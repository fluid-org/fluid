module Eval where

import Prelude hiding (absurd, apply)

import Bind (Name, Var, dottedName, prefixOf, varAnon, varThis)
import Classes (ClassTable, ancestors, arity, askClasses, checkArity, fieldNames)
import Control.Monad.Error.Class (class MonadError)
import Control.Monad.State (class MonadState, runStateT)
import Data.Array as A
import Data.Either (either)
import Data.Foldable (elem, fold, foldM, foldl)
import Data.FunctorWithIndex (mapWithIndex)
import Data.List (List(..), drop, elemIndex, length, take, zip, (:))
import Data.List as L
import Data.List.NonEmpty (fromList, toList) as NEL
import Data.List.NonEmpty (head, last, snoc, unsnoc)
import Data.Map as Map
import Data.Maybe (Maybe(..), maybe)
import Data.Profunctor.Strong (first, second)
import Data.Set (Set)
import Data.Set as Set
import Data.Traversable (for, traverse)
import Data.Tuple (fst, snd)
import DepGraph (DepGraph, Support, VisibleGraph, addTrace, attachDoc, bindings, construct, controlDep, materialise, newStmtTrace, reuse, dataDep, tupling)
import Dict (Dict)
import Dict (fromFoldable) as D
import Effect.Exception (Error)
import Expr (Branch(..), Def(..), Expr(..), Import(..), Module(..), Pattern(..), Qualifier(..), Stmt(..), assigns, bv, fv)
import File (withClasses)
import Lattice (DepKind, Raw)
import Literal (Literal(..), eqLiteral)
import Module.Defs (ModuleName, builtins, submods)
import Operator (binopSymbol, unopSymbol)
import Path (Position, Step(..), Vertex, followedBy)
import Pretty (prettyP)
import Primitive (applyBinop, boolean, dropα, int, string, typeMismatch, unopFun, unpack, unpack')
import Trace as Tr
import Types (Type(..)) as T
import Types.Defs (cComplex)
import Util (type (×), absurd, check, definitely', error, isEmpty, orElse, orThrow, quoted, singleton, throw, withMsg, (×))
import Util.Map (get, keys, lookup, lookup', mapWithKey, maplet, restrict, unionWith_never, (<+>), (\\))
import Util.Pair (Pair(..))
import Util.Set (empty, (∪))
import Val (BaseVal(..), Fun(..)) as V
import Val (class HasModuleStore, class MonadEval, class MonadProgram, ModuleState(..), loadedEnv, DictRep(..), Env(..), EnvAt, ForeignOp(..), ForeignOp'(..), GVal, MatrixRep(..), ValAt, Val(..), elementCount, forDefs, modifyModuleStore, moduleStore, child, valAt)
import Val.Dependence (applyDepFun, bindingsAt, childAt, concatOf, deliver, dictionary, elementAt, elementsAt, elementStep, explode, lengthPositions, newValue, positionsIn, reuseAt, sequenceOf)

-- Returned value, or bindings introduced and any new control positions
data Result = Returns ValAt | Assigns EnvAt (Set Position)

asReturns :: Result -> ValAt
asReturns (Returns pv) = pv
asReturns (Assigns _ _) = error "Returns expected"

asAssigns :: Result -> EnvAt × Set Position
asAssigns (Assigns ρ ps) = ρ × ps
asAssigns (Returns _) = error "Assigns expected"

controlledBy :: Set Position -> Set Position -> Set Position
controlledBy qs ps = if isEmpty qs then ps else qs

-- Variables bound if the pattern matches the value at a position; also each inspected position
matches :: ClassTable -> ValAt -> Pattern -> Maybe EnvAt × List Position
matches _ pv (PVar x)
   | x == varAnon = Just empty × Nil
   | otherwise = Just (maplet x pv) × Nil
matches _ _ PWild = Just empty × Nil
matches classes pv (PAs p x) = first (map (_ `unionWith_never` maplet x pv)) (matches classes pv p)
matches classes pv@(q × Val _ v) p = second (q : _) case v, p of
   V.Lit ℓ', PLit ℓ | eqLiteral ℓ ℓ' -> Just empty × Nil
   V.Obj c' xvs, PConstr c ps Nil
      | c `elem` ancestors classes c' ->
           matchesMany classes ((\(x × _) -> childAt (Field x) pv) <$> take (length ps) xvs) ps
   V.Dictionary (DictRep xvs), PRecord xps ->
      case traverse (\(x × p') -> lookup x xvs $> (x × childAt (DictVal x) pv × p')) xps of
         Just kvs -> second ((kvs <#> \(x × _) -> fst (childAt (DictKey x) pv)) <> _)
            (matchesMany classes (fst <<< snd <$> kvs) (snd <<< snd <$> kvs))
         Nothing -> Nothing × Nil
   V.List vs, PList ps | A.length vs == length ps -> matchesMany classes (elementsAt pv) ps
   V.Tuple vs, PTuple ps | A.length vs == length ps -> matchesMany classes (elementsAt pv) ps
   _, _ -> Nothing × Nil

matchesMany :: ClassTable -> List ValAt -> List Pattern -> Maybe EnvAt × List Position
matchesMany _ Nil Nil = Just empty × Nil
matchesMany classes (pv : pvs) (p : ps) = case matches classes pv p of
   Nothing × qs -> Nothing × qs
   Just ρ × qs -> case matchesMany classes pvs ps of
      Nothing × qs' -> Nothing × (qs <> qs')
      Just ρ' × qs' -> Just (ρ `unionWith_never` ρ') × (qs <> qs')
matchesMany _ _ _ = error absurd

-- Bindings of the first matching case; also every position inspected in trying the cases
--now also returns selected case alongside its bindings, so tracing can retain the matched pattern
dispatch :: forall b. ClassTable -> List (Pattern × b) -> ValAt -> Maybe (EnvAt × b) × Set Position
dispatch classes cases pv = second Set.fromFoldable (go cases)
   where
   go :: List (Pattern × b) -> Maybe (EnvAt × b) × List Position
   go Nil = Nothing × Nil
   go ((p × b) : cases') = case matches classes pv p of
      Just ρ × qs -> Just (ρ × b) × qs
      Nothing × qs -> second (qs <> _) (go cases')

-- dispatch on a single pattern, which must match.
destructure :: forall m. MonadError Error m => ClassTable -> Pattern -> ValAt -> m (EnvAt × Set Position)
destructure classes p pv = case dispatch classes (singleton (p × unit)) pv of
   Just (ρ × _) × qs -> pure (ρ × qs)
   Nothing × _ -> throw ("Pattern mismatch: " <> prettyP (snd pv) <> " does not match " <> prettyP p)

object :: forall s. Semiring s => ClassTable -> Support (Set Position) s -> Name -> List (GVal s) -> GVal s
object classes support c vs = Val unit (V.Obj c (zip (fieldNames classes c) (fst <$> vs))) ×
   construct support (Map.fromFoldable (zip (Field <$> fieldNames classes c) (snd <$> vs)))

-- Closure which captures ρ, reusing position of each binding; root depends on control positions ps
closure :: forall s. Semiring s => Set Position -> EnvAt -> Dict Def -> Def -> GVal s
closure ps ρ ds d = Val unit (V.Fun (V.Closure (Env (snd <$> ρ)) ds d)) ×
   construct (controlDep ps) (maplet ClosureEnv (tupling (bindings (reuse <<< fst <$> ρ))))

-- Bind each definition in xs to its closure at new vertex; closure root depends on control positions ps
closeDefs
   :: forall m s. MonadState (DepGraph Val s) m => Semiring s => Set Position -> EnvAt -> Dict Def -> Set Var -> m EnvAt
closeDefs ps ρ ds xs = traverse identity (mapWithKey close (restrict xs ds))
   where
   close x d =
      let ds' = ds `forDefs` d
      in record (closure ps (restrict (fv ds' ∪ fv d) ρ) ds' d × Tr.ImplicitValueTrace (Tr.DefinitionClosure x))

record :: forall m s. MonadState (DepGraph Val s) m => GVal s × Tr.Trace (Raw Val) Tr.TraceRef -> m ValAt
record (v × tr) = do
   pv@((a × _) × _) <- newValue v
   addTrace a tr
   pure pv

-- ======================
-- Evaluation
-- ======================

-- Evaluator specialised to its class dictionaries once per use
eval
   :: forall m s
    . MonadEval s m
   => { stmt :: EnvAt -> Set Position -> Stmt -> m (Result × Vertex)
      , program :: EnvAt -> Set Position -> Stmt -> m (ValAt × Vertex)
      }
eval = { stmt, program }
   where
   expr :: EnvAt -> Set Position -> Expr -> m ValAt
   expr ρ ps = case _ of
      DocExpr doc body -> do
         pvBody <- expr ρ ps body
         pv@((a × _) × _) <- newValue (reuseAt pvBody)
         ((a' × _) × _) <- expr (ρ <+> maplet varThis pv) ps doc
         attachDoc a a'
         addTrace a (Tr.ExprTrace (Tr.DocExpr (Tr.ValueRef (fst pvBody))))
         pure pv
      e -> value e >>= \(v × tr) -> record (v × Tr.ExprTrace tr)
      where
      literal ℓ = Val unit (V.Lit ℓ) × construct (controlDep ps) Map.empty

      -- Value of an expression, before vertex is allocated
      value :: Expr -> m (GVal s × Tr.ExprTrace Tr.TraceRef)
      value = case _ of
         Var x -> pure (deliver ps (reuseAt (get x ρ)) × Tr.Variable x)
         Lit ℓ -> pure (literal ℓ × Tr.Literal ℓ)
         Imaginary y -> askClasses <#> \classes ->
            object classes (controlDep ps) cComplex (literal (Float 0.0) : literal (Float y) : Nil) × Tr.ImLiteral y
         Dictionary ees -> for ees (\(Pair e e') -> dictEntry ρ ps e e') <#> \kvs ->
            deliver ps (dictionary (controlDep ps) (kvs <#> \(pv × pv') -> reuseAt pv × reuseAt pv'))
               × Tr.DictLiteral (kvs <#> \(pv × pv') -> Pair (Tr.ValueRef (fst pv)) (Tr.ValueRef (fst pv')))
         DictComp e e' gs -> do
            pv@(p × _) <- qualifiers body ρ ps gs
            pure
               ( deliver ps (dictionary (dataDep p) (elementsAt pv <#> \pv' -> reuseAt (childAt (Element 0) pv') × reuseAt (childAt (Element 1) pv')))
                    × Tr.DictComp e e' gs (Tr.ValueRef p)
               )
            where
            body ρ' ps' = do
               kv@(pv × pv') <- dictEntry ρ' ps' e e'
               pure
                  ( singletonList ps' (entry kv)
                       × Tr.DictYield { bindings: snd <$> restrict (bv gs) ρ', body: Pair (fst pv) (fst pv') }
                  )
         List es -> do
            pvs <- traverse (expr ρ ps) es
            pure (sequenceOf V.List (controlDep ps) (reuseAt <$> pvs) × Tr.ListLiteral (Tr.ValueRef <<< fst <$> pvs))
         Tuple es -> do
            pvs <- traverse (expr ρ ps) es
            pure (sequenceOf V.Tuple (controlDep ps) (reuseAt <$> pvs) × Tr.TupleLiteral (Tr.ValueRef <<< fst <$> pvs))
         ListComp e gs -> do
            pv <- qualifiers body ρ ps gs
            pure (reuseAt pv × Tr.ListComp e gs (Tr.ValueRef (fst pv)))
            where
            body ρ' ps' = do
               pv <- expr ρ' ps' e
               pure
                  ( singletonList ps' (reuseAt pv)
                       × Tr.ListYield { bindings: snd <$> restrict (bv gs) ρ', body: fst pv }
                  )
         Constr c es -> do
            classes <- askClasses
            checkArity c (length es) classes
            pvs <- traverse (expr ρ ps) es
            pure (object classes (controlDep ps) c (reuseAt <$> pvs) × Tr.ObjectConstructor c (Tr.ValueRef <<< fst <$> pvs))
         Matrix e (x × y) e' -> do
            pv@(_ × v) <- expr ρ ps e'
            i' × j' <- case v of
               Val _ (V.Tuple [ Val _ (V.Lit (Int i')), Val _ (V.Lit (Int j')) ]) -> pure (i' × j')
               Val _ u -> throw (typeMismatch u "pair of int")
            check
               (i' >= 1 && j' >= 1)
               ("array must be at least (" <> show (1 × 1) <> "); got (" <> show (i' × j') <> ")")
            is <- for (A.range 0 (i' - 1)) (index (fst (childAt (Element 0) pv)))
            js <- for (A.range 0 (j' - 1)) (index (fst (childAt (Element 1) pv)))
            rss <- for is \pi -> for js \pj -> expr (ρ <+> (maplet x pi `unionWith_never` maplet y pj)) ps e
            pure $
               ( Val unit (V.Matrix (MatrixRep ((map snd <$> rss) × child (Element 0) v × child (Element 1) v))) ×
                    construct (controlDep ps)
                       ( Map.fromFoldable $
                            [ MatrixRows × reuse (fst (childAt (Element 0) pv)), MatrixCols × reuse (fst (childAt (Element 1) pv)) ]
                               <> A.concat (mapWithIndex (\i -> mapWithIndex (\j (q × _) -> MatrixElement i j × reuse q)) rss)
                       )
               ) × Tr.Matrix (Tr.ValueRef (fst pv)) (map (map (Tr.ValueRef <<< fst)) rss)
            where
            index :: Position -> Int -> m ValAt
            index dim n = record
               ( (Val unit (V.Lit (Int n)) × construct (controlDep (singleton dim)) Map.empty)
                    × Tr.ImplicitValueTrace (Tr.MatrixIndex n (Tr.ValueRef dim))
               )
         Lambda d -> pure (closure ps (restrict (fv d) ρ) empty d × Tr.Lambda d)
         Type τ -> pure ((Val unit (V.Fun (V.Type τ)) × construct (controlDep ps) Map.empty) × Tr.Type τ)
         Attribute e x -> do
            pv@(p × v) <- expr ρ ps e
            case v of
               Val _ (V.Obj c xvs) -> do
                  _ <- elemIndex x (fst <$> xvs) # orElse (quoted (dottedName c) <> " does not have field " <> quoted x)
                  pure (deliver (singleton p) (reuseAt (childAt (Field x) pv)) × Tr.Attribute x (Tr.ValueRef p))
               _ -> throw $ "Found " <> prettyP v <> ", expected object"
         Subscript e e' -> do
            pv@(_ × v) <- expr ρ ps e
            pv'@(_ × v') <- expr ρ ps e'
            let
               Val _ u = v
               Val _ u' = v'
            case u, u' of
               V.Dictionary (DictRep d), V.Lit (Str k) -> do
                  _ <- withMsg "Dict lookup" $ lookup k d # orElse ("Key \"" <> k <> "\" not found")
                  subscript (singleton (fst (childAt (DictKey k) pv))) pv pv' (reuseAt (childAt (DictVal k) pv))
               V.Dictionary _, _ -> throw $ "Found " <> prettyP v' <> ", expected str"
               _, V.Lit (Int i) | Just n <- elementCount v -> do
                  let i' = if i < 0 then n + i else i
                  unless (0 <= i' && i' < n) $ throw ("Index " <> show i <> " out of range")
                  subscript empty pv pv' (elementAt i' pv)
               V.List _, _ -> throw $ "Found " <> prettyP v' <> ", expected int"
               V.Tuple _, _ -> throw $ "Found " <> prettyP v' <> ", expected int"
               V.Lit (Str _), _ -> throw $ "Found " <> prettyP v' <> ", expected int"
               V.Matrix (MatrixRep (_ × m × n)), V.Tuple [ Val _ (V.Lit (Int i)), Val _ (V.Lit (Int j)) ] -> do
                  unless (0 <= i && i < dropα (unpack' int m) && 0 <= j && j < dropα (unpack' int n)) $ throw ("Index (" <> show i <> ", " <> show j <> ") out of range")
                  subscript empty pv pv' (reuseAt (childAt (MatrixElement i j) pv))
               V.Matrix _, _ -> throw $ "Found " <> prettyP v' <> ", expected pair of int"
               _, _ -> throw $ "Found " <> prettyP v <> ", expected list, tuple, str, dict or matrix"
            where
            -- Child u at index pv' of pv; qs are further control positions
            subscript :: Set Position -> ValAt -> ValAt -> GVal s -> m (GVal s × Tr.ExprTrace Tr.TraceRef)
            subscript qs (p × _) pv' u = pure (deliver (singleton p ∪ qs ∪ positionsIn pv') u × Tr.Subscript (Tr.ValueRef p) (Tr.ValueRef (fst pv')))
         ModMember q x -> do
            { modules } <- moduleStore
            pv <- withMsg "Module member" (lookup' x (definitely' (loadedEnv (get q modules))))
            pure (deliver ps (reuseAt pv) × Tr.ModMember q x)
         App e es -> do
            pv <- expr ρ ps e
            pvs <- traverse (expr ρ ps) es
            second Tr.App <$> withMsg ("In " <> funName e) (apply pv pvs)
         BinOp e op e' -> do
            pv <- expr ρ ps e
            pv' <- expr ρ ps e'
            v <- withMsg ("In " <> binopSymbol op) $ orThrow (applyBinop op ps pv pv')
            pure (v × Tr.Binary op (Tr.ValueRef (fst pv)) (Tr.ValueRef (fst pv')))
         UnOp op e -> do
            pv <- expr ρ ps e
            v <- withMsg ("In " <> unopSymbol op) $ orThrow (applyDepFun (unopFun op) Set.empty ps (pv : Nil))
            pure (v × Tr.Unary op (Tr.ValueRef (fst pv)))
         And e e' -> do
            { holds, pv: pv@(p × _) } <- condition ρ ps e
            if holds then do
               pv' <- expr ρ (singleton p) e'
               pure (reuseAt pv' × Tr.AndFull (Tr.ValueRef p) (Tr.ValueRef (fst pv')))
            else pure (reuseAt pv × Tr.AndShort (Tr.ValueRef p) e')
         Or e e' -> do
            { holds, pv: pv@(p × _) } <- condition ρ ps e
            if holds then pure (reuseAt pv × Tr.OrShort (Tr.ValueRef p) e')
            else do
               pv' <- expr ρ (singleton p) e'
               pure (reuseAt pv' × Tr.OrFull (Tr.ValueRef p) (Tr.ValueRef (fst pv')))
         Cond e1 e e2 -> do
            { holds, pv: p × _ } <- condition ρ ps e
            pv <- expr ρ (singleton p) (if holds then e1 else e2)
            pure (reuseAt pv × if holds then Tr.CondTrue (Tr.ValueRef p) (Tr.ValueRef (fst pv)) e2 else Tr.CondFalse (Tr.ValueRef p) e1 (Tr.ValueRef (fst pv)))
         DocExpr _ _ -> error absurd

   -- Positions of key e and value e'
   dictEntry :: EnvAt -> Set Position -> Expr -> Expr -> m (ValAt × ValAt)
   dictEntry ρ ps e e' = do
      pv <- expr ρ ps e
      _ <- orThrow (unpack string (snd pv))
      (pv × _) <$> expr ρ ps e'

   -- Tuple of key and value
   entry :: ValAt × ValAt -> GVal s
   entry (pv × pv') = sequenceOf V.Tuple mempty (reuseAt pv : reuseAt pv' : Nil)

   funName :: Expr -> String
   funName (Var x) = quoted x
   funName (App e _) = funName e
   funName _ = "unknown"

   -- Evaluate e as a Boolean
   condition :: EnvAt -> Set Position -> Expr -> m { holds :: Boolean, pv :: ValAt }
   condition ρ ps e = do
      pv <- expr ρ ps e
      holds × _ <- orThrow (unpack boolean (snd pv))
      pure { holds, pv }

   singletonList :: Set Position -> GVal s -> GVal s
   singletonList ps v = sequenceOf V.List (controlDep ps) (v : Nil)

   -- Evaluate qualifiers gs and return list of elements; body returns list of one element
   qualifiers
      :: (EnvAt -> Set Position -> m (GVal s × Tr.QualifierTrace (Raw Val) Position))
      -> EnvAt
      -> Set Position
      -> List Qualifier
      -> m ValAt
   qualifiers body ρ ps gs = elements gs >>= \(v × tr) -> record (v × Tr.QualifierTrace (Tr.ValueRef <$> tr))
      where
      -- List of elements, before vertex is allocated
      elements :: List Qualifier -> m (GVal s × Tr.QualifierTrace (Raw Val) Position)
      elements Nil = body ρ ps
      elements (Guard e : gs') = do
         { holds, pv: q × _ } <- condition ρ ps e
         if holds then do
            pvRest <- qualifiers body ρ (singleton q) gs'
            pure (reuseAt pvRest × Tr.GuardPassed q (fst pvRest))
         else pure ((Val unit (V.List []) × construct (controlDep (singleton q)) Map.empty) × Tr.GuardFailed q)
      elements (Generator p e : gs') = do
         pv@(_ × v) <- expr ρ ps e
         n <- case elementCount v of
            Just n -> pure n
            Nothing -> throw ("Found " <> prettyP v <> ", expected list, tuple, str or dict")
         classes <- askClasses
         pvs <- case traverse (flip elementStep v) (L.take n (L.range 0 n)) of
            Just steps -> pure (flip childAt pv <$> steps)
            Nothing -> elementsAt <$> record (explode pv × Tr.ImplicitValueTrace (Tr.ExplodedSequence (Tr.ValueRef (fst pv))))
         candidates <- for pvs \pv' ->
            case dispatch classes (singleton (p × unit)) pv' of
               Nothing × qs -> pure ((Nil × qs) × Nothing)
               Just (ρ' × _) × qs -> do
                  pvRest <- qualifiers body (ρ <+> ρ') (lengthPositions pv ∪ qs) gs'
                  pure ((singleton pvRest × empty) × Just (fst pvRest))
         let pvs' × ps' = fold (fst <$> candidates)
         pure
            ( concatOf V.List (controlDep (lengthPositions pv ∪ ps')) pvs'
                 × Tr.GeneratorTrace (fst pv) (snd <$> candidates)
            )
      elements (Decl p e : gs') = do
         pv <- expr ρ ps e
         classes <- askClasses
         ρ' × qs <- destructure classes p pv
         pv' <- qualifiers body (ρ <+> ρ') (controlledBy qs ps) gs'
         pure (reuseAt pv' × Tr.DeclTrace (fst pv) (fst pv'))

   stmt :: EnvAt -> Set Position -> Stmt -> m (Result × Vertex)
   stmt ρ ps s = do
      res × tr <- result ρ ps s
      a <- newStmtTrace tr
      pure (res × a)

   result :: EnvAt -> Set Position -> Stmt -> m (Result × Tr.StmtTrace Tr.TraceRef)
   result ρ ps = case _ of
      Return e -> do
         pv <- expr ρ ps e
         res <- newReturn pv
         pure (res × Tr.Return (Tr.ValueRef (fst pv)))
      --keep source for branches not executed; only executed refs are premises
      If bs s_opt -> go Nil (NEL.toList bs) ps
         where
         go branches Nil ps' = case s_opt of
            Nothing -> packAssigns empty ps' (Tr.Conditional branches Nothing)
            Just s' -> do
               res × tr <- stmt ρ ps' s'
               let tr' = Tr.Conditional branches (Just (Tr.ElseTaken (Tr.StmtRef tr)))
               case res of
                  Returns pv -> (_ × tr') <$> newReturn pv
                  Assigns ρ' qs -> packAssigns ρ' (controlledBy qs ps') tr'
         go branches (Branch e s' : bs') ps' = do
            { holds, pv: q × _ } <- condition ρ ps' e
            if holds then do
               res × tr <- stmt ρ (singleton q) s'
               let
                  remaining = bs' <#> \(Branch conditionSource bodySource) -> Tr.NotReached conditionSource bodySource
                  tr' = Tr.Conditional
                     (branches <> (Tr.Taken (Tr.ValueRef q) (Tr.StmtRef tr) : remaining))
                     (Tr.ElseNotTaken <$> s_opt)
               case res of
                  Returns pv -> (_ × tr') <$> newReturn pv
                  Assigns ρ' qs -> packAssigns ρ' (controlledBy qs (singleton q)) tr'
            else go (branches <> singleton (Tr.NotTaken (Tr.ValueRef q) s')) bs' (singleton q)
      Match e bs -> do
         pv <- expr ρ ps e
         classes <- askClasses
         case dispatch classes (map (\(p × s') -> p × (p × s')) (NEL.toList bs)) pv of
            Nothing × qs -> packAssigns empty qs (Tr.MatchFailed (Tr.ValueRef (fst pv)))
            Just (ρ' × (p × s')) × qs -> do
               res × tr <- stmt (ρ <+> ρ') (controlledBy qs ps) s'
               let tr' = Tr.MatchTaken (Tr.ValueRef (fst pv)) p (Tr.StmtRef tr)
               case res of
                  Returns pv' -> (_ × tr') <$> newReturn pv'
                  Assigns ρ'' qs' -> packAssigns (ρ' <+> ρ'') (controlledBy qs' qs) tr'
      Declare x -> packAssigns empty empty (Tr.Declare x)
      Assign p e -> do
         pv <- expr ρ ps e
         classes <- askClasses
         ρ' × qs <- destructure classes p pv
         packAssigns ρ' qs (Tr.Assign p (Tr.ValueRef (fst pv)))
      DefRegion ds -> closeDefs ps ρ ds (keys ds) >>= \ρ' -> packAssigns ρ' empty (Tr.DefRegion ds)
      Pass -> packAssigns empty empty Tr.Pass
      ExprStmt e -> expr ρ ps e >>= \pv -> packAssigns empty empty (Tr.ExprStmt (Tr.ValueRef (fst pv)))
      Assert e e_opt -> do
         { holds, pv: q × _ } <- condition ρ ps e
         if holds then packAssigns empty (singleton q) (Tr.AssertPassed (Tr.ValueRef q))
         else case e_opt of
            Nothing -> throw "AssertionError"
            Just e' -> do
               _ × Val _ u <- expr ρ (singleton q) e'
               throw ("AssertionError: " <> either (\_ -> prettyP u) identity (string.unpack u))
      Dataclass c -> do
         pv <- record ((Val unit (V.Fun (V.Type (T.ClassTy c Nil))) × constant) × Tr.ImplicitValueTrace (Tr.ClassValue c))
         packAssigns (maplet (last c) pv) empty (Tr.Dataclass c)
      TypeAlias x αs τ -> do
         pv <- record ((Val unit (V.TypeAlias αs τ) × constant) × Tr.ImplicitValueTrace (Tr.TypeAliasValue x))
         packAssigns (maplet x pv) empty (Tr.TypeAlias x αs τ)
      s@(Seq _ _) -> do
         res × tr <- build empty empty s
         case res of
            Returns pv -> (_ × tr) <$> newReturn pv
            Assigns _ _ -> pure (res × tr)
         where
         --accumulate bindings and ctrls down the sequence, stopping at the first return
         build :: EnvAt -> Set Position -> Stmt -> m (Result × Tr.StmtTrace Tr.TraceRef)
         build ρ' qs (Seq t t') = do
            res × a <- stmt (ρ <+> ρ') (controlledBy qs ps) t
            case res of
               Returns pv -> pure (Returns pv × Tr.SeqReturned (Tr.StmtRef a) t')
               Assigns ρ'' qs' -> do
                  res' × tr' <- build (ρ' <+> ρ'') (controlledBy qs' qs) t'
                  b <- newStmtTrace tr'
                  pure (res' × Tr.SeqFull (Tr.StmtRef a) (Tr.StmtRef b))
         build ρ' qs t = do
            res × tr <- result (ρ <+> ρ') (controlledBy qs ps) t
            case res of
               Returns _ -> pure (res × tr)
               Assigns ρ'' qs' -> packAssigns (ρ' <+> ρ'') (controlledBy qs' qs) tr
      where
      constant = construct (controlDep ps) Map.empty

   --before, this was "returns" and attached trace to newly created vertex, but now this is deferred to stmt
   --record return alias separately
   newReturn :: ValAt -> m Result
   newReturn pv = Returns <$> record (reuseAt pv × Tr.ImplicitValueTrace (Tr.ReturnAlias (Tr.ValueRef (fst pv))))

   packAssigns :: EnvAt -> Set Position -> Tr.StmtTrace Tr.TraceRef -> m (Result × Tr.StmtTrace Tr.TraceRef)
   packAssigns ρ qs trace = pure (Assigns ρ qs × trace)

   program :: EnvAt -> Set Position -> Stmt -> m (ValAt × Vertex)
   program ρ ps (Seq t t') = do
      res × a <- stmt ρ ps t
      let ρ' × qs = asAssigns res
      pv × b <- program (ρ <+> ρ') (controlledBy qs ps) t'
      root <- newStmtTrace (Tr.SeqFull (Tr.StmtRef a) (Tr.StmtRef b))
      pure (pv × root)
   program ρ ps (ExprStmt e) = do
      pv <- expr ρ ps e
      a <- newStmtTrace (Tr.ExprStmt (Tr.ValueRef (fst pv)))
      pure (pv × a)
   program _ _ _ = error absurd

   -- Apply function, partially if there are fewer arguments than its arity; apply the result to any arguments
   -- beyond the arity
   apply :: ValAt -> List ValAt -> m (GVal s × Tr.AppTrace Tr.TraceRef)
   apply pv@(q × v) pvs = case v of
      Val _ (V.Fun (V.Partial _ us)) ->
         applyFun (childAt PartialFun pv) (mapWithIndex (\i _ -> childAt (PartialArg i) pv) us) pvs
      _ -> applyFun pv Nil pvs
      where
      applyFun :: ValAt -> List ValAt -> List ValAt -> m (GVal s × Tr.AppTrace Tr.TraceRef)
      applyFun pv'@(q' × u) stored supplied = case u of
         Val _ (V.Fun φ) -> do
            n <- arity'
            let k = length stored + length supplied
            if k < n then
               pure $
                  ( Val unit (V.Fun (V.Partial u (snd <$> (stored <> supplied)))) × construct (controlDep (singleton q))
                       (Map.fromFoldable ((PartialFun × reuse q') : mapWithIndex (\i (p × _) -> PartialArg i × reuse p) (stored <> supplied)))
                  )
                     × Tr.Partial (Tr.ValueRef q) (Tr.ValueRef <<< fst <$> supplied)
            else if k == n then call φ
            else do
               let consumed = n - length stored
               v' × tr <- applyFun pv' stored (take consumed supplied)
               pv'' <- record (v' × Tr.AppTrace tr)
               apply pv'' (drop consumed supplied)
            where

            arity' :: m Int
            arity' = case φ of
               V.Closure _ _ (Def xs _) -> pure (length xs)
               V.Prim (ForeignOp (_ × ForeignOp' φ')) -> pure φ'.arity
               V.Type (T.ClassTy c _) -> askClasses >>= arity c
               V.Type τ -> throw ("Not callable: " <> prettyP τ)
               V.Partial _ _ -> error absurd
         _ -> throw $ "Found " <> prettyP u <> ", expected function"
         where
         call :: V.Fun Unit -> m (GVal s × Tr.AppTrace Tr.TraceRef)
         call = case _ of
            V.Closure γ ds d@(Def xs s) -> do
               ρ_ds <- closeDefs (singleton q) ρ ds (fv d)
               res × tr <- stmt (ρ <+> ρ_ds <+> args) (singleton q) s
               pure (reuseAt (asReturns res) × Tr.Closure (Tr.ValueRef q) (Tr.ValueRef <<< fst <$> supplied) (Tr.StmtRef tr))
               where
               ρ = bindingsAt (q' `followedBy` singleton ClosureEnv) γ
               args = foldl (\ρ1 (x × pu) -> if x == varAnon then ρ1 else ρ1 `unionWith_never` maplet x pu) empty (zip xs (stored <> supplied))
            V.Prim (ForeignOp (name × ForeignOp' { depOp })) -> do
               v' <- depOp (singleton q) (stored <> supplied)
               pure (v' × Tr.Primitive name (Tr.ValueRef q) (Tr.ValueRef <<< fst <$> supplied))
            V.Type (T.ClassTy c _) -> askClasses <#> \classes ->
               object classes (controlDep (singleton q)) c (reuseAt <$> (stored <> supplied))
                  × Tr.Constructor c (Tr.ValueRef q) (Tr.ValueRef <<< fst <$> supplied)
            V.Type _ -> error absurd
            V.Partial _ _ -> error absurd

-- Evaluate module q from given environment; bindings of body override module value of each submodule
evalModule :: forall m s. MonadEval s m => EnvAt -> ModuleName -> Module -> m EnvAt
evalModule ρ q (Module ιs s) = do
   ρ' <- foldM (evalImport q) empty ιs
   { modules } <- moduleStore
   ρ'' × _ <- asAssigns <<< fst <$> eval.stmt (ρ <+> ρ') empty s
   (_ <+> ρ'') <$> traverse record ((subMods modules <+> unbound) \\ ρ'')
   where
   subMods modules = moduleVal <$> D.fromFoldable (submods (Map.keys modules) q)
   unbound = D.fromFoldable (L.fromFoldable (assigns s) <#> \x ->
      x × ((Val unit V.Unbound × construct mempty Map.empty) × Tr.ImplicitValueTrace (Tr.UnboundMember q x)))

-- Allocate input vertex for each member of predefined module
predefinedModule :: forall m s. MonadState (DepGraph Val s) m => Semiring s => ModuleName -> Raw Env -> m EnvAt
predefinedModule q (Env ρ) = traverse record (mapWithKey member ρ)
   where member x v = (v × construct mempty Map.empty) × Tr.ImplicitValueTrace (Tr.PredefinedMember q x)

-- Bind imported members, and names of imported modules to module values.
evalImport
   :: forall m s
    . MonadEval s m
   => ModuleName
   -> EnvAt
   -> Import
   -> m EnvAt
evalImport enclosing ρ = case _ of
   Import q Nothing -> do
      _ <- load q
      loadAncestors Nothing q
      record (moduleVal (pure (head q))) <#> \pv -> ρ <+> maplet (head q) pv
   Import q (Just xs) -> do
      ρ_q <- load q
      loadAncestors (Just enclosing) q
      importsFrom q ρ_q ρ xs
   where
   loadAncestors bound q = case NEL.fromList (unsnoc q).init of
      Nothing -> pure unit
      Just q'
         | maybe false (q' `prefixOf` _) bound -> pure unit
         | otherwise -> void (load q') *> loadAncestors bound q'

   importsFrom q ρ_q = foldM step
      where
      step ρ' x = do
         { modules } <- moduleStore
         when (Map.member (snoc q x) modules) (void (load (snoc q x)))
         pure (ρ' <+> maplet x (get x ρ_q))

moduleVal :: forall s. Semiring s => ModuleName -> GVal s × Tr.Trace (Raw Val) Tr.TraceRef
moduleVal q = (Val unit (V.Module q) × construct mempty Map.empty) × Tr.ImplicitValueTrace (Tr.ModuleValue q)

builtinsEnv :: forall m s. HasModuleStore s m => m EnvAt
builtinsEnv = moduleStore <#> \{ modules } -> definitely' (loadedEnv (get builtins modules))

load :: forall m s. MonadEval s m => ModuleName -> m EnvAt
load q = do
   { modules } <- moduleStore
   case Map.lookup q modules of
      Just (Loaded ρ) -> pure ρ
      Just (Parsed body) -> builtinsEnv >>= \ρ -> evalModule ρ q body >>= loaded
      Nothing -> loaded empty
   where
   loaded ρ = modifyModuleStore (\s -> s { modules = Map.insert q (Loaded ρ) s.modules }) $> ρ

type Eval =
   { g :: DepGraph Val DepKind
   , out :: Vertex
   , traceRoot :: Vertex
   }

visible :: Eval -> Set Vertex
visible { g, out } = Map.keys g.docs ∪ Set.fromFoldable (Map.values g.docs) ∪ singleton out

-- Graph of the visible vertices, which are labelled by values
visibleGraph :: Eval -> VisibleGraph Val DepKind
visibleGraph r = materialise r.g (visible r)

-- Vertices documented with the name x.
documentedAs :: forall s. DepGraph Val s -> String -> Array Vertex
documentedAs g x = A.fromFoldable (Map.keys (Map.filter (\d -> valAt g d == Val unit (V.Lit (Str x))) g.docs))

evalProgram
   :: forall m
    . MonadProgram m
   => EnvAt -- imported bindings
   -> ClassTable
   -> Stmt
   -> m Eval
evalProgram ρ classes s =
   withClasses classes do
      { depGraph } <- moduleStore
      (pv × traceRoot) × g <- flip runStateT depGraph do
         ρ' <- builtinsEnv
         eval.program (ρ' <+> ρ) empty s
      pure { g, out: fst (fst pv), traceRoot }
