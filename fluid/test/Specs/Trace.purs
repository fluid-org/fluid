module Test.Specs.Trace where

import Prelude

import Control.Monad.State (runStateT)
import Data.Foldable (any, foldMap, for_)
import Data.List (List(..), (:))
import Data.List as List
import Data.Map as Map
import Data.Maybe (Maybe(..))
import Data.String (joinWith)
import Data.Set as Set
import Dict as Dict
import Eval (Eval, eval, evalProgram)
import DepGraph as G
import Expr as E
import File (withClasses)
import Literal (Literal(..))
import Module (prepConfig, throwParseFailure)
import Path (Vertex(..))
import Pretty (prettyP)
import Pretty.Trace (renderTrace)
import Test.Util (TestSuite, checkPretty)
import Trace as Tr
import Trace.Term (TraceTerm(..), holes, traceToTerm)
import Trace.Transform (contractUndocumented)
import Types as T
import Util (check, (×))
import Val (class MonadProgram, Val, moduleStore, valAt)

traceTests :: forall m. MonadProgram m => TestSuite m
traceTests =
   [ "trace/closure" × do
        ev <- evaluate (add <> "add(1, 2)\n") "3"
        case Map.lookup ev.out ev.g.traces of
           Just (Tr.ExprTrace (Tr.App (Tr.Closure _ (left : right : Nil) bodyRef))) -> do
              checkAt ev left "1"
              checkAt ev right "2"
              body <- returnBody ev bodyRef
              checkAt ev body "3"
              check
                 ( case traceAt ev body of
                      Just (Tr.ExprTrace (Tr.Binary E.Add _ _)) -> true
                      _ -> false
                 )
                 "Closure body lost its expression trace"
           _ -> failTrace ev "Expected closure application with ordered arguments and return trace"
   , "trace/primitive" × do
        ev <- evaluate "len([1, 2])\n" "2"
        case Map.lookup ev.out ev.g.traces of
           Just (Tr.ExprTrace (Tr.App (Tr.Primitive _ _ (argument : Nil)))) ->
              checkAt ev argument "[1, 2]"
           _ -> failTrace ev "Expected primitive application with one argument"
   , "trace/imaginary literal" × do
        ev <- evaluate "2j\n" "2j"
        case Map.lookup ev.out ev.g.traces of
           Just trace@(Tr.ExprTrace (Tr.ImLiteral y)) -> do
              check (y == 2.0) "Imaginary trace lost its literal coefficient"
              check (List.null (Tr.premises trace)) "Imaginary literal introduced expression premises"
           _ -> failTrace ev "Expected an explicit imaginary-literal rule"
   , "trace/type value" × do
        { inputs, classes } <- throwParseFailure (prepConfig "0\n")
        ev <- evalProgram inputs classes (E.ExprStmt (E.Type (T.PrimitiveTy T.Int)))
        checkPretty "int" (prettyP (valAt ev.g ev.out))
        case Map.lookup ev.out ev.g.traces of
           Just trace@(Tr.ExprTrace (Tr.Type τ)) -> do
              check (τ == T.PrimitiveTy T.Int) "Type trace lost the evaluated type"
              check (List.null (Tr.premises trace)) "Type value introduced expression premises"
           _ -> failTrace ev "Expected an explicit type-value rule"
   , "trace/module member" × do
        ev <- evaluate "import math\nmath.floor(2.7)\n" "2"
        case Map.lookup ev.out ev.g.traces of
           Just (Tr.ExprTrace (Tr.App (Tr.Primitive _ fun (argument : Nil)))) -> do
              checkAt ev argument "2.7"
              case traceAt ev fun of
                 Just trace@(Tr.ExprTrace (Tr.ModMember name member)) -> do
                    check (name == pure "math" && member == "floor") "Module-member trace lost its qualified name"
                    check (List.null (Tr.premises trace)) "Module lookup introduced expression premises"
                 _ -> failTrace ev "Expected an explicit module-member rule for the applied function"
           _ -> failTrace ev "Expected an application of a module member"
   , "trace/partial" × do
        ev <- evaluate (add <> "add(1)\n") "cl(1)"
        case Map.lookup ev.out ev.g.traces of
           Just (Tr.ExprTrace (Tr.App (Tr.Partial _ (argument : Nil)))) -> checkAt ev argument "1"
           _ -> failTrace ev "Expected partial application with its supplied argument"
   , "trace/overapplication" × do
        ev <- evaluate overapplication "6"
        case Map.lookup ev.out ev.g.traces of
           Just (Tr.ExprTrace (Tr.App (Tr.Closure intermediate (argument : Nil) bodyRef))) -> do
              checkAt ev argument "3"
              body <- returnBody ev bodyRef
              checkAt ev body "6"
              case traceAt ev intermediate of
                 Just (Tr.AppTrace (Tr.Closure _ (consumed : Nil) _)) -> checkAt ev consumed "2"
                 _ -> failTrace ev "Expected direct AppTrace on the intermediate application"
           _ -> failTrace ev "Expected excess argument applied to the intermediate result"
   , "trace/documented expression" × do
        ev <- evaluate "@doc(this) (1 + 2)\n" "3"
        case Map.lookup ev.out ev.g.traces of
           Just trace@(Tr.ExprTrace (Tr.DocExpr body@(Tr.ValueRef (bodyVertex × _)))) -> do
              check (Tr.premises trace == List.singleton body) "DocExpr must have only its body as a premise"
              checkAt ev body "3"
              check (bodyVertex /= ev.out) "Documented value lost its wrapper vertex"
              case Map.lookup ev.out ev.g.docs of
                 Just docVertex -> do
                    checkAt ev (Tr.ValueRef (docVertex × Nil)) "3"
                    check
                       ( case traceAt ev (Tr.ValueRef (docVertex × Nil)) of
                            Just (Tr.ExprTrace (Tr.Variable "this")) -> true
                            _ -> false
                       )
                       "Documentation was not evaluated with this bound to the documented value"
                 Nothing -> failTrace ev "Documentation association missing from the graph"
           _ -> failTrace ev "Expected documented-expression trace with its body premise"
   , "trace/conditional return" × checkBranch "2" "3" true
   , "trace/conditional fallthrough" × checkBranch "-1" "0" false
   , "trace/repeated statement executions" × do
        ev <- evaluate (add <> "[add(1, 2), add(1, 2)]\n") "[3, 3]"
        case Map.lookup ev.out ev.g.traces of
           Just (Tr.ExprTrace (Tr.ListLiteral (left : right : Nil))) ->
              case traceAt ev left, traceAt ev right of
                 Just (Tr.ExprTrace (Tr.App (Tr.Closure _ _ a))), Just (Tr.ExprTrace (Tr.App (Tr.Closure _ _ b))) -> do
                    check (a /= b) "Repeated executions reused a statement vertex"
                    bodyA <- returnBody ev a
                    bodyB <- returnBody ev b
                    checkAt ev bodyA "3"
                    checkAt ev bodyB "3"
                 _, _ -> failTrace ev "Expected references to both executed closure bodies"
           _ -> failTrace ev "Expected two closure applications"
   , "trace/top-level statements" × do
        ev <- evaluate "x: int = 7\n0\n" "0"
        let nodes = statementNodes ev (Tr.StmtRef ev.traceRoot)
        check
           ( any
                ( case _ of
                     Tr.Assign (E.PVar "x") _ -> true
                     _ -> false
                )
                nodes
           )
           "Unused top-level assignment missing from the program trace"
        check
           ( any
                ( case _ of
                     Tr.ExprStmt value -> value == Tr.ValueRef (ev.out × Nil)
                     _ -> false
                )
                nodes
           )
           "Final expression statement missing from the program trace"
   , "trace/premise order" × do
        let
           trace = Tr.IfTaken (List.fromFoldable [ 1, 1 ]) 2
           stopped = Tr.SeqReturned 1 (E.Return (E.Lit (Int 9)))
        check (Tr.premises trace == List.fromFoldable [ 1, 1, 2 ])
           "Statement folding changed premise order or removed repeated references"
        check (Tr.premises stopped == List.singleton 1) "Skipped syntax contributed trace premises"
   , "trace/statement allocations" × do
        { inputs, classes } <- throwParseFailure (prepConfig "0\n")
        { depGraph } <- moduleStore
        for_ statementCases \(statement × (valueCount × stmtCount)) -> do
           (_ × graph) <- withClasses classes (runStateT (eval.stmt inputs Set.empty statement) depGraph)
           check (Map.size graph.vals == Map.size depGraph.vals + valueCount)
              ("Statement changed value allocation: " <> prettyP statement)
           check (graph.size == depGraph.size + valueCount + stmtCount)
              ("Expected one additional vertex per executed statement: " <> prettyP statement)
           check (statementCount graph.traces == statementCount depGraph.traces + stmtCount)
              "Statement executions did not get distinct trace records"
           check (Map.size graph.edges == Map.size graph.vals) "Value vertices lost their dependencies"
   , "trace/automatic undocumented contraction" × do
        ev <- evaluate "(1 + 2) * 3\n" "9"
        let ref = Tr.ValueRef (ev.out × Nil)
        case contractUndocumented ev.g (Hole ref) of
           Rule root
              ( Tr.ExprTrace
                   ( Tr.Binary E.Mul
                        (Rule _ (Tr.ExprTrace (Tr.Binary E.Add _ _)))
                        _
                   )
              ) ->
              check (root == ref) "Automatic contraction changed the selected root"
           _ -> failTrace ev "Hidden addition was not incorporated into multiplication"
        check (List.null (holes (contractUndocumented ev.g (Hole ref))))
           "Undocumented scalar computation retained open premises"
   , "trace/automatic documented argument boundary" × do
        ev <- evaluate (add <> "add(@doc(\"sum\") (1 + 2), 4)\n") "7"
        let term = contractUndocumented ev.g (Hole (Tr.ValueRef (ev.out × Nil)))
        case term of
           Rule _ (Tr.ExprTrace (Tr.App (Tr.Closure _ (Hole boundary : _ : Nil) (Rule _ _)))) ->
              check (documented ev boundary) "Visible argument boundary points to the wrong value"
           _ -> failTrace ev "Documented argument did not remain a hole alongside the assembled body"
   , "trace/automatic document inside body" × do
        ev <- evaluate
           "def sq(z: int) -> int:\n   return @doc(\"square\") (z * z)\nsq(1 + 2)\n"
           "9"
        let term = contractUndocumented ev.g (Hole (Tr.ValueRef (ev.out × Nil)))
        case term of
           Rule _
              ( Tr.ExprTrace
                   ( Tr.App
                        ( Tr.Closure _
                             (Rule _ (Tr.ExprTrace (Tr.Binary E.Add _ _)) : Nil)
                             (Rule _ (Tr.StmtTrace (Tr.Return (Hole product))))
                        )
                   )
              ) -> do
              check (documented ev product) "Body boundary is not the documented product"
              check (not (any isMultiplication (rules term)))
                 "Contraction crossed the document boundary into its product"
           _ -> failTrace ev "Expected body structure exposed up to the documented product"
   , "trace/automatic documented root" × do
        ev <- evaluate "@doc(\"sum\") (1 + 2)\n" "3"
        let ref = Tr.ValueRef (ev.out × Nil)
        case contractUndocumented ev.g (Hole ref) of
           Rule root (Tr.ExprTrace (Tr.DocExpr (Rule _ (Tr.ExprTrace (Tr.Binary E.Add _ _))))) ->
              check (root == ref) "Documented root lost its identity"
           _ -> failTrace ev "A selected documented root must expose its own computation"
   , "trace/automatic preassembled boundary" × do
        ev <- evaluate "(@doc(\"sum\") (1 + 2)) * 3\n" "9"
        let
           ref = Tr.ValueRef (ev.out × Nil)
           assemble r = case traceAt ev r of
              Just tr -> Rule r (assemble <$> tr)
              Nothing -> Hole r
           contracted = contractUndocumented ev.g (assemble ref)
        case contracted of
           Rule _ (Tr.ExprTrace (Tr.Binary E.Mul (Hole boundary) _)) ->
              check (documented ev boundary) "Preassembled boundary points to the wrong value"
           _ -> failTrace ev "Automatic contraction must also restore boundaries in assembled terms"
        case traceAt ev ref of
           Just tr -> check (holes contracted == holes (contractUndocumented ev.g (traceToTerm ref tr)))
              "One-step and fully assembled inputs disagree about boundaries"
           Nothing -> failTrace ev "Expected output trace"
   , "trace/automatic unrecorded reference" × do
        ev <- evaluate "0\n" "0"
        let missing = Tr.StmtRef (Vertex ev.g.size)
        case contractUndocumented ev.g (Hole missing) of
           Hole ref -> check (ref == missing) "Unrecorded reference changed identity"
           _ -> failTrace ev "Unrecorded reference must remain an explicit hole"
   ]
   where
   add = "def add(x: int, y: int) -> int:\n   return x + y\n"
   documented ev (Tr.ValueRef (a × Nil)) = Map.member a ev.g.docs
   documented _ _ = false

   rules (Hole _) = Nil
   rules (Rule _ tr) = tr : foldMap rules tr

   isMultiplication (Tr.ExprTrace (Tr.Binary E.Mul _ _)) = true
   isMultiplication _ = false
   choose = joinWith "\n"
      [ "def choose(x: int) -> int:"
      , "   y: int = x + 1"
      , "   if x > 0:"
      , "      return y"
      , "   return 0"
      , ""
      ]
   overapplication = joinWith "\n"
      [ "from typing import Callable"
      , "def adder(x: int, y: int) -> Callable[[int], int]:"
      , "   return lambda z: x + y + z"
      , "partial: Callable[[int], Callable[[int], int]] = adder(1)"
      , "partial(2, 3)"
      , ""
      ]
   statementCases =
      [ E.Pass × (0 × 1)
      , E.Declare "x" × (0 × 1)
      , E.Seq E.Pass E.Pass × (0 × 3)
      , E.Assign (E.PVar "x") (E.Lit (Int 3)) × (1 × 1)
      , E.ExprStmt (E.Lit (Int 3)) × (1 × 1)
      , E.Assert (E.Lit (Bool true)) Nothing × (1 × 1)
      , E.DefRegion (Dict.fromFoldable []) × (0 × 1)
      , E.Dataclass (pure "C") × (1 × 1)
      , E.TypeAlias "A" Nil (T.PrimitiveTy T.Int) × (1 × 1)
      , E.If (pure (E.Branch (E.Lit (Bool true)) E.Pass)) Nothing × (1 × 2)
      , E.If (pure (E.Branch (E.Lit (Bool false)) E.Pass)) Nothing × (1 × 1)
      , E.Match (E.Lit (Int 3)) (pure (E.PLit (Int 3) × E.Pass)) × (1 × 2)
      , E.Match (E.Lit (Int 3)) (pure (E.PLit (Int 4) × E.Pass)) × (1 × 1)
      , E.Return (E.Lit (Int 3)) × (2 × 1)
      , E.Seq E.Pass (E.Return (E.Lit (Int 3))) × (3 × 3)
      , E.Seq E.Pass (E.Seq E.Pass (E.Return (E.Lit (Int 3)))) × (3 × 5)
      , E.Seq (E.Seq E.Pass (E.Return (E.Lit (Int 3)))) E.Pass × (4 × 4)
      ]

   evaluate :: String -> String -> m Eval
   evaluate source expected = do
      { e, inputs, classes } <- throwParseFailure (prepConfig source)
      ev <- evalProgram inputs classes e
      checkPretty expected (prettyP (valAt ev.g ev.out))
      check (Map.size ev.g.vals + statementCount ev.g.traces == ev.g.size)
         "Allocated vertices disagree with value and statement records"
      check (Map.size ev.g.edges == Map.size ev.g.vals) "Value vertices lost their dependencies"
      for_ (Map.toUnfoldable ev.g.traces :: List _) \(a × trace) -> do
         case trace of
            Tr.StmtTrace _ -> check (not (Map.member a ev.g.vals) && not (Map.member a ev.g.edges))
               "Statement vertex acquired a value label or dependency edge"
            _ -> check (Map.member a ev.g.vals) "Expression trace has no value label"
         for_ (Tr.premises trace) case _ of
            Tr.ValueRef (b × _) -> check (Map.member b ev.g.vals) "Value premise has no value label"
            Tr.StmtRef b -> check
               ( case Map.lookup b ev.g.traces of
                    Just (Tr.StmtTrace _) -> true
                    _ -> false
               )
               "Statement premise does not refer to a statement record"
      pure ev

   checkAt :: Eval -> Tr.TraceRef -> String -> m Unit
   checkAt ev (Tr.ValueRef (a × path)) expected = do
      check (List.null path) "Expected an expression-result root"
      checkPretty expected (prettyP (valAt ev.g a))

   checkAt ev (Tr.StmtRef _) _ = failTrace ev "Expected a value reference"

   returnBody :: Eval -> Tr.TraceRef -> m Tr.TraceRef
   returnBody ev ref = case traceAt ev ref of
      Just (Tr.StmtTrace (Tr.Return value)) -> pure value
      _ -> failTrace ev "Expected reference to a return statement" $> ref

   failTrace :: Eval -> String -> m Unit
   failTrace ev message = check false (message <> "\n" <> renderTrace ev)

   checkBranch :: String -> String -> Boolean -> m Unit
   checkBranch argument expected taken = do
      ev <- evaluate (choose <> "choose(" <> argument <> ")\n") expected
      case Map.lookup ev.out ev.g.traces of
         Just (Tr.ExprTrace (Tr.App (Tr.Closure _ _ body))) -> do
            let nodes = statementNodes ev body
            case
               List.find
                  ( case _ of
                       Tr.Assign (E.PVar "y") _ -> true
                       _ -> false
                  )
                  nodes
               of
               Just (Tr.Assign _ value) -> checkAt ev value expected
               _ -> failTrace ev "Assignment missing from statement trace"
            if taken then do
               case
                  List.find
                     ( case _ of
                          Tr.IfTaken _ _ -> true
                          _ -> false
                     )
                     nodes
                  of
                  Just (Tr.IfTaken (condition : Nil) branch) -> do
                     checkAt ev condition "True"
                     value <- returnBody ev branch
                     checkAt ev value expected
                  _ -> failTrace ev "Expected selected branch with a return reference"
               check
                  ( any
                       ( case _ of
                            Tr.SeqReturned _ (E.Return (E.Lit (Int 0))) -> true
                            _ -> false
                       )
                       nodes
                  )
                  "Early return did not retain the skipped remainder"
            else do
               case
                  List.find
                     ( case _ of
                          Tr.IfSkipped _ -> true
                          _ -> false
                     )
                     nodes
                  of
                  Just (Tr.IfSkipped (condition : Nil)) -> checkAt ev condition "False"
                  _ -> failTrace ev "Expected failed condition in the skipped-branch trace"
               check
                  ( not
                       ( any
                            ( case _ of
                                 Tr.SeqReturned _ _ -> true
                                 _ -> false
                            )
                            nodes
                       )
                  )
                  "Fallthrough incorrectly recorded an early return"
         _ -> failTrace ev "Expected closure body containing statement traces"

traceAt :: Eval -> Tr.TraceRef -> Maybe (Tr.Trace (Val Unit) Tr.TraceRef)
traceAt ev = G.traceAt ev.g

statementNodes :: Eval -> Tr.TraceRef -> List (Tr.StmtTrace Tr.TraceRef)
statementNodes ev ref = case traceAt ev ref of
   Just (Tr.StmtTrace trace) -> trace : (Tr.premises trace >>= statementNodes ev)
   _ -> Nil

statementCount :: forall v a. Map.Map Vertex (Tr.Trace v a) -> Int
statementCount = Map.size <<< Map.filter case _ of
   Tr.StmtTrace _ -> true
   _ -> false
