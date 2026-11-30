module Test.Specs.Trace where

import Prelude

import Control.Monad.State (runStateT)
import Data.Foldable (any, for_)
import Data.List (List(..), (:))
import Data.List as List
import Data.Map as Map
import Data.Maybe (Maybe(..))
import Data.String (joinWith)
import Data.Set as Set
import Eval (Eval, eval, evalProgram)
import Expr as E
import File (withClasses)
import Literal (Literal(..))
import Module (prepConfig, throwParseFailure)
import Path (Position)
import Pretty (prettyP)
import Pretty.Trace (renderTrace)
import Test.Util (TestSuite, checkPretty)
import Trace as Tr
import Types as T
import Util (check, (×))
import Val (class MonadProgram, Val, moduleStore, valAt)

traceTests :: forall m. MonadProgram m => TestSuite m
traceTests =
   [ "trace/closure" × do
        ev <- evaluate (add <> "add(1, 2)\n") "3"
        case Map.lookup ev.out ev.g.traces of
           Just (Tr.ExprTrace (Tr.App (Tr.Closure _ (left : right : Nil) (Tr.Return body)))) -> do
              checkAt ev left "1"
              checkAt ev right "2"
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
           Just (Tr.ExprTrace (Tr.App (Tr.Closure intermediate (argument : Nil) (Tr.Return body)))) -> do
              checkAt ev argument "3"
              checkAt ev body "6"
              case traceAt ev intermediate of
                 Just (Tr.AppTrace (Tr.Closure _ (consumed : Nil) _)) -> checkAt ev consumed "2"
                 _ -> failTrace ev "Expected direct AppTrace on the intermediate application"
           _ -> failTrace ev "Expected excess argument applied to the intermediate result"
   , "trace/documented expression" × do
        ev <- evaluate "@doc(this) (1 + 2)\n" "3"
        case Map.lookup ev.out ev.g.traces of
           Just trace@(Tr.ExprTrace (Tr.DocExpr body@(bodyVertex × _))) -> do
              check (Tr.premises trace == List.singleton body) "DocExpr must have only its body as a premise"
              checkAt ev body "3"
              check (bodyVertex /= ev.out) "Documented value lost its wrapper vertex"
              case Map.lookup ev.out ev.g.docs of
                 Just docVertex -> do
                    checkAt ev (docVertex × Nil) "3"
                    check
                       ( case traceAt ev (docVertex × Nil) of
                            Just (Tr.ExprTrace (Tr.Variable "this")) -> true
                            _ -> false
                       )
                       "Documentation was not evaluated with this bound to the documented value"
                 Nothing -> failTrace ev "Documentation association missing from the graph"
           _ -> failTrace ev "Expected documented-expression trace with its body premise"
   , "trace/conditional return" × checkBranch "2" "3" true
   , "trace/conditional fallthrough" × checkBranch "-1" "0" false
   , "trace/premise order" × do
        let
           trace = Tr.SeqFull (Tr.Assign (E.PVar "x") 1)
              (Tr.IfTaken (List.fromFoldable [ 2, 2 ]) (Tr.Return 3))
           stopped = Tr.SeqReturned (Tr.Return 1) (E.Return (E.Lit (Int 9)))
        check (Tr.premises trace == List.fromFoldable [ 1, 2, 2, 3 ])
           "Statement folding changed premise order or removed repeated references"
        check (Tr.premises stopped == List.singleton 1) "Skipped syntax contributed trace premises"
   , "trace/statement allocations" × do
        { inputs, classes } <- throwParseFailure (prepConfig "0\n")
        { depGraph } <- moduleStore
        for_ statementCases \(statement × count) -> do
           (_ × graph) <- withClasses classes (runStateT (eval.stmt inputs Set.empty statement) depGraph)
           check (graph.size == depGraph.size + count)
              ("Statement changed upstream vertex allocation: " <> prettyP statement)
           check (Map.size graph.vals == graph.size && Map.size graph.edges == graph.size)
              "Trace allocated a vertex without a value or dependence"
   ]
   where
   add = "def add(x: int, y: int) -> int:\n   return x + y\n"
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
      [ E.Pass × 0
      , E.Declare "x" × 0
      , E.Seq E.Pass E.Pass × 0
      , E.Assign (E.PVar "x") (E.Lit (Int 3)) × 1
      , E.Return (E.Lit (Int 3)) × 2
      , E.Seq E.Pass (E.Return (E.Lit (Int 3))) × 3
      , E.Seq E.Pass (E.Seq E.Pass (E.Return (E.Lit (Int 3)))) × 3
      , E.Seq (E.Seq E.Pass (E.Return (E.Lit (Int 3)))) E.Pass × 4
      ]

   evaluate :: String -> String -> m Eval
   evaluate source expected = do
      { e, inputs, classes } <- throwParseFailure (prepConfig source)
      ev <- evalProgram inputs classes e
      checkPretty expected (prettyP (valAt ev.g ev.out))
      check (Map.size ev.g.vals == ev.g.size && Map.size ev.g.edges == ev.g.size)
         "Trace allocated a vertex without a value or dependence"
      for_ (Map.keys ev.g.traces) \a ->
         check (Map.member a ev.g.vals) "Trace recorded against a nonexistent value vertex"
      pure ev

   checkAt :: Eval -> Position -> String -> m Unit
   checkAt ev (a × path) expected = do
      check (List.null path) "Expected an expression-result root"
      checkPretty expected (prettyP (valAt ev.g a))

   failTrace :: Eval -> String -> m Unit
   failTrace ev message = check false (message <> "\n" <> renderTrace ev)

   checkBranch :: String -> String -> Boolean -> m Unit
   checkBranch argument expected taken = do
      ev <- evaluate (choose <> "choose(" <> argument <> ")\n") expected
      case Map.lookup ev.out ev.g.traces of
         Just (Tr.ExprTrace (Tr.App (Tr.Closure _ _ body))) -> do
            let nodes = statementNodes body
            case
               List.find
                  ( case _ of
                       Tr.Assign (E.PVar "y") _ -> true
                       _ -> false
                  )
                  nodes
               of
               Just (Tr.Assign _ value) -> checkAt ev value expected
               _ -> failTrace ev "Assignment missing from nested statement trace"
            if taken then do
               case
                  List.find
                     ( case _ of
                          Tr.IfTaken _ _ -> true
                          _ -> false
                     )
                     nodes
                  of
                  Just (Tr.IfTaken (condition : Nil) (Tr.Return value)) -> do
                     checkAt ev condition "True"
                     checkAt ev value expected
                  _ -> failTrace ev "Expected selected branch with a nested return"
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
         _ -> failTrace ev "Expected closure body containing nested statement traces"

traceAt :: Eval -> Position -> Maybe (Tr.Trace (Val Unit) Position)
traceAt ev (a × path)
   | List.null path = Map.lookup a ev.g.traces
   | otherwise = Nothing

statementNodes :: forall a. Tr.StmtTrace a -> List (Tr.StmtTrace a)
statementNodes trace = trace : case trace of
   Tr.IfTaken _ branch -> statementNodes branch
   Tr.MatchTaken _ _ branch -> statementNodes branch
   Tr.SeqFull first second -> statementNodes first <> statementNodes second
   Tr.SeqReturned first _ -> statementNodes first
   _ -> Nil
