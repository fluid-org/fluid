module Test.Specs.Trace where

import Prelude

import Control.Monad.State (runStateT)
import Data.Array as Array
import Data.Foldable (any, foldMap, for_)
import Data.List (List(..), (:))
import Data.List as List
import Data.Map as Map
import Data.Maybe (Maybe(..))
import Data.String (Pattern(..), contains, joinWith)
import Data.Traversable (traverse)
import Data.Set as Set
import Dict as Dict
import Eval (Eval, documentedAs, eval, evalProgram, visible)
import DepGraph as G
import Expr as E
import File (File(..), loadFile, withClasses)
import Literal (Literal(..))
import Module (prepConfig, throwParseFailure)
import Path (Position, Vertex(..))
import Pretty (prettyP)
import Pretty.Trace.Collapsed (renderCollapsed, renderExplanationTree)
import Pretty.Trace.Doc as Doc
import Test.Util (TestSuite, checkPretty, fluidSrcPaths)
import Explanation.Rule as R
import Explanation (Explanation(..), holes)
import Trace.Explain (ExplanationState, containsVisible, contractHidden, explainAt, explanationState, isExplanationRoot, isPremiseBoundary, isVisibleRoot, resolveReusesUntil)
import Types as T
import Util (check, (×))
import Val (class MonadProgram, Val, moduleStore, valAt)

traceTests :: forall m. MonadProgram m => TestSuite m
traceTests =
   [ "trace/closure" × do
        ev <- evaluate (add <> "add(1, 2)\n") "3"
        case ruleAt ev (R.ValueRef (ev.out × Nil)) of
           Just (R.ExprTrace (R.App (R.Closure _ (left : right : Nil) bodyRef))) -> do
              checkAt ev left "1"
              checkAt ev right "2"
              body <- returnBody ev bodyRef
              checkAt ev body "3"
              check
                 ( case ruleAt ev body of
                      Just (R.ExprTrace (R.Binary E.Add _ _)) -> true
                      _ -> false
                 )
                 "Closure body lost its expression trace"
           _ -> check false "Expected closure application with ordered arguments and return trace"
   , "trace/primitive" × do
        ev <- evaluate "len([1, 2])\n" "2"
        case ruleAt ev (R.ValueRef (ev.out × Nil)) of
           Just (R.ExprTrace (R.App (R.Primitive _ _ (argument : Nil)))) ->
              checkAt ev argument "[1, 2]"
           _ -> check false "Expected primitive application with one argument"
   , "trace/imaginary literal" × do
        ev <- evaluate "2j\n" "2j"
        case ruleAt ev (R.ValueRef (ev.out × Nil)) of
           Just rule@(R.ExprTrace (R.ImLiteral y)) -> do
              check (y == 2.0) "Imaginary trace lost its literal coefficient"
              check (List.null (R.premises rule)) "Imaginary literal introduced expression premises"
           _ -> check false "Expected an explicit imaginary-literal rule"
   , "trace/type value" × do
        { inputs, classes } <- throwParseFailure (prepConfig "0\n")
        ev <- evalProgram inputs classes (E.ExprStmt (E.Type (T.PrimitiveTy T.Int)))
        checkPretty "int" (prettyP (valAt ev.g ev.out))
        case ruleAt ev (R.ValueRef (ev.out × Nil)) of
           Just rule@(R.ExprTrace (R.Type τ)) -> do
              check (τ == T.PrimitiveTy T.Int) "Type trace lost the evaluated type"
              check (List.null (R.premises rule)) "Type value introduced expression premises"
           _ -> check false "Expected an explicit type-value rule"
   , "trace/module member" × do
        ev <- evaluate "import math\nmath.floor(2.7)\n" "2"
        case ruleAt ev (R.ValueRef (ev.out × Nil)) of
           Just (R.ExprTrace (R.App (R.Primitive _ fun (argument : Nil)))) -> do
              checkAt ev argument "2.7"
              case ruleAt ev fun of
                 Just rule@(R.ExprTrace (R.ModMember name member)) -> do
                    check (name == pure "math" && member == "floor") "Module-member trace lost its qualified name"
                    check (List.null (R.premises rule)) "Module lookup introduced expression premises"
                 _ -> check false "Expected an explicit module-member rule for the applied function"
           _ -> check false "Expected an application of a module member"
   , "trace/partial" × do
        ev <- evaluate (add <> "add(1)\n") "cl(1)"
        case ruleAt ev (R.ValueRef (ev.out × Nil)) of
           Just (R.ExprTrace (R.App (R.Partial _ (argument : Nil)))) -> checkAt ev argument "1"
           _ -> check false "Expected partial application with its supplied argument"
   , "trace/overapplication" × do
        ev <- evaluate overapplication "6"
        case ruleAt ev (R.ValueRef (ev.out × Nil)) of
           Just (R.ExprTrace (R.App (R.Closure intermediate (argument : Nil) bodyRef))) -> do
              checkAt ev argument "3"
              body <- returnBody ev bodyRef
              checkAt ev body "6"
              case ruleAt ev intermediate of
                 Just (R.AppTrace (R.Closure _ (consumed : Nil) _)) -> checkAt ev consumed "2"
                 _ -> check false "Expected direct AppTrace on the intermediate application"
           _ -> check false "Expected excess argument applied to the intermediate result"
   , "trace/documented expression" × do
        ev <- evaluate "@doc(this) (1 + 2)\n" "3"
        case ruleAt ev (R.ValueRef (ev.out × Nil)) of
           Just rule@(R.ExprTrace (R.DocExpr body@(R.ValueRef (bodyVertex × _)))) -> do
              check (R.premises rule == List.singleton body) "DocExpr must have only its body as a premise"
              checkAt ev body "3"
              check (bodyVertex /= ev.out) "Documented value lost its wrapper vertex"
              case Map.lookup ev.out ev.g.docs of
                 Just docVertex -> do
                    checkAt ev (R.ValueRef (docVertex × Nil)) "3"
                    check
                       ( case ruleAt ev (R.ValueRef (docVertex × Nil)) of
                            Just (R.ExprTrace (R.Variable "this")) -> true
                            _ -> false
                       )
                       "Documentation was not evaluated with this bound to the documented value"
                 Nothing -> check false "Documentation association missing from the graph"
           _ -> check false "Expected documented-expression trace with its body premise"
   , "trace/conditional return" × checkBranch "2" "3" true
   , "trace/conditional fallthrough" × checkBranch "-1" "0" false
   , "trace/repeated statement executions" × do
        ev <- evaluate (add <> "[add(1, 2), add(1, 2)]\n") "[3, 3]"
        case ruleAt ev (R.ValueRef (ev.out × Nil)) of
           Just (R.ExprTrace (R.ListLiteral (left : right : Nil))) ->
              case ruleAt ev left, ruleAt ev right of
                 Just (R.ExprTrace (R.App (R.Closure _ _ a))), Just (R.ExprTrace (R.App (R.Closure _ _ b))) -> do
                    check (a /= b) "Repeated executions reused a statement vertex"
                    bodyA <- returnBody ev a
                    bodyB <- returnBody ev b
                    checkAt ev bodyA "3"
                    checkAt ev bodyB "3"
                 _, _ -> check false "Expected references to both executed closure bodies"
           _ -> check false "Expected two closure applications"
   , "trace/top-level statements" × do
        ev <- evaluate "x: int = 7\n0\n" "0"
        let nodes = statementNodes ev (R.StmtRef ev.traceRoot)
        check
           ( any
                ( case _ of
                     R.Assign (E.PVar "x") _ -> true
                     _ -> false
                )
                nodes
           )
           "Unused top-level assignment missing from the program trace"
        check
           ( any
                ( case _ of
                     R.ExprStmt value -> value == R.ValueRef (ev.out × Nil)
                     _ -> false
                )
                nodes
           )
           "Final expression statement missing from the program trace"
   , "trace/premise order" × do
        let
           rule = R.Conditional
              (R.NotTaken 1 E.Pass : R.Taken 1 2 : R.NotReached (E.Lit (Bool true)) E.Pass : Nil)
              (Just (R.ElseNotTaken E.Pass))
           stopped = R.SeqReturned 1 (E.Return (E.Lit (Int 9)))
        check (R.premises rule == List.fromFoldable [ 1, 1, 2 ])
           "Statement folding changed premise order or removed repeated references"
        check (R.premises stopped == List.singleton 1) "Skipped syntax contributed trace premises"
   , "trace/statement allocations" × do
        { inputs, classes } <- throwParseFailure (prepConfig "0\n")
        { depGraph } <- moduleStore
        for_ statementCases \(statement × (valueCount × stmtCount)) -> do
           (_ × graph) <- withClasses classes (runStateT (eval.stmt inputs Set.empty statement) depGraph)
           check (Map.size graph.vals == Map.size depGraph.vals + valueCount)
              ("Statement changed value allocation: " <> prettyP statement)
           check (graph.size == depGraph.size + valueCount + stmtCount)
              ("Expected one additional vertex per executed statement: " <> prettyP statement)
           check (statementCount graph.explanations == statementCount depGraph.explanations + stmtCount)
              "Statement executions did not get distinct trace records"
           check (Map.size graph.edges == Map.size graph.vals) "Value vertices lost their dependencies"
   , "trace/automatic undocumented contraction" × do
        ev <- evaluate "(1 + 2) * 3\n" "9"
        let ref = R.ValueRef (ev.out × Nil)
        case contractHidden ev.g (explanationState ev.g (Map.keys ev.g.docs)) (Hole ref) of
           Rule root
              ( R.ExprTrace
                   ( R.Binary E.Mul
                        (Rule _ (R.ExprTrace (R.Binary E.Add _ _)))
                        _
                   )
              ) ->
              check (root == ref) "Automatic contraction changed the selected root"
           _ -> check false "Hidden addition was not incorporated into multiplication"
        check (List.null (holes (contractHidden ev.g (explanationState ev.g (Map.keys ev.g.docs)) (Hole ref))))
           "Undocumented scalar computation retained open premises"
   , "trace/automatic documented argument boundary" × do
        ev <- evaluate (add <> "add(@doc(\"sum\") (1 + 2), 4)\n") "7"
        let expl = contractHidden ev.g (explanationState ev.g (Map.keys ev.g.docs)) (Hole (R.ValueRef (ev.out × Nil)))
        case expl of
           Rule _ (R.ExprTrace (R.App (R.Closure _ (Hole boundary : _ : Nil) (Rule _ _)))) ->
              check (documented ev boundary) "Visible argument boundary points to the wrong value"
           _ -> check false "Documented argument did not remain a hole alongside the assembled body"
   , "trace/automatic document inside body" × do
        ev <- evaluate
           "def sq(z: int) -> int:\n   return @doc(\"square\") (z * z)\nsq(1 + 2)\n"
           "9"
        let
           state = explanationState ev.g (Map.keys ev.g.docs)
           ref = R.ValueRef (ev.out × Nil)
           expl = contractHidden ev.g state (Hole ref)
        case ruleAt ev ref of
           Just (R.ExprTrace (R.App (R.Closure _ _ bodyRef))) ->
              check (containsVisible state bodyRef) "Statement root did not retain descendant visibility"
           _ -> check false "Expected closure application"
        check (Map.size state.containsVisible == ev.g.size)
           "A visible ancestor prevented descendants from receiving cache entries"
        case expl of
           Rule _
              ( R.ExprTrace
                   ( R.App
                        ( R.Closure _
                             (Rule _ (R.ExprTrace (R.Binary E.Add _ _)) : Nil)
                             (Rule _ (R.StmtTrace (R.Return (Hole product))))
                        )
                   )
              ) -> do
              check (documented ev product) "Body boundary is not the documented product"
              check (not (any isMultiplication (rules expl)))
                 "Contraction crossed the document boundary into its product"
           _ -> check false "Expected body structure exposed up to the documented product"
   , "trace/automatic documented root" × do
        ev <- evaluate "@doc(\"sum\") (1 + 2)\n" "3"
        let ref = R.ValueRef (ev.out × Nil)
        case contractHidden ev.g (explanationState ev.g (Map.keys ev.g.docs)) (Hole ref) of
           Rule root (R.ExprTrace (R.DocExpr (Rule _ (R.ExprTrace (R.Binary E.Add _ _))))) ->
              check (root == ref) "Documented root lost its identity"
           _ -> check false "A selected documented root must expose its own computation"
   , "trace/automatic preassembled boundary" × do
        ev <- evaluate "(@doc(\"sum\") (1 + 2)) * 3\n" "9"
        let
           ref = R.ValueRef (ev.out × Nil)
           assemble r = case ruleAt ev r of
              Just rule -> Rule r (assemble <$> rule)
              Nothing -> Hole r
           contracted = contractHidden ev.g (explanationState ev.g (Map.keys ev.g.docs)) (assemble ref)
        case contracted of
           Rule _ (R.ExprTrace (R.Binary E.Mul (Hole boundary) _)) ->
              check (documented ev boundary) "Preassembled boundary points to the wrong value"
           _ -> check false "Automatic contraction must also restore boundaries in assembled terms"
        case G.explanationAt ev.g ref of
           Just expl -> check (holes contracted == holes (contractHidden ev.g (explanationState ev.g (Map.keys ev.g.docs)) expl))
              "One-step and fully assembled inputs disagree about boundaries"
           Nothing -> check false "Expected output trace"
   , "trace/automatic unrecorded reference" × do
        ev <- evaluate "0\n" "0"
        let missing = R.StmtRef (Vertex ev.g.size)
        case contractHidden ev.g (explanationState ev.g (Map.keys ev.g.docs)) (Hole missing) of
           Hole ref -> check (ref == missing) "Unrecorded reference changed identity"
           _ -> check false "Unrecorded reference must remain an explicit hole"
   , "trace/producer preserves whole closure call" × do
        ev <- evaluate (square <> "sq(3)\n") "9"
        let selected = ev.out × Nil
        check (producerAt ev selected == selected)
           "Producer search skipped the selected closure call"
        case explainAt ev.g (explanationState ev.g Set.empty) selected of
           Rule root (R.ExprTrace (R.App (R.Closure _ _ _))) ->
              check (root == R.ValueRef selected) "Explanation changed the call root"
           _ -> check false "Expected a closure-call explanation"
   , "trace/producer preserves conditional" × do
        ev <- evaluate "1 + 2 if True else 0\n" "3"
        let selected = ev.out × Nil
        check (producerAt ev selected == selected) "Producer search skipped the conditional"
        case explainAt ev.g (explanationState ev.g Set.empty) selected of
           Rule _ (R.ExprTrace (R.CondTrue _ _ _)) -> pure unit
           _ -> check false "Expected conditional at explanation root"
   , "trace/explanation root preserves selected lookup" × do
        ev <- evaluate "xs: list[list[int]] = @doc(\"xs\") [[1, 4, 8], [3, 2, 17], [0, 14, 6]]\nys: Matrix[int] = [| xs[i][j] for (i, j) in (3, 3) |]\nys[2, 1]\n" "14"
        let
           selected = ev.out × Nil
           state = explanationState ev.g (Map.keys ev.g.docs)
           expl = explainAt ev.g state selected
        check (resolveReusesUntil ev.g (isExplanationRoot ev.g) selected == selected) "Explanation skipped the selected matrix lookup"
        case ruleAt ev (R.ValueRef (producerAt ev selected)) of
           Just (R.ExprTrace (R.Literal (Int 14))) -> pure unit
           _ -> check false "Explanation-root policy changed ultimate producer lookup"
        case expl of
           Rule root (R.ExprTrace (R.Subscript _ _)) ->
              check (root == R.ValueRef selected) "Explanation changed the selected lookup reference"
           _ -> check false "Expected the matrix lookup at explanation root"
   , "trace/explanation root preserves attribute access" × do
        for_
           [ "p.x\n"
           , "value: int = p.x\nvalue\n"
           ]
           \suffix -> do
              ev <- evaluate ("from dataclasses import dataclass\n@dataclass\nclass P:\n   x: int\n   y: int\np: P = @doc(\"p\") P(1, 2)\n" <> suffix)
                 "1"
              let
                 selected = ev.out × Nil
                 state = explanationState ev.g (Map.keys ev.g.docs)
              case explainAt ev.g state selected of
                 Rule _ (R.ExprTrace (R.Attribute "x" (Hole ref))) ->
                    check (documented ev ref) "Attribute explanation lost the visible receiver"
                 _ -> check false "Expected attribute access at explanation root"
              checkPretty "·.x" (renderCollapsed state (explainAt ev.g state selected))
              case ruleAt ev (R.ValueRef (producerAt ev selected)) of
                 Just (R.ExprTrace (R.Literal (Int 1))) -> pure unit
                 _ -> check false "Attribute explanation changed ultimate producer lookup"
   , "trace/automatic visible alias boundary" × do
        ev <- evaluate "x: int = @doc(\"x\") (3 + 4)\nx * 2\n" "14"
        let expl = contractHidden ev.g (explanationState ev.g (Map.keys ev.g.docs)) (Hole (R.ValueRef (ev.out × Nil)))
        case expl of
           Rule _ (R.ExprTrace (R.Binary E.Mul (Hole boundary) _)) ->
              check (documented ev boundary) "Variable reuse missed the documented boundary"
           _ -> check false "Expected a visible hole through the variable-read reuse"
   , "trace/automatic preserves hidden matrix subscript" × do
        ev <- evaluate "kernel: Matrix[int] = [| i * 2 + j + 1 for (i, j) in (2, 2) |]\nkernel[1, 1] * 2\n" "8"
        let expl = contractHidden ev.g (explanationState ev.g Set.empty) (Hole (R.ValueRef (ev.out × Nil)))
        case expl of
           Rule _ (R.ExprTrace (R.Binary E.Mul (Rule _ (R.ExprTrace (R.Subscript _ _))) _)) -> pure unit
           _ -> check false "Contraction erased the hidden matrix subscript"
   , "trace/producer honours caller stopping condition" × do
        ev <- evaluate "x: int = @doc(\"x\") (3 + 4)\nx\n" "7"
        let
           selected = ev.out × Nil
           visible = Map.keys ev.g.docs
           boundary = resolveReusesUntil ev.g (isVisibleRoot visible) selected
        check (documented ev (R.ValueRef boundary)) "Reuse traversal passed the requested boundary"
        case ruleAt ev (R.ValueRef (producerAt ev selected)) of
           Just (R.ExprTrace (R.Binary E.Add _ _)) -> pure unit
           _ -> check false "Root producer lookup did not pass the documentation wrapper"
   , "trace/explanation state excludes visible arguments from callee" × do
        ev <- evaluate (square <> "sq(@doc(\"argument\") 3)\n") "9"
        let state = explanationState ev.g (Map.keys ev.g.docs)
        check (containsVisible state (R.ValueRef (ev.out × Nil)))
           "Application did not record its visible argument descendant"
        case ruleAt ev (R.ValueRef (ev.out × Nil)) of
           Just (R.ExprTrace (R.App (R.Closure _ _ bodyRef))) ->
              check (not (containsVisible state bodyRef))
                 "A visible argument outside the callee forced its body to be retained"
           _ -> check false "Expected closure application"
        check (Map.size state.containsVisible == ev.g.size)
           "Visibility cache did not cover every allocated vertex"
   , "trace/visible relu condition retains callee" × do
        source <- loadFile fluidSrcPaths (File "dependence/collapsed/relu_condition.fld")
        ev <- evaluate source "0"
        let state = explanationState ev.g (visible ev)
        case ruleAt ev (R.ValueRef (ev.out × Nil)) of
           Just (R.ExprTrace (R.App (R.Closure _ _ bodyRef))) ->
              check (containsVisible state bodyRef) "Visible condition did not retain the relu body"
           _ -> check false "Expected relu closure application"
        case explainAt ev.g state (ev.out × Nil) of
           Rule _ (R.ExprTrace (R.App (R.Closure _ _ body))) -> case body of
              Rule _ (R.StmtTrace (R.Conditional (R.Taken (Hole condition) _ : Nil)
                 (Just (R.ElseNotTaken (E.Return (E.Var "x")))))) ->
                 check (documented ev condition) "The relu condition did not become a visible hole"
              _ -> check false "Expected retained conditional with a hole for its visible condition"
           _ -> check false "Expected relu application at explanation root"
        check
           (renderAt ev state (ev.out × Nil) ==
              "relu (·₁ - ·₂) ▽\n  if ·₃:\n    return 0\n  else: … [not taken]\n⇓ 0\n├─ ₁ a  1 ⇓ 1\n├─ ₂ b  2 ⇓ 2\n└─ ₃ negative  x{-1} < 0 ⇓ True")
           "Expected an indented taken body and numbered references for both inputs and the condition"
   , "trace/untaken multiline source stays compressed" × do
        ev <- evaluate "def example(x: int) -> int:\n   if @doc(\"negative\") (x < 0):\n      return 0\n   else:\n      a: int = x + 1\n      b: int = a * 2\n      if b > 10:\n         return b\n      else:\n         return b + 1\nexample(-1)\n" "0"
        let state = explanationState ev.g (visible ev)
        case ruleAt ev (R.ValueRef (ev.out × Nil)) of
           Just (R.ExprTrace (R.App (R.Closure _ _ body))) -> case ruleAt ev body of
              Just (R.StmtTrace (R.Conditional _ (Just (R.ElseNotTaken (E.Seq _ _))))) -> pure unit
              _ -> check false "Untaken multiline source was not retained"
           _ -> check false "Expected example application"
        checkPretty "example (-1) ▽ if ·: return 0; else: … [not taken]"
           (renderCollapsed state (explainAt ev.g state (ev.out × Nil)))
   , "trace/conditional retains untaken and unreached source" × do
        source <- loadFile fluidSrcPaths (File "dependence/collapsed/conditional_chain.fld")
        ev <- evaluate source "1"
        case ruleAt ev (R.ValueRef (ev.out × Nil)) of
           Just (R.ExprTrace (R.App (R.Closure _ _ body))) -> case ruleAt ev body of
              Just rule@(R.StmtTrace (R.Conditional
                 (R.NotTaken first firstSource : R.Taken second executed : R.NotReached _ laterSource : Nil)
                 (Just (R.ElseNotTaken elseSource)))) -> do
                 checkAt ev first "False"
                 checkAt ev second "True"
                 check (R.premises rule == (first : second : executed : Nil))
                    "Unevaluated source contributed execution premises"
                 for_ [ firstSource, laterSource, elseSource ] \bodySource ->
                    case bodySource of
                       E.Return (E.DocExpr _ _) -> pure unit
                       _ -> check false "Untaken branch lost its documented source"
              _ -> check false "Expected rejected, taken and unreached branches in source order"
           _ -> check false "Expected classify application"
        for_ [ "false-body", "unreached", "later-body", "else-body" ] \label ->
           check (Array.null (documentedAs ev.g label)) "Documentation in unevaluated source was executed"
   , "trace/untaken documentation does not retain callee" × do
        ev <- evaluate "def hidden(x: int) -> int:\n   if x < 0:\n      return @doc(\"untaken\") 0\n   else:\n      return x\nhidden(1)\n" "1"
        let state = explanationState ev.g (visible ev)
        check (Array.null (documentedAs ev.g "untaken")) "Untaken documentation created a visible vertex"
        case ruleAt ev (R.ValueRef (ev.out × Nil)) of
           Just (R.ExprTrace (R.App (R.Closure _ _ bodyRef))) ->
              check (not (containsVisible state bodyRef)) "Retained source incorrectly retained the callee"
           _ -> check false "Expected hidden application"
        checkPretty "hidden 1 ▷" (renderCollapsed state (explainAt ev.g state (ev.out × Nil)))
   , "trace/collapsed matrix iteration suppression" × do
        ev <- evaluate "def make() -> Matrix[int]:\n   return [| i * 3 + j for (i, j) in (3, 3) |]\nmake()\n"
           "0, 1, 2,\n3, 4, 5,\n6, 7, 8"
        let
           hidden = explanationState ev.g Set.empty
           selected = ev.out × Nil
        checkPretty "make () ▷" (renderCollapsed hidden (explainAt ev.g hidden selected))
   , "trace/collapsed list comprehension suppression" × do
        ev <- evaluate (square <> "[sq(x) for x in range(0, 3)]\n") "[0, 1, 4]"
        let
           hidden = explanationState ev.g Set.empty
        checkPretty "[sq(x) for x in range(0, 3)] ▷"
           (renderCollapsed hidden (explainAt ev.g hidden (ev.out × Nil)))
   , "trace/collapsed dictionary comprehension suppression" × do
        ev <- evaluate "{key: len(key) for key in [\"a\", \"bb\"]}\n" "{\"a\": 1, \"bb\": 2}"
        let
           hidden = explanationState ev.g Set.empty
        checkPretty "{key: len(key) for key in [\"a\", \"bb\"]} ▷"
           (renderCollapsed hidden (explainAt ev.g hidden (ev.out × Nil)))
   , "trace/inline bindings retain captured values" × do
        ev <- evaluate "from typing import Callable\ndef make(x: int) -> Callable[[int], int]:\n   return lambda y: x * y\nfirst: Callable[[int], int] = make(2)\nsecond: Callable[[int], int] = make(5)\nfirst(3)\n" "6"
        checkBodyBindings ev (R.ValueRef (ev.out × Nil)) "x{2} × y{3} ⇓ 6"
   , "trace/inline bindings distinguish repeated calls" × do
        ev <- evaluate "def sq(x: int) -> int:\n   return x * x\n(sq(2), sq(5))\n" "(4, 25)"
        case ruleAt ev (R.ValueRef (ev.out × Nil)) of
           Just (R.ExprTrace (R.TupleLiteral (first : second : Nil))) -> do
              checkBodyBindings ev first "x{2} × x{2} ⇓ 4"
              checkBodyBindings ev second "x{5} × x{5} ⇓ 25"
           _ -> check false "Expected two recorded applications"
   , "trace/inline bindings respect parameter scope" × do
        ev <- evaluate "x: int = 99\ndef sq(x: int) -> int:\n   return x * x\nsq(2)\n" "4"
        checkBodyBindings ev (R.ValueRef (ev.out × Nil)) "x{2} × x{2} ⇓ 4"
   , "trace/inline bindings bound container previews" × do
        ev <- evaluate "xs: list[int] = [1, 2, 3, 4, 5]\nlen(xs)\n" "5"
        let state = explanationState ev.g Set.empty
        checkPretty "len xs{[1, 2, 3, …] (5 items)} ⇓ 5" (renderAt ev state (ev.out × Nil))
   , "trace/explanation node displays selected result" × do
        ev <- evaluate "xs: list[int] = [2, 5]\nxs\n" "[2, 5]"
        let state = explanationState ev.g Set.empty
        -- A hole without a child explanation keeps its value preview.
        checkPretty "·{[2, 5]} ⇓ [2, 5]"
           (renderExplanationTree ev.g state (ev.out × Nil) (Hole (R.ValueRef (ev.out × Nil))))
   , "trace/explanation tree follows rendered holes" × do
        program <- loadFile fluidSrcPaths (File "dependence/collapsed/sq_sum_argument.fld")
        ev <- evaluate program "9"
        let state = explanationState ev.g (visible ev)
        let selected = ev.out × Nil
        check
           (renderExplanationTree ev.g state selected (explainAt ev.g state selected) ==
              "sq · ▷ ⇓ 9\n└─ sum  ·₁ + ·₂ ⇓ 3\n   ├─ ₁ a  1 ⇓ 1\n   └─ ₂ b  2 ⇓ 2")
           "Expected the documented sum and both inputs under the suppressed call"
   , "trace/explanation tree prints each premise occurrence" × do
        ev <- evaluate "a: int = @doc(\"a\") 2\nb: int = @doc(\"b\") (a + a)\na + b\n" "6"
        let state = explanationState ev.g (visible ev)
        let selected = ev.out × Nil
        check
           ( renderAt ev state selected == joinWith "\n"
                [ "·₁ + ·₂ ⇓ 6"
                , "├─ ₁ a  2 ⇓ 2"
                , "└─ ₂ b  ·₁ + ·₂ ⇓ 4"
                , "   ├─ ₁ a  2 ⇓ 2"
                , "   └─ ₂ a  2 ⇓ 2"
                ]
           )
           "Expected an explanation for each premise occurrence"
   , "trace/explanation tree lays out nested multi-statement callees" × do
        program <- loadFile fluidSrcPaths (File "dependence/collapsed/multiline.fld")
        ev <- evaluate program "9"
        let state = explanationState ev.g (visible ev)
        let selected = ev.out × Nil
        check
           ( renderAt ev state selected == joinWith "\n"
                [ "outer 3 ▽"
                , "  y = ·₁"
                , "  return ·₂ + 1"
                , "⇓ 9"
                , "├─ ₁ intermediate"
                , "│  inner x{3} ▽"
                , "│    z = x{3} + 1"
                , "│    return ·"
                , "│  ⇓ 8"
                , "│  └─ product  z{4} × 2 ⇓ 8"
                , "└─ ₂ intermediate"
                , "   inner x{3} ▽"
                , "     z = x{3} + 1"
                , "     return ·"
                , "   ⇓ 8"
                , "   └─ product  z{4} × 2 ⇓ 8"
                ]
           )
           "Expected multiline child explanations to start below their doc label"
   , "trace/delimited collections wrap without changing premise order" × do
        let
           row first second = Doc.Delimited "[" "]" [ Doc.Premise first, Doc.Premise second ]
           list = Doc.Delimited "[" "]" [ row "100" "200", row "300" "400" ]
           render columns = Doc.render columns identity list
        check (render 40 == "[[100, 200], [300, 400]]") "Expected the lists to fit on one line"
        check (render 20 == "[\n  [100, 200],\n  [300, 400]\n]") "Expected one nested list per line in order"
        check
           ( Doc.render 12 identity (Doc.Delimited "{" "}" [ Doc.text "a: 100", Doc.text "b: 200" ]) ==
                "{\n  a: 100,\n  b: 200\n}"
           )
           "Expected dictionary delimiters and key-value pairs to be preserved when wrapping"
   , "trace/matrix layout keeps rows and wraps to available width" × do
        let
           matrix = Doc.Matrix (map (map Doc.text) [ [ "aa", "b", "ccc" ], [ "d", "ee", "f" ] ])
           render columns = Doc.render columns identity matrix
        check (render 40 == "[| aa, b, ccc, d, ee, f |]") "Expected the compact matrix to fit on one line"
        check (render 16 == "[|\n  aa, b,  ccc,\n  d,  ee, f\n|]") "Expected aligned columns and one line per row"
        check (render 10 == "[|\n  aa, b,\n  ccc,\n  d,  ee,\n  f\n|]") "Expected cells to wrap within each row"
        check
           ( Doc.render 20 identity (Doc.Matrix [ [ Doc.text "a", Doc.text "b\nc", Doc.text "d" ] ]) ==
                "[|\n  a,\n  b\n  c,\n  d\n|]"
           )
           "Expected a multiline cell to occupy its own block"
   , "trace/explanation tree puts long matrix cells on separate lines" × do
        ev <- evaluate "long_binding_for_visible_cells: int = 2\n[| (@doc(\"col\") j) + long_binding_for_visible_cells + i for (i, j) in (1, 3) |]\n"
           "2, 3, 4"
        let state = explanationState ev.g (visible ev)
        let selected = ev.out × Nil
        let rendered = renderExplanationTree ev.g state selected (explainAt ev.g state selected)
        check
           (contains (Pattern (joinWith "\n"
              [ "[|"
              , "  ▽·₁ + long_binding_for_visible_cells{2} + i{0},"
              , "  ▽·₂ + long_binding_for_visible_cells{2} + i{0},"
              , "  ▽·₃ + long_binding_for_visible_cells{2} + i{0}"
              , "|]"
              , "⇓ <matrix 1x3>"
              ])) rendered)
           "Expected each long matrix cell on a separate line"
   , "trace/inline bindings quote string values" × do
        ev <- evaluate "s: str = \"a{b}\"\nlen(s)\n" "4"
        let state = explanationState ev.g Set.empty
        checkPretty "len s{\"a{b}\"} ⇓ 4" (renderAt ev state (ev.out × Nil))
   ]
   where
   square = "def sq(z: int) -> int:\n   return z * z\n"

   renderAt :: Eval -> ExplanationState -> Position -> String
   renderAt ev state selected = renderExplanationTree ev.g state selected (explainAt ev.g state selected)

   -- Resolve without visibility to exercise the existing producer policy.
   producerAt :: Eval -> Position -> Position
   producerAt ev = resolveReusesUntil ev.g (isPremiseBoundary ev.g Set.empty)

   checkBodyBindings :: Eval -> R.TraceRef -> String -> m Unit
   checkBodyBindings ev ref expected = case ruleAt ev ref of
      Just (R.ExprTrace (R.App (R.Closure _ _ bodyRef))) -> do
         returned <- returnBody ev bodyRef
         case returned of
            R.ValueRef selected -> do
               let state = explanationState ev.g Set.empty
               checkPretty expected
                  (renderExplanationTree ev.g state selected (contractHidden ev.g state (Hole returned)))
            _ -> check false "Expected a returned value reference"
      _ -> check false "Expected closure application"

   add = "def add(x: int, y: int) -> int:\n   return x + y\n"
   documented ev (R.ValueRef (a × Nil)) = Map.member a ev.g.docs
   documented _ _ = false

   rules (Hole _) = Nil
   rules (Rule _ rule) = rule : foldMap rules rule

   isMultiplication (R.ExprTrace (R.Binary E.Mul _ _)) = true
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
      check (Map.size ev.g.vals + statementCount ev.g.explanations == ev.g.size)
         "Allocated vertices disagree with value and statement records"
      check (Map.size ev.g.edges == Map.size ev.g.vals) "Value vertices lost their dependencies"
      for_ (Map.keys ev.g.vals) \a ->
         check (Map.member a ev.g.explanations) ("Missing trace for value vertex " <> show a)
      for_ (Map.toUnfoldable ev.g.explanations :: List _) \(a × expl) -> do
         case atomicRule expl of
            Just _ -> pure unit
            Nothing -> check false "Recorded explanation is not atomic"
         case expl of
            Rule ref (R.StmtTrace _) -> do
               check (ref == R.StmtRef a) "Statement explanation has the wrong root"
               check (not (Map.member a ev.g.vals) && not (Map.member a ev.g.edges))
                  "Statement vertex acquired a value label or dependency edge"
            Rule ref _ -> do
               check (ref == R.ValueRef (a × Nil)) "Value explanation has the wrong root"
               check (Map.member a ev.g.vals) "Expression trace has no value label"
            Hole _ -> check false "Recorded explanation has no rule"
         for_ (holes expl) case _ of
            R.ValueRef (b × _) -> check (Map.member b ev.g.vals) "Value premise has no value label"
            R.StmtRef b -> check
               ( case Map.lookup b ev.g.explanations of
                    Just (Rule _ (R.StmtTrace _)) -> true
                    _ -> false
               )
               "Statement premise does not refer to a statement record"
      pure ev

   checkAt :: Eval -> R.TraceRef -> String -> m Unit
   checkAt ev (R.ValueRef (a × path)) expected = do
      check (List.null path) "Expected an expression-result root"
      checkPretty expected (prettyP (valAt ev.g a))

   checkAt _ (R.StmtRef _) _ = check false "Expected a value reference"

   returnBody :: Eval -> R.TraceRef -> m R.TraceRef
   returnBody ev ref = case ruleAt ev ref of
      Just (R.StmtTrace (R.Return value)) -> pure value
      _ -> check false "Expected reference to a return statement" $> ref

   checkBranch :: String -> String -> Boolean -> m Unit
   checkBranch argument expected taken = do
      ev <- evaluate (choose <> "choose(" <> argument <> ")\n") expected
      case ruleAt ev (R.ValueRef (ev.out × Nil)) of
         Just (R.ExprTrace (R.App (R.Closure _ _ body))) -> do
            let nodes = statementNodes ev body
            case
               List.find
                  ( case _ of
                       R.Assign (E.PVar "y") _ -> true
                       _ -> false
                  )
                  nodes
               of
               Just (R.Assign _ value) -> checkAt ev value expected
               _ -> check false "Assignment missing from statement trace"
            if taken then do
               case
                  List.find
                     ( case _ of
                          R.Conditional (R.Taken _ _ : Nil) _ -> true
                          _ -> false
                     )
                     nodes
                  of
                  Just (R.Conditional (R.Taken condition branch : Nil) _) -> do
                     checkAt ev condition "True"
                     value <- returnBody ev branch
                     checkAt ev value expected
                  _ -> check false "Expected selected branch with a return reference"
               check
                  ( any
                       ( case _ of
                            R.SeqReturned _ (E.Return (E.Lit (Int 0))) -> true
                            _ -> false
                       )
                       nodes
                  )
                  "Early return did not retain the skipped remainder"
            else do
               case
                  List.find
                     ( case _ of
                          R.Conditional (R.NotTaken _ _ : Nil) Nothing -> true
                          _ -> false
                     )
                     nodes
                  of
                  Just (R.Conditional (R.NotTaken condition _ : Nil) Nothing) -> checkAt ev condition "False"
                  _ -> check false "Expected failed condition in the skipped-branch trace"
               check
                  ( not
                       ( any
                            ( case _ of
                                 R.SeqReturned _ _ -> true
                                 _ -> false
                            )
                            nodes
                       )
                  )
                  "Fallthrough incorrectly recorded an early return"
         _ -> check false "Expected closure body containing statement traces"

ruleAt :: Eval -> R.TraceRef -> Maybe (R.ExplanationF (Val Unit) R.TraceRef)
ruleAt ev ref = G.explanationAt ev.g ref >>= atomicRule

-- The structural tests still inspect individual atomic rules.
atomicRule :: forall v. Explanation v -> Maybe (R.ExplanationF v R.TraceRef)
atomicRule (Hole _) = Nothing
atomicRule (Rule _ rule) = traverse premise rule
   where
   premise (Hole ref) = Just ref
   premise (Rule _ _) = Nothing

statementNodes :: Eval -> R.TraceRef -> List (R.StmtTrace R.TraceRef)
statementNodes ev ref = case ruleAt ev ref of
   Just (R.StmtTrace rule) -> rule : (R.premises rule >>= statementNodes ev)
   _ -> Nil

statementCount :: forall v. Map.Map Vertex (Explanation v) -> Int
statementCount = Map.size <<< Map.filter case _ of
   Rule _ (R.StmtTrace _) -> true
   _ -> false
