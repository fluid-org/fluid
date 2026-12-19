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
import Data.Set as Set
import Dict as Dict
import Eval (Eval, documentedAs, eval, evalProgram, visible)
import DepGraph as G
import Expr as E
import File (File(..), loadFile, withClasses)
import Literal (Literal(..))
import Module (prepConfig, throwParseFailure)
import Path (Position, Step(..), Vertex(..))
import Pretty (prettyP)
import Pretty.Trace.Tree (renderTrace)
import Pretty.Trace.Collapsed (renderCollapsed, renderExplanationTree, renderExplanationTreeWith)
import Pretty.Trace.Doc (ReferenceStyle(..))
import Pretty.Trace.Doc as Doc
import Test.Util (TestSuite, checkPretty, fluidSrcPaths)
import Trace as Tr
import Trace.Term (TraceTerm(..), holes, traceToTerm)
import Trace.Explain (ExplanationState, containsVisible, contractHidden, explainAt, explanationState, isExplanationRoot, isPremiseBoundary, isVisibleRoot, resolveReusesUntil)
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
           trace = Tr.Conditional
              (Tr.NotTaken 1 E.Pass : Tr.Taken 1 2 : Tr.NotReached (E.Lit (Bool true)) E.Pass : Nil)
              (Just (Tr.ElseNotTaken E.Pass))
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
        case contractHidden ev.g (explanationState ev.g (Map.keys ev.g.docs)) (Hole ref) of
           Rule root
              ( Tr.ExprTrace
                   ( Tr.Binary E.Mul
                        (Rule _ (Tr.ExprTrace (Tr.Binary E.Add _ _)))
                        _
                   )
              ) ->
              check (root == ref) "Automatic contraction changed the selected root"
           _ -> failTrace ev "Hidden addition was not incorporated into multiplication"
        check (List.null (holes (contractHidden ev.g (explanationState ev.g (Map.keys ev.g.docs)) (Hole ref))))
           "Undocumented scalar computation retained open premises"
   , "trace/automatic documented argument boundary" × do
        ev <- evaluate (add <> "add(@doc(\"sum\") (1 + 2), 4)\n") "7"
        let term = contractHidden ev.g (explanationState ev.g (Map.keys ev.g.docs)) (Hole (Tr.ValueRef (ev.out × Nil)))
        case term of
           Rule _ (Tr.ExprTrace (Tr.App (Tr.Closure _ (Hole boundary : _ : Nil) (Rule _ _)))) ->
              check (documented ev boundary) "Visible argument boundary points to the wrong value"
           _ -> failTrace ev "Documented argument did not remain a hole alongside the assembled body"
   , "trace/automatic document inside body" × do
        ev <- evaluate
           "def sq(z: int) -> int:\n   return @doc(\"square\") (z * z)\nsq(1 + 2)\n"
           "9"
        let
           state = explanationState ev.g (Map.keys ev.g.docs)
           ref = Tr.ValueRef (ev.out × Nil)
           term = contractHidden ev.g state (Hole ref)
        case traceAt ev ref of
           Just (Tr.ExprTrace (Tr.App (Tr.Closure _ _ bodyRef))) ->
              check (containsVisible state bodyRef) "Statement root did not retain descendant visibility"
           _ -> failTrace ev "Expected closure application"
        check (Map.size state.containsVisible == ev.g.size)
           "A visible ancestor prevented descendants from receiving cache entries"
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
        case contractHidden ev.g (explanationState ev.g (Map.keys ev.g.docs)) (Hole ref) of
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
           contracted = contractHidden ev.g (explanationState ev.g (Map.keys ev.g.docs)) (assemble ref)
        case contracted of
           Rule _ (Tr.ExprTrace (Tr.Binary E.Mul (Hole boundary) _)) ->
              check (documented ev boundary) "Preassembled boundary points to the wrong value"
           _ -> failTrace ev "Automatic contraction must also restore boundaries in assembled terms"
        case traceAt ev ref of
           Just tr -> check (holes contracted == holes (contractHidden ev.g (explanationState ev.g (Map.keys ev.g.docs)) (traceToTerm ref tr)))
              "One-step and fully assembled inputs disagree about boundaries"
           Nothing -> failTrace ev "Expected output trace"
   , "trace/automatic unrecorded reference" × do
        ev <- evaluate "0\n" "0"
        let missing = Tr.StmtRef (Vertex ev.g.size)
        case contractHidden ev.g (explanationState ev.g (Map.keys ev.g.docs)) (Hole missing) of
           Hole ref -> check (ref == missing) "Unrecorded reference changed identity"
           _ -> failTrace ev "Unrecorded reference must remain an explicit hole"
   , "trace/producer preserves whole closure call" × do
        ev <- evaluate (square <> "sq(3)\n") "9"
        let selected = ev.out × Nil
        check (producerAt ev selected == selected)
           "Producer search skipped the selected closure call"
        case explainAt ev.g (explanationState ev.g Set.empty) selected of
           Rule root (Tr.ExprTrace (Tr.App (Tr.Closure _ _ _))) ->
              check (root == Tr.ValueRef selected) "Explanation changed the call root"
           _ -> failTrace ev "Expected a closure-call explanation"
   , "trace/producer follows nested element reuses" × do
        ev <- evaluate (square <> "x: int = sq(3)\na: list[int] = [x]\nb: list[list[int]] = [a]\nb\n") "[[9]]"
        let
           selected = ev.out × (Element 0 : Element 0 : Nil)
           producer = producerAt ev selected
        checkProducerCall ev producer
        case explainAt ev.g (explanationState ev.g Set.empty) selected of
           Rule root (Tr.ExprTrace (Tr.App (Tr.Closure _ _ _))) ->
              check (root == Tr.ValueRef producer) "Nested selection lost its producer"
           _ -> failTrace ev "Expected nested element to resolve to its closure call"
   , "trace/producer distinguishes returned container and entry" × do
        ev <- evaluate "def make() -> list[int]:\n   return [3 * 3]\nmake()\n" "[9]"
        let
           whole = ev.out × Nil
           entry = ev.out × (Element 0 : Nil)
           producer = producerAt ev entry
        check (producerAt ev whole == whole) "Whole-container selection skipped its call"
        case traceAt ev (Tr.ValueRef producer) of
           Just (Tr.ExprTrace (Tr.Binary E.Mul _ _)) -> pure unit
           _ -> failTrace ev "Entry selection did not reach the multiplication inside the call"
   , "trace/producer preserves conditional" × do
        ev <- evaluate "1 + 2 if True else 0\n" "3"
        let selected = ev.out × Nil
        check (producerAt ev selected == selected) "Producer search skipped the conditional"
        case explainAt ev.g (explanationState ev.g Set.empty) selected of
           Rule _ (Tr.ExprTrace (Tr.CondTrue _ _ _)) -> pure unit
           _ -> failTrace ev "Expected conditional at explanation root"
   , "trace/explanation root preserves selected lookup" × do
        ev <- evaluate "xs: list[list[int]] = @doc(\"xs\") [[1, 4, 8], [3, 2, 17], [0, 14, 6]]\nys: Matrix[int] = [| xs[i][j] for (i, j) in (3, 3) |]\nys[2, 1]\n" "14"
        let
           selected = ev.out × Nil
           state = explanationState ev.g (Map.keys ev.g.docs)
           term = explainAt ev.g state selected
        check (resolveReusesUntil ev.g (isExplanationRoot ev.g) selected == selected) "Explanation skipped the selected matrix lookup"
        case traceAt ev (Tr.ValueRef (producerAt ev selected)) of
           Just (Tr.ExprTrace (Tr.Literal (Int 14))) -> pure unit
           _ -> failTrace ev "Explanation-root policy changed ultimate producer lookup"
        case term of
           Rule root (Tr.ExprTrace (Tr.Subscript _ _)) ->
              check (root == Tr.ValueRef selected) "Explanation changed the selected lookup reference"
           _ -> failTrace ev "Expected the matrix lookup at explanation root"
   , "trace/explanation root preserves attribute access" × do
        for_
           [ "p.x\n" × Nil
           , "value: int = p.x\nvalue\n" × Nil
           , "values: list[int] = [p.x]\nvalues\n" × (Element 0 : Nil)
           ] \(suffix × path) -> do
              ev <- evaluate ("from dataclasses import dataclass\n@dataclass\nclass P:\n   x: int\n   y: int\np: P = @doc(\"p\") P(1, 2)\n" <> suffix)
                 (if List.null path then "1" else "[1]")
              let
                 selected = ev.out × path
                 state = explanationState ev.g (Map.keys ev.g.docs)
              case explainAt ev.g state selected of
                 Rule _ (Tr.ExprTrace (Tr.Attribute "x" (Hole ref))) ->
                    check (documented ev ref) "Attribute explanation lost the visible receiver"
                 _ -> failTrace ev "Expected attribute access at explanation root"
              checkPretty "·.x" (renderCollapsed state (explainAt ev.g state selected))
              case traceAt ev (Tr.ValueRef (producerAt ev selected)) of
                 Just (Tr.ExprTrace (Tr.Literal (Int 1))) -> pure unit
                 _ -> failTrace ev "Attribute explanation changed ultimate producer lookup"
   , "trace/explanation root follows comprehension entry to lookup" × do
        ev <- evaluate "xs: list[int] = @doc(\"xs\") [3, 7]\n[xs[i] for i in range(0, 2)]\n" "[3, 7]"
        let
           state = explanationState ev.g (Map.keys ev.g.docs)
           selected = ev.out × (Element 1 : Nil)
        checkPretty "·[i{1}] ⇓ 7\n└─ xs  [3, 7] ⇓ [3, 7]"
           (renderAt ev state selected)
   , "trace/automatic visible alias boundary" × do
        ev <- evaluate "x: int = @doc(\"x\") (3 + 4)\nx * 2\n" "14"
        let term = contractHidden ev.g (explanationState ev.g (Map.keys ev.g.docs)) (Hole (Tr.ValueRef (ev.out × Nil)))
        case term of
           Rule _ (Tr.ExprTrace (Tr.Binary E.Mul (Hole boundary) _)) ->
              check (documented ev boundary) "Variable reuse missed the documented boundary"
           _ -> failTrace ev "Expected a visible hole through the variable-read reuse"
   , "trace/automatic preserves hidden matrix subscript" × do
        ev <- evaluate "kernel: Matrix[int] = [| i * 2 + j + 1 for (i, j) in (2, 2) |]\nkernel[1, 1] * 2\n" "8"
        let term = contractHidden ev.g (explanationState ev.g Set.empty) (Hole (Tr.ValueRef (ev.out × Nil)))
        case term of
           Rule _ (Tr.ExprTrace (Tr.Binary E.Mul (Rule _ (Tr.ExprTrace (Tr.Subscript _ _))) _)) -> pure unit
           _ -> failTrace ev "Contraction erased the hidden matrix subscript"
   , "trace/producer honours caller stopping condition" × do
        ev <- evaluate "x: int = @doc(\"x\") (3 + 4)\nx\n" "7"
        let
           selected = ev.out × Nil
           visible = Map.keys ev.g.docs
           boundary = resolveReusesUntil ev.g (isVisibleRoot visible) selected
        check (documented ev (Tr.ValueRef boundary)) "Reuse traversal passed the requested boundary"
        case traceAt ev (Tr.ValueRef (producerAt ev selected)) of
           Just (Tr.ExprTrace (Tr.Binary E.Add _ _)) -> pure unit
           _ -> failTrace ev "Root producer lookup did not pass the documentation wrapper"
   , "trace/transient matrix entry retains visibility boundaries" × do
        ev <- evaluate "m: Matrix[int] = @doc(\"matrix\") [| i * 3 + j for (i, j) in (3, 3) |]\nm\n"
           "0, 1, 2,\n3, 4, 5,\n6, 7, 8"
        let
           visible = Map.keys ev.g.docs
           selected = ev.out × (MatrixElement 1 1 : Nil)
           producer = producerAt ev selected
        case explainAt ev.g (explanationState ev.g visible) selected of
           Rule root (Tr.ExprTrace (Tr.Binary E.Add _ _)) ->
              check (root == Tr.ValueRef producer) "Matrix entry explanation chose the wrong root"
           _ -> failTrace ev "Expected the selected matrix entry's addition"
        -- Inspecting the entry does not turn its containing value into an expanded premise.
        case contractHidden ev.g (explanationState ev.g visible) (Hole (Tr.ValueRef (ev.out × Nil))) of
           Rule _ (Tr.ExprTrace (Tr.Variable _)) -> pure unit
           _ -> failTrace ev "Entry inspection changed the original matrix explanation"
   , "trace/explanation state excludes visible arguments from callee" × do
        ev <- evaluate (square <> "sq(@doc(\"argument\") 3)\n") "9"
        let state = explanationState ev.g (Map.keys ev.g.docs)
        check (containsVisible state (Tr.ValueRef (ev.out × Nil)))
           "Application did not record its visible argument descendant"
        case traceAt ev (Tr.ValueRef (ev.out × Nil)) of
           Just (Tr.ExprTrace (Tr.App (Tr.Closure _ _ bodyRef))) ->
              check (not (containsVisible state bodyRef))
                 "A visible argument outside the callee forced its body to be retained"
           _ -> failTrace ev "Expected closure application"
        check (Map.size state.containsVisible == ev.g.size)
           "Visibility cache did not cover every allocated vertex"
   , "trace/visible relu condition retains callee" × do
        source <- loadFile fluidSrcPaths (File "dependence/collapsed/relu_condition.fld")
        ev <- evaluate source "0"
        let state = explanationState ev.g (visible ev)
        case traceAt ev (Tr.ValueRef (ev.out × Nil)) of
           Just (Tr.ExprTrace (Tr.App (Tr.Closure _ _ bodyRef))) ->
              check (containsVisible state bodyRef) "Visible condition did not retain the relu body"
           _ -> failTrace ev "Expected relu closure application"
        case explainAt ev.g state (ev.out × Nil) of
           Rule _ (Tr.ExprTrace (Tr.App (Tr.Closure _ _ body))) -> case body of
              Rule _ (Tr.StmtTrace (Tr.Conditional (Tr.Taken (Hole condition) _ : Nil)
                 (Just (Tr.ElseNotTaken (E.Return (E.Var "x")))))) ->
                 check (documented ev condition) "The relu condition did not become a visible hole"
              _ -> failTrace ev "Expected retained conditional with a hole for its visible condition"
           _ -> failTrace ev "Expected relu application at explanation root"
        check
           (renderAt ev state (ev.out × Nil) ==
              "relu (·₁ - ·₂) ▽\n  if ·₃:\n    return 0\n  else: … [not taken]\n⇓ 0\n├─ ₁ a  1 ⇓ 1\n├─ ₂ b  2 ⇓ 2\n└─ ₃ negative  x{-1} < 0 ⇓ True")
           "Expected an indented taken body and numbered references for both inputs and the condition"
   , "trace/untaken multiline source stays compressed" × do
        ev <- evaluate "def example(x: int) -> int:\n   if @doc(\"negative\") (x < 0):\n      return 0\n   else:\n      a: int = x + 1\n      b: int = a * 2\n      if b > 10:\n         return b\n      else:\n         return b + 1\nexample(-1)\n" "0"
        let state = explanationState ev.g (visible ev)
        case traceAt ev (Tr.ValueRef (ev.out × Nil)) of
           Just (Tr.ExprTrace (Tr.App (Tr.Closure _ _ body))) -> case traceAt ev body of
              Just (Tr.StmtTrace (Tr.Conditional _ (Just (Tr.ElseNotTaken (E.Seq _ _))))) -> pure unit
              _ -> failTrace ev "Untaken multiline source was not retained"
           _ -> failTrace ev "Expected example application"
        checkPretty "example (-1) ▽ if ·: return 0; else: … [not taken]"
           (renderCollapsed state (explainAt ev.g state (ev.out × Nil)))
   , "trace/conditional retains untaken and unreached source" × do
        source <- loadFile fluidSrcPaths (File "dependence/collapsed/conditional_chain.fld")
        ev <- evaluate source "1"
        case traceAt ev (Tr.ValueRef (ev.out × Nil)) of
           Just (Tr.ExprTrace (Tr.App (Tr.Closure _ _ body))) -> case traceAt ev body of
              Just trace@(Tr.StmtTrace (Tr.Conditional
                 (Tr.NotTaken first firstSource : Tr.Taken second executed : Tr.NotReached _ laterSource : Nil)
                 (Just (Tr.ElseNotTaken elseSource)))) -> do
                 checkAt ev first "False"
                 checkAt ev second "True"
                 check (Tr.premises trace == (first : second : executed : Nil))
                    "Unevaluated source contributed execution premises"
                 for_ [ firstSource, laterSource, elseSource ] \bodySource ->
                    case bodySource of
                       E.Return (E.DocExpr _ _) -> pure unit
                       _ -> failTrace ev "Untaken branch lost its documented source"
              _ -> failTrace ev "Expected rejected, taken and unreached branches in source order"
           _ -> failTrace ev "Expected classify application"
        for_ [ "false-body", "unreached", "later-body", "else-body" ] \label ->
           check (Array.null (documentedAs ev.g label)) "Documentation in unevaluated source was executed"
   , "trace/untaken documentation does not retain callee" × do
        ev <- evaluate "def hidden(x: int) -> int:\n   if x < 0:\n      return @doc(\"untaken\") 0\n   else:\n      return x\nhidden(1)\n" "1"
        let state = explanationState ev.g (visible ev)
        check (Array.null (documentedAs ev.g "untaken")) "Untaken documentation created a visible vertex"
        case traceAt ev (Tr.ValueRef (ev.out × Nil)) of
           Just (Tr.ExprTrace (Tr.App (Tr.Closure _ _ bodyRef))) ->
              check (not (containsVisible state bodyRef)) "Retained source incorrectly retained the callee"
           _ -> failTrace ev "Expected hidden application"
        checkPretty "hidden 1 ▷" (renderCollapsed state (explainAt ev.g state (ev.out × Nil)))
   , "trace/explanation state rebuilds for matrix entry visibility" × do
        ev <- evaluate "m: Matrix[int] = [| i * 3 + j for (i, j) in (3, 3) |]\nm[1, 1]\n" "4"
        let
           entry@(producer × _) = producerAt ev (ev.out × Nil)
           hidden = explanationState ev.g Set.empty
           revealed = explanationState ev.g (Set.insert producer hidden.visible)
           concealed = explanationState ev.g (Set.delete producer revealed.visible)
        check (not (containsVisible hidden (Tr.ValueRef entry))) "Hidden entry started visible"
        check (containsVisible revealed (Tr.ValueRef entry)) "Rebuilt cache missed the revealed entry"
        check (not (containsVisible concealed (Tr.ValueRef entry))) "Rebuilt cache retained stale visibility"
        case explainAt ev.g revealed entry of
           Rule root (Tr.ExprTrace (Tr.Binary E.Add _ _)) ->
              check (root == Tr.ValueRef entry) "Visible selected root was not exposed"
           _ -> failTrace ev "Expected selected entry's addition"
        check (revealed.visible == Set.singleton producer)
           "Transient explanation changed the visibility boundaries"
   , "trace/collapsed matrix iteration suppression" × do
        ev <- evaluate "def make() -> Matrix[int]:\n   return [| i * 3 + j for (i, j) in (3, 3) |]\nmake()\n"
           "0, 1, 2,\n3, 4, 5,\n6, 7, 8"
        let
           hidden = explanationState ev.g Set.empty
           selected = ev.out × Nil
           producer × _ = producerAt ev (ev.out × (MatrixElement 1 1 : Nil))
           revealed = explanationState ev.g (Set.singleton producer)
        checkPretty "make () ▷" (renderCollapsed hidden (explainAt ev.g hidden selected))
        checkPretty "make () ▽ return [| ▷, ▷, ▷, ▷, ▽·, ▷, ▷, ▷, ▷ |]"
           (renderCollapsed revealed (explainAt ev.g revealed selected))
   , "trace/collapsed list comprehension suppression and selection" × do
        ev <- evaluate (square <> "[sq(x) for x in range(0, 3)]\n") "[0, 1, 4]"
        let
           hidden = explanationState ev.g Set.empty
           selected = ev.out × (Element 2 : Nil)
        checkPretty "[sq(x) for x in range(0, 3)] ▷"
           (renderCollapsed hidden (explainAt ev.g hidden (ev.out × Nil)))
        checkPretty "sq x{2} ▷ ⇓ 4"
           (renderAt ev hidden selected)
        check (Set.isEmpty hidden.visible) "Transient element selection changed visibility"
   , "trace/collapsed list comprehension retains visible iteration" × do
        ev <- evaluate "[x * x for x in range(0, 3)]\n" "[0, 1, 4]"
        let
           producer × _ = producerAt ev (ev.out × (Element 1 : Nil))
           state = explanationState ev.g (Set.singleton producer)
        checkPretty "[x * x for x in range(0, 3)] ▽ generator builtins.range(0, 3) [▷, ▽·, ▷]"
           (renderCollapsed state (explainAt ev.g state (ev.out × Nil)))
   , "trace/collapsed nested comprehension retains filtered iteration" × do
        ev <- evaluate "[x * 10 + y for x in range(0, 2) for y in range(0, 2) if y > 0]\n" "[1, 11]"
        let
           producer × _ = producerAt ev (ev.out × (Element 1 : Nil))
           state = explanationState ev.g (Set.singleton producer)
        checkPretty "[x * 10 + y for x in range(0, 2) for y in range(0, 2) if y > 0] ▽ generator builtins.range(0, 2) [▷, ▽generator builtins.range(0, 2) [▷, ▽guard y > 0; ·]]"
           (renderCollapsed state (explainAt ev.g state (ev.out × Nil)))
   , "trace/collapsed dictionary comprehension suppression and selection" × do
        ev <- evaluate "{key: len(key) for key in [\"a\", \"bb\"]}\n" "{\"a\": 1, \"bb\": 2}"
        let
           hidden = explanationState ev.g Set.empty
           selected = ev.out × (DictVal "bb" : Nil)
           producer × _ = producerAt ev selected
           revealed = explanationState ev.g (Set.singleton producer)
        checkPretty "{key: len(key) for key in [\"a\", \"bb\"]} ▷"
           (renderCollapsed hidden (explainAt ev.g hidden (ev.out × Nil)))
        checkPretty "len key{\"bb\"} ⇓ 2"
           (renderAt ev hidden selected)
        checkPretty "{key: len(key) for key in [\"a\", \"bb\"]} ▽ generator [\"a\", \"bb\"] [▷, ▽key: ·]"
           (renderCollapsed revealed (explainAt ev.g revealed (ev.out × Nil)))
   , "trace/collapsed convolution documented intermediate" × do
        ev <- evaluate (convolution true) "19"
        selected <- convolutionCell ev
        let state = explanationState ev.g (Map.keys ev.g.docs)
        checkPretty "(matrix_sum · ▷) quot area"
           (renderCollapsed state (explainAt ev.g state selected))
        case Array.index (documentedAs ev.g "intermediate") 8 of
           Just intermediate -> do
              let
                 whole = intermediate × Nil
                 entry = intermediate × (MatrixElement 1 1 : Nil)
                 producer × _ = producerAt ev entry
                 revealed = explanationState ev.g (Set.insert producer state.visible)
              checkPretty "interMatrix (m_, n_) ▷"
                 (renderCollapsed state (explainAt ev.g state whole))
              checkPretty "(lookup (m_ + i_ - half_i, n_ + j_ - half_j, image) ▷) × kernel[i_, j_]"
                 (renderCollapsed state (explainAt ev.g state entry))
              checkPretty "interMatrix (m_, n_) ▽ return [| ▷, ▷, ▷, ▷, ▽·, ▷, ▷, ▷, ▷ |]"
                 (renderCollapsed revealed (explainAt ev.g revealed whole))
           Nothing -> failTrace ev "Expected the documented intermediate for output cell (2, 2)"
   , "trace/collapsed convolution hidden intermediate" × do
        ev <- evaluate (convolution false) "19"
        selected <- convolutionCell ev
        let state = explanationState ev.g Set.empty
        checkPretty "(matrix_sum (interMatrix (m_, n_) ▷) ▷) quot area"
           (renderCollapsed state (explainAt ev.g state selected))
   , "trace/inline bindings retain captured values" × do
        ev <- evaluate "from typing import Callable\ndef make(x: int) -> Callable[[int], int]:\n   return lambda y: x * y\nfirst: Callable[[int], int] = make(2)\nsecond: Callable[[int], int] = make(5)\nfirst(3)\n" "6"
        checkBodyBindings ev (Tr.ValueRef (ev.out × Nil)) "x{2} × y{3} ⇓ 6"
   , "trace/inline bindings distinguish repeated calls" × do
        ev <- evaluate "def sq(x: int) -> int:\n   return x * x\n(sq(2), sq(5))\n" "(4, 25)"
        case traceAt ev (Tr.ValueRef (ev.out × Nil)) of
           Just (Tr.ExprTrace (Tr.TupleLiteral (first : second : Nil))) -> do
              checkBodyBindings ev first "x{2} × x{2} ⇓ 4"
              checkBodyBindings ev second "x{5} × x{5} ⇓ 25"
           _ -> failTrace ev "Expected two recorded applications"
   , "trace/inline bindings distinguish comprehension iterations" × do
        ev <- evaluate "xs: list[int] = [x * x for x in range(0, 4)]\nxs\n" "[0, 1, 4, 9]"
        let state = explanationState ev.g Set.empty
        checkPretty "x{1} × x{1} ⇓ 1" (renderAt ev state (ev.out × (Element 1 : Nil)))
        checkPretty "x{3} × x{3} ⇓ 9" (renderAt ev state (ev.out × (Element 3 : Nil)))
   , "trace/inline bindings respect parameter scope" × do
        ev <- evaluate "x: int = 99\ndef sq(x: int) -> int:\n   return x * x\nsq(2)\n" "4"
        checkBodyBindings ev (Tr.ValueRef (ev.out × Nil)) "x{2} × x{2} ⇓ 4"
   , "trace/inline bindings bound container previews" × do
        ev <- evaluate "xs: list[int] = [1, 2, 3, 4, 5]\nlen(xs)\n" "5"
        let state = explanationState ev.g Set.empty
        checkPretty "len xs{[1, 2, 3, …] (5 items)} ⇓ 5" (renderAt ev state (ev.out × Nil))
   , "trace/explanation node displays selected result" × do
        ev <- evaluate "xs: list[int] = [2, 5]\nxs\n" "[2, 5]"
        let state = explanationState ev.g Set.empty
        let selected = ev.out × (Element 1 : Nil)
        checkPretty "5 ⇓ 5" (renderAt ev state selected)
        -- A hole without a child explanation keeps its value preview.
        checkPretty "·{[2, 5]} ⇓ [2, 5]"
           (renderExplanationTree ev.g state (ev.out × Nil) (Hole (Tr.ValueRef (ev.out × Nil))))
   , "trace/explanation tree follows rendered holes" × do
        program <- loadFile fluidSrcPaths (File "dependence/collapsed/sq_sum_argument.fld")
        ev <- evaluate program "9"
        let state = explanationState ev.g (visible ev)
        let selected = ev.out × Nil
        check
           (renderExplanationTree ev.g state selected (explainAt ev.g state selected) ==
              "sq · ▷ ⇓ 9\n└─ sum  ·₁ + ·₂ ⇓ 3\n   ├─ ₁ a  1 ⇓ 1\n   └─ ₂ b  2 ⇓ 2")
           "Expected the documented sum and both inputs under the suppressed call"
   , "trace/explanation tree marks repeated references" × do
        ev <- evaluate "a: int = @doc(\"a\") 2\nb: int = @doc(\"b\") (a + a)\na + b\n" "6"
        let state = explanationState ev.g (visible ev)
        let selected = ev.out × Nil
        case documentedAs ev.g "a" × documentedAs ev.g "b" of
           [ a ] × [ b ] -> do
              let id = "#" <> show a
              case traceAt ev (Tr.ValueRef (b × Nil)) of
                 Just (Tr.ExprTrace (Tr.DocExpr (Tr.ValueRef (sum × Nil)))) -> check
                    (renderExplanationTreeWith PlainRefs ev.g state selected (explainAt ev.g state selected) ==
                       joinWith "\n"
                          [ "[#" <> show ev.out <> "] ·₁ + ·₂ ⇓ 6"
                          , "├─ ₁ [" <> id <> "] a  2 ⇓ 2"
                          , "└─ ₂ [#" <> show b <> "] b  ⟦·₁ + ·₂⟧#" <> show sum <> " ⇓ 4"
                          , "   ├─ ₁ ↩ " <> id
                          , "   └─ ₂ ↩ " <> id
                          ])
                    "Expected full references on the root, premises, inline sum and back-references"
                 _ -> failTrace ev "Expected a trace for the documented sum"
              check
                 (renderAt ev state selected == joinWith "\n"
                    [ "·₁ + ·₂ ⇓ 6"
                    , "├─ ₁ [" <> id <> "] a  2 ⇓ 2"
                    , "└─ ₂ b  ·₁ + ·₂ ⇓ 4"
                    , "   ├─ ₁ ↩ " <> id
                    , "   └─ ₂ ↩ " <> id
                    ])
                 "Expected both cross-branch repeats to identify the original vertex"
              check
                 (renderAt ev state (b × Nil) == "·₁ + ·₂ ⇓ 4\n├─ ₁ [" <> id <> "] a  2 ⇓ 2\n└─ ₂ ↩ " <> id)
                 "Expected a sibling repeat to identify its target vertex"
           _ -> failTrace ev "Expected one documented a and one documented b"
   , "trace/explanation tree lays out nested multi-statement callees" × do
        program <- loadFile fluidSrcPaths (File "dependence/collapsed/multiline.fld")
        ev <- evaluate program "9"
        let state = explanationState ev.g (visible ev)
        let selected = ev.out × Nil
        case documentedAs ev.g "intermediate" of
           [ intermediate ] -> check
              (renderAt ev state selected ==
              joinWith "\n"
                 [ "outer 3 ▽"
                 , "  y = ·₁"
                 , "  return ·₂ + 1"
                 , "⇓ 9"
                 , "├─ ₁ [#" <> show intermediate <> "] intermediate"
                 , "│  inner x{3} ▽"
                 , "│    z = x{3} + 1"
                 , "│    return ·"
                 , "│  ⇓ 8"
                 , "│  └─ product  z{4} × 2 ⇓ 8"
                 , "└─ ₂ ↩ #" <> show intermediate
                 ])
              "Expected multiline child explanations to start below their doc label"
           _ -> failTrace ev "Expected one documented intermediate"
   , "trace/delimited collections wrap without changing premise order" × do
        let
           row first second = Doc.Delimited "[" "]" [ Doc.Premise first, Doc.Premise second ]
           list = Doc.Delimited "[" "]" [ row "100" "200", row "300" "400" ]
           render columns = Doc.render ReusedRefs columns identity list
        check (render 40 == "[[100, 200], [300, 400]]") "Expected the lists to fit on one line"
        check (render 20 == "[\n  [100, 200],\n  [300, 400]\n]") "Expected one nested list per line in order"
        check
           (Doc.render ReusedRefs 12 identity (Doc.Delimited "{" "}" [ Doc.text "a: 100", Doc.text "b: 200" ]) ==
              "{\n  a: 100,\n  b: 200\n}")
           "Expected dictionary delimiters and key-value pairs to be preserved when wrapping"
   , "trace/matrix layout keeps rows and wraps to available width" × do
        let
           matrix = Doc.Matrix (map (map Doc.text) [ [ "aa", "b", "ccc" ], [ "d", "ee", "f" ] ])
           render columns = Doc.render ReusedRefs columns identity matrix
        check (render 40 == "[| aa, b, ccc, d, ee, f |]") "Expected the compact matrix to fit on one line"
        check (render 16 == "[|\n  aa, b,  ccc,\n  d,  ee, f\n|]") "Expected aligned columns and one line per row"
        check (render 10 == "[|\n  aa, b,\n  ccc,\n  d,  ee,\n  f\n|]") "Expected cells to wrap within each row"
        check
           (Doc.render ReusedRefs 20 identity (Doc.Matrix [ [ Doc.text "a", Doc.text "b\nc", Doc.text "d" ] ]) ==
              "[|\n  a,\n  b\n  c,\n  d\n|]")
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
   , "trace/reference brackets preserve precedence grouping" × do
        ev <- evaluate "((1 + 2) * 3, (4, 5))\n" "(9, (4, 5))"
        let
           state = explanationState ev.g Set.empty
           selected = ev.out × Nil
           term = explainAt ev.g state selected
           annotated = renderExplanationTreeWith PlainRefs ev.g state selected term
           coloured = renderExplanationTreeWith ColouredRefs ev.g state selected term
        check (contains (Pattern "(1 + 2) × 3") (renderAt ev state selected))
           "Expected precedence parentheses in the default explanation"
        check (contains (Pattern "(⟦1 + 2⟧#") annotated && contains (Pattern ") × 3") annotated &&
           contains (Pattern "⟦(4, 5)⟧#") annotated)
           "Expected grouping parentheses outside the annotation and tuple parentheses inside it"
        check (contains (Pattern "(\x1b[35m\x1b[2m⟦\x1b[22m\x1b[39m1 + 2\x1b[35m\x1b[2m⟧#") coloured &&
           contains (Pattern "\x1b[36m\x1b[2m⟦\x1b[22m\x1b[39m(4, 5)\x1b[36m\x1b[2m⟧#") coloured)
           "Expected dim brackets and IDs with normal-intensity parentheses"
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

   -- Select the matrix entry itself, rather than the final subscript expression.
   convolutionCell :: Eval -> m Position
   convolutionCell ev = case traceAt ev (Tr.ValueRef (ev.out × Nil)) of
      Just (Tr.ExprTrace (Tr.Subscript (Tr.ValueRef (a × path)) _)) ->
         pure (a × (path <> (MatrixElement 2 2 : Nil)))
      _ -> failTrace ev "Expected the convolution output lookup" $> (ev.out × Nil)

   checkBodyBindings :: Eval -> Tr.TraceRef -> String -> m Unit
   checkBodyBindings ev ref expected = case traceAt ev ref of
      Just (Tr.ExprTrace (Tr.App (Tr.Closure _ _ bodyRef))) -> do
         returned <- returnBody ev bodyRef
         case returned of
            Tr.ValueRef selected -> do
               let state = explanationState ev.g Set.empty
               checkPretty expected
                  (renderExplanationTree ev.g state selected (contractHidden ev.g state (Hole returned)))
            _ -> failTrace ev "Expected a returned value reference"
      _ -> failTrace ev "Expected closure application"

   -- Same image and first kernel as linked_outputs/convolution.fld. Document
   -- the call result so its producer remains the interMatrix application.
   -- Only evaluate the leading 3x3 output region needed for cell (2, 2).
   convolution documentedIntermediate = joinWith "\n"
      [ "from fluid.prelude import sum"
      , "data: list[list[int]] = [[15, 13, 6, 9, 16], [12, 5, 15, 4, 13], [14, 9, 20, 8, 1], [4, 10, 3, 7, 19], [3, 11, 15, 2, 9]]"
      , "filter1: list[list[int]] = [[0, 0, 0], [3, 7, 1], [0, 0, 0]]"
      , "image: Matrix[int] = [| data[i][j] for (i, j) in (5, 5) |]"
      , "kernel: Matrix[int] = [| filter1[i][j] for (i, j) in (3, 3) |]"
      , "def lookup(m: int, n: int, image: Matrix[int]) -> int:"
      , "   m_size, n_size = dims(image)"
      , "   if (m >= 0 and m < m_size) and (n >= 0 and n < n_size):"
      , "      return image[m, n]"
      , "   return 0"
      , "def matrix_sum(matr: Matrix[int]) -> int:"
      , "   m, n = dims(matr)"
      , "   return sum([matr[i, j] for i in range(0, m) for j in range(0, n)])"
      , "def convolve(image: Matrix[int], kernel: Matrix[int]) -> Matrix[int]:"
      , "   ((m, n), (i, j)) = (dims(image), dims(kernel))"
      , "   half_i, half_j = i |quot| 2, j |quot| 2"
      , "   area: int = i * j"
      , "   def interMatrix(m_: int, n_: int) -> Matrix[int]:"
      , "      return [| lookup(m_ + i_ - half_i, n_ + j_ - half_j, image) * kernel[i_, j_] for (i_, j_) in (i, j) |]"
      , "   return [| matrix_sum(" <>
           (if documentedIntermediate then "@doc(\"intermediate\") interMatrix(m_, n_)" else "interMatrix(m_, n_)") <>
           ") |quot| area for (m_, n_) in (3, 3) |]"
      , "convolve(image, kernel)[2, 2]"
      , ""
      ]

   checkProducerCall :: Eval -> Position -> m Unit
   checkProducerCall ev producer = case traceAt ev (Tr.ValueRef producer) of
      Just (Tr.ExprTrace (Tr.App (Tr.Closure _ _ _))) -> pure unit
      _ -> failTrace ev "Producer search did not retain the closure call"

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
      for_ (Map.keys ev.g.vals) \a ->
         check (Map.member a ev.g.traces) ("Missing trace for value vertex " <> show a)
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
                          Tr.Conditional (Tr.Taken _ _ : Nil) _ -> true
                          _ -> false
                     )
                     nodes
                  of
                  Just (Tr.Conditional (Tr.Taken condition branch : Nil) _) -> do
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
                          Tr.Conditional (Tr.NotTaken _ _ : Nil) Nothing -> true
                          _ -> false
                     )
                     nodes
                  of
                  Just (Tr.Conditional (Tr.NotTaken condition _ : Nil) Nothing) -> checkAt ev condition "False"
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
