module Test.Util where

import Prelude hiding (absurd, compare)

import App.Util (SelStates, SelectionType(..), Selector, SetSel, getPersistent, unselected)
import App.Util.Selector (ObjArg, objArg)
import Data.Array as A
import Data.Foldable (any, minimum)
import Data.Map as Map
import Data.Set (Set)
import Control.Monad.Error.Class (class MonadError)
import Control.Monad.Writer.Class (class MonadWriter)
import Control.Monad.Writer.Trans (runWriterT)
import Data.List.Lazy (replicateM)
import Data.Maybe (Maybe(..), fromMaybe)
import Data.String (joinWith, trim)
import Data.String (Pattern(..), codePointFromChar, drop, length, null, split) as S
import Data.String.CodePoints (takeWhile) as S
import Data.Tuple (fst)
import Effect.Exception (Error)
import Eval (Eval, documentedAs, evalProgram, visible, visibleGraph)
import DepGraph (DepGraph, Labelling, bwd, fwd, paths, positions, selected)
import File (File, Folder(..), loadFile)
import Lattice (class BotOf, class MeetSemilattice, class Neg, DepKind(..), botOf, 𝔹)
import Module (Config, prepConfig, throwParseFailure)
import Parse (parseProgram)
import Path (Path, Vertex)
import Pretty (class Pretty, compare, prettyP)
import Pretty.Trace.Collapsed (renderCollapsed)
import SExpr (Stmt) as SE
import Test.Benchmark.Util (BenchRow, benchmark, divRow, recordDepGraphSize, recordVisibleGraphSize)
import Test.Util.Debug (timing)
import Trace.Explain (explainAt, explanationState)
import Util (type (×), AffError, EffectError, assertWith, check, error, log', throw, throwLeft, withMsg, (!), (×))
import Util.Map (get, maplet)
import Val (class MonadProgram, Val, ValWithDoc(..), moduleStore, val, valAt)

type TestSuite m = Array (String × m Unit)

fluidSrcPaths :: Array Folder
fluidSrcPaths = [ Folder "lib", Folder "test/lib" ]

test ∷ forall m. MonadProgram m => File -> String -> Int × Boolean -> m BenchRow
test file expect (n × _) = do
   fluidSrc <- loadFile fluidSrcPaths file
   log' ("**** prepConfig")
   config <- throwParseFailure (prepConfig fluidSrc)
   testPretty config.s
   when timing.benchmark (void (runWriterT (testProperties config expect))) -- load modules before measuring
   _ × res <- runWriterT (replicateM n (testProperties config expect))
   pure $ res `divRow` n

-- Check that program output prints as expected
testProperties :: forall m. MonadProgram m => MonadWriter BenchRow m => Config -> String -> m Unit
testProperties { e, inputs, classes } expect = do
   eval@{ g, out } <- benchmark "Dep" \_ ->
      evalProgram inputs classes e
   withMsg "fwd_expect" $
      checkPretty expect (prettyP (ValWithDoc { val: valAt g out, doc: valAt g <$> Map.lookup out g.docs }))
   recordDepGraphSize eval.g

-- Visible vertex carrying the selection.
data VertexSpec
   = Output
   | Input String -- vertex documented with the name
   | Intermediate Int -- index among documented vertices of the program, in evaluation order
   | Doc VertexSpec

-- Dependence queries use showDeps: data ⸨ ⸩, control ⟪ ⟫.
-- Collapsed queries inspect one value position without changing visibility.
data Query
   = Bwd VertexSpec (ObjArg -> Selector Val) String
   | Fwd VertexSpec (ObjArg -> Selector Val) String
   | Collapsed VertexSpec Path String

type DepSpec = { file :: String, queries :: Array Query }

depName :: String -> Query -> String
depName file = case _ of
   Bwd vertex _ _ -> file <> ", bwd from " <> name vertex
   Fwd vertex _ _ -> file <> ", fwd from " <> name vertex
   Collapsed vertex path _ -> file <> ", collapsed at " <> name vertex <> " " <> show path
   where
   name = case _ of
      Output -> "output"
      Input x -> x
      Intermediate n -> "intermediate " <> show n
      Doc vertex -> "doc of " <> name vertex

-- depGraph holds the vertices created by loading the modules, before the program ran.
vertexOf :: forall s. DepGraph Val s -> Eval -> VertexSpec -> Vertex
vertexOf depGraph eval@{ g: g@{ docs }, out } = case _ of
   Output -> out
   Input x -> case documentedAs g x of
      [ p ] -> p
      _ -> error ("no vertex documented " <> show x)
   Intermediate n -> intermediates ! n
   Doc vertex -> get (vertexOf depGraph eval vertex) docs
   where
   intermediates = A.filter (not <<< (_ `Map.member` depGraph.vals)) (A.fromFoldable (Map.keys docs))

-- Documented vertices in evaluation order, each with its doc if the doc has dependence, then the output.
showDeps :: Eval -> Labelling (Val DepKind) -> String
showDeps { g: { docs }, out } deps = joinWith "\n" (documented <> output)
   where
   dep p = get p deps
   documented = Map.toUnfoldable docs <#> \(p × d) ->
      prettyP (val deps (p × if any (_ /= Zero) (dep d) then Just d else Nothing))
   output = if Map.member out docs then [] else [ prettyP (dep out) ]

selection
   :: forall s
    . DepGraph Val s
   -> Eval
   -> VertexSpec
   -> (ObjArg -> Selector Val)
   -> Labelling (Set Path)
selection depGraph eval vertex δv =
   maplet p (selected (selectOn δv objArg (valAt eval.g p)))
   where
   p = vertexOf depGraph eval vertex

testDep :: forall m. MonadProgram m => File -> Query -> m BenchRow
testDep file query = do
   fluidSrc <- loadFile fluidSrcPaths file
   config <- throwParseFailure (prepConfig fluidSrc)
   when timing.benchmark (void (runWriterT (run config))) -- load modules before measuring
   _ × row <- runWriterT (replicateM n (run config))
   pure (row `divRow` n)
   where
   n = if timing.benchmark then 10 else 1

   run :: forall m'. MonadProgram m' => MonadWriter BenchRow m' => Config -> m' Unit
   run { e, inputs, classes } = do
      { depGraph } <- moduleStore
      eval <- benchmark "Dep" \_ -> evalProgram inputs classes e
      let
         queryGraph runQuery = do
            graph <- benchmark "Visible" \_ -> pure (visibleGraph eval)
            result <- benchmark "Query" \_ -> pure (runQuery graph)
            recordVisibleGraphSize graph
            pure (showDeps eval result)
      actual × expect <- case query of
         Bwd vertex δv expect' -> (_ × expect') <$> queryGraph (\graph -> bwd graph (selection depGraph eval vertex δv))
         Fwd vertex δv expect' -> (_ × expect') <$> queryGraph (\graph -> fwd graph (selection depGraph eval vertex δv))
         Collapsed vertex path expect' -> do
            when timing.benchmark do
               graph <- benchmark "Visible" \_ -> pure (visibleGraph eval)
               recordVisibleGraphSize graph
            result <- benchmark "Query" \_ -> do
               let p = vertexOf depGraph eval vertex
               check (any (fst >>> (_ == path)) (positions (paths (valAt eval.g p))))
                  ("Collapsed query has no value at path " <> show path)
               let state = explanationState eval.g (visible eval)
               pure (renderCollapsed state (explainAt eval.g state (p × path)))
            pure (result × expect')
      recordDepGraphSize eval.g
      withMsg "expect" $ checkPretty expect actual

-- Persistent selection made by δv on the output.
selectOn :: forall a. (ObjArg -> Selector Val) -> ObjArg -> Val a -> Val 𝔹
selectOn δv arg v = fst (δv arg (const unselected <$> (map (const top) v :: Val 𝔹))) <#> getPersistent

-- Result at this position, printed with its persistent selections, must match; leave it unselected.
at :: forall f. Functor f => Pretty (f 𝔹) => String -> SetSel (f (SelStates 𝔹))
at expected v =
   assertWith ("at:\nExpected\n" <> expected' <> "\nReceived\n" <> actual) (expected' == actual) (botOf <$> v) × Persistent
   where
   expected' = dedent expected
   actual = prettyP (getPersistent <$> v)

-- Expectation applied to the selection must cancel it.
checkSelection
   :: forall m f
    . MonadError Error m
   => Functor f
   => Eq (f (SelStates 𝔹))
   => Pretty (f (SelStates 𝔹))
   => Selector f
   -> f (SelStates 𝔹)
   -> m Unit
checkSelection expect v =
   check (residual == (botOf <$> v)) ("selection differs from expectation at:\n" <> prettyP residual)
   where
   residual = fst (expect v)

checkEq
   :: forall m a
    . BotOf a a
   => Neg a
   => MeetSemilattice a
   => Eq a
   => Pretty a
   => MonadError Error m
   => String
   -> String
   -> a
   -> a
   -> m Unit
checkEq op1 op2 x y = do
   let left × right = compare op1 op2 x y
   check (left == "") left
   check (right == "") right

testPretty :: forall m. SE.Stmt -> AffError m Unit
testPretty s = do
   log' ("**** prettyP")
   log' (prettyP s)
   s' × _ <- throwLeft <#> withMsg "testPretty" $ parseProgram (prettyP s)
   unless (s == s') $
      throw ("parse/prettyP round trip:\nOriginal\n" <> prettyP s <> "\nNew\n" <> prettyP s')

-- Drop surrounding blank lines and common indentation, so that an expectation can be indented with the code.
dedent :: String -> String
dedent s = joinWith "\n" (S.drop indent <$> lines)
   where
   lines = A.dropWhile blank (A.reverse (A.dropWhile blank (A.reverse (S.split (S.Pattern "\n") s))))
   blank = trim >>> S.null
   indent = fromMaybe 0 (minimum (S.length <<< S.takeWhile (_ == S.codePointFromChar ' ') <$> A.filter (not <<< blank) lines))

checkPretty :: forall m. String -> String -> EffectError m Unit
checkPretty expect actual = do
   unless (expect' `eq` actual) $
      throw ("checkPretty:\nExpected\n" <> expect' <> "\nReceived\n" <> actual)
   where
   expect' = dedent expect
