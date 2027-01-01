module Trace.Explain where

import Prelude
import Control.Monad.Rec.Class (Step(..), tailRecM)
import Control.Monad.State (State, execState, gets, modify_)
import Data.Foldable (or)
import Data.List (List(..))
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..), fromMaybe, maybe)
import Data.Set (Set)
import Data.Set as Set
import Data.Traversable (traverse)
import DepGraph (DepGraph, Restructuring(..), restructuringAtPath, explanationAt)
import Path (Position, Vertex)
import Explanation.Rule as R
import Explanation (Explanation(..), holes, reference)
import Util ((×))
import Util.Map (get)

type ExplanationState =
   { visible :: Set Vertex
   , containsVisible :: Map Vertex Boolean
   }

explanationState :: forall f s. DepGraph f s -> Set Vertex -> ExplanationState
explanationState g visible =
   { visible
   , containsVisible: computeContainsVisible g visible
   }

--traverses traces, memoised results
--traverse_ over larger vertex sets overflowed JS stack:
--each State sequencing wrapper waits for remaining actions to finish, even after its own vertex has been processed
--hence switched to tailRecM for stack-safe outer recursive loop
computeContainsVisible :: forall f s. DepGraph f s -> Set Vertex -> Map Vertex Boolean
computeContainsVisible g visible =
    execState (tailRecM visitNext (Set.toUnfoldable vertices :: List Vertex)) Map.empty
    where
    vertices = Set.union (Map.keys g.vals) (Map.keys g.explanations)

    visitNext :: List Vertex -> State (Map Vertex Boolean) (Step (List Vertex) Unit)
    visitNext Nil = pure (Done unit)
    visitNext (Cons a rest) = do
        _ <- visitVertex a
        pure (Loop rest)

    visitVertex :: Vertex -> State (Map Vertex Boolean) Boolean
    visitVertex a = do
        cached <- gets (Map.lookup a)
        case cached of
            Just result -> pure result
            Nothing -> do
                result <-
                    --check that a is a value, ie statements do not count as visible (not yet supported)
                    if Set.member a visible && Map.member a g.vals then pure true --this vertex is visible, base case
                    else case Map.lookup a g.explanations of
                        Just expl -> or <$> traverse visitRef (holes expl)
                        Nothing -> pure false --no premises, base case
                modify_ (Map.insert a result)
                pure result

    visitRef :: R.TraceRef -> State (Map Vertex Boolean) Boolean
    visitRef = case _ of
        R.ValueRef (a × Nil) -> visitVertex a
        R.ValueRef _ -> pure false --a value reference with a non-empty path, false under current representation
        R.StmtRef a -> visitVertex a

containsVisible :: ExplanationState -> R.TraceRef -> Boolean
containsVisible state = case _ of
    R.ValueRef (a × Nil) -> fromMaybe false (Map.lookup a state.containsVisible)
    R.ValueRef _ -> false
    R.StmtRef a -> fromMaybe false (Map.lookup a state.containsVisible)

--follow reuses until the caller's stopping condition, NoReuse or Tupling
resolveReusesUntil
   :: forall f s
    . DepGraph f s
   -> (Position -> Boolean)
   -> Position
   -> Position
resolveReusesUntil g stop position@(a × path)
   | stop position = position
   | otherwise =
        let _ × (θ × _) = get a g.edges
        in case restructuringAtPath path θ of
            Reuse _ source -> resolveReusesUntil g stop source
            NoReuse _ -> position
            Tupling _ _ -> position

isProducerBoundary :: forall v. Explanation v -> Boolean
isProducerBoundary = case _ of
    Rule _ (R.ExprTrace (R.App _)) -> true
    Rule _ (R.ExprTrace (R.ListComp _ _ _)) -> true
    Rule _ (R.ExprTrace (R.DictComp _ _ _ _)) -> true
    Rule _ (R.ExprTrace (R.CondTrue _ _ _)) -> true
    Rule _ (R.ExprTrace (R.CondFalse _ _ _)) -> true
    Rule _ (R.AppTrace _) -> true
    _ -> false

--initial inspection preserves lookup operations as well as producer boundaries
isExplanationRoot :: forall f s. DepGraph f s -> Position -> Boolean
isExplanationRoot g (a × Nil) = case Map.lookup a g.explanations of
    Just (Rule _ (R.ExprTrace (R.Subscript _ _))) -> true
    Just (Rule _ (R.ExprTrace (R.Attribute _ _))) -> true
    Just expl -> isProducerBoundary expl
    Nothing -> false
isExplanationRoot _ _ = false

--premise resolution searches through lookups for visible values
--producer boundaries stop that search, but become holes only if visible
--e.g. 
--   x: int = @doc("x") (2 + 3)
--   xs: list[int] = [1, x, 9]
--   xs[1] * 2
--explanation is ·{5} × 2 ⇓ 10, in this implementation we hide the subscript operation
--and hence lose the retrieval route
isPremiseBoundary
   :: forall f s
    . DepGraph f s
   -> Set Vertex
   -> Position
   -> Boolean
isPremiseBoundary g visible (a × Nil) =
    Set.member a visible || maybe false isProducerBoundary (Map.lookup a g.explanations)
isPremiseBoundary _ _ _ = false

isVisibleRoot :: Set Vertex -> Position -> Boolean
isVisibleRoot visible (a × Nil) = Set.member a visible
isVisibleRoot _ _ = false

--CURRENTLY STMT TRACES NEVER VISIBLE
--open the root's trace, even if the root is visible
--for each trace premise:
--  resolve value reuses to a visible value or producer boundary
--  if the resolved value is visible, leave a hole pointing to it
--  otherwise open the original premise, preserving its operations
--no recorded trace = leave as hole
contractHidden
   :: forall f s
    . DepGraph f s
   -> ExplanationState
   -> Explanation (f Unit)
   -> Explanation (f Unit)
contractHidden g state = assemble
    where
    assemble (Hole ref) = case explanationAt g ref of
        Just expl -> assemble expl
        Nothing -> Hole ref
    assemble (Rule ref rule) = Rule ref (premise <$> rule)

    premise expl =
        let 
            original = reference expl
            resolved = case original of
                R.ValueRef position ->
                    R.ValueRef (resolveReusesUntil g (isPremiseBoundary g state.visible) position)
                R.StmtRef _ -> original

            visible = case resolved of
                R.ValueRef position -> isVisibleRoot state.visible position
                R.StmtRef _ -> false
        in
            if visible then Hole resolved
            else assemble expl

explainAt :: forall f s. DepGraph f s -> ExplanationState -> Position -> Explanation (f Unit)
explainAt g state selected =
    let root = resolveReusesUntil g (isExplanationRoot g) selected
    in contractHidden g state (Hole (R.ValueRef root))
