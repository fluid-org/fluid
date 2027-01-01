module Trace.Explain where

import Prelude
import Control.Monad.Rec.Class (Step(..), tailRecM)
import Control.Monad.State (State, execState, gets, modify_)
import Data.Foldable (or)
import Data.List (List(..))
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..), fromMaybe)
import Data.Set (Set)
import Data.Set as Set
import Data.Traversable (traverse)
import DepGraph (DepGraph, explanationAt)
import Path (Vertex)
import Explanation (Explanation(..), holes, reference)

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
                        Just expl -> or <$> traverse visitVertex (holes expl)
                        Nothing -> pure false --no premises, base case
                modify_ (Map.insert a result)
                pure result

containsVisible :: ExplanationState -> Vertex -> Boolean
containsVisible state a = fromMaybe false (Map.lookup a state.containsVisible)

--CURRENTLY STMT TRACES NEVER VISIBLE
--open the root's explanation, even if the root is visible
--leave visible premises as holes and compose hidden premises
--no recorded explanation = leave as hole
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
        let ref = reference expl
        in if Set.member ref state.visible && Map.member ref g.vals then Hole ref
           else assemble expl

explainAt :: forall f s. DepGraph f s -> ExplanationState -> Vertex -> Explanation (f Unit)
explainAt g state selected = contractHidden g state (Hole selected)
