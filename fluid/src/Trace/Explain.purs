module Trace.Explain where

import Prelude
import Control.Monad.Rec.Class (Step(..), tailRecM)
import Control.Monad.State (State, execState, gets, modify_)
import Data.Foldable (or)
import Data.List (List(..))
import Data.List as List
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..), fromMaybe)
import Data.Set (Set)
import Data.Set as Set
import Data.Traversable (traverse)
import DepGraph (DepGraph, Restructuring(..), restructuringAtPath, traceAt)
import Path (Position, Vertex)
import Trace as Tr
import Trace.Term (TraceTerm(..), traceToTerm)
import Util ((×))
import Util.Map (get)

type ExplanationState =
   { visible :: Set Vertex
   , containsVisible :: Map Vertex Boolean
   }

explanationState :: forall f s. DepGraph f s -> Set Vertex -> ExplanationState
explanationState g visible = { visible, containsVisible: computeContainsVisible g visible }

--traverses traces, memoised results
--traverse_ over larger vertex sets overflowed JS stack:
--each State sequencing wrapper waits for remaining actions to finish, even after its own vertex has been processed
--hence switched to tailRecM for stack-safe outer recursive loop
computeContainsVisible :: forall f s. DepGraph f s -> Set Vertex -> Map Vertex Boolean
computeContainsVisible g visible =
    execState (tailRecM visitNext (Set.toUnfoldable vertices :: List Vertex)) Map.empty
    where
    vertices = Set.union (Map.keys g.vals) (Map.keys g.traces)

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
                    else case Map.lookup a g.traces of
                        Just trace -> or <$> traverse visitRef (Tr.premises trace)
                        Nothing -> pure false --no premises, base case
                modify_ (Map.insert a result)
                pure result

    visitRef :: Tr.TraceRef -> State (Map Vertex Boolean) Boolean
    visitRef = case _ of
        Tr.ValueRef (a × Nil) -> visitVertex a
        Tr.ValueRef _ -> pure false --a value reference with a non-empty path, false under current representation
        Tr.StmtRef a -> visitVertex a

containsVisible :: ExplanationState -> Tr.TraceRef -> Boolean
containsVisible state = case _ of
    Tr.ValueRef (a × Nil) -> fromMaybe false (Map.lookup a state.containsVisible)
    Tr.ValueRef _ -> false
    Tr.StmtRef a -> fromMaybe false (Map.lookup a state.containsVisible)

calleeContainsVisible :: ExplanationState -> Tr.AppTrace Tr.TraceRef -> Boolean
calleeContainsVisible state = case _ of
    Tr.Closure _ _ bodyRef -> containsVisible state bodyRef
    _ -> false

isProducerBoundary :: forall v. Tr.Trace v Tr.TraceRef -> Boolean
isProducerBoundary = case _ of
    Tr.ExprTrace (Tr.App _) -> true
    Tr.ExprTrace (Tr.CondTrue _ _ _) -> true
    Tr.ExprTrace (Tr.CondFalse _ _ _) -> true
    Tr.AppTrace _ -> true
    _ -> false

isProducerVertex :: forall f s. DepGraph f s -> Vertex -> Boolean
isProducerVertex g a = case Map.lookup a g.traces of
   Just trace -> isProducerBoundary trace
   Nothing -> false

findProducerUntil
   :: forall f s
    . DepGraph f s
   -> (Position -> Boolean)
   -> Position
   -> Position
findProducerUntil g stop position@(a × path)
   | stop position = position
   | otherwise =
        let
           _ × (θ × _) = get a g.edges
        in case restructuringAtPath path θ of
            Reuse _ source -> findProducerUntil g stop source
            NoReuse _ -> position
            Tupling _ _ -> position

isProducerPosition :: forall f s. DepGraph f s -> Position -> Boolean
isProducerPosition g (a × path) = List.null path && isProducerVertex g a

isVisibleRoot :: Set Vertex -> Position -> Boolean
isVisibleRoot visible (a × path) = List.null path && Set.member a visible

--follows reuses until it reaches a producer boundary, or stops at NoReuse or Tupling
findProducer :: forall f s. DepGraph f s -> Position -> Position
findProducer g = findProducerUntil g (isProducerPosition g)

--CURRENTLY STMT TRACES NEVER VISIBLE
--open the root’s trace, even if the root is visible
--for each trace premise (*):
--  resolve value premises through reuses, stopping at a visible position, a producer boundary, or a restructuring that is not Reuse
--  if the resolved premise is visible, leave a hole pointing to it
--  otherwise, or for statements, incorporate the original premise's trace, go back to (*)
--no recorded trace = leave as hole
contractHidden
   :: forall f s
    . DepGraph f s
   -> ExplanationState
   -> TraceTerm (f Unit)
   -> TraceTerm (f Unit)
contractHidden g state = assemble
    where
    --after root exposure, going into each premise we want to stop at either
    --  a visible value, then leave Hole
    --  a producer
    stop position = isVisibleRoot state.visible position || isProducerPosition g position

    assemble (Hole ref) = case traceAt g ref of
        --open the Hole up one level and run assemble on it
        Just tr -> assemble (traceToTerm ref tr)
        Nothing -> Hole ref
    assemble (Rule ref tr) = Rule ref (premise <$> tr)

    premise term =
        let 
            original = case term of
                Hole ref -> ref
                Rule ref _ -> ref

            resolved = case original of
                Tr.ValueRef position -> Tr.ValueRef (findProducerUntil g stop position)
                Tr.StmtRef _ -> original

            boundary = case resolved of
                Tr.ValueRef position -> isVisibleRoot state.visible position
                Tr.StmtRef _ -> false
        in
            if boundary then Hole resolved --visible
            else assemble term

explainAt :: forall f s. DepGraph f s -> ExplanationState -> Position -> TraceTerm (f Unit)
explainAt g state selected =
    let
        producer × _ = findProducer g selected
        root = Tr.ValueRef (producer × Nil)
    in contractHidden g state (Hole root)

