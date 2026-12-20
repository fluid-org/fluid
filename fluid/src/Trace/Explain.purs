module Trace.Explain where

import Prelude
import Control.Monad.Rec.Class (Step(..), tailRecM)
import Control.Monad.State (State, execState, gets, modify_)
import Data.Either (Either(..))
import Data.Foldable (foldl, or)
import Data.List (List(..))
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..), fromMaybe, maybe)
import Data.Set (Set)
import Data.Set as Set
import Data.Traversable (traverse)
import DepGraph (DepGraph, Restructuring(..), restructuringAtPath, traceAt)
import Path (Position, Vertex)
import Trace as Tr
import Trace.Term (TraceTerm(..), reference, traceToTerm)
import Util (MayFail, (×))
import Util.Map (get)

type ExplanationState =
    { visible :: Set Vertex
    , containsVisible :: Map Vertex Boolean
    , calleeBodies :: Set Vertex
    , openedCallees :: Set Vertex
    }

explanationState :: forall f s. DepGraph f s -> Set Vertex -> ExplanationState
explanationState g visible =
    { visible
    , containsVisible: computeContainsVisible g visible
    , calleeBodies: foldl collectCalleeBody Set.empty (Map.values g.traces)
    , openedCallees: Set.empty
    }
    where
    collectCalleeBody bodies = case _ of
        Tr.ExprTrace (Tr.App (Tr.Closure _ _ (Tr.StmtRef a))) -> Set.insert a bodies
        Tr.AppTrace (Tr.Closure _ _ (Tr.StmtRef a)) -> Set.insert a bodies
        _ -> bodies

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

isProducerBoundary :: forall v a. Tr.Trace v a -> Boolean
isProducerBoundary = case _ of
    Tr.ExprTrace (Tr.App _) -> true
    Tr.ExprTrace (Tr.ListComp _ _ _) -> true
    Tr.ExprTrace (Tr.DictComp _ _ _ _) -> true
    Tr.ExprTrace (Tr.CondTrue _ _ _) -> true
    Tr.ExprTrace (Tr.CondFalse _ _ _) -> true
    Tr.AppTrace _ -> true
    _ -> false

--initial inspection preserves lookup operations as well as producer boundaries
isExplanationRoot :: forall f s. DepGraph f s -> Position -> Boolean
isExplanationRoot g (a × Nil) = case Map.lookup a g.traces of
    Just (Tr.ExprTrace (Tr.Subscript _ _)) -> true
    Just (Tr.ExprTrace (Tr.Attribute _ _)) -> true
    Just trace -> isProducerBoundary trace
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
    Set.member a visible || maybe false isProducerBoundary (Map.lookup a g.traces)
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
   -> TraceTerm (f Unit)
   -> TraceTerm (f Unit)
contractHidden g state = assemble
    where
    assemble (Hole ref) = case traceAt g ref of
        Just tr -> assemble (traceToTerm ref tr)
        Nothing -> Hole ref
    assemble (Rule ref tr) = Rule ref (premise <$> tr)

    premise term =
        let 
            original = reference term
            resolved = case original of
                Tr.ValueRef position ->
                    Tr.ValueRef (resolveReusesUntil g (isPremiseBoundary g state.visible) position)
                Tr.StmtRef _ -> original

            visible = case resolved of
                Tr.ValueRef position -> isVisibleRoot state.visible position
                Tr.StmtRef _ -> false
        in
            if visible then Hole resolved
            else assemble term

explainAt :: forall f s. DepGraph f s -> ExplanationState -> Position -> TraceTerm (f Unit)
explainAt g state selected =
    let root = resolveReusesUntil g (isExplanationRoot g) selected
    in contractHidden g state (Hole (Tr.ValueRef root))


expandVertex :: forall f s. DepGraph f s -> ExplanationState -> Vertex -> MayFail ExplanationState
expandVertex = setVertexVisibility true

contractVertex :: forall f s. DepGraph f s -> ExplanationState -> Vertex -> MayFail ExplanationState
contractVertex = setVertexVisibility false

setVertexVisibility :: forall f s. Boolean -> DepGraph f s -> ExplanationState -> Vertex -> MayFail ExplanationState
setVertexVisibility makeVisible g state a = case Map.member a g.vals, Map.member a g.traces of
    false, false -> Left ("No vertex #" <> show a)
    false, true -> Left ("Vertex #" <> show a <> " has no value")
    true, false -> Left ("Vertex #" <> show a <> " has no trace")
    true, true ->
        if Set.member a state.visible == makeVisible then Right state
        else
            let visible = (if makeVisible then Set.insert else Set.delete) a state.visible
            in Right (state { visible = visible, containsVisible = computeContainsVisible g visible })


expandCalleeBody :: forall f s. DepGraph f s -> ExplanationState -> Vertex -> MayFail ExplanationState
expandCalleeBody = setCalleeBodyOpen true

contractCalleeBody :: forall f s. DepGraph f s -> ExplanationState -> Vertex -> MayFail ExplanationState
contractCalleeBody = setCalleeBodyOpen false

setCalleeBodyOpen :: forall f s. Boolean -> DepGraph f s -> ExplanationState -> Vertex -> MayFail ExplanationState
setCalleeBodyOpen open g state a = case Map.lookup a g.traces of
    Just (Tr.StmtTrace _) ->
        if Set.member a state.calleeBodies then
        let change = if open then Set.insert else Set.delete
        in Right (state { openedCallees = change a state.openedCallees })
        else Left ("Vertex #" <> show a <> " is not a callee body root")
    Just _ -> Left ("Vertex #" <> show a <> " has no statement trace")
    Nothing ->
        if Map.member a g.vals then Left ("Vertex #" <> show a <> " has no statement trace")
        else Left ("No vertex #" <> show a)