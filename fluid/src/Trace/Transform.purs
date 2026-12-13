module Trace.Transform where

import Prelude

import Data.List (List(..), (:))
import Data.List as List
import Data.Map as Map
import Data.Maybe (Maybe(..))
import DepGraph (DepGraph, traceAt)
import Trace as Tr
import Trace.Term (TraceView, PremiseAddr, TraceTerm(..), traceToTerm)
import Util (type (×), error, (×))
import Util.Traversable (replaceAt)

contractAt :: forall f s. DepGraph f s -> TraceView (f Unit) -> PremiseAddr -> TraceView (f Unit)
contractAt g expl addr = expl
   --remove saved subtree on contraction because it is now back inside term
   { term = contract expl.term addr
   , detached = Map.delete addr expl.detached
   }
   where
   contract :: TraceTerm (f Unit) -> PremiseAddr -> TraceTerm (f Unit)
   contract (Rule ref tr) (idx : rest)
      | idx < 0 = error "contractAt: negative premise index"
      | otherwise = case List.index (Tr.premises tr) idx of
         Nothing -> error "contractAt: premise index out of range"
         Just selected -> Rule ref (replaceAt idx (contract selected rest) tr)
   contract (Hole ref) Nil = case Map.lookup addr expl.detached of
      --if Hole has been previous contracted, preserve its contraction state
      Just saved@(Rule savedRef _) ->
         if savedRef == ref then saved
         else error "contractAt: detached region does not match selected reference"
      Just _ -> error "contractAt: invalid detached region"
      --otherwise just do the immediate-level contraction
      Nothing -> case traceAt g ref of
         Just tr -> traceToTerm ref tr
         Nothing -> error "contractAt: selected premise has no trace"
   contract (Rule _ _) Nil = error "contractAt: term at selected address is already contracted"
   contract (Hole _) (_ : _) = error "contractAt: cannot descend into Hole"

expandAt :: forall v. TraceView v -> PremiseAddr -> TraceView v
expandAt expl addr =
   let rewritten × detached = expand expl.term addr
   in
      expl
         { term = rewritten
         , detached = Map.insert addr detached expl.detached
         }
   where
   expand :: TraceTerm v -> PremiseAddr -> TraceTerm v × TraceTerm v
   expand (Rule ref tr) (idx : rest)
      | idx < 0 = error "expandAt: negative premise index"
      | otherwise =
         case List.index (Tr.premises tr) idx of
            Nothing -> error "expandAt: premise index out of range"
            Just selected ->
               let rewritten × detached = expand selected rest
               in Rule ref (replaceAt idx rewritten tr) × detached
   expand term@(Rule ref _) Nil = Hole ref × term
   expand (Hole _) Nil = error "expandAt: vertex at selected address is already expanded"
   expand (Hole _) (_ : _) = error "expandAt: cannot descend through Hole"


contractUndocumented :: forall f s. DepGraph f s -> TraceTerm (f Unit) -> TraceTerm (f Unit)
contractUndocumented g = assemble
   where
   assemble (Hole ref) = case traceAt g ref of
      Just tr -> assemble (traceToTerm ref tr)
      Nothing -> Hole ref
   assemble (Rule ref tr) = Rule ref (premise <$> tr)

   premise term =
      let ref = case term of 
            Hole r -> r
            Rule r _ -> r
      in if documented ref then Hole ref else contractUndocumented g term

   documented (Tr.ValueRef (a × Nil)) = Map.member a g.docs
   documented _ = false