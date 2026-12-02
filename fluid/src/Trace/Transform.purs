module Trace.Transform where

import Prelude

import Data.List (List(..), (:))
import Data.List as List
import Data.Maybe (Maybe(..))
import DepGraph (DepGraph, traceAt)
import Trace as Tr
import Trace.Term (PremiseAddr, TraceTerm(..), traceToTerm)
import Util (type (×), error, (×))
import Util.Traversable (replaceAt)

contractAt :: forall f s. DepGraph f s -> TraceTerm (f Unit) -> PremiseAddr -> TraceTerm (f Unit)
--contractAt g term addr
contractAt g (Rule ref tr) (idx : rest)
   | idx < 0 = error "contractAt: negative premise index"
   | otherwise = case List.index (Tr.premises tr) idx of
      Nothing -> error "contractAt: premise index out of range"
      Just selected -> Rule ref (replaceAt idx (contractAt g selected rest) tr)
contractAt g (Hole ref) Nil = case traceAt g ref of
   Just tr -> traceToTerm ref tr
   Nothing -> error "contractAt: selected premise has no trace"
contractAt _ (Rule _ _) Nil = error "contractAt: vertex at selected address is already contracted"
contractAt _ (Hole _) (_ : _) = error "contractAt: cannot descend into Hole"

expandAt :: forall v. TraceTerm v -> PremiseAddr -> TraceTerm v × TraceTerm v
expandAt (Rule ref tr) (idx : rest)
   | idx < 0 = error "expandAt: negative premise index"
   | otherwise =
         case List.index (Tr.premises tr) idx of
            Nothing -> error "expandAt: premise index out of range"
            Just selected ->
               let rewritten × detached = expandAt selected rest
               in Rule ref (replaceAt idx rewritten tr) × detached
expandAt term@(Rule ref _) Nil = Hole ref × term
expandAt (Hole _) Nil = error "expandAt: vertex at selected address is already expanded"
expandAt (Hole _) (_ : _) = error "expandAt: cannot descend through Hole"
