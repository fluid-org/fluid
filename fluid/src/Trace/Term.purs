module Trace.Term where

import Prelude

import Data.Foldable (foldMap)
import Data.List (List, singleton)
import Data.Map (Map)
import Trace as Tr

--the TraceRef in Rule accomodates expansion
data TraceTerm v = Hole Tr.TraceRef | Rule Tr.TraceRef (Tr.Trace v (TraceTerm v))

type PremiseAddr = List Int

type TraceView v =
   { term :: TraceTerm v
   , detached :: Map PremiseAddr (TraceTerm v)
   }

traceToTerm :: forall v. Tr.TraceRef -> Tr.Trace v Tr.TraceRef -> TraceTerm v
traceToTerm ref tr = Rule ref (Hole <$> tr)

--depth-first in field order, ie Mul (Add (Hole a) (Hole b)) (Hole c) yields [a,b,c]
holes :: forall v. TraceTerm v -> List Tr.TraceRef
holes (Hole ref) = singleton ref
holes (Rule _ tr) = foldMap holes tr
