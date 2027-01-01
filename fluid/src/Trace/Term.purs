module Trace.Term where

import Prelude

import Data.Foldable (foldMap)
import Data.List (List, singleton)
import Trace as Tr

--the TraceRef in Rule accomodates expansion
data Explanation v = Hole Tr.TraceRef | Rule Tr.TraceRef (Tr.ExplanationF v (Explanation v))

reference :: forall v. Explanation v -> Tr.TraceRef
reference (Hole ref) = ref
reference (Rule ref _) = ref

--construct one rule, leaving a hole at each premise
atomicExplanation :: forall v. Tr.TraceRef -> Tr.ExplanationF v Tr.TraceRef -> Explanation v
atomicExplanation ref tr = Rule ref (Hole <$> tr)

--depth-first in field order, ie Mul (Add (Hole a) (Hole b)) (Hole c) yields [a,b,c]
holes :: forall v. Explanation v -> List Tr.TraceRef
holes (Hole ref) = singleton ref
holes (Rule _ tr) = foldMap holes tr
