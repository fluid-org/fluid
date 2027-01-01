module Explanation where

import Prelude

import Data.Foldable (foldMap)
import Data.List (List, singleton)
import Explanation.Rule as R

--the TraceRef in Rule accomodates expansion
data Explanation v = Hole R.TraceRef | Rule R.TraceRef (R.ExplanationF v (Explanation v))

reference :: forall v. Explanation v -> R.TraceRef
reference (Hole ref) = ref
reference (Rule ref _) = ref

-- Construct one rule, leaving a hole at each premise.
atomicExplanation :: forall v. R.TraceRef -> R.ExplanationF v R.TraceRef -> Explanation v
atomicExplanation ref rule = Rule ref (Hole <$> rule)

--depth-first in field order, ie Mul (Add (Hole a) (Hole b)) (Hole c) yields [a,b,c]
holes :: forall v. Explanation v -> List R.TraceRef
holes (Hole ref) = singleton ref
holes (Rule _ rule) = foldMap holes rule
