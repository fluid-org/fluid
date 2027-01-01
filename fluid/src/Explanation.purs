module Explanation where

import Prelude

import Data.Foldable (foldMap)
import Data.List (List, singleton)
import Explanation.Rule as R
import Path (Vertex)

data Explanation v = Hole Vertex | Rule Vertex (R.ExplanationF v (Explanation v))

reference :: forall v. Explanation v -> Vertex
reference (Hole ref) = ref
reference (Rule ref _) = ref

-- Construct one rule, leaving a hole at each premise.
atomicExplanation :: forall v. Vertex -> R.ExplanationF v Vertex -> Explanation v
atomicExplanation ref rule = Rule ref (Hole <$> rule)

--depth-first in field order, ie Mul (Add (Hole a) (Hole b)) (Hole c) yields [a,b,c]
holes :: forall v. Explanation v -> List Vertex
holes (Hole ref) = singleton ref
holes (Rule _ rule) = foldMap holes rule
