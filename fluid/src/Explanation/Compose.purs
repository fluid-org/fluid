module Explanation.Compose where

import Prelude hiding (compose)
import Data.Foldable (foldl)
import Data.Map as Map
import Data.Set (Set)
import Data.Set as Set
import DepGraph (Labelling)
import Path (Vertex)
import Explanation (Explanation(..), reference)
import Util (error)
import Util.Map (get)

compose :: forall v. Set Vertex -> Labelling (Explanation v) -> Labelling (Explanation v)
compose visible atomic =
    foldl (\acc a -> Map.insert a (composeAt a) acc) Map.empty visible
    where
    composeAt :: Vertex -> Explanation v
    composeAt a = case get a atomic of
        Rule ref rule -> Rule ref (premise <$> rule)
        Hole _ -> error "Expected atomic explanation"

    premise :: Explanation v -> Explanation v
    premise expl =
        let ref = reference expl
        in if Set.member ref visible then Hole ref else composeAt ref
