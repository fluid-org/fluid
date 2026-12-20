module Trace.Select (parseValuePath, selectPosition, selectValuePath) where

import Prelude

import Data.Array as Array
import Data.Bifunctor (lmap)
import Data.Either (Either(..))
import Data.Foldable (any)
import Data.List (List(..), (:))
import Data.Map as Map
import Data.Maybe (Maybe(..))
import Data.Tuple (fst)
import DepGraph (DepGraph, paths, positions)
import Eval (Eval, documentedAs)
import Literal (Literal(..))
import Parse (parseProgram)
import Path (Path, Position, Step(..), Vertex(..))
import SExpr as S
import Util (MayFail, (×))
import Val (Val)

--turns string Path into Fluid internal Path
--reuse Fluid's surface parser but accept only navigation with literal indices
parseValuePath :: String -> MayFail Path
parseValuePath selection = do
    parsed <- lmap ("Invalid --at path: " <> _) (parseProgram ("selected" <> selection <> "\n"))
    case parsed of
        S.ExprStmt expr × Nil -> navigate expr
        _ -> Left "--at must be a value path, not a program"
    where
    navigate (S.Var "selected") = Right Nil
    navigate (S.Attribute parent field) = (_ <> pure (Field field)) <$> navigate parent
    navigate (S.Subscript parent index) = do
        prefix <- navigate parent
        step <- indexStep index
        pure (prefix <> pure step)
    navigate _ = Left "--at supports [index], [row,column], [\"key\"] and .field only"

    indexStep (S.Lit (Int i)) | i >= 0 = Right (Element i)
    indexStep (S.Lit (Str key)) = Right (DictVal key)
    indexStep (S.Tuple (S.Lit (Int i) : S.Lit (Int j) : Nil)) | i >= 0 && j >= 0 =
        Right (MatrixElement i j)
    indexStep _ = Left "--at indices must be non-negative integer literals or string keys"

selectValuePath :: forall s. DepGraph Val s -> Vertex -> String -> MayFail Position
selectValuePath g selected selection = do
    path <- parseValuePath selection
    case Map.lookup selected g.vals of
        Just value | any (fst >>> (_ == path)) (positions (paths value)) -> Right (selected × path)
        _ -> Left ("Value path does not exist: " <> selection)

--resolve user-facing selection flags to the execution's vertex and path
--duplicate documentation labels require an explicit zero-based occurrence index
selectPosition :: Eval -> Maybe Vertex -> Maybe String -> Maybe Int -> String -> MayFail Position
selectPosition ev vertex document occurrence selection = do
    selected <- selectVertex
    selectValuePath ev.g selected selection
    where
    selectVertex :: MayFail Vertex
    selectVertex = case vertex, document, occurrence of
        Just _, Just _, _ -> Left "--vertex cannot be used with --doc"
        _, Nothing, Just _ -> Left "--occurrence requires --doc"
        Just v@(Vertex id), Nothing, Nothing
            | id < 0 -> Left "--vertex must be non-negative"
            | Map.member v ev.g.vals -> Right v
            | Map.member v ev.g.traces -> Left ("Vertex #" <> show id <> " has no value")
            | otherwise -> Left ("No vertex #" <> show id)
        Nothing, Nothing, Nothing -> Right ev.out
        Nothing, Just name, requested ->
            let matches = documentedAs ev.g name
            in case requested of
                Just i | i < 0 -> Left "--occurrence must be non-negative"
                Just i -> case Array.index matches i of
                    Just matching -> Right matching
                    Nothing -> Left ("No occurrence " <> show i <> " for documented value " <> show name)
                Nothing -> case matches of
                    [] -> Left ("No documented value named " <> show name)
                    [ matching ] -> Right matching
                    _ -> Left ("Documented value " <> show name <> " has " <> show (Array.length matches) <>
                        " occurrences; select one with --occurrence (zero-based)")
