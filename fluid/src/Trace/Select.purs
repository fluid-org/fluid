module Trace.Select (parseValuePath, selectPosition) where

import Prelude

import Data.Array as Array
import Data.Bifunctor (lmap)
import Data.Either (Either(..))
import Data.Foldable (any)
import Data.List (List(..), (:))
import Data.Map as Map
import Data.Maybe (Maybe(..))
import Data.Tuple (fst)
import DepGraph (paths, positions)
import Eval (Eval, documentedAs)
import Literal (Literal(..))
import Parse (parseProgram)
import Path (Path, Position, Step(..), Vertex)
import SExpr as S
import Util (MayFail, (×))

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

--resolve user-facing selection flags to the execution's vertex and path
--duplicate documentation labels require an explicit zero-based occurrence index
selectPosition :: Eval -> Maybe String -> Maybe Int -> String -> MayFail Position
selectPosition ev document occurrence selection = do
    vertex <- selectVertex
    path <- parseValuePath selection
    case Map.lookup vertex ev.g.vals of
        Just value | any (fst >>> (_ == path)) (positions (paths value)) -> Right (vertex × path)
        _ -> Left ("Value path does not exist: " <> selection)
    where
    selectVertex :: MayFail Vertex
    selectVertex = case document, occurrence of
        Nothing, Nothing -> Right ev.out
        Nothing, Just _ -> Left "--occurrence requires --doc"
        Just name, requested ->
            let matches = documentedAs ev.g name
            in case requested of
                Just i | i < 0 -> Left "--occurrence must be non-negative"
                Just i -> case Array.index matches i of
                    Just vertex -> Right vertex
                    Nothing -> Left ("No occurrence " <> show i <> " for documented value " <> show name)
                Nothing -> case matches of
                    [] -> Left ("No documented value named " <> show name)
                    [ vertex ] -> Right vertex
                    _ -> Left ("Documented value " <> show name <> " has " <> show (Array.length matches) <>
                        " occurrences; select one with --occurrence (zero-based)")
