module Pretty.Trace.Tree (TreePosition, positionChildren, valueAt, valueSummary) where

import Prelude

import Bind (dottedName)
import Data.Array as Array
import Data.Foldable (foldr)
import Data.List (List(..), (:))
import Data.List as List
import Data.String (joinWith)
import Data.String.CodePoints as String
import Literal as Literal
import Path (Path, Step(..))
import Pretty (prettyP)
import Util (type (×), (×))
import Util.Map (get)
import Util.Set (size)
import Val (DictRep(..), Env(..), ForeignOp(..), MatrixRep(..), Val(..), child)
import Val as V

type TreePosition = { linePrefix :: String, childPrefix :: String }

positionChildren :: forall a. String -> List a -> List (TreePosition × a)
positionChildren prefix = foldr position Nil
   where
   position node Nil =
      ({ linePrefix: prefix <> "└─ ", childPrefix: prefix <> "   " } × node) : Nil
   position node siblings =
      ({ linePrefix: prefix <> "├─ ", childPrefix: prefix <> "│  " } × node) : siblings

valueAt :: Val Unit -> Path -> Val Unit
valueAt v Nil = v
valueAt (Val _ (V.Fun (V.Closure (Env bindings) _ _))) (ClosureEnv : Binding x : steps) =
   valueAt (get x bindings) steps
valueAt v (step : steps) = valueAt (child step v) steps

valueSummary :: forall a. Val a -> String
valueSummary = preview 2
   where
   preview depth (Val _ value) = abbreviate 64 case value of
      V.Lit literal -> literalSummary literal
      V.List values -> sequencePreview depth "[" "]" values
      V.Tuple values -> sequencePreview depth "(" (if Array.length values == 1 then ",)" else ")") values
      V.Obj name fields -> "<" <> abbreviate 24 (dottedName name) <> "; " <> show (List.length fields) <> " fields>"
      V.Dictionary (DictRep entries) -> "<dict; " <> show (size entries) <> " entries>"
      V.Matrix (MatrixRep (_ × height × width)) -> "<matrix " <> dimension height <> "x" <> dimension width <> ">"
      V.Fun (V.Closure _ _ _) -> "<closure>"
      V.Fun (V.Prim (ForeignOp (name × _))) -> "<primitive " <> abbreviate 32 name <> ">"
      V.Fun (V.Partial _ args) -> "<partial; " <> show (List.length args) <> " supplied>"
      V.Fun (V.Type _) -> "<constructor>"
      V.Opaque name -> "<opaque " <> abbreviate 32 (dottedName name) <> ">"
      V.Module name -> "<module " <> abbreviate 32 (dottedName name) <> ">"
      V.Unbound -> "<unbound>"
      V.TypeAlias _ _ -> "<type alias>"

   sequencePreview depth opening closing values = opening <> contents <> closing <> suffix
      where
      count = Array.length values
      suffix = if count > 3 || depth <= 0 then " (" <> show count <> " items)" else ""
      contents
         | count == 0 = ""
         | depth <= 0 = "…"
         | otherwise = joinWith ", "
              ( map (preview (depth - 1)) (Array.take 3 values)
                   <> if count > 3 then [ "…" ] else []
              )

   dimension (Val _ (V.Lit (Literal.Int n))) = show n
   dimension _ = "?"

literalSummary :: Literal.Literal -> String
literalSummary (Literal.Str value) = show (abbreviate 24 value)
literalSummary literal = prettyP literal

abbreviate :: Int -> String -> String
abbreviate limit value =
   if String.length prefix > limit then String.take (limit - 1) prefix <> "…" else prefix
   where
   prefix = String.take (limit + 1) value
