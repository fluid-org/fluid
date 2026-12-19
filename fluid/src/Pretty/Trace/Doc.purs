module Pretty.Trace.Doc (Doc(..), text, render) where

import Prelude
import Control.Apply (lift2)
import Data.Array as Array
import Data.Foldable (class Foldable, intercalate)
import Data.List (List(..), (:))
import Data.List as List
import Data.Maybe (Maybe(..), isNothing)
import Data.String (Pattern(..), Replacement(..), contains, joinWith, replaceAll)
import Data.String.CodePoints as String
import Data.Traversable (class Traversable)
import Pretty.Doc (config, spaces)
import Trace (TraceRef)
import Util (type (×), (×))

data Doc hole
    = Empty
    | Text String
    | Premise hole
    | Append (Doc hole) (Doc hole)
    | Join String (Array (Doc hole))
    | Body (Doc hole)
    | CalleeBody (Doc hole)
    | Matrix (Array (Doc hole))
    | Region TraceRef (Doc hole)

derive instance Functor Doc
derive instance Foldable Doc
derive instance Traversable Doc

instance Semigroup (Doc hole) where
    append = Append

instance Monoid (Doc hole) where
    mempty = Empty

text :: forall hole. String -> Doc hole
text = Text

-- A line width is needed only for fragments that fit on a single line.
newtype Layout = Layout { width :: Maybe Int, output :: Output }

-- Keep trace references through layout so the output stage can style them.
data Output
    = Characters String
    | Beside Output Output
    | Indent Output
    | Tagged TraceRef Output

instance Semigroup Layout where
    append (Layout left) (Layout right) = Layout
        { width: lift2 (+) left.width right.width, output: Beside left.output right.output }

instance Monoid Layout where
    mempty = characters ""

render :: forall hole. (hole -> String) -> Doc hole -> String
render label doc = case layout doc of
    Layout laidOut -> write laidOut.output
    where
    layout = case _ of
        Empty -> mempty
        Text value -> characters value
        Premise target -> characters (label target)
        Append first second -> layout first <> layout second
        Join separator parts -> intercalate (characters separator) (layout <$> parts)
        Body body -> block (layout body)
        CalleeBody body ->
            let laidOut@(Layout { width }) = layout body
            in if isNothing width then block laidOut else characters " " <> laidOut
        Matrix cells ->
            let
                laidOut = layout <$> cells
                compact@(Layout { width }) = characters "[| " <> intercalate (characters ", ") laidOut <> characters " |]"
            in case width of
                Just columns | columns <= 88 -> compact
                _ -> characters "[|" <> block (intercalate (characters ",\n") laidOut) <> characters "\n|]"
        Region ref body ->
            let Layout laidOut = layout body
            in Layout (laidOut { output = Tagged ref laidOut.output })

characters :: String -> Layout
characters value = Layout
    { width: if contains (Pattern "\n") value then Nothing else Just (String.length value)
    , output: Characters value
    }

block :: Layout -> Layout
block (Layout body) = Layout { width: Nothing, output: Indent (Beside (Characters "\n") body.output) }

write :: Output -> String
write output = joinWith "" (Array.fromFoldable (List.reverse (collect ((0 × output) : Nil) Nil)))
    where
    collect :: List (Int × Output) -> List String -> List String
    collect Nil chunks = chunks
    collect ((indent × part) : rest) chunks = case part of
        Characters value ->
            let indented = if indent == 0 then value else replaceAll (Pattern "\n") (Replacement ("\n" <> spaces indent)) value
            in collect rest (indented : chunks)
        Beside first second -> collect ((indent × first) : (indent × second) : rest) chunks
        Indent body -> collect (((indent + config.indentation) × body) : rest) chunks
        Tagged _ body -> collect ((indent × body) : rest) chunks
