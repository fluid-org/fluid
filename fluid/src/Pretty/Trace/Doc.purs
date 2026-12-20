module Pretty.Trace.Doc (Doc(..), ReferenceStyle(..), RegionKind(..), dimReference, text, render) where

import Prelude
import Control.Apply (lift2)
import Data.Array as Array
import Data.Foldable (class Foldable, foldl, intercalate)
import Data.List (List(..), (:))
import Data.List as List
import Data.Maybe (Maybe(..), fromMaybe, isNothing)
import Data.String (Pattern(..), Replacement(..), contains, joinWith, replaceAll, split)
import Data.String.CodePoints as String
import Data.Traversable (class Traversable)
import Pretty.Doc (config, spaces)
import Pretty.Trace.Tree (refName)
import Trace (TraceRef)

data Doc hole
    = Empty
    | Text String
    | Premise hole
    | Append (Doc hole) (Doc hole)
    | Join String (Array (Doc hole))
    | Grouping (Doc hole)
    | Infix (Doc hole) String (Doc hole)
    | Body (Doc hole)
    | CalleeBody (Doc hole)
    | Delimited String String (Array (Doc hole))
    | Matrix (Array (Array (Doc hole)))
    | Region RegionKind TraceRef (Doc hole)

data RegionKind = Operation | Suffix | Unmarked

data ReferenceStyle = ReusedRefs | PlainRefs | ColouredRefs

derive instance Eq ReferenceStyle

dimReference :: ReferenceStyle -> String -> String
dimReference ColouredRefs value = "\x1b[2m" <> value <> "\x1b[22m"
dimReference _ value = value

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
newtype Layout = Layout { width :: Maybe Int, lastWidth :: Int, output :: Output }

-- Keep trace references through layout so the output stage can style them.
data Output
    = Characters String
    | Beside Output Output
    | Indent Output
    | Bracketed TraceRef Output
    | ReferenceSuffix TraceRef Output

instance Semigroup Layout where
    append (Layout left) (Layout right) = Layout
        { width: lift2 (+) left.width right.width
        , lastWidth: fromMaybe right.lastWidth ((left.lastWidth + _) <$> right.width)
        , output: Beside left.output right.output
        }

instance Monoid Layout where
    mempty = characters ""

render :: forall hole. ReferenceStyle -> Int -> (hole -> String) -> Doc hole -> String
render style columns label doc = case layout columns columns doc of
    Layout laidOut -> write style laidOut.output
    where
    layout width available = case _ of
        Empty -> mempty
        Text value -> characters value
        Premise target -> characters (label target)
        Append first second ->
            let left = layout width available first
            in left <> layout width (remaining width available left) second
        Join separator parts -> case Array.uncons parts of
            Nothing -> mempty
            Just { head, tail } -> foldl
                (\prefix part ->
                    let before = prefix <> characters separator
                    in before <> layout width (remaining width available before) part)
                (layout width available head) tail
        Grouping body -> parentheses (finishGrouping (layout width (available - 2) body))
        Infix left operator right ->
            let
                lhs@(Layout result) = layout width available left
                separator = characters (operator <> " ")
                inner = width - config.indentation
            in case result.width of
                Nothing -> lhs <> block (separator <> layout inner (remaining inner inner separator) right)
                Just _ ->
                    let prefix = lhs <> characters " " <> separator
                    in prefix <> layout width (remaining width available prefix) right
        Body body -> block (layout (width - config.indentation) (width - config.indentation) body)
        CalleeBody body ->
            let
                inner = width - config.indentation
                laidOut@(Layout result) = layout inner (min inner (available - 1)) body
            in if isNothing result.width then block laidOut else characters " " <> laidOut
        Delimited open close elements
            | Array.null elements -> characters (open <> close)
            | otherwise ->
                let
                    inner = width - config.indentation
                    laidOut = layout inner (inner - 1) <$> elements
                in delimited available open close "" laidOut \_ ->
                    intercalate (characters ",\n") laidOut
        Matrix rows ->
            let
                inner = width - config.indentation
                laidOut = map (map (layout inner inner)) rows
            in delimited available "[|" "|]" " " (Array.concat laidOut) \_ -> matrixLines inner laidOut
        Region kind ref body -> case style, kind, body of
            ReusedRefs, _, _ -> layout width available body
            _, Unmarked, _ -> layout width available body
            _, Operation, Grouping grouped ->
                parentheses (annotate ref 2 (Bracketed ref)
                    (finishGrouping (layout width (available - String.length (refName ref) - 4) grouped)))
            _, Operation, _ ->
                annotate ref 2 (Bracketed ref) (layout width (available - String.length (refName ref) - 2) body)
            _, Suffix, _ ->
                annotate ref 0 (ReferenceSuffix ref) (layout width (available - String.length (refName ref)) body)

    annotate ref delimiters wrap (Layout laidOut) =
        let idWidth = String.length (refName ref)
        in Layout
            { width: (\used -> used + idWidth + delimiters) <$> laidOut.width
            , lastWidth: laidOut.lastWidth + idWidth + if isNothing laidOut.width then div delimiters 2 else delimiters
            , output: wrap laidOut.output
            }

    remaining width available (Layout result) =
        fromMaybe (width - result.lastWidth) ((available - _) <$> result.width)

delimited :: Int -> String -> String -> String -> Array Layout -> (Unit -> Layout) -> Layout
delimited available open close padding elements expanded =
    let
        compact@(Layout result) =
            characters (open <> padding) <> intercalate (characters ", ") elements <> characters (padding <> close)
    in case result.width of
        Just used | used <= available -> compact
        _ -> characters open <> block (expanded unit) <> characters ("\n" <> close)

matrixLines :: Int -> Array (Array Layout) -> Layout
matrixLines available rows =
    intercalate (characters "\n") (Array.concat (Array.mapWithIndex packRow rows))
    where
    columnCount = foldl (\count row -> max count (Array.length row)) 0 rows
    columnWidths = Array.mapWithIndex
        (\index _ -> foldl (\widest row -> max widest (maybeWidth (Array.index row index))) 0 rows)
        (Array.replicate columnCount unit)

    maybeWidth = case _ of
        Just (Layout cell) -> fromMaybe 0 cell.width
        Nothing -> 0

    packRow rowIndex row =
        let
            cells = Array.mapWithIndex (\index cell@(Layout result) ->
                { cell: if rowIndex == Array.length rows - 1 && index == Array.length row - 1 then cell else cell <> characters ","
                , padding: fromMaybe 0 (columnWidths Array.!! index) - fromMaybe 0 result.width
                }) row
            packed = foldl place { line: Nothing, lines: Nil, padding: 0 } cells
        in Array.fromFoldable (List.reverse (finish packed))

    finish { line: Nothing, lines } = lines
    finish { line: Just line, lines } = line : lines

    place packed { cell, padding } = case packed.line of
        Just line ->
            let joined@(Layout result) = line <> characters (spaces (packed.padding + 1)) <> cell
            in case result.width of
                Just used | used <= available -> packed { line = Just joined, padding = padding }
                _ -> { line: Just cell, lines: finish packed, padding }
        Nothing -> packed { line = Just cell, padding = padding }

characters :: String -> Layout
characters value = Layout
    { width: if multiline then Nothing else Just lastWidth
    , lastWidth
    , output: Characters value
    }
    where
    multiline = contains (Pattern "\n") value
    lastWidth = String.length (if multiline then fromMaybe "" (Array.last (split (Pattern "\n") value)) else value)

parentheses :: Layout -> Layout
parentheses body = characters "(" <> body <> characters ")"

finishGrouping :: Layout -> Layout
finishGrouping body@(Layout result) =
    if isNothing result.width then body <> characters "\n" else body

block :: Layout -> Layout
block (Layout body) = Layout
    { width: Nothing
    , lastWidth: config.indentation + body.lastWidth
    , output: Indent (Beside (Characters "\n") body.output)
    }

type WriteFrame = { indent :: Int, depth :: Int, output :: Output }

write :: ReferenceStyle -> Output -> String
write style output = joinWith "" (Array.fromFoldable (List.reverse (collect initial Nil)))
    where
    initial = { indent: 0, depth: 0, output } : Nil

    collect :: List WriteFrame -> List String -> List String
    collect Nil chunks = chunks
    collect (frame@{ indent, depth, output: part } : rest) chunks = case part of
        Characters value ->
            let indented = if indent == 0 then value else replaceAll (Pattern "\n") (Replacement ("\n" <> spaces indent)) value
            in collect rest (indented : chunks)
        Beside first second -> collect ((frame { output = first }) : (frame { output = second }) : rest) chunks
        Indent body -> collect ((frame { indent = indent + config.indentation, output = body }) : rest) chunks
        Bracketed ref body ->
            let id = refName ref
            in collect ((frame { depth = depth + 1, output = body }) :
                (frame { output = Characters (bracket depth ("⟧" <> id)) }) : rest)
                (bracket depth "⟦" : chunks)
        ReferenceSuffix ref body ->
            collect ((frame { output = body }) :
                (frame { output = Characters (dimReference style (refName ref)) }) : rest) chunks

    bracket depth marker = case style of
        ColouredRefs ->
            let code = case depth `mod` 3 of
                    0 -> "36"
                    1 -> "35"
                    _ -> "33"
            in "\x1b[" <> code <> "m" <> dimReference style marker <> "\x1b[39m"
        _ -> marker
