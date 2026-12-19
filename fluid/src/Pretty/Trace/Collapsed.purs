module Pretty.Trace.Collapsed (renderCollapsed, renderExplanationTree) where

import Prelude
import Bind (dottedName)
import Data.Array as Array
import Data.Enum (fromEnum, toEnum)
import Data.Foldable (class Foldable, foldl, intercalate)
import Data.FunctorWithIndex (mapWithIndex)
import Data.List (List(..), (:))
import Data.List as List
import Data.Map as Map
import Data.Maybe (Maybe(..), fromMaybe, maybe)
import Data.Set as Set
import Data.String (Pattern(..), Replacement(..), contains, joinWith, replaceAll)
import Data.String.CodeUnits as CodeUnits
import Data.String.CodePoints as String
import DepGraph (DepGraph)
import Dict as Dict
import Expr as E
import Literal (Literal(..))
import Operator (Operator(..), assoc, binopSymbol, prec, unopSymbol)
import Parsing.Expr (Assoc(..))
import Path (Position)
import Pretty (prettyP)
import Pretty.Trace.Tree (positionChildren, valueAt, valueSummary)
import Trace as Tr
import Trace.Explain (ExplanationState, containsVisible, contractHidden, isVisibleRoot)
import Trace.Term (TraceTerm(..), reference)
import Util ((×))
import Util.Pair (Pair(..))
import Val (Val(..))
import Val as V

renderCollapsed :: forall v. ExplanationState -> TraceTerm v -> String
renderCollapsed state = plainText <<< renderUsing false (\_ -> text) (\_ -> text "·") state

resultSummary :: forall s. DepGraph Val s -> Position -> Maybe String
resultSummary g (a × path) = valueSummary <<< flip valueAt path <$> Map.lookup a g.vals

renderExplanationTree :: forall s. DepGraph Val s -> ExplanationState -> Position -> TraceTerm (Val Unit) -> String
renderExplanationTree g state selected term = joinWith "\n" (Array.fromFoldable (List.reverse lines))
    where
    lines =
        let root × children = renderNode term
        in render (Set.singleton (reference term)) (positionChildren "" children) (withResult root (resultSummary g selected) : Nil)

    render seen pending output = case pending of
        Nil -> output
        (position × { target: p@(a × _), marker, earlier }) : rest ->
            let branch = position.linePrefix <> marker
            in case earlier of
                Just first -> render seen rest ((branch <> "↩ " <> first) : output)
                Nothing ->
                    let
                        ref = Tr.ValueRef p
                        result = resultSummary g p
                    in if Set.member ref seen then
                        let line = withResult (branch <> "↩" <> maybe "" (" " <> _) (label a)) result
                        in render seen rest (line : output)
                    else
                        let
                            expression × holes = renderNode (contractHidden g state (Hole ref))
                            rendered = withResult expression result
                            line = case label a of
                                Just name | isMultiline expression ->
                                    branch <> name <> "\n" <> position.childPrefix <> indentLines position.childPrefix rendered
                                name ->
                                    let
                                        heading = maybe "" (_ <> "  ") name
                                        continuation = position.childPrefix <> joinWith "" (Array.replicate (String.length marker) " ")
                                    in branch <> heading <> indentLines continuation rendered
                        in render (Set.insert ref seen) (positionChildren position.childPrefix holes <> rest) (line : output)

    -- Number only the holes that the renderer actually displayed, in first-use order.
    renderNode node =
        let Rendered rendered = renderUsing true (annotateBinding g) renderHole state node
        in case rendered.holes of
            _ : _ : _ ->
                let
                    numbered = mapWithIndex (\i target -> target × subscript (i + 1)) rendered.holes
                    { children } = foldl addChild { first: Map.empty, children: Nil } numbered
                in rendered.numbered 1 × List.reverse children
            _ -> rendered.plain × (rendered.holes <#> \target -> { target, marker: "", earlier: Nothing })

    addChild { first, children } (target × number) =
        let earlier = Map.lookup target first
        in
            { first: maybe (Map.insert target number first) (const first) earlier
            , children: { target, marker: number <> " ", earlier } : children
            }

    withResult expression = case _ of
        Just result -> expression <> (if isMultiline expression then "\n" else " ") <> "⇓ " <> result
        Nothing -> expression

    renderHole (Tr.ValueRef p@(a × _))
        | isVisibleRoot state.visible p && Map.member a g.traces =
            Rendered { plain: "·", numbered: ("·" <> _) <<< subscript, holes: p : Nil, count: 1 }
    renderHole ref = annotateBinding g ref "·"

    label a = case Map.lookup a g.docs >>= flip Map.lookup g.vals of
        Just (Val _ (V.Lit (Str name))) ->
            Just (replaceAll (Pattern "\n") (Replacement "\\n") (replaceAll (Pattern "\r") (Replacement "\\r") name))
        _ -> Nothing

subscript :: Int -> String
subscript = CodeUnits.fromCharArray <<< map digit <<< CodeUnits.toCharArray <<< show
    where
    digit ch = fromMaybe ch (toEnum (fromEnum '₀' + fromEnum ch - fromEnum '0'))

-- Annotate recorded reads, not names looked up in a final environment
annotateBinding :: forall s. DepGraph Val s -> Tr.TraceRef -> String -> Rendered
annotateBinding g (Tr.ValueRef (a × Nil)) name = text case Map.lookup a g.vals of
        Just value@(Val _ base) -> case base of
            V.Fun _ -> name
            V.Module _ -> name
            V.TypeAlias _ _ -> name
            _ -> name <> "{" <> valueSummary value <> "}"
        Nothing -> name
annotateBinding _ _ name = text name

-- Keep visible hole occurrences in the order in which the text is assembled.
newtype Rendered = Rendered
    { plain :: String
    , numbered :: Int -> String
    , holes :: List Position
    , count :: Int
    }

instance Semigroup Rendered where
    append (Rendered left) (Rendered right) = Rendered
        { plain: left.plain <> right.plain
        , numbered: \start -> left.numbered start <> right.numbered (start + left.count)
        , holes: left.holes <> right.holes
        , count: left.count + right.count
        }

instance Monoid Rendered where
    mempty = text ""

text :: String -> Rendered
text value = Rendered { plain: value, numbered: const value, holes: Nil, count: 0 }

plainText :: Rendered -> String
plainText (Rendered rendered) = rendered.plain

formatText :: (String -> String) -> Rendered -> Rendered
formatText format (Rendered rendered) =
    Rendered (rendered { plain = format rendered.plain, numbered = format <<< rendered.numbered })

renderUsing :: forall v. Boolean -> (Tr.TraceRef -> String -> Rendered) -> (Tr.TraceRef -> Rendered) -> ExplanationState -> TraceTerm v -> Rendered
renderUsing multiline annotate renderHole state = render 0
    where
    render :: Int -> TraceTerm v -> Rendered
    render _ (Hole ref) = renderHole ref
    render context (Rule ref trace) = case trace of
        Tr.ExprTrace expression -> expressionText ref context expression
        Tr.AppTrace application -> applicationText context application
        Tr.StmtTrace statement -> statementText statement
        Tr.QualifierTrace qualifier -> qualifierText qualifier
        Tr.ImplicitValueTrace implicitValue -> case implicitValue of
            Tr.DefinitionClosure name -> text name
            Tr.ClassValue name -> text (dottedName name)
            Tr.TypeAliasValue name -> text name
            Tr.PredefinedMember name member -> text (dottedName name <> "." <> member)
            Tr.ModuleValue name -> text (dottedName name)
            Tr.UnboundMember name member -> text (dottedName name <> "." <> member)
            Tr.MatrixIndex i _ -> text (show i)
            Tr.ExplodedSequence term -> text "explode(" <> render 0 term <> text ")"
            Tr.ReturnAlias term -> render context term

    expressionText ref context = case _ of
        Tr.Variable name -> annotate ref name
        Tr.Literal literal -> text (prettyP literal)
        Tr.ImLiteral coefficient -> text (prettyP (E.Imaginary coefficient))
        Tr.Type ty -> text (prettyP ty)
        Tr.ModMember name member -> annotate ref (dottedName name <> "." <> member)
        Tr.Binary op left right -> binary context (Binary op) (symbol op) left right
        Tr.Unary op argument ->
            let priority = precedence (Unary op)
            in parenthesise (context > priority)
                (text (unopSymbol op <> (if op == E.Not then " " else "")) <> render priority argument)
        Tr.AndShort left skipped -> shortCircuit context AndOp "and" left skipped
        Tr.AndFull left right -> binary context AndOp "and" left right
        Tr.OrShort left skipped -> shortCircuit context OrOp "or" left skipped
        Tr.OrFull left right -> binary context OrOp "or" left right
        Tr.CondTrue condition chosen skipped ->
            parenthesise (context > 5)
                (render 6 chosen <> text " if " <> render 6 condition <> text " else " <> source skipped)
        Tr.CondFalse condition skipped chosen ->
            parenthesise (context > 5)
                (source skipped <> text " if " <> render 6 condition <> text " else " <> render 5 chosen)
        Tr.ListLiteral elements -> text "[" <> comma (render 0 <$> elements) <> text "]"
        Tr.TupleLiteral elements -> tuple (render 0 <$> elements)
        Tr.DictLiteral entries ->
            text "{" <> comma (entries <#> \(Pair key value) -> render 0 key <> text ": " <> render 0 value) <> text "}"
        Tr.Lambda definition -> parenthesise (context > 5) (text ("lambda " <> prettyP definition))
        Tr.App application -> applicationText context application
        Tr.Matrix _ rows ->
            let
                cells = iteration <$> Array.concat rows
                compact = text "[| " <> comma cells <> text " |]"
            in if multiline then matrixLayout compact (text "[|" <> indentedBody (intercalate (text ",\n") cells) <> text "\n|]")
               else compact
        Tr.Subscript container index -> render 110 container <> text "[" <> indexText index <> text "]"
        Tr.ObjectConstructor name arguments -> text (dottedName name <> "(") <> comma (render 0 <$> arguments) <> text ")"
        Tr.Attribute name receiver -> render 110 receiver <> text ("." <> name)
        Tr.DocExpr body -> render context body
        -- Keep the source once; expose qualifier execution only when it
        -- contains visible values, suppressing its hidden iteration branches.
        Tr.ListComp body qualifiers execution ->
            parenthesise (context > 5)
                (text (prettyP (E.ListComp body qualifiers)) <> executionText execution)
        Tr.DictComp key value qualifiers execution ->
            parenthesise (context > 5)
                (text (prettyP (E.DictComp key value qualifiers)) <> executionText execution)

    executionText term = executionRegion " " (text " " <> _) term

    applicationText context = case _ of
        Tr.Closure function arguments body ->
            parenthesise (context > 10)
                (call function arguments <> executionRegion " " calleeBody body)
        -- Fluid desugars infix |quot| into this primitive application.
        Tr.Primitive "quot" _ (left : right : Nil) ->
            binary context (Binary E.FloorDiv) "quot" left right
        Tr.Primitive _ function arguments ->
            parenthesise (context > 10) (call function arguments)
        Tr.Partial function arguments ->
            parenthesise (context > 10) (call function arguments)
        Tr.Constructor name _ arguments ->
            parenthesise (context > 10) (text (dottedName name <> " ") <> argumentsText arguments)

    call function arguments = render 110 function <> text " " <> argumentsText arguments

    calleeBody = formatText \body ->
        if multiline && isMultiline body then indentBody body else " " <> body

    argumentsText = case _ of
        argument : Nil -> render 110 argument
        arguments -> text "(" <> comma (render 0 <$> arguments) <> text ")"

    iteration term = executionRegion "" identity term

    executionRegion spacing layout term =
        if containsVisible state (reference term) then text (spacing <> "▽") <> layout (render 0 term)
        else text (spacing <> "▷")

    indexText (Rule _ (Tr.ExprTrace (Tr.TupleLiteral indices))) = comma (render 0 <$> indices)
    indexText term = render 0 term

    binary context op operator left right =
        let
            priority = precedence op
            leftContext = case assoc op of
                AssocLeft -> priority
                _ -> priority + 1
            rightContext = case assoc op of
                AssocRight -> priority
                _ -> priority + 1
        in parenthesise (context > priority)
            (render leftContext left <> text (" " <> operator <> " ") <> render rightContext right)

    shortCircuit context op operator left skipped =
        parenthesise (context > precedence op)
            (render (precedence op + 1) left <> text (" " <> operator <> " ") <> source skipped)

    statementText = case _ of
        Tr.Return value -> text "return " <> render 0 value
        Tr.Conditional branches otherwise -> intercalate statementSeparator
            (mapWithIndex conditionalBranch branches <> maybe Nil (pure <<< elseBranch) otherwise)
        Tr.MatchTaken value pattern branch ->
            text "match " <> render 0 value <> text (" as " <> prettyP pattern <> ":") <> branchBody branch
        Tr.MatchFailed value -> text "match " <> render 0 value <> text ": <no match>"
        Tr.Declare name -> text ("declare " <> name)
        Tr.Assign pattern value -> text (prettyP pattern <> " = ") <> render 0 value
        Tr.DefRegion definitions -> text "def " <> comma (Dict.toArrayWithKey (\name _ -> text name) definitions)
        Tr.Pass -> text "pass"
        Tr.ExprStmt value -> render 0 value
        Tr.AssertPassed condition -> text "assert " <> render 0 condition
        Tr.Dataclass name -> text ("dataclass " <> dottedName name)
        Tr.TypeAlias name _ ty -> text ("type " <> name <> " = " <> prettyP ty)
        Tr.SeqFull first second -> render 0 first <> statementSeparator <> render 0 second
        Tr.SeqReturned first _ -> render 0 first

    conditionalBranch i branch = text (if i == 0 then "if " else "elif ") <> case branch of
        Tr.Taken condition body -> render 0 condition <> text ":" <> branchBody body
        Tr.NotTaken condition _ -> render 0 condition <> text ": " <> untaken
        Tr.NotReached condition _ -> text (prettyP condition <> " [not evaluated]: ") <> untaken

    elseBranch = case _ of
        Tr.ElseTaken body -> text "else:" <> branchBody body
        Tr.ElseNotTaken _ -> text "else: " <> untaken

    -- Untaken body source remains in the trace for future manual inspection.
    untaken = text "… [not taken]"

    statementSeparator = text (if multiline then "\n" else "; ")

    branchBody body =
        let rendered = render 0 body
        in if multiline then indentedBody rendered else text " " <> rendered

    qualifierText = case _ of
        Tr.GeneratorTrace value branches ->
            text "generator " <> render 0 value <> text " [" <>
                comma (maybe (text "<pattern failed>") iteration <$> branches) <> text "]"
        Tr.GuardPassed condition rest -> text "guard " <> render 0 condition <> text "; " <> render 0 rest
        Tr.GuardFailed condition -> text "guard " <> render 0 condition <> text " <failed>"
        Tr.DeclTrace value rest -> text "bind " <> render 0 value <> text "; " <> render 0 rest
        Tr.ListYield { body } -> render 0 body
        Tr.DictYield { body: Pair key value } -> render 0 key <> text ": " <> render 0 value

-- Higher numbers bind more tightly. Calls with execution markers bind loosely
-- so an application used inside an arithmetic expression is parenthesised.
precedence :: Operator -> Int
precedence op = 20 + 10 * prec op

isMultiline :: String -> Boolean
isMultiline = contains (Pattern "\n")

indentLines :: String -> String -> String
indentLines prefix = replaceAll (Pattern "\n") (Replacement ("\n" <> prefix))

indentedBody :: Rendered -> Rendered
indentedBody = formatText indentBody

indentBody :: String -> String
indentBody body = "\n  " <> indentLines "  " body

matrixLayout :: Rendered -> Rendered -> Rendered
matrixLayout (Rendered compact) (Rendered expanded) =
    Rendered (compact
        { plain = if needsBlock compact.plain then expanded.plain else compact.plain
        , numbered = \start ->
            let line = compact.numbered start
            in if needsBlock line then expanded.numbered start else line
        })
    where
    needsBlock line = String.length line > 88 || isMultiline line

symbol :: E.Binop -> String
symbol E.Mul = "×"
symbol op = binopSymbol op

parenthesise :: Boolean -> Rendered -> Rendered
parenthesise true body = text "(" <> body <> text ")"
parenthesise false body = body

comma :: forall f. Foldable f => f Rendered -> Rendered
comma = intercalate (text ", ")

tuple :: List Rendered -> Rendered
tuple elements = text "(" <> comma elements <> text (if List.length elements == 1 then ",)" else ")")

-- These fragments are retained source syntax, not executed premises.
source :: E.Expr -> Rendered
source expression = text ("(" <> prettyP expression <> ")")
