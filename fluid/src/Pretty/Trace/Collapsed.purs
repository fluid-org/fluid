module Pretty.Trace.Collapsed (renderCollapsed, renderExplanationTree) where

import Prelude
import Bind (dottedName)
import Data.Array as Array
import Data.Enum (fromEnum, toEnum)
import Data.Foldable (class Foldable, intercalate)
import Data.FunctorWithIndex (mapWithIndex)
import Data.List (List(..), (:))
import Data.List as List
import Data.Map as Map
import Data.Maybe (Maybe(..), fromMaybe, maybe)
import Data.String (Pattern(..), Replacement(..), contains, joinWith, replaceAll)
import Data.String.CodeUnits as CodeUnits
import Data.String.CodePoints as String
import Data.Traversable (mapAccumL)
import DepGraph (DepGraph)
import Dict as Dict
import Expr as E
import Literal (Literal(..))
import Operator (Operator(..), assoc, binopSymbol, prec, unopSymbol)
import Parsing.Expr (Assoc(..))
import Path (Position)
import Pretty (prettyP)
import Pretty.Doc (config, spaces)
import Pretty.Trace.Doc (Doc(..), text)
import Pretty.Trace.Doc as Doc
import Pretty.Trace.Tree (positionChildren, valueAt, valueSummary)
import Explanation.Rule as R
import Trace.Explain (ExplanationState, containsVisible, contractHidden, isVisibleRoot)
import Explanation (Explanation(..), reference)
import Util ((×))
import Util.Pair (Pair(..))
import Val (Val(..))
import Val as V

renderCollapsed :: forall v. ExplanationState -> Explanation v -> String
renderCollapsed state = Doc.render config.lineWidth (const "·") <<< explanationDoc false (\_ -> text) (\_ -> text "·") state

resultSummary :: forall s. DepGraph Val s -> Position -> Maybe String
resultSummary g (a × path) = valueSummary <<< flip valueAt path <$> Map.lookup a g.vals

renderExplanationTree :: forall s. DepGraph Val s -> ExplanationState -> Position -> Explanation (Val Unit) -> String
renderExplanationTree g state selected rootExpl =
    joinWith "\n" (Array.fromFoldable (List.reverse lines))
    where
    columns = config.lineWidth

    lines =
        let
            root × children = renderNode rootExpl
            line = withResult (root columns) (resultSummary g selected)
        in
            render (positionChildren "" children) (line : Nil)

    render pending output = case pending of
        Nil -> output
        (position × { target: p@(a × _), marker }) : rest ->
            let
                branch = position.linePrefix <> marker
                expression × holes = renderNode (contractHidden g state (Hole (R.ValueRef p)))
                result = resultSummary g p
                name = label a
                inlineLabel = maybe "" (_ <> "  ") name
                inline = expression (columns - String.length (branch <> inlineLabel))
                line = case name of
                    Just docLabel | isMultiline inline ->
                        let
                            body = expression (columns - String.length position.childPrefix)
                        in
                            branch <> docLabel <> "\n" <> position.childPrefix <>
                                indentLines position.childPrefix (withResult body result)
                    _ ->
                        let
                            continuation = position.childPrefix <> spaces (String.length marker)
                        in
                            branch <> inlineLabel <> indentLines continuation (withResult inline result)
            in
                render (positionChildren position.childPrefix holes <> rest) (line : output)

    -- Assign labels and collect their child rows from the same premise occurrences.
    renderNode expl =
        let
            doc = explanationDoc true (bindingText g) renderHole state expl
            { accum: { children, next }, value } = mapAccumL addChild { children: Nil, next: 1 } doc
            numbered = next > 2
            rows = List.reverse children <#> \child -> if numbered then child else child { marker = "" }
        in
            (\available -> Doc.render available (if numbered then ("·" <> _) else const "·") value) × rows

    addChild { children, next } target =
        let number = subscript next
        in
            { accum:
                { children: { target, marker: number <> " " } : children
                , next: next + 1
                }
            , value: number
            }

    withResult expression = case _ of
        Just result -> expression <> (if isMultiline expression then "\n" else " ") <> "⇓ " <> result
        Nothing -> expression

    renderHole (R.ValueRef p@(a × _))
        | isVisibleRoot state.visible p && Map.member a g.explanations = Premise p
    renderHole ref = bindingText g ref "·"

    label a = case Map.lookup a g.docs >>= flip Map.lookup g.vals of
        Just (Val _ (V.Lit (Str name))) ->
            Just (replaceAll (Pattern "\n") (Replacement "\\n") (replaceAll (Pattern "\r") (Replacement "\\r") name))
        _ -> Nothing

subscript :: Int -> String
subscript = CodeUnits.fromCharArray <<< map digit <<< CodeUnits.toCharArray <<< show
    where
    digit ch = fromMaybe ch (toEnum (fromEnum '₀' + fromEnum ch - fromEnum '0'))

-- Annotate recorded reads, not names looked up in a final environment
bindingText :: forall s hole. DepGraph Val s -> R.TraceRef -> String -> Doc hole
bindingText g (R.ValueRef (a × Nil)) name = text case Map.lookup a g.vals of
        Just value@(Val _ base) -> case base of
            V.Fun _ -> name
            V.Module _ -> name
            V.TypeAlias _ _ -> name
            _ -> name <> "{" <> valueSummary value <> "}"
        Nothing -> name
bindingText _ _ name = text name

explanationDoc :: forall v hole. Boolean -> (R.TraceRef -> String -> Doc hole) -> (R.TraceRef -> Doc hole) -> ExplanationState -> Explanation v -> Doc hole
explanationDoc multiline binding renderHole state = case _ of
    Hole ref -> renderHole ref
    Rule ref rule -> ruleText ref 0 rule
    where
    render :: Int -> Explanation v -> Doc hole
    render _ (Hole ref) = renderHole ref
    render context (Rule ref rule) = ruleText ref context rule

    ruleText ref context = case _ of
        R.ExprTrace expression -> expressionText ref context expression
        R.AppTrace application -> applicationText context application
        R.StmtTrace statement -> statementText statement
        R.QualifierTrace qualifier -> qualifierText qualifier
        R.ImplicitValueTrace implicitValue -> case implicitValue of
            R.DefinitionClosure name -> text name
            R.ClassValue name -> text (dottedName name)
            R.TypeAliasValue name -> text name
            R.PredefinedMember name member -> text (dottedName name <> "." <> member)
            R.ModuleValue name -> text (dottedName name)
            R.UnboundMember name member -> text (dottedName name <> "." <> member)
            R.MatrixIndex i _ -> text (show i)
            R.ExplodedSequence expl -> text "explode(" <> render 0 expl <> text ")"
            R.ReturnAlias expl -> render context expl

    expressionText ref context = case _ of
        R.Variable name -> text name
        R.Literal literal -> text (prettyP literal)
        R.ImLiteral coefficient -> text (prettyP (E.Imaginary coefficient))
        R.Type ty -> text (prettyP ty)
        R.ModMember name member -> binding ref (dottedName name <> "." <> member)
        R.Binary op left right -> binary context (Binary op) (symbol op) left right
        R.Unary op argument ->
            let priority = precedence (Unary op)
            in parenthesise (context > priority)
                (text (unopSymbol op <> (if op == E.Not then " " else "")) <> render priority argument)
        R.AndShort left skipped -> shortCircuit context AndOp "and" left skipped
        R.AndFull left right -> binary context AndOp "and" left right
        R.OrShort left skipped -> shortCircuit context OrOp "or" left skipped
        R.OrFull left right -> binary context OrOp "or" left right
        R.CondTrue condition chosen skipped ->
            parenthesise (context > 5)
                (render 6 chosen <> text " if " <> render 6 condition <> text " else " <> source skipped)
        R.CondFalse condition skipped chosen ->
            parenthesise (context > 5)
                (source skipped <> text " if " <> render 6 condition <> text " else " <> render 5 chosen)
        R.ListLiteral elements -> collection "[" "]" (render 0 <$> elements)
        R.TupleLiteral elements -> case render 0 <$> elements of
            element : Nil -> collection "(" ")" [ element <> text "," ]
            items -> collection "(" ")" items
        R.DictLiteral entries ->
            collection "{" "}" (entries <#> \(Pair key value) -> render 0 key <> text ": " <> render 0 value)
        R.Lambda definition -> parenthesise (context > 5) (text ("lambda " <> prettyP definition))
        R.App application -> applicationText context application
        R.Matrix _ rows ->
            let cells = map (map iteration) rows
            in if multiline then Matrix cells else text "[| " <> comma (Array.concat cells) <> text " |]"
        R.Subscript container index -> render 110 container <> text "[" <> indexText index <> text "]"
        R.ObjectConstructor name arguments -> text (dottedName name) <> collection "(" ")" (render 0 <$> arguments)
        R.Attribute name receiver -> render 110 receiver <> text ("." <> name)
        R.DocExpr body -> render context body
        -- Keep the source once; expose qualifier execution only when it
        -- contains visible values, suppressing its hidden iteration branches.
        R.ListComp body qualifiers execution ->
            parenthesise (context > 5)
                (text (prettyP (E.ListComp body qualifiers)) <> executionText execution)
        R.DictComp key value qualifiers execution ->
            parenthesise (context > 5)
                (text (prettyP (E.DictComp key value qualifiers)) <> executionText execution)

    executionText expl = executionRegion " " (text " " <> _) expl

    applicationText context = case _ of
        R.Closure function arguments body ->
            parenthesise (context > 10)
                ( call function arguments <>
                      executionRegion " " calleeBody body
                )
        -- Fluid desugars infix |quot| into this primitive application.
        R.Primitive "quot" _ (left : right : Nil) ->
            binary context (Binary E.FloorDiv) "quot" left right
        R.Primitive _ function arguments ->
            parenthesise (context > 10) (call function arguments)
        R.Partial function arguments ->
            parenthesise (context > 10) (call function arguments)
        R.Constructor name _ arguments ->
            parenthesise (context > 10) (text (dottedName name <> " ") <> argumentsText arguments)

    call function arguments = render 110 function <> text " " <> argumentsText arguments

    calleeBody body = if multiline then CalleeBody body else text " " <> body

    argumentsText = case _ of
        argument : Nil -> render 110 argument
        arguments -> collection "(" ")" (render 0 <$> arguments)

    collection :: forall f. Foldable f => String -> String -> f (Doc hole) -> Doc hole
    collection open close elements
        | multiline = Delimited open close (Array.fromFoldable elements)
        | otherwise = text open <> comma elements <> text close

    iteration expl = executionRegion "" identity expl

    executionRegion spacing layout expl =
        let
            ref = reference expl
        in
            text spacing <>
                if containsVisible state ref then text "▽" <> layout (render 0 expl)
                else text "▷"

    indexText (Rule _ (R.ExprTrace (R.TupleLiteral indices))) = comma (render 0 <$> indices)
    indexText expl = render 0 expl

    binary context op operator left right =
        let
            priority = precedence op
            leftContext = case assoc op of
                AssocLeft -> priority
                _ -> priority + 1
            rightContext = case assoc op of
                AssocRight -> priority
                _ -> priority + 1
            lhs = render leftContext left
            rhs = render rightContext right
        in parenthesise (context > priority)
            (if multiline then Infix lhs operator rhs else lhs <> text (" " <> operator <> " ") <> rhs)

    shortCircuit context op operator left skipped =
        parenthesise (context > precedence op)
            (render (precedence op + 1) left <> text (" " <> operator <> " ") <> source skipped)

    statementText = case _ of
        R.Return value -> text "return " <> render 0 value
        R.Conditional branches otherwise -> intercalate statementSeparator
            (mapWithIndex conditionalBranch branches <> maybe Nil (pure <<< elseBranch) otherwise)
        R.MatchTaken value pattern branch ->
            text "match " <> render 0 value <> text (" as " <> prettyP pattern <> ":") <> branchBody branch
        R.MatchFailed value -> text "match " <> render 0 value <> text ": <no match>"
        R.Declare name -> text ("declare " <> name)
        R.Assign pattern value -> text (prettyP pattern <> " = ") <> render 0 value
        R.DefRegion definitions -> text "def " <> comma (Dict.toArrayWithKey (\name _ -> text name) definitions)
        R.Pass -> text "pass"
        R.ExprStmt value -> render 0 value
        R.AssertPassed condition -> text "assert " <> render 0 condition
        R.Dataclass name -> text ("dataclass " <> dottedName name)
        R.TypeAlias name _ ty -> text ("type " <> name <> " = " <> prettyP ty)
        R.SeqFull first second -> render 0 first <> statementSeparator <> render 0 second
        R.SeqReturned first _ -> render 0 first

    conditionalBranch i branch = text (if i == 0 then "if " else "elif ") <> case branch of
        R.Taken condition body -> render 0 condition <> text ":" <> branchBody body
        R.NotTaken condition _ -> render 0 condition <> text ": " <> untaken
        R.NotReached condition _ -> text (prettyP condition <> " [not evaluated]: ") <> untaken

    elseBranch = case _ of
        R.ElseTaken body -> text "else:" <> branchBody body
        R.ElseNotTaken _ -> text "else: " <> untaken

    -- Untaken body source remains in the trace for future manual inspection.
    untaken = text "… [not taken]"

    statementSeparator = text (if multiline then "\n" else "; ")

    branchBody body =
        let rendered = render 0 body
        in if multiline then Body rendered else text " " <> rendered

    qualifierText = case _ of
        R.GeneratorTrace value branches ->
            text "generator " <> render 0 value <> text " [" <>
                comma (maybe (text "<pattern failed>") iteration <$> branches) <> text "]"
        R.GuardPassed condition rest -> text "guard " <> render 0 condition <> text "; " <> render 0 rest
        R.GuardFailed condition -> text "guard " <> render 0 condition <> text " <failed>"
        R.DeclTrace value rest -> text "bind " <> render 0 value <> text "; " <> render 0 rest
        R.ListYield { body } -> render 0 body
        R.DictYield { body: Pair key value } -> render 0 key <> text ": " <> render 0 value

-- Higher numbers bind more tightly. Calls with execution markers bind loosely
-- so an application used inside an arithmetic expression is parenthesised.
precedence :: Operator -> Int
precedence op = 20 + 10 * prec op

isMultiline :: String -> Boolean
isMultiline = contains (Pattern "\n")

indentLines :: String -> String -> String
indentLines prefix = replaceAll (Pattern "\n") (Replacement ("\n" <> prefix))

symbol :: E.Binop -> String
symbol E.Mul = "×"
symbol op = binopSymbol op

parenthesise :: forall hole. Boolean -> Doc hole -> Doc hole
parenthesise true body = Grouping body
parenthesise false body = body

comma :: forall f hole. Foldable f => f (Doc hole) -> Doc hole
comma = Join ", " <<< Array.fromFoldable

-- These fragments are retained source syntax, not executed premises.
source :: forall hole. E.Expr -> Doc hole
source expression = text ("(" <> prettyP expression <> ")")
