module Pretty.Trace.Collapsed (renderCollapsed, renderExplanationTree, renderExplanationTreeWith, renderExplanationTreeAtWidth) where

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
import Data.Set as Set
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
import Pretty.Trace.Doc (Doc(..), ReferenceStyle(..), RegionKind(..), dimReference, text)
import Pretty.Trace.Doc as Doc
import Pretty.Trace.Tree (positionChildren, refName, valueAt, valueSummary)
import Trace as Tr
import Trace.Explain (ExplanationState, containsVisible, contractHidden, isVisibleRoot)
import Trace.Term (TraceTerm(..), reference)
import Util ((×))
import Util.Pair (Pair(..))
import Val (Val(..))
import Val as V

renderCollapsed :: forall v. ExplanationState -> TraceTerm v -> String
renderCollapsed state = Doc.render ReusedRefs config.lineWidth (const "·") <<< explanationDoc false (\_ -> text) (\_ -> text "·") state

resultSummary :: forall s. DepGraph Val s -> Position -> Maybe String
resultSummary g (a × path) = valueSummary <<< flip valueAt path <$> Map.lookup a g.vals

renderExplanationTree :: forall s. DepGraph Val s -> ExplanationState -> Position -> TraceTerm (Val Unit) -> String
renderExplanationTree = renderExplanationTreeWith ReusedRefs

renderExplanationTreeWith :: forall s. ReferenceStyle -> DepGraph Val s -> ExplanationState -> Position -> TraceTerm (Val Unit) -> String
renderExplanationTreeWith = renderExplanationTreeAtWidth config.lineWidth

renderExplanationTreeAtWidth :: forall s. Int -> ReferenceStyle -> DepGraph Val s -> ExplanationState -> Position -> TraceTerm (Val Unit) -> String
renderExplanationTreeAtWidth columns style g state selected term =
    joinWith "\n" (Array.fromFoldable (List.reverse tree.lines <#> (\line -> line tree.reused)))
    where
    tree =
        let
            root × children = renderNode term
            result = resultSummary g selected
            line refs =
                let
                    heading = refHeading refs (reference term)
                    available = columns - String.length heading
                in dimReference style heading <> withResult (root available) result
        in render (Set.singleton (reference term)) Set.empty (positionChildren "" children)
            (line : Nil)

    -- Delay the first row's heading until later references have been collected.
    render seen repeated pending output = case pending of
        Nil -> { lines: output, reused: repeated }
        (position × { target: p@(a × _), marker }) : rest ->
            let
                branch = position.linePrefix <> marker
                ref = Tr.ValueRef p
            in if Set.member ref seen then
                let targets = if style == ReusedRefs then Set.insert ref repeated else repeated
                in render seen targets rest (const (branch <> "↩ " <> dimReference style (refName ref)) : output)
            else
                let
                    expression × holes = renderNode (contractHidden g state (Hole ref))
                    result = resultSummary g p
                    name = label a
                    line refs =
                        let
                            plainHeading = refHeading refs ref
                            heading = dimReference style plainHeading
                            inlineLabel = maybe "" (_ <> "  ") name
                            available = columns - String.length (branch <> plainHeading <> inlineLabel)
                            inline = expression available
                        in case name of
                            Just docLabel | isMultiline inline ->
                                let
                                    bodyWidth = columns - String.length position.childPrefix
                                    body = expression bodyWidth
                                in branch <> heading <> docLabel <> "\n" <> position.childPrefix <>
                                    indentLines position.childPrefix (withResult body result)
                            _ ->
                                let
                                    continuation = position.childPrefix <> spaces (String.length (marker <> plainHeading))
                                in branch <> heading <> inlineLabel <> indentLines continuation (withResult inline result)
                in render (Set.insert ref seen) repeated (positionChildren position.childPrefix holes <> rest) (line : output)

    refHeading refs ref = if style /= ReusedRefs || Set.member ref refs then "[" <> refName ref <> "] " else ""

    -- Assign labels and collect their child rows from the same premise occurrences.
    renderNode node =
        let
            doc = explanationDoc true (bindingText g) renderHole state node
            { accum: { children, next }, value } = mapAccumL addChild { children: Nil, next: 1 } doc
            numbered = next > 2
            rows = List.reverse children <#> \child -> if numbered then child else child { marker = "" }
        in (\available -> Doc.render style available (if numbered then ("·" <> _) else const "·") value) × rows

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

    renderHole (Tr.ValueRef p@(a × _))
        | isVisibleRoot state.visible p && Map.member a g.traces = Premise p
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
bindingText :: forall s hole. DepGraph Val s -> Tr.TraceRef -> String -> Doc hole
bindingText g (Tr.ValueRef (a × Nil)) name = text case Map.lookup a g.vals of
        Just value@(Val _ base) -> case base of
            V.Fun _ -> name
            V.Module _ -> name
            V.TypeAlias _ _ -> name
            _ -> name <> "{" <> valueSummary value <> "}"
        Nothing -> name
bindingText _ _ name = text name

explanationDoc :: forall v hole. Boolean -> (Tr.TraceRef -> String -> Doc hole) -> (Tr.TraceRef -> Doc hole) -> ExplanationState -> TraceTerm v -> Doc hole
explanationDoc multiline binding renderHole state = case _ of
    Hole ref -> renderHole ref
    Rule ref trace -> ruleText ref 0 trace
    where
    render :: Int -> TraceTerm v -> Doc hole
    render _ (Hole ref) = renderHole ref
    render context (Rule ref trace) = Region (operationRegion trace) ref (ruleText ref context trace)

    ruleText ref context = case _ of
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
        Tr.Variable name -> binding ref name
        Tr.Literal literal -> text (prettyP literal)
        Tr.ImLiteral coefficient -> text (prettyP (E.Imaginary coefficient))
        Tr.Type ty -> text (prettyP ty)
        Tr.ModMember name member -> binding ref (dottedName name <> "." <> member)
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
        Tr.ListLiteral elements -> collection "[" "]" (render 0 <$> elements)
        Tr.TupleLiteral elements -> case render 0 <$> elements of
            element : Nil -> collection "(" ")" [ element <> text "," ]
            items -> collection "(" ")" items
        Tr.DictLiteral entries ->
            collection "{" "}" (entries <#> \(Pair key value) -> render 0 key <> text ": " <> render 0 value)
        Tr.Lambda definition -> parenthesise (context > 5) (text ("lambda " <> prettyP definition))
        Tr.App application -> applicationText context application
        Tr.Matrix _ rows ->
            let cells = map (map iteration) rows
            in if multiline then Matrix cells else text "[| " <> comma (Array.concat cells) <> text " |]"
        Tr.Subscript container index -> render 110 container <> text "[" <> indexText index <> text "]"
        Tr.ObjectConstructor name arguments -> text (dottedName name) <> collection "(" ")" (render 0 <$> arguments)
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

    executionText term = executionRegion false " " (text " " <> _) term

    applicationText context = case _ of
        Tr.Closure function arguments body ->
            parenthesise (context > 10)
                (call function arguments <>
                    executionRegion (isCalleeExplicitlyOpen (reference body)) " " calleeBody body)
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

    calleeBody body = if multiline then CalleeBody body else text " " <> body

    argumentsText = case _ of
        argument : Nil -> render 110 argument
        arguments -> collection "(" ")" (render 0 <$> arguments)

    collection :: forall f. Foldable f => String -> String -> f (Doc hole) -> Doc hole
    collection open close elements
        | multiline = Delimited open close (Array.fromFoldable elements)
        | otherwise = text open <> comma elements <> text close

    iteration term = executionRegion false "" identity term

    isCalleeExplicitlyOpen :: Tr.TraceRef -> Boolean
    isCalleeExplicitlyOpen = case _ of
        Tr.StmtRef a -> Set.member a state.openedCallees
        Tr.ValueRef _ -> false

    executionRegion explicitlyOpen spacing layout term =
        let
            ref = reference term
            marker = if explicitlyOpen then Region Suffix ref (text "▽") else text "▽"
        in text spacing <>
            if explicitlyOpen || containsVisible state ref then marker <> layout (render 0 term)
            else Region Suffix ref (text "▷")

    indexText (Rule ref (Tr.ExprTrace (Tr.TupleLiteral indices))) = Region Operation ref (comma (render 0 <$> indices))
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
            lhs = render leftContext left
            rhs = render rightContext right
        in parenthesise (context > priority)
            (if multiline then Infix lhs operator rhs else lhs <> text (" " <> operator <> " ") <> rhs)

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
        in if multiline then Body rendered else text " " <> rendered

    qualifierText = case _ of
        Tr.GeneratorTrace value branches ->
            text "generator " <> render 0 value <> text " [" <>
                comma (maybe (text "<pattern failed>") iteration <$> branches) <> text "]"
        Tr.GuardPassed condition rest -> text "guard " <> render 0 condition <> text "; " <> render 0 rest
        Tr.GuardFailed condition -> text "guard " <> render 0 condition <> text " <failed>"
        Tr.DeclTrace value rest -> text "bind " <> render 0 value <> text "; " <> render 0 rest
        Tr.ListYield { body } -> render 0 body
        Tr.DictYield { body: Pair key value } -> render 0 key <> text ": " <> render 0 value

operationRegion :: forall v a. Tr.Trace v a -> RegionKind
operationRegion = case _ of
    Tr.AppTrace _ -> Operation
    Tr.ExprTrace expression -> case expression of
        Tr.Variable _ -> Unmarked
        Tr.Literal _ -> Unmarked
        Tr.ImLiteral _ -> Unmarked
        Tr.Type _ -> Unmarked
        Tr.ModMember _ _ -> Unmarked
        Tr.DocExpr _ -> Unmarked
        Tr.Matrix _ _ -> Suffix
        _ -> Operation
    _ -> Unmarked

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
