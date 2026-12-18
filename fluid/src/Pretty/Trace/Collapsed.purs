module Pretty.Trace.Collapsed (renderCollapsed, renderCollapsedWithBindings, renderExplanation, renderExplanationTree) where

import Prelude
import Bind (dottedName)
import Data.Array as Array
import Data.Foldable (class Foldable, intercalate)
import Data.FunctorWithIndex (mapWithIndex)
import Data.List (List(..), (:))
import Data.List as List
import Data.Map as Map
import Data.Maybe (Maybe(..), maybe)
import Data.Set as Set
import Data.String (Pattern(..), Replacement(..), joinWith, replaceAll)
import Data.Tuple (fst)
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
import Trace.Explain (ExplanationState, calleeContainsVisible, containsVisible, contractHidden, isVisibleRoot)
import Trace.Term (TraceTerm(..))
import Util (type (×), (×))
import Util.Pair (Pair(..))
import Val (Val(..))
import Val as V

renderCollapsed :: forall v. ExplanationState -> TraceTerm v -> String
renderCollapsed state = fst <<< renderUsing (\_ -> text) (\_ -> text "·") state

-- Render one explanation node
renderExplanation :: forall s. DepGraph Val s -> ExplanationState -> Position -> TraceTerm (Val Unit) -> String
renderExplanation g state selected term =
    renderCollapsedWithBindings g state term <> resultText g selected

resultText :: forall s. DepGraph Val s -> Position -> String
resultText g (a × path) = case Map.lookup a g.vals of
    Just value -> " ⇓ " <> valueSummary (valueAt value path)
    Nothing -> ""

renderExplanationTree :: forall s. DepGraph Val s -> ExplanationState -> Position -> TraceTerm (Val Unit) -> String
renderExplanationTree g state selected term = joinWith "\n" (Array.fromFoldable (List.reverse lines))
    where
    lines =
        let root × children = renderUsing (annotateBinding g) renderHole state term
        in render (Set.singleton (reference term)) (positionChildren "" children) ((root <> resultText g selected) : Nil)

    render seen pending output = case pending of
        Nil -> output
        (position × p@(a × _)) : rest ->
            let
                ref = Tr.ValueRef p
                result = resultText g p
            in if Set.member ref seen then
                let line = position.linePrefix <> "↩" <> maybe "" (" " <> _) (label a) <> result
                in render seen rest (line : output)
            else
                let
                    expression × holes = renderUsing (annotateBinding g) renderHole state (contractHidden g state (Hole ref))
                    line = position.linePrefix <> maybe "" (_ <> "  ") (label a) <> expression <> result
                in render (Set.insert ref seen) (positionChildren position.childPrefix holes <> rest) (line : output)

    renderHole (Tr.ValueRef p@(a × _))
        | isVisibleRoot state.visible p && Map.member a g.traces = "·" × (p : Nil)
    renderHole ref = annotateBinding g ref "·"

    label a = case Map.lookup a g.docs >>= flip Map.lookup g.vals of
        Just (Val _ (V.Lit (Str name))) ->
            Just (replaceAll (Pattern "\n") (Replacement "\\n") (replaceAll (Pattern "\r") (Replacement "\\r") name))
        _ -> Nothing

-- Annotate recorded reads, not names looked up in a final environment
renderCollapsedWithBindings :: forall s. DepGraph Val s -> ExplanationState -> TraceTerm (Val Unit) -> String
renderCollapsedWithBindings g state = fst <<< renderUsing (annotateBinding g) (flip (annotateBinding g) "·") state

annotateBinding :: forall s. DepGraph Val s -> Tr.TraceRef -> String -> Rendered
annotateBinding g (Tr.ValueRef (a × Nil)) name = text case Map.lookup a g.vals of
        Just value@(Val _ base) -> case base of
            V.Fun _ -> name
            V.Module _ -> name
            V.TypeAlias _ _ -> name
            _ -> name <> "{" <> valueSummary value <> "}"
        Nothing -> name
annotateBinding _ _ name = text name

-- Collect only holes that actually appear in the rendered text, in display order.
type Rendered = String × List Position

text :: String -> Rendered
text value = value × Nil

renderUsing :: forall v. (Tr.TraceRef -> String -> Rendered) -> (Tr.TraceRef -> Rendered) -> ExplanationState -> TraceTerm v -> Rendered
renderUsing annotate renderHole state = render 0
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
            text "[| " <> comma (iteration <$> Array.concat rows) <> text " |]"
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

    executionText execution =
        if containsVisible state (reference execution) then text " ▽ " <> render 0 execution
        else text " ▷"

    applicationText context application = case application of
        Tr.Closure function arguments body ->
            parenthesise (context > 10)
                (call function arguments <>
                    if calleeContainsVisible state (reference <$> application) then
                        text " ▽ " <> render 0 body
                    else text " ▷")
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

    argumentsText = case _ of
        argument : Nil -> render 110 argument
        arguments -> text "(" <> comma (render 0 <$> arguments) <> text ")"

    iteration term =
        if containsVisible state (reference term) then text "▽" <> render 0 term
        else text "▷"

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
        Tr.Conditional branches otherwise -> intercalate (text "; ")
            (mapWithIndex conditionalBranch branches <> maybe Nil (pure <<< elseBranch) otherwise)
        Tr.MatchTaken value pattern branch ->
            text "match " <> render 0 value <> text (" as " <> prettyP pattern <> ": ") <> render 0 branch
        Tr.MatchFailed value -> text "match " <> render 0 value <> text ": <no match>"
        Tr.Declare name -> text ("declare " <> name)
        Tr.Assign pattern value -> text (prettyP pattern <> " = ") <> render 0 value
        Tr.DefRegion definitions -> text "def " <> comma (Dict.toArrayWithKey (\name _ -> text name) definitions)
        Tr.Pass -> text "pass"
        Tr.ExprStmt value -> render 0 value
        Tr.AssertPassed condition -> text "assert " <> render 0 condition
        Tr.Dataclass name -> text ("dataclass " <> dottedName name)
        Tr.TypeAlias name _ ty -> text ("type " <> name <> " = " <> prettyP ty)
        Tr.SeqFull first second -> render 0 first <> text "; " <> render 0 second
        Tr.SeqReturned first _ -> render 0 first

    conditionalBranch i branch = text (if i == 0 then "if " else "elif ") <> case branch of
        Tr.Taken condition body -> render 0 condition <> text ": " <> render 0 body
        Tr.NotTaken condition _ -> render 0 condition <> text ": " <> untaken
        Tr.NotReached condition _ -> text (prettyP condition <> " [not evaluated]: ") <> untaken

    elseBranch = case _ of
        Tr.ElseTaken body -> text "else: " <> render 0 body
        Tr.ElseNotTaken _ -> text "else: " <> untaken

    -- Untaken body source remains in the trace for future manual inspection.
    untaken = text "… [not taken]"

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

symbol :: E.Binop -> String
symbol E.Mul = "×"
symbol op = binopSymbol op

reference :: forall v. TraceTerm v -> Tr.TraceRef
reference (Hole ref) = ref
reference (Rule ref _) = ref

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
