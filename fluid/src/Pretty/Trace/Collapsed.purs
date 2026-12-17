module Pretty.Trace.Collapsed (renderCollapsed, renderCollapsedWithBindings, renderExplanation) where

import Prelude
import Bind (dottedName)
import Data.Array as Array
import Data.Foldable (class Foldable, intercalate)
import Data.FunctorWithIndex (mapWithIndex)
import Data.List (List(..), (:))
import Data.List as List
import Data.Map as Map
import Data.Maybe (Maybe(..), maybe)
import DepGraph (DepGraph)
import Dict as Dict
import Expr as E
import Operator (Operator(..), assoc, binopSymbol, prec, unopSymbol)
import Parsing.Expr (Assoc(..))
import Path (Position)
import Pretty (prettyP)
import Pretty.Trace.Tree (valueAt, valueSummary)
import Trace as Tr
import Trace.Explain (ExplanationState, calleeContainsVisible, containsVisible)
import Trace.Term (TraceTerm(..))
import Util ((×))
import Util.Pair (Pair(..))
import Val (Val(..))
import Val as V

renderCollapsed :: forall v. ExplanationState -> TraceTerm v -> String
renderCollapsed = renderUsing (\_ name -> name)

-- Render one explanation node
renderExplanation :: forall s. DepGraph Val s -> ExplanationState -> Position -> TraceTerm (Val Unit) -> String
renderExplanation g state (a × path) term =
    renderCollapsedWithBindings g state term <> case Map.lookup a g.vals of
        Just value -> " ⇓ " <> valueSummary (valueAt value path)
        Nothing -> ""

-- Annotate recorded reads, not names looked up in a final environment
renderCollapsedWithBindings :: forall s. DepGraph Val s -> ExplanationState -> TraceTerm (Val Unit) -> String
renderCollapsedWithBindings g = renderUsing annotate
    where
    annotate (Tr.ValueRef (a × Nil)) name = case Map.lookup a g.vals of
        Just value@(Val _ base) -> case base of
            V.Fun _ -> name
            V.Module _ -> name
            V.TypeAlias _ _ -> name
            _ -> name <> "{" <> valueSummary value <> "}"
        Nothing -> name
    annotate _ name = name

renderUsing :: forall v. (Tr.TraceRef -> String -> String) -> ExplanationState -> TraceTerm v -> String
renderUsing annotate state = render 0
    where
    render :: Int -> TraceTerm v -> String
    render _ (Hole ref) = annotate ref "·"
    render context (Rule ref trace) = case trace of
        Tr.ExprTrace expression -> expressionText ref context expression
        Tr.AppTrace application -> applicationText context application
        Tr.StmtTrace statement -> statementText statement
        Tr.QualifierTrace qualifier -> qualifierText qualifier
        Tr.ImplicitValueTrace implicitValue -> case implicitValue of
            Tr.DefinitionClosure name -> name
            Tr.ClassValue name -> dottedName name
            Tr.TypeAliasValue name -> name
            Tr.PredefinedMember name member -> dottedName name <> "." <> member
            Tr.ModuleValue name -> dottedName name
            Tr.UnboundMember name member -> dottedName name <> "." <> member
            Tr.MatrixIndex i _ -> show i
            Tr.ExplodedSequence term -> "explode(" <> render 0 term <> ")"
            Tr.ReturnAlias term -> render context term

    expressionText ref context = case _ of
        Tr.Variable name -> annotate ref name
        Tr.Literal literal -> prettyP literal
        Tr.ImLiteral coefficient -> prettyP (E.Imaginary coefficient)
        Tr.Type ty -> prettyP ty
        Tr.ModMember name member -> annotate ref (dottedName name <> "." <> member)
        Tr.Binary op left right -> binary context (Binary op) (symbol op) left right
        Tr.Unary op argument ->
            let priority = precedence (Unary op)
            in parenthesise (context > priority)
                (unopSymbol op <> (if op == E.Not then " " else "") <> render priority argument)
        Tr.AndShort left skipped -> shortCircuit context AndOp "and" left skipped
        Tr.AndFull left right -> binary context AndOp "and" left right
        Tr.OrShort left skipped -> shortCircuit context OrOp "or" left skipped
        Tr.OrFull left right -> binary context OrOp "or" left right
        Tr.CondTrue condition chosen skipped ->
            parenthesise (context > 5)
                (render 6 chosen <> " if " <> render 6 condition <> " else " <> source skipped)
        Tr.CondFalse condition skipped chosen ->
            parenthesise (context > 5)
                (source skipped <> " if " <> render 6 condition <> " else " <> render 5 chosen)
        Tr.ListLiteral elements -> "[" <> comma (render 0 <$> elements) <> "]"
        Tr.TupleLiteral elements -> tuple (render 0 <$> elements)
        Tr.DictLiteral entries ->
            "{" <> comma (entries <#> \(Pair key value) -> render 0 key <> ": " <> render 0 value) <> "}"
        Tr.Lambda definition -> parenthesise (context > 5) ("lambda " <> prettyP definition)
        Tr.App application -> applicationText context application
        Tr.Matrix _ rows ->
            "[| " <> comma (iteration <$> Array.concat rows) <> " |]"
        Tr.Subscript container index -> render 110 container <> "[" <> indexText index <> "]"
        Tr.ObjectConstructor name arguments -> dottedName name <> "(" <> comma (render 0 <$> arguments) <> ")"
        Tr.Attribute name receiver -> render 110 receiver <> "." <> name
        Tr.DocExpr body -> render context body
        -- Keep the source once; expose qualifier execution only when it
        -- contains visible values, suppressing its hidden iteration branches.
        Tr.ListComp body qualifiers execution ->
            parenthesise (context > 5)
                (prettyP (E.ListComp body qualifiers) <> executionText execution)
        Tr.DictComp key value qualifiers execution ->
            parenthesise (context > 5)
                (prettyP (E.DictComp key value qualifiers) <> executionText execution)

    executionText execution =
        if containsVisible state (reference execution) then " ▽ " <> render 0 execution
        else " ▷"

    applicationText context application = case application of
        Tr.Closure function arguments body ->
            parenthesise (context > 10)
                (call function arguments <>
                    if calleeContainsVisible state (reference <$> application) then
                        " ▽ " <> render 0 body
                    else " ▷")
        -- Fluid desugars infix |quot| into this primitive application.
        Tr.Primitive "quot" _ (left : right : Nil) ->
            binary context (Binary E.FloorDiv) "quot" left right
        Tr.Primitive _ function arguments ->
            parenthesise (context > 10) (call function arguments)
        Tr.Partial function arguments ->
            parenthesise (context > 10) (call function arguments)
        Tr.Constructor name _ arguments ->
            parenthesise (context > 10) (dottedName name <> " " <> argumentsText arguments)

    call function arguments = render 110 function <> " " <> argumentsText arguments

    argumentsText = case _ of
        argument : Nil -> render 110 argument
        arguments -> "(" <> comma (render 0 <$> arguments) <> ")"

    iteration term =
        if containsVisible state (reference term) then "▽" <> render 0 term
        else "▷"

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
            (render leftContext left <> " " <> operator <> " " <> render rightContext right)

    shortCircuit context op operator left skipped =
        parenthesise (context > precedence op)
            (render (precedence op + 1) left <> " " <> operator <> " " <> source skipped)

    statementText = case _ of
        Tr.Return value -> "return " <> render 0 value
        Tr.Conditional branches otherwise -> intercalate "; "
            (mapWithIndex conditionalBranch branches <> maybe Nil (pure <<< elseBranch) otherwise)
        Tr.MatchTaken value pattern branch ->
            "match " <> render 0 value <> " as " <> prettyP pattern <> ": " <> render 0 branch
        Tr.MatchFailed value -> "match " <> render 0 value <> ": <no match>"
        Tr.Declare name -> "declare " <> name
        Tr.Assign pattern value -> prettyP pattern <> " = " <> render 0 value
        Tr.DefRegion definitions -> "def " <> comma (Dict.toArrayWithKey (\name _ -> name) definitions)
        Tr.Pass -> "pass"
        Tr.ExprStmt value -> render 0 value
        Tr.AssertPassed condition -> "assert " <> render 0 condition
        Tr.Dataclass name -> "dataclass " <> dottedName name
        Tr.TypeAlias name _ ty -> "type " <> name <> " = " <> prettyP ty
        Tr.SeqFull first second -> render 0 first <> "; " <> render 0 second
        Tr.SeqReturned first _ -> render 0 first

    conditionalBranch i branch = (if i == 0 then "if " else "elif ") <> case branch of
        Tr.Taken condition body -> render 0 condition <> ": " <> render 0 body
        Tr.NotTaken condition _ -> render 0 condition <> ": " <> untaken
        Tr.NotReached condition _ -> prettyP condition <> " [not evaluated]: " <> untaken

    elseBranch = case _ of
        Tr.ElseTaken body -> "else: " <> render 0 body
        Tr.ElseNotTaken _ -> "else: " <> untaken

    -- Untaken body source remains in the trace for future manual inspection.
    untaken = "… [not taken]"

    qualifierText = case _ of
        Tr.GeneratorTrace value branches ->
            "generator " <> render 0 value <> " [" <>
                comma (maybe "<pattern failed>" iteration <$> branches) <> "]"
        Tr.GuardPassed condition rest -> "guard " <> render 0 condition <> "; " <> render 0 rest
        Tr.GuardFailed condition -> "guard " <> render 0 condition <> " <failed>"
        Tr.DeclTrace value rest -> "bind " <> render 0 value <> "; " <> render 0 rest
        Tr.ListYield { body } -> render 0 body
        Tr.DictYield { body: Pair key value } -> render 0 key <> ": " <> render 0 value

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

parenthesise :: Boolean -> String -> String
parenthesise true text = "(" <> text <> ")"
parenthesise false text = text

comma :: forall f. Foldable f => f String -> String
comma = intercalate ", "

tuple :: List String -> String
tuple elements = "(" <> comma elements <> (if List.length elements == 1 then "," else "") <> ")"

-- These fragments are retained source syntax, not executed premises.
source :: E.Expr -> String
source expression = "(" <> prettyP expression <> ")"
