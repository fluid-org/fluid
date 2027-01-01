module Explanation.Rule where

import Prelude

import Bind (Name, Var)
import Data.Foldable (class Foldable, foldMap)
import Data.List (List, singleton)
import Data.Maybe (Maybe)
import Data.Traversable (class Traversable)
import Dict (Dict)
import Expr (Binop, Def, Expr, Pattern, Qualifier, Stmt, Unop)
import Literal (Literal)
import Path (Position, Vertex)
import Types as T
import Util.Pair (Pair)

--values have paths, unlabelled statement vertices don't
data TraceRef = ValueRef Position | StmtRef Vertex

derive instance Eq TraceRef
derive instance Ord TraceRef

data ExplanationF v a
   = ExprTrace (ExprTrace a)
   | AppTrace (AppTrace a)
   | QualifierTrace (QualifierTrace v a)
   | StmtTrace (StmtTrace a)
   | ImplicitValueTrace (ImplicitValueTrace a)

data ExprTrace a
   = Variable Var
   | Literal Literal
   | ImLiteral Number
   | Type T.Type
   | ModMember Name Var
   | Binary Binop a a
   | Unary Unop a
   | AndShort a Expr
   | AndFull a a
   | OrShort a Expr
   | OrFull a a
   | CondTrue a a Expr
   | CondFalse a Expr a
   | ListLiteral (List a)
   | TupleLiteral (List a)
   | DictLiteral (List (Pair a))
   | DictComp Expr Expr (List Qualifier) a
   | ListComp Expr (List Qualifier) a
   | Lambda Def
   | App (AppTrace a)
   | Matrix a (Array (Array a))
   | Subscript a a
   | ObjectConstructor Name (List a)
   | Attribute Var a
   | DocExpr a

data AppTrace a
   = Closure a (List a) a
   | Primitive String a (List a)
   | Partial a (List a)
   | Constructor Name a (List a)

--Nothing marks a failed generator pattern
data QualifierTrace v a
   = GeneratorTrace a (List (Maybe a))
   | GuardPassed a a
   | GuardFailed a
   | DeclTrace a a
   | ListYield (CompYield v a)
   | DictYield (CompYield v (Pair a))

--bindings for display
type CompYield v b = { bindings :: Dict v, body :: b }

data StmtTrace a
   = Return a
   | Conditional (List (IfBranch a)) (Maybe (ElseBranch a))
   | MatchTaken a Pattern a
   | MatchFailed a
   | Declare Var
   | Assign Pattern a
   | DefRegion (Dict Def)
   | Pass
   | ExprStmt a
   | AssertPassed a
   | Dataclass Name
   | TypeAlias Var (List Var) T.Type
   | SeqFull a a
   | SeqReturned a Stmt

--only evaluated conds and executed bodies are premises
--untaken source is retained
data IfBranch a
   = Taken a a
   | NotTaken a Stmt
   | NotReached Expr Stmt

data ElseBranch a
   = ElseTaken a
   | ElseNotTaken Stmt

data ImplicitValueTrace a
   = DefinitionClosure Var
   | ClassValue Name
   | TypeAliasValue Var
   | PredefinedMember Name Var
   | ModuleValue Name
   | UnboundMember Name Var
   | MatrixIndex Int a
   | ExplodedSequence a
   | ReturnAlias a

derive instance Functor IfBranch
derive instance Functor ImplicitValueTrace
derive instance Functor ElseBranch
derive instance Functor ExprTrace
derive instance Functor AppTrace
derive instance Functor (QualifierTrace v)
derive instance Functor StmtTrace
derive instance Functor (ExplanationF v)

derive instance Foldable ExprTrace
derive instance Foldable ImplicitValueTrace
derive instance Foldable IfBranch
derive instance Foldable ElseBranch
derive instance Foldable AppTrace
derive instance Foldable (QualifierTrace v)
derive instance Foldable StmtTrace

derive instance Foldable (ExplanationF v)

derive instance Traversable ExprTrace
derive instance Traversable ImplicitValueTrace
derive instance Traversable IfBranch
derive instance Traversable ElseBranch
derive instance Traversable AppTrace
derive instance Traversable (QualifierTrace v)
derive instance Traversable StmtTrace
derive instance Traversable (ExplanationF v)

premises :: forall f a. Foldable f => f a -> List a
premises = foldMap singleton
