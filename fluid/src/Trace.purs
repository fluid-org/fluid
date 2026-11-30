module Trace where

import Bind (Name, Var)
import Data.Foldable (class Foldable, foldMap)
import Data.List (List, singleton)
import Data.Maybe (Maybe)
import Dict (Dict)
import Expr (Binop, Def, Expr, Pattern, Qualifier, Stmt, Unop)
import Literal (Literal)
import Types as T
import Util.Pair (Pair)

data Trace v a
   = ExprTrace (ExprTrace v a)
   | AppTrace (AppTrace a)
   | QualifierTrace (QualifierTrace v a)
   | StmtTrace (StmtTrace a)

data ExprTrace v a
   = Variable Var
   | Literal Literal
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
   | DocExpr a a
   | ValueLeaf v

data AppTrace a
   = Closure a (List a) (StmtTrace a)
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

--stmt premises are nested directly, so tracing needs no additional graph vertices
data StmtTrace a
   = Return a
   | IfTaken (List a) (StmtTrace a)
   | IfSkipped (List a)
   | MatchTaken a Pattern (StmtTrace a)
   | MatchFailed a
   | Declare Var
   | Assign Pattern a
   | DefRegion (Dict Def)
   | Pass
   | ExprStmt a
   | AssertPassed a
   | Dataclass Name
   | TypeAlias Var (List Var) T.Type
   | SeqFull (StmtTrace a) (StmtTrace a)
   | SeqReturned (StmtTrace a) Stmt

derive instance Foldable (ExprTrace v)
derive instance Foldable AppTrace
derive instance Foldable (QualifierTrace v)
derive instance Foldable StmtTrace

derive instance Foldable (Trace v)

premises :: forall f a. Foldable f => f a -> List a
premises = foldMap singleton

valueTrace :: forall v a. v -> ExprTrace v a
valueTrace = ValueLeaf
