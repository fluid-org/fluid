import math
from typing import Annotated, Callable

class Array[T]:
    def __getitem__(self, index: tuple[int, ...]) -> T: ...

# Sorts

type Size = int
type Shape = tuple[int, ...]

# Sizes: a constant Literal[n], a size variable, or one of the following

type Add[D1: Size, D2: Size] = Annotated[int, D1 + D2]  # pyright: ignore[reportOperatorIssue]
type Multiply[D1: Size, D2: Size] = Annotated[int, D1 * D2]  # pyright: ignore[reportOperatorIssue]
type Prod[S: Shape] = Annotated[int, math.prod(S)]  # pyright: ignore[reportCallIssue, reportArgumentType]
type Len[S: Shape] = Annotated[int, len(S)]  # pyright: ignore[reportArgumentType]

# Every shape has an arbitrary rank: a hidden size variable, written Len[S] for a shape variable S. No two shape
# variables are assumed to share a rank.
#
# Shapes: a list of sizes tuple[D1, ..., Dk], with tuple[()] the empty list, a shape variable, or one of the
# following

type Concat[S1: Shape, S2: Shape] = Annotated[tuple[int, ...], S1 + S2]  # pyright: ignore[reportOperatorIssue]
type Reversed[S: Shape] = Annotated[tuple[int, ...], reversed(S)]  # pyright: ignore[reportCallIssue, reportArgumentType]

# Shape with an axis of size D after the axes of S1
type Split[S1: Shape, D: Size, S2: Shape] = Concat[S1, Concat[tuple[D], S2]]

# Types

type Length[D: Size] = Annotated[int, D]
type ShapeOf[S: Shape] = Annotated[tuple[int, ...], S]
type Index[D: Size] = Annotated[tuple[int, ...], D]
type Arr[T, S: Shape] = Annotated[Array[T], S]
type Some[D: Size, T] = Annotated[T, D]

# Primitives

def tabulate[T, S: Shape](
    shape: ShapeOf[S], f: Callable[[Index[Len[S]]], T]
) -> Arr[T, S]: ...
def shape[T, S: Shape](x: Arr[T, S]) -> ShapeOf[S]: ...
def prod[S: Shape](shape: ShapeOf[S]) -> Length[Prod[S]]: ...
def reduce[T, S1: Shape, D: Size, S2: Shape](
    f: Callable[[T, T], T],
    initial: T,
    x: Arr[T, Split[S1, D, S2]],
    axis: Length[Len[S1]],
) -> Arr[T, Concat[S1, S2]]: ...
def filter[T, D: Size, I: Size](
    f: Callable[[T], bool], x: Arr[T, tuple[D]]
) -> Some[I, Arr[T, tuple[I]]]: ...
def transpose[T, S: Shape](x: Arr[T, S]) -> Arr[T, Reversed[S]]: ...

# Prod[S] equal to Prod[S1]
def reshape[T, S: Shape, S1: Shape](shape: ShapeOf[S1], x: Arr[T, S]) -> Arr[T, S1]: ...

# Requires 0 <= start and start + D1 <= D (checked at runtime)
def slice[T, S1: Shape, D: Size, S2: Shape, D1: Size](
    x: Arr[T, Split[S1, D, S2]], axis: Length[Len[S1]], start: int, length: Length[D1]
) -> Arr[T, Split[S1, D1, S2]]: ...
def broadcast[T, S1: Shape, S2: Shape, D: Size](
    x: Arr[T, Concat[S1, S2]], axis: Length[Len[S1]], length: Length[D]
) -> Arr[T, Split[S1, D, S2]]: ...
def size[I: Size](n: int) -> Some[I, Length[I]]: ...

# Library: elementwise

def map[T, U, S: Shape](f: Callable[[T], U], x: Arr[T, S]) -> Arr[U, S]: ...
def zip_with[T, U, V, S: Shape](
    f: Callable[[T, U], V], x: Arr[T, S], y: Arr[U, S]
) -> Arr[V, S]: ...
def add[S: Shape](x: Arr[int, S], y: Arr[int, S]) -> Arr[int, S]: ...
def where[T, S: Shape](c: Arr[bool, S], x: Arr[T, S], y: Arr[T, S]) -> Arr[T, S]: ...

# Library: construction

def full[T, S: Shape](s: ShapeOf[S], c: T) -> Arr[T, S]: ...
def zeros[S: Shape](s: ShapeOf[S]) -> Arr[int, S]: ...
def ones[S: Shape](s: ShapeOf[S]) -> Arr[int, S]: ...
def arange[N: Size](n: Length[N]) -> Arr[int, tuple[N]]: ...
def eye[N: Size](n: Length[N]) -> Arr[int, tuple[N, N]]: ...

# Library: restructuring

def ravel[T, S: Shape](x: Arr[T, S]) -> Arr[T, tuple[Prod[S]]]: ...
def concatenate[T, N: Size, M: Size](
    x: Arr[T, tuple[N]], y: Arr[T, tuple[M]]
) -> Arr[T, tuple[Add[N, M]]]: ...

# Elements of indices less than N
def take[T, N: Size, K: Size](
    x: Arr[T, tuple[N]], indices: Arr[int, tuple[K]]
) -> Arr[T, tuple[K]]: ...

# Library: reductions

def sum[S: Shape](x: Arr[int, S]) -> int: ...
def sum_axis[S1: Shape, N: Size, S2: Shape](
    x: Arr[int, Split[S1, N, S2]], axis: Length[Len[S1]]
) -> Arr[int, Concat[S1, S2]]: ...

# Non-empty
def max[N: Size](x: Arr[int, tuple[N]]) -> int: ...

# Library: linear algebra

def dot[N: Size](x: Arr[int, tuple[N]], y: Arr[int, tuple[N]]) -> int: ...
def matmul[N: Size, K: Size, M: Size](
    x: Arr[int, tuple[N, K]], y: Arr[int, tuple[K, M]]
) -> Arr[int, tuple[N, M]]: ...

# Library: filtering

def extract[T, N: Size, M: Size](
    c: Arr[bool, tuple[N]], x: Arr[T, tuple[N]]
) -> Some[M, Arr[T, tuple[M]]]: ...
