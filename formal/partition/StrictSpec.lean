import Gate

namespace R108.FullCount

structure Quad where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  deriving DecidableEq, Repr

def Valid (k : Nat) (q : Quad) : Prop :=
  1 ≤ q.a ∧ q.a < q.b ∧ q.b < q.c ∧ q.c < q.d ∧ q.d ≤ full k

def good (k : Nat) (q : Quad) : Bool :=
  decide (k + 1 ≤ q.a ∧ 2*k + 2 ≤ q.b ∧ 3*k + 2 ≤ q.c ∧ q.d = full k)

def encode (k : Nat) (q : Quad) : Word :=
  List.replicate (q.a - 1) false ++ [true] ++
  List.replicate (q.b - q.a - 1) false ++ [true] ++
  List.replicate (q.c - q.b - 1) false ++ [true] ++
  List.replicate (q.d - q.c - 1) false ++ [true] ++
  List.replicate (full k - q.d) false

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, r + 1 => binom n r + binom n (r + 1)

def target (k : Nat) : Nat :=
  let n := full k
  (binom n 4 - binom (n / 2) 2) / n - binom k 2

end R108.FullCount
