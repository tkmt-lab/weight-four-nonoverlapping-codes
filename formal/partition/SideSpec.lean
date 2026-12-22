import Std

namespace R108.Side

abbrev Degree := Nat × Nat

def plus (u v : Degree) : Degree := (u.1 + v.1, u.2 + v.2)
def size (u : Degree) : Nat := u.1 + u.2
def half (k : Nat) : Degree := (2 * k - 1, 2)
def full (k : Nat) : Degree := plus (half k) (half k)

structure Side where
  n : Nat
  wt : Fin n → Degree
  positive : ∀ a, 0 < size (wt a)

abbrev Word (s : Side) := List (Fin s.n)

def comp (s : Side) : Word s → Degree
  | [] => (0, 0)
  | a :: xs => plus (s.wt a) (comp s xs)

def words (s : Side) : Nat → List (Word s)
  | 0 => [[]]
  | r + 1 => (List.finRange s.n).flatMap fun a => (words s r).map (a :: ·)

def bucket (s : Side) (u : Degree) (r : Nat) : List (Word s) :=
  (words s r).filter fun xs => decide (comp s xs = u)

-- A list of exponents represents a sum of monomials, including repeated terms.
def atomPoly (s : Side) : List Degree := (List.finRange s.n).map s.wt

def mulPoly (p q : List Degree) : List Degree :=
  p.flatMap fun a => q.map (plus a)

def powPoly (p : List Degree) : Nat → List Degree
  | 0 => [(0, 0)]
  | r + 1 => mulPoly p (powPoly p r)

def powerCoeff (s : Side) (u : Degree) (r : Nat) : Nat :=
  (powPoly (atomPoly s) r).count u

def lengths (u : Degree) := List.range' 1 (size u)
def denom (u : Degree) : Nat := (lengths u).foldr Nat.mul 1

-- The truncated rational coefficient is logNum / denom, interpreted over ℚ.
def logNum (s : Side) (u : Degree) : Nat :=
  ((lengths u).map fun r => powerCoeff s u r * (denom u / r)).sum

def rotations {s : Side} (xs : Word s) : List (Word s) :=
  (List.range xs.length).map fun j => xs.rotateLeft j

def reads {s : Side} (xs : Word s) := (rotations xs).eraseDups
def stab {s : Side} (xs : Word s) : Nat := (rotations xs).count xs
def repr {s : Side} (xs : Word s) : Word s :=
  (rotations xs).foldl (fun x y => if x ≤ y then x else y) xs

def reps (s : Side) (u : Degree) (r : Nat) : List (Word s) :=
  ((bucket s u r).map repr).eraseDups

def circles (s : Side) (u : Degree) : List (Word s) :=
  (lengths u).flatMap (reps s u)

-- Interfaces for the three workers. These definitions state obligations.
def CoeffSpec : Prop :=
  (∀ s u r, powerCoeff s u r = (bucket s u r).length) ∧
  (∀ s u r, size u < r → powerCoeff s u r = 0) ∧
  (∀ u, 0 < denom u) ∧
  (∀ u r, r ∈ lengths u → (denom u / r) * r = denom u)

def OrbitSpec : Prop :=
  ∀ (s : Side) (xs : Word s), xs ≠ [] →
    0 < stab xs ∧ (reads xs).length * stab xs = xs.length ∧
    stab xs ∣ (comp s xs).1 ∧ stab xs ∣ (comp s xs).2

def EnumSpec : Prop :=
  (∀ (s : Side) (k : Nat), 1 ≤ k → ∀ u, u = half k ∨ u = full k →
    (circles s u).Nodup ∧
    (∀ p, p ∈ circles s u ↔ p ≠ [] ∧ comp s p = u ∧ repr p = p) ∧
    (∀ (xs : Word s), xs ≠ [] → comp s xs = u →
      ∃ p ∈ circles s u, xs ∈ reads p ∧
        ∀ q ∈ circles s u, xs ∈ reads q → q = p) ∧
    (∀ r, r ∈ lengths u →
      (reps s u r).all (fun p => decide (p.length = r ∧ comp s p = u)) = true ∧
      (bucket s u r).length =
        ((reps s u r).map fun p => (reads p).length).sum)) ∧
  (∀ k d, 1 ≤ k → 0 < d → ∀ (u : Degree), d ∣ u.1 → d ∣ u.2 →
    (u = half k → d = 1) ∧ (u = full k → d = 1 ∨ d = 2))

def Identification : Prop :=
  ∀ s k, 1 ≤ k →
    logNum s (half k) = denom (half k) * (circles s (half k)).length ∧
    2 * logNum s (full k) = denom (full k) *
      ((circles s (full k)).map fun p => 2 / stab p).sum

end R108.Side
