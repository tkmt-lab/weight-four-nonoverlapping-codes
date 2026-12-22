import Std

namespace R108.AtomPairs

/-- Each value of α identifies a concrete atom on one side of the partition. -/
structure Alphabet (α : Type) where
  zeros : α → Nat
  ones : α → Nat
  positive : ∀ a, 0 < zeros a + ones a

abbrev Word (α : Type) := List α

def nZeros (A : Alphabet α) (w : Word α) : Nat := (w.map A.zeros).sum
def nOnes (A : Alphabet α) (w : Word α) : Nat := (w.map A.ones).sum

def Half (A : Alphabet α) (k : Nat) (w : Word α) : Prop :=
  nZeros A w = 2 * k - 1 ∧ nOnes A w = 2

def height (A : Alphabet α) (k : Nat) (w : Word α) : Int :=
  2 * (nZeros A w : Int) - ((2 * k - 1 : Nat) : Int) * (nOnes A w : Int)

def Strict (A : Alphabet α) (k : Nat) (w : Word α) : Prop :=
  ∀ i : Fin w.length, 0 < i.val → 0 < height A k (w.take i.val)

def IsMin (A : Alphabet α) (k : Nat) (w : Word α) (i : Fin w.length) : Prop :=
  ∀ j : Fin w.length, height A k (w.take i.val) ≤ height A k (w.take j.val)

def rot (w : Word α) (i : Nat) : Word α := w.drop i ++ w.take i

/-- A nonempty oriented circle is represented by its set of atom readings. -/
abbrev Circle (α : Type) := Word α → Prop

def orbit (w : Word α) : Circle α := fun u => ∃ i : Fin w.length, rot w i.val = u

def stabSize [DecidableEq α] (w : Word α) : Nat :=
  ((List.range w.length).filter fun i => decide (rot w i = w)).length

/-- Used only on circles in the concatenation image, whose stabilizer divides two. -/
noncomputable def twiceMass [inst : DecidableEq α] (c : Circle α) : Nat := by
  classical
  exact if hc : ∃ w, c w then 2 / @stabSize α inst (Classical.choose hc) else 0

abbrev PairCode (h : Nat) := {p : Fin h × Fin h // p.1.val ≤ p.2.val}

def joinImage (f : Fin h → Word α) (p : PairCode h) : Circle α :=
  orbit (f p.val.1 ++ f p.val.2)

end R108.AtomPairs
