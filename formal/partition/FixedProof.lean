import CutUniqueness
import TerminalCoefficients

open R108.Terminal

namespace R108.FixedSplit

theorem cutUniqueOf {N : Nat} (p : Split N) (D : R108.Partition N)
    (h : ∀ (t i : Nat) (w : List Bool),
      w ∈ joins p.l p.r t i ↔ R108.P D.L D.R t i w) : CutUnique p := by
  intro t _ htN i j hi hit hj hjt w wi wj
  exact R108.position_unique D htN hi hit hj hjt ((h t i w).mp wi) ((h t j w).mp wj)

example (k : Nat) (hk : 1 ≤ k) (p : Split (full k)) (D : R108.Partition (full k))
    (h : ∀ (t i : Nat) (w : List Bool),
      w ∈ joins p.l p.r t i ↔ R108.P D.L D.R t i w) : Result k p :=
  _root_.terminalCoefficients k hk p (cutUniqueOf p D h)

end R108.FixedSplit
