import JoinedCodeBound
import FixedSideCircles
import Side
import Arithmetic
import Attainment

namespace R108.Maximum

/-- The split and both of its side estimates are chosen inside the upper bound. -/
theorem upper (k : Nat) (hk : 1 ≤ k) (C : List Word) (hC : Admissible k C) :
    C.length ≤ M k := by
  obtain ⟨hd, hw, ho⟩ := hC
  have hn : Terminal.full k = 4*k+2 := by unfold Terminal.full; omega
  obtain ⟨p, _, _, hbound, _⟩ := CodeFiber.joinedCodeBound k hk C hd
    (by simpa only [hn] using hw) (by simpa only [hn] using ho)
  obtain ⟨hab, htotal⟩ := SideFibers.fixedSideCircles k hk p
  have hleft := sideSquare (SideFibers.leftSide p) k hk
  have hright := sideSquare (SideFibers.rightSide p) k hk
  have hexact := (FixedSplit.fixedTerminalCoefficients k hk p).2
  rw [← hexact] at hbound
  have hterm := Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_left hbound)
    (Terminal.coefficient_denominators k).2.2.2
  exact coefficientUpper hk hab hleft hright hterm htotal

/-- The maximum number of distinct weight-four words, including the self-pair tests. -/
theorem maximum (k : Nat) (hk : 1 ≤ k) :
    (∀ C : List Word, Admissible k C → C.length ≤ M k) ∧
    (∃ C : List Word, Admissible k C ∧ C.length = M k) :=
  ⟨upper k hk, attainment k hk⟩

#check @maximum
#print axioms maximum

end R108.Maximum
