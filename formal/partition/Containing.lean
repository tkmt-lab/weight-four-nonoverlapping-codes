import Orientation
import Partition
import Reduction

namespace R108.Containing

/-- Both the orientation and the intermediate coloring are fixed by the whole code. -/
noncomputable def forCode (n : Nat) (C : Family) : Partition n :=
  canonical n (orientation C) (Pre C)

/-- The same partition contains each codeword of an arbitrary fixed-length code. -/
theorem forCode_contains {n : Nat} {C : Family} (hn : 2 ≤ n)
    (hl : FixedLength n C) (ho : NonOverlap n C) :
    Legal (forCode n C) ∧ ∀ w, C w → (forCode n C).terminal w := by
  refine ⟨canonical_legal hn _ _, ?_⟩
  intro w hw
  have len := hl w hw
  let L := Piece n (orientation C) (Pre C) true
  let R := Piece n (orientation C) (Pre C) false
  have ends := orientation_spec hn hl ho
  have front (p : Word) (hp : ProperPrefix p w) (h : L p ∨ R p) : L p := by
    rcases h with h | h
    · exact h
    · have pref : Pre C p := ⟨w, hw, hp⟩
      rcases right_cases h with eq | away
      · rw [eq] at pref
        have clash := ends.1 _ pref
        cases e : orientation C <;> simp [e] at clash
      · exact (away pref).elim
  have back (p : Word) (hp : ProperSuffix p w) (h : L p ∨ R p) : R p := by
    rcases h with h | h
    · have suff : Suf C p := ⟨w, hw, hp⟩
      rcases left_cases h with eq | pref
      · rw [eq] at suff
        have clash := ends.2 _ suff
        cases e : orientation C <;> simp [e] at clash
      · exact (pre_suf_disjoint hl ho pref suff).elim
    · exact h
  obtain ⟨a, b, ha, hb, cut⟩ := reduceWord (L := L) (R := R) (w := w)
    (by omega) (piece_single n (orientation C) (Pre C)) front back
    (fun _ _ h₁ h₂ hlt => piece_merge h₁ h₂ (by simpa [len] using hlt))
  rw [cut] at len ⊢
  exact mem_terminal ha hb len

/-- R108: every admissible weight-four code is contained in one legal terminal layer. -/
theorem containing_partition (k : Nat) (hk : 1 ≤ k) (C : Family)
    (hw : ∀ w, C w → Layer (4*k+2) 4 w) (ho : NonOverlap (4*k+2) C) :
    ∃ π : Partition (4*k+2), Legal π ∧
      ∀ w, C w → π.terminal w ∧ Layer (4*k+2) 4 w := by
  obtain ⟨legal, contains⟩ := forCode_contains (C := C) (n := 4*k+2)
    (by omega) (fun w h => (hw w h).1) ho
  exact ⟨forCode _ C, legal, fun w h => ⟨contains w h, hw w h⟩⟩

end R108.Containing
