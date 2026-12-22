import Binary
import Maximum
import ValueBridge

namespace CardsPStage2

/-- The domain of codes, including the ordered self-pairs, on both sides. -/
theorem admissible_iff (k : Nat) (C : List (List Bool)) :
    R108.Maximum.Admissible k C ↔ CardsP.BinaryAdmissible k C := by
  constructor
  · rintro ⟨nd, layer, pairs⟩
    refine ⟨nd, layer, ?_⟩
    intro x hx y hy j hj hjn
    have len : y.length = CardsP.width k := (layer y hy).1
    have ne := pairs x hx y hy ⟨j, hjn⟩ hj
    simpa only [len] using ne
  · rintro ⟨nd, layer, pairs⟩
    refine ⟨nd, layer, ?_⟩
    intro x hx y hy j hj
    have len : y.length = CardsP.width k := (layer y hy).1
    rw [len]
    exact pairs x hx y hy j.val hj j.isLt

/-- Specialize the research declaration once and transport both components to
    the fixed blind specification at the same index. -/
theorem research_implies_fixed : CardsP.BinaryP := by
  intro k hk
  obtain ⟨upper, attain⟩ := R108.Maximum.maximum k hk
  have bound_eq := value_eq k hk
  constructor
  · intro C hC
    rw [← bound_eq]
    exact upper C ((admissible_iff k C).2 hC)
  · obtain ⟨C, hC, size⟩ := attain
    exact ⟨C, (admissible_iff k C).1 hC, size.trans bound_eq⟩

#check @R108.Maximum.maximum
#check (research_implies_fixed : CardsP.BinaryP)
#print axioms R108.Maximum.maximum
#print axioms research_implies_fixed

end CardsPStage2
