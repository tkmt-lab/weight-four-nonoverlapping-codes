import HalfCount
import JoinCount
import BalanceCount

namespace R108.ConstructionCount

def leftGroup (k : Nat) := BalanceCount.left (HalfCount.words k)
def rightGroup (k : Nat) := BalanceCount.right (HalfCount.words k)

def codewords (k : Nat) (F : List Word) : List Word :=
  JoinCount.C F (leftGroup k) (rightGroup k)

/-- If F enumerates the full strict words exactly once, the balanced construction
    is a non-overlapping weight-four code with the indicated cardinality. -/
theorem balanced_construction (k : Nat) (hk : 1 ≤ k) (F : List Word) (s : Nat)
    (enumF : ∀ w, w ∈ F ↔ FullStrict k w) (hF : F.Nodup) (hs : F.length = s) :
    (codewords k F).Nodup ∧
    (∀ w, w ∈ codewords k F ↔ Construction k (JoinCount.P (leftGroup k))
        (JoinCount.P (rightGroup k)) w) ∧
    (∀ w ∈ codewords k F, Layer (full k) 4 w) ∧
    NonOverlap (full k) (JoinCount.P (codewords k F)) ∧
    (codewords k F).length = s + k ^ 2 / 4 := by
  have strictOfSide (w : Word) (hw : w ∈ leftGroup k ∨ w ∈ rightGroup k) :
      HalfStrict k w :=
    (HalfCount.mem_words_iff k hk w).mp ((BalanceCount.mem_iff _ w).mpr hw)
  have hl : ∀ w ∈ leftGroup k, HalfStrict k w := fun w hw => strictOfSide w (.inl hw)
  have hr : ∀ w ∈ rightGroup k, HalfStrict k w := fun w hw => strictOfSide w (.inr hw)
  have hH := HalfCount.words_nodup k
  obtain ⟨nd, mem, count⟩ := JoinCount.construction_count enumF hs hl hr hF
    (BalanceCount.nodup_left hH) (BalanceCount.nodup_right hH)
  have sep : Separate (JoinCount.P (leftGroup k)) (JoinCount.P (rightGroup k)) :=
    BalanceCount.separate hH
  have nonoverlap := (construction_code hl hr sep).2
  refine ⟨nd, mem, fun w hw => construction_layer hl hr ((mem w).mp hw),
    fun x hx y hy => nonoverlap x ((mem x).mp hx) y ((mem y).mp hy), ?_⟩
  calc
    (codewords k F).length = s + (leftGroup k).length * (rightGroup k).length := count
    _ = s + (HalfCount.words k).length ^ 2 / 4 :=
      congrArg (s + ·) (BalanceCount.length_product (HalfCount.words k))
    _ = s + k ^ 2 / 4 := by rw [HalfCount.words_length]

-- With the unique half-word on the right, no joined word is added.
example (F : List Word) : codewords 1 F = F := (JoinCount.empty_left F (rightGroup 1)).2

-- The first two distinct half-words have exactly one ordered join in this split.
example : JoinCount.words (leftGroup 2) (rightGroup 2) =
    [[false, false, true, false, true, false, false, false, true, true]] := rfl

#print axioms balanced_construction

end R108.ConstructionCount
