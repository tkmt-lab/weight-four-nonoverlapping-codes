import R108TerminalBase
import Factors

namespace R108.FixedSplit

open R108.Terminal

private theorem joins_mem (l r : Layer) (t i : Nat) (w : List Bool) :
    w ∈ joins l r t i ↔ R108.P (fun s u => u ∈ l s) (fun s v => v ∈ r s) t i w := by
  constructor
  · intro hw
    obtain ⟨u, hu, huv⟩ := List.mem_flatMap.mp hw
    obtain ⟨v, hv, heq⟩ := List.mem_map.mp huv
    exact ⟨u, v, hu, hv, heq.symm⟩
  · rintro ⟨u, v, hu, hv, rfl⟩
    exact List.mem_flatMap.mpr ⟨u, hu, List.mem_map.mpr ⟨v, hv, rfl⟩⟩

private theorem candidates_mem (l r : Layer) (t : Nat) (w : List Bool) :
    w ∈ candidates l r t ↔ R108.C (fun s u => u ∈ l s) (fun s v => v ∈ r s) t w := by
  constructor
  · intro hw
    obtain ⟨j, hj, hw'⟩ := List.mem_flatMap.mp hw
    have hj' := List.mem_range.mp hj
    exact ⟨j + 1, by omega, by omega, (joins_mem l r t (j + 1) w).mp hw'⟩
  · rintro ⟨i, hi, hit, hw⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    exact List.mem_flatMap.mpr
      ⟨j, List.mem_range.mpr (by omega), (joins_mem l r t (j + 1) w).mpr hw⟩

private theorem first_layers {N : Nat} (p : Split N) :
    let b := decide ([true] ∈ p.l 1)
    p.l 1 = [[b]] ∧ p.r 1 = [[!b]] := by
  rcases p.firstLayer with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;> simp [hl, hr]

private theorem singleton_mem {xs : List (List Bool)} {x : List Bool}
    (h : xs = [x]) (w : List Bool) : w ∈ xs ↔ w = x := by
  simp [h]

/-- Read each layer as membership in the original list of binary words. -/
def toPartition {N : Nat} (p : Split N) : R108.Partition N where
  b := decide ([true] ∈ p.l 1)
  L s w := w ∈ p.l s
  R s w := w ∈ p.r s
  leftLength := fun {_ _} _ _ h => (p.lenL _ _ h).2.2
  rightLength := fun {_ _} _ _ h => (p.lenR _ _ h).2.2
  firstLeft w := singleton_mem (first_layers p).1 w
  firstRight w := singleton_mem (first_layers p).2 w
  disjoint := fun {_ _} _ _ => p.disjoint _ _
  cover := fun {s w} hs hn => (p.cover s hs hn w).trans (candidates_mem p.l p.r s w)

theorem left_iff {N : Nat} (p : Split N) (s : Nat) (w : List Bool) :
    (toPartition p).L s w ↔ w ∈ p.l s := Iff.rfl

theorem right_iff {N : Nat} (p : Split N) (s : Nat) (w : List Bool) :
    (toPartition p).R s w ↔ w ∈ p.r s := Iff.rfl

theorem joins_iff {N : Nat} (p : Split N) (t i : Nat) (w : List Bool) :
    w ∈ joins p.l p.r t i ↔ R108.P (toPartition p).L (toPartition p).R t i w :=
  joins_mem p.l p.r t i w

theorem candidates_iff {N : Nat} (p : Split N) (t : Nat) (w : List Bool) :
    w ∈ candidates p.l p.r t ↔ R108.C (toPartition p).L (toPartition p).R t w :=
  candidates_mem p.l p.r t w

private theorem eraseLoop_mem (w : List Bool) (xs seen : List (List Bool)) :
    w ∈ List.eraseDups.loop xs seen ↔ w ∈ xs ∨ w ∈ seen := by
  induction xs generalizing seen with
  | nil => simp [List.eraseDups.loop]
  | cons a xs ih =>
    cases he : seen.elem a with
    | false =>
      simp only [List.eraseDups.loop, he, ih, List.mem_cons]
      simp only [or_assoc, or_left_comm]
    | true =>
      have ha : a ∈ seen := by simpa using he
      simp only [List.eraseDups.loop, he, ih, List.mem_cons]
      constructor
      · intro hw
        exact hw.imp Or.inr id
      · rintro ((rfl | hx) | hs)
        · exact Or.inr ha
        · exact Or.inl hx
        · exact Or.inr hs

theorem ends_iff {N : Nat} (p : Split N) (w : List Bool) :
    w ∈ ends p ↔ R108.C (toPartition p).L (toPartition p).R N w := by
  simpa only [ends, List.eraseDups, eraseLoop_mem, List.not_mem_nil, or_false] using
    (candidates_iff p N w)

end R108.FixedSplit
