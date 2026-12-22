import Gate

namespace R108.Containing

def Pre (C : Family) (z : Word) : Prop :=
  ∃ w, C w ∧ ProperPrefix z w

def Suf (C : Family) (z : Word) : Prop :=
  ∃ w, C w ∧ ProperSuffix z w

theorem pre_suf_disjoint {n C} (hl : FixedLength n C) (hn : NonOverlap n C)
    {z} : Pre C z → Suf C z → False := by
  rintro ⟨x, hx, hp⟩ ⟨y, hy, hs⟩
  exact ((pairOK_iff_no_border (hl x hx) (hl y hy)).mp (hn x hx y hy)) ⟨z, hp, hs⟩

/-- A fixed rule for the first letter, also when the family is empty. -/
noncomputable def orientation (C : Family) : Bool := by
  classical
  exact if Pre C [true] then true else false

@[simp] theorem orientation_empty : orientation (fun _ => False) = false := by
  classical
  simp [orientation, Pre]

private theorem singleton_of_length_one {l : Word} (h : l.length = 1) :
    ∃ a, l = [a] := by
  cases l with
  | nil => simp at h
  | cons a t =>
    cases t with
    | nil => exact ⟨a, rfl⟩
    | cons b u => simp at h

private theorem endpoint_letters {w : Word} (hw : 2 ≤ w.length) :
    (∃ a : Bool, ProperPrefix [a] w) ∧ (∃ b : Bool, ProperSuffix [b] w) := by
  have ht : (w.take 1).length = 1 := by
    rw [List.length_take, Nat.min_eq_left (by omega)]
  have hd : (w.drop (w.length - 1)).length = 1 := by
    rw [List.length_drop]
    omega
  obtain ⟨a, ha⟩ := singleton_of_length_one ht
  obtain ⟨b, hb⟩ := singleton_of_length_one hd
  exact ⟨⟨a, ⟨by simp, hw, ha⟩⟩, ⟨b, ⟨by simp, hw, hb⟩⟩⟩

/-- Disjoint, populated subsets of the two letters must be opposite singletons. -/
theorem orientation_spec {n C} (hn : 2 ≤ n) (hl : FixedLength n C)
    (ho : NonOverlap n C) :
    (∀ a : Bool, Pre C [a] → a = orientation C) ∧
    (∀ a : Bool, Suf C [a] → a = !(orientation C)) := by
  classical
  have different {a b : Bool} (hp : Pre C [a]) (hs : Suf C [b]) : a ≠ b := by
    rintro rfl
    exact pre_suf_disjoint hl ho hp hs
  have same_first {a b : Bool} (ha : Pre C [a]) (hb : Pre C [b]) : a = b := by
    obtain ⟨w, hw, hwPre⟩ := ha
    obtain ⟨d, hd⟩ := (endpoint_letters (w := w) (by rw [hl w hw]; exact hn)).2
    have hs : Suf C [d] := ⟨w, hw, hd⟩
    have had := Bool.eq_not_of_ne (different (a := a) ⟨w, hw, hwPre⟩ hs)
    exact had.trans (Bool.eq_not_of_ne (different hb hs)).symm
  have first (a : Bool) (hp : Pre C [a]) : a = orientation C := by
    cases a with
    | true => simp [orientation, hp]
    | false =>
      have ht : ¬ Pre C [true] := fun h => Bool.noConfusion (same_first hp h)
      simp [orientation, ht]
  refine ⟨first, ?_⟩
  rintro b ⟨w, hw, hb⟩
  obtain ⟨a, ha⟩ := (endpoint_letters (w := w) (by rw [hl w hw]; exact hn)).1
  have hp : Pre C [a] := ⟨w, hw, ha⟩
  rw [← first a hp]
  exact Bool.eq_not_of_ne (Ne.symm (different hp (b := b) ⟨w, hw, hb⟩))

theorem codeword_endpoints {n C} (hn : 2 ≤ n) (hl : FixedLength n C)
    (ho : NonOverlap n C) {w} (hw : C w) :
    ProperPrefix [orientation C] w ∧ ProperSuffix [!(orientation C)] w := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := endpoint_letters (w := w) (by rw [hl w hw]; exact hn)
  obtain ⟨hp, hs⟩ := orientation_spec hn hl ho
  exact ⟨hp a ⟨w, hw, ha⟩ ▸ ha, hs b ⟨w, hw, hb⟩ ▸ hb⟩

end R108.Containing
