import CommonTerminal

namespace R108.CodeFiber

private theorem count_sum (w : Word) : w.count false + w.count true = w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [List.count_cons] <;> omega

private def weightFour (k : Nat) (p : Terminal.Split (Terminal.full k)) : List Word :=
  (Terminal.ends p).filter fun w =>
    (w.count false == 2 * Terminal.zerosHalf k) && (w.count true == 4)

private theorem mem_weightFour {k : Nat} (hk : 1 ≤ k) (p : Terminal.Split (Terminal.full k))
    (w : Word) : w ∈ weightFour k p ↔ w ∈ Terminal.ends p ∧ R108.Layer (Terminal.full k) 4 w := by
  have hs := count_sum w
  have hz : 2 * Terminal.zerosHalf k + 4 = Terminal.full k := by
    unfold Terminal.zerosHalf Terminal.full
    omega
  simp only [weightFour, List.mem_filter, Bool.and_eq_true, beq_iff_eq, Layer, weight]
  constructor
  · rintro ⟨hm, hf, ht⟩
    exact ⟨hm, by omega, ht⟩
  · rintro ⟨hm, hl, ht⟩
    exact ⟨hm, by omega, ht⟩

private theorem nodup_loop (xs acc : List Word) (ha : acc.Nodup) :
    (List.eraseDups.loop xs acc).Nodup := by
  induction xs generalizing acc with
  | nil => simpa only [List.eraseDups.loop] using ha.perm (List.reverse_perm acc).symm
  | cons w ws ih =>
    cases he : acc.elem w with
    | true => simpa only [List.eraseDups.loop, he] using ih acc ha
    | false =>
      have hw : w ∉ acc := by simpa using he
      simpa only [List.eraseDups.loop, he] using ih (w :: acc) (List.nodup_cons.mpr ⟨hw, ha⟩)

private theorem length_le_of_subset {α : Type} {A B : List α} (hd : A.Nodup) (sub : A ⊆ B) :
    A.length ≤ B.length := by
  induction A generalizing B with
  | nil => simp
  | cons a as ih =>
    obtain ⟨ha, hn⟩ := List.nodup_cons.mp hd
    obtain ⟨l, r, rfl⟩ := List.append_of_mem (sub (by simp : a ∈ a :: as))
    have hl := ih hn (B := l ++ r) (by
      intro w hw
      have hne : w ≠ a := fun e => ha (e ▸ hw)
      have hm := sub (List.mem_cons_of_mem a hw)
      simpa [List.mem_append, List.mem_cons, hne] using hm)
    simp only [List.length_cons, List.length_append] at *
    omega

/-- Compare a code with the weight-four terminal layer of any split covering that code. -/
theorem fixedFiber (k : Nat) (hk : 1 ≤ k) (C : List R108.Word) (hd : C.Nodup)
    (hw : ∀ w, w ∈ C → R108.Layer (Terminal.full k) 4 w)
    (p : Terminal.Split (Terminal.full k)) (hc : ∀ w, w ∈ C → w ∈ Terminal.ends p) :
    C.length ≤ Terminal.terminalCoeff p (2 * Terminal.zerosHalf k) 4 ∧
      (C.length = Terminal.terminalCoeff p (2 * Terminal.zerosHalf k) 4 ↔
        ∀ w, w ∈ Terminal.ends p → R108.Layer (Terminal.full k) 4 w → w ∈ C) := by
  let W := weightFour k p
  have ends_nd : (Terminal.ends p).Nodup :=
    nodup_loop (Terminal.candidates p.l p.r (Terminal.full k)) [] (by simp)
  have W_nd : W.Nodup := List.Pairwise.filter _ ends_nd
  have sub : C ⊆ W := fun {w} hm => (mem_weightFour hk p w).2 ⟨hc w hm, hw w hm⟩
  change C.length ≤ W.length ∧ (C.length = W.length ↔ _)
  have le := length_le_of_subset hd sub
  refine ⟨le, ?_, ?_⟩
  · intro eqLen w he hl
    have hm := (mem_weightFour hk p w).2 ⟨he, hl⟩
    apply Decidable.byContradiction
    intro h
    have longer : (w :: C).length ≤ W.length :=
      length_le_of_subset (List.nodup_cons.mpr ⟨h, hd⟩)
        (List.cons_subset.mpr ⟨hm, sub⟩)
    simp only [List.length_cons] at longer
    omega
  · intro sat
    apply Nat.le_antisymm le (length_le_of_subset W_nd ?_)
    intro w hm
    obtain ⟨he, hl⟩ := (mem_weightFour hk p w).1 hm
    exact sat w he hl

/-- One witness covers the entire code and gives both cardinality conclusions. -/
theorem commonFiber (k : Nat) (hk : 1 ≤ k) (C : List R108.Word) (hd : C.Nodup)
    (hw : ∀ w, w ∈ C → R108.Layer (Terminal.full k) 4 w)
    (ho : R108.NonOverlap (Terminal.full k) (fun w => w ∈ C)) :
    ∃ p : Terminal.Split (Terminal.full k),
      (∀ w, w ∈ C → w ∈ Terminal.ends p) ∧
      C.length ≤ Terminal.terminalCoeff p (2 * Terminal.zerosHalf k) 4 ∧
      (C.length = Terminal.terminalCoeff p (2 * Terminal.zerosHalf k) 4 ↔
        ∀ w, w ∈ Terminal.ends p → R108.Layer (Terminal.full k) 4 w → w ∈ C) := by
  obtain ⟨p, covered⟩ := Common.commonTerminal k hk (fun w => w ∈ C) hw ho
  have hc : ∀ w, w ∈ C → w ∈ Terminal.ends p := fun w hm => (covered w hm).1
  exact ⟨p, hc, fixedFiber k hk C hd hw p hc⟩

#check @fixedFiber
#print axioms fixedFiber
#check @commonFiber
#print axioms commonFiber

end R108.CodeFiber
