import CommonTerminal
import FixedTerminalCoefficients

namespace R108.CodeFiber

private theorem binaryCounts (w : Word) : w.count false + w.count true = w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b <;> simp [List.count_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] at * <;> omega

private theorem nodupEraseLoop (xs acc : List Word) (ha : acc.Nodup) :
    (List.eraseDups.loop xs acc).Nodup := by
  induction xs generalizing acc with
  | nil => exact ha.perm (List.reverse_perm acc).symm
  | cons x xs ih =>
    cases he : acc.elem x with
    | true => simpa only [List.eraseDups.loop, he] using ih acc ha
    | false =>
      have hx : x ∉ acc := by simpa using he
      simpa only [List.eraseDups.loop, he] using
        ih (x :: acc) (List.nodup_cons.mpr ⟨hx, ha⟩)

private theorem lengthOfSubset {xs ys : List Word} (hd : xs.Nodup) (h : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp hd
    have hay : a ∈ ys := h (by simp)
    have htail : xs ⊆ ys.erase a := by
      intro w hw
      have hne : w ≠ a := fun he => ha (he ▸ hw)
      exact (List.mem_erase_of_ne hne).mpr (h (List.mem_cons_of_mem _ hw))
    have hle := ih ht htail
    rw [List.length_erase_of_mem hay] at hle
    have hpos := List.length_pos_of_mem hay
    simp only [List.length_cons]
    omega

private theorem fixedFiberLocal (k : Nat) (hk : 1 ≤ k) (C : List Word) (hd : C.Nodup)
    (hw : ∀ w, w ∈ C → Layer (Terminal.full k) 4 w)
    (p : Terminal.Split (Terminal.full k)) (hc : ∀ w, w ∈ C → w ∈ Terminal.ends p) :
    C.length ≤ Terminal.terminalCoeff p (2 * Terminal.zerosHalf k) 4 ∧
      (C.length = Terminal.terminalCoeff p (2 * Terminal.zerosHalf k) 4 ↔
        ∀ w, w ∈ Terminal.ends p → Layer (Terminal.full k) 4 w → w ∈ C) := by
  let z := 2 * Terminal.zerosHalf k
  let E := (Terminal.ends p).filter (fun w => (w.count false == z) && (w.count true == 4))
  have memE (w : Word) : w ∈ E ↔ w ∈ Terminal.ends p ∧ Layer (Terminal.full k) 4 w := by
    simp only [E, List.mem_filter, Bool.and_eq_true, beq_iff_eq]
    have counts := binaryCounts w
    dsimp [Layer, weight, Terminal.full, z, Terminal.zerosHalf]
    constructor
    · rintro ⟨he, hz, ht⟩
      exact ⟨he, by omega, ht⟩
    · rintro ⟨he, hl, ht⟩
      exact ⟨he, by omega, ht⟩
  have covered : C ⊆ E := fun {w} h => (memE w).mpr ⟨hc w h, hw w h⟩
  have distinct : E.Nodup :=
    List.Pairwise.filter _ (nodupEraseLoop _ [] (by simp))
  change C.length ≤ E.length ∧ (C.length = E.length ↔ _)
  have bound := lengthOfSubset hd covered
  refine ⟨bound, ?_, ?_⟩
  · intro eqLen w he hl
    by_cases inside : w ∈ C
    · exact inside
    · have more : w :: C ⊆ E := by
        intro v hv
        rcases List.mem_cons.mp hv with rfl | h
        · exact (memE _).mpr ⟨he, hl⟩
        · exact covered h
      have tooMany := lengthOfSubset (List.nodup_cons.mpr ⟨inside, hd⟩) more
      simp only [List.length_cons] at tooMany
      omega
  · intro sat
    apply Nat.le_antisymm bound (lengthOfSubset distinct ?_)
    intro w h
    exact sat w ((memE w).mp h).1 ((memE w).mp h).2

/-- Assemble the estimate from a fiber comparison on every covering split. -/
theorem codeBoundWith
    (fixedFiber : ∀ (k : Nat), 1 ≤ k → ∀ (C : List R108.Word), C.Nodup →
      (∀ w, w ∈ C → R108.Layer (Terminal.full k) 4 w) →
      ∀ (p : Terminal.Split (Terminal.full k)), (∀ w, w ∈ C → w ∈ Terminal.ends p) →
        C.length ≤ Terminal.terminalCoeff p (2 * Terminal.zerosHalf k) 4 ∧
        (C.length = Terminal.terminalCoeff p (2 * Terminal.zerosHalf k) 4 ↔
          ∀ w, w ∈ Terminal.ends p → R108.Layer (Terminal.full k) 4 w → w ∈ C))
    (k : Nat) (hk : 1 ≤ k) (C : List R108.Word) (hd : C.Nodup)
    (hw : ∀ w, w ∈ C → R108.Layer (Terminal.full k) 4 w)
    (ho : R108.NonOverlap (Terminal.full k) (fun w => w ∈ C)) :
    let n := Terminal.full k
    let h := Terminal.zerosHalf k
    let z := 2*h
    let D := Terminal.den n
    ∃ p : Terminal.Split n,
      let B := Terminal.both n (Terminal.lhs p) (Terminal.rhs p)
      (∀ w, w ∈ C → w ∈ Terminal.ends p) ∧
      B h 2 = D*k ∧
      n*B z 4 + n*D*C.length ≤ D*Terminal.choose n 4 ∧
      (n*B z 4 + n*D*C.length = D*Terminal.choose n 4 ↔
        ∀ w, w ∈ Terminal.ends p → R108.Layer n 4 w → w ∈ C) := by
  obtain ⟨p, hcover⟩ := Common.commonTerminal k hk (fun w => w ∈ C) hw ho
  have hc : ∀ w, w ∈ C → w ∈ Terminal.ends p := fun w hw' => (hcover w hw').1
  obtain ⟨hle, heq⟩ := fixedFiber k hk C hd hw p hc
  obtain ⟨hhalf, hfull⟩ := FixedSplit.fixedTerminalCoefficients k hk p
  have hpos := (Terminal.coefficient_denominators k).2.2.2
  refine ⟨p, hc, hhalf, ?_, ?_⟩
  · exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hle) _) (Nat.le_of_eq hfull)
  · refine Iff.trans ⟨fun e => Nat.mul_left_cancel hpos (Nat.add_left_cancel (e.trans hfull.symm)),
        fun e => ?_⟩ heq
    rw [e]
    exact hfull

/-- One split covers the whole code and witnesses both coefficient conclusions. -/
theorem codeBound (k : Nat) (hk : 1 ≤ k) (C : List R108.Word) (hd : C.Nodup)
    (hw : ∀ w, w ∈ C → R108.Layer (Terminal.full k) 4 w)
    (ho : R108.NonOverlap (Terminal.full k) (fun w => w ∈ C)) :
    let n := Terminal.full k
    let h := Terminal.zerosHalf k
    let z := 2*h
    let D := Terminal.den n
    ∃ p : Terminal.Split n,
      let B := Terminal.both n (Terminal.lhs p) (Terminal.rhs p)
      (∀ w, w ∈ C → w ∈ Terminal.ends p) ∧
      B h 2 = D*k ∧
      n*B z 4 + n*D*C.length ≤ D*Terminal.choose n 4 ∧
      (n*B z 4 + n*D*C.length = D*Terminal.choose n 4 ↔
        ∀ w, w ∈ Terminal.ends p → R108.Layer n 4 w → w ∈ C) :=
  codeBoundWith fixedFiberLocal k hk C hd hw ho

end R108.CodeFiber
