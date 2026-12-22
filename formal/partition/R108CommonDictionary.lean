import R108CommonAPI

namespace R108.Common

/-- All binary words of length s, with the false-headed block first. -/
def words : Nat → List Word
  | 0 => [[]]
  | s + 1 => (words s).map (List.cons false) ++ (words s).map (List.cons true)

theorem mem_words (s : Nat) (w : Word) : w ∈ words s ↔ w.length = s := by
  induction s generalizing w with
  | zero => cases w <;> simp [words]
  | succ s ih =>
    cases w with
    | nil => simp [words, List.mem_map]
    | cons b w => cases b <;> simp [words, List.mem_map, ih]

theorem words_nodup (s : Nat) : (words s).Nodup := by
  induction s with
  | zero => simp [words]
  | succ s ih =>
    have block (b : Bool) : ((words s).map (List.cons b)).Nodup :=
      List.Pairwise.map (List.cons b) (fun _ _ h e => h (List.cons.inj e).2) ih
    apply List.pairwise_append.mpr
    refine ⟨block false, block true, ?_⟩
    intro x hx y hy
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hy
    simp

/-- Only this filter requires a decision for an arbitrary proposition. -/
private noncomputable def selectWords (P : Word → Prop) (s : Nat) : List Word := by
  classical
  exact (words s).filter (fun w => decide (P w))

private theorem mem_selectWords (P : Word → Prop) (s : Nat) (w : Word) :
    w ∈ selectWords P s ↔ w.length = s ∧ P w := by
  classical
  simp [selectWords, List.mem_filter, mem_words]

private theorem selectWords_nodup (P : Word → Prop) (s : Nat) :
    (selectWords P s).Nodup := List.Pairwise.filter _ (words_nodup s)

/-- Represent both predicates of the same legal partition at every index. -/
noncomputable def makeDict : Factory := fun {_} π hπ => {
  l := fun s => selectWords (π.left s) s
  r := fun s => selectWords (π.right s) s
  memL := fun s w => (mem_selectWords _ s w).trans
    ⟨And.right, fun h => ⟨(hπ.leftRange s w h).1, h⟩⟩
  memR := fun s w => (mem_selectWords _ s w).trans
    ⟨And.right, fun h => ⟨(hπ.rightRange s w h).1, h⟩⟩
  nodupL := fun s => selectWords_nodup _ s
  nodupR := fun s => selectWords_nodup _ s
}

private theorem singleton_of_mem {α : Type} {xs : List α} {a : α}
    (nd : xs.Nodup) (mem : ∀ x, x ∈ xs ↔ x = a) : xs = [a] := by
  cases xs with
  | nil => exact False.elim (List.not_mem_nil ((mem a).mpr rfl))
  | cons x tail =>
    have hx := (mem x).mp List.mem_cons_self
    subst x
    have ht : tail = [] := List.eq_nil_iff_forall_not_mem.mpr (by
      intro y hy
      have he := (mem y).mp (List.mem_cons_of_mem _ hy)
      exact (List.nodup_cons.mp nd).1 (he ▸ hy))
    rw [ht]

namespace Dict

variable {n : Nat} {π : Containing.Partition n} (D : Dict π)

theorem leftRange (hπ : Containing.Legal π) {s : Nat} {w : Word} (hm : w ∈ D.l s) :
    w.length = s ∧ 0 < s ∧ s < n := hπ.leftRange s w ((D.memL s w).mp hm)

theorem rightRange (hπ : Containing.Legal π) {s : Nat} {w : Word} (hm : w ∈ D.r s) :
    w.length = s ∧ 0 < s ∧ s < n := hπ.rightRange s w ((D.memR s w).mp hm)

theorem leftOne (hπ : Containing.Legal π) : D.l 1 = [[π.bit]] :=
  singleton_of_mem (D.nodupL 1) (fun w => (D.memL 1 w).trans (hπ.leftOne w))

theorem rightOne (hπ : Containing.Legal π) : D.r 1 = [[!π.bit]] :=
  singleton_of_mem (D.nodupR 1) (fun w => (D.memR 1 w).trans (hπ.rightOne w))

theorem leftEmpty {s : Nat} (h : ∀ w, ¬ π.left s w) : D.l s = [] :=
  List.eq_nil_iff_forall_not_mem.mpr (fun w hm => h w ((D.memL s w).mp hm))

theorem rightEmpty {s : Nat} (h : ∀ w, ¬ π.right s w) : D.r s = [] :=
  List.eq_nil_iff_forall_not_mem.mpr (fun w hm => h w ((D.memR s w).mp hm))

theorem leftZero (hπ : Containing.Legal π) : D.l 0 = [] :=
  D.leftEmpty (fun w hw => (Nat.lt_irrefl 0) (hπ.leftRange 0 w hw).2.1)

theorem rightZero (hπ : Containing.Legal π) : D.r 0 = [] :=
  D.rightEmpty (fun w hw => (Nat.lt_irrefl 0) (hπ.rightRange 0 w hw).2.1)

theorem leftOfLe (hπ : Containing.Legal π) {s : Nat} (hs : n ≤ s) : D.l s = [] :=
  D.leftEmpty (fun w hw => (Nat.not_lt_of_ge hs) (hπ.leftRange s w hw).2.2)

theorem rightOfLe (hπ : Containing.Legal π) {s : Nat} (hs : n ≤ s) : D.r s = [] :=
  D.rightEmpty (fun w hw => (Nat.not_lt_of_ge hs) (hπ.rightRange s w hw).2.2)

end Dict
end R108.Common
