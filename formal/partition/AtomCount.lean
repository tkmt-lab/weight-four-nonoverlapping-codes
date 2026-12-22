import AtomPairSpec

namespace R108.AtomPairs.Count

private def diagonal (h : Nat) : PairCode (h + 1) := ⟨(0, 0), Nat.le_refl 0⟩

private def firstRow (j : Fin h) : PairCode (h + 1) := ⟨(0, j.succ), Nat.zero_le _⟩

private def shift (p : PairCode h) : PairCode (h + 1) :=
  ⟨(p.val.1.succ, p.val.2.succ), Nat.succ_le_succ p.property⟩

/-- Add the row with first index zero, then shift the previous triangle. -/
def pairs : (h : Nat) → List (PairCode h)
  | 0 => []
  | h + 1 => diagonal h :: ((List.finRange h).map firstRow ++ (pairs h).map shift)

theorem mem_pairs {h : Nat} (p : PairCode h) : p ∈ pairs h := by
  induction h with
  | zero => exact Fin.elim0 p.val.1
  | succ h ih =>
    obtain ⟨⟨i, j⟩, hij⟩ := p
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact List.Mem.head _
      | succ j =>
        apply List.Mem.tail
        apply List.mem_append_left
        apply List.mem_map.mpr
        exact ⟨j, by simp [List.finRange, List.mem_ofFn], rfl⟩
    | succ i =>
      cases j using Fin.cases with
      | zero => exact False.elim (Nat.not_succ_le_zero _ hij)
      | succ j =>
        apply List.Mem.tail
        apply List.mem_append_right
        apply List.mem_map.mpr
        let q : PairCode h := ⟨(i, j), Nat.le_of_succ_le_succ hij⟩
        exact ⟨q, ih q, rfl⟩

private theorem map_nodup {l : List α} {f : α → β}
    (inj : ∀ a b, f a = f b → a = b) (hl : l.Nodup) : (l.map f).Nodup := by
  exact List.pairwise_map.mpr (hl.imp fun hne he => hne (inj _ _ he))

private theorem finRange_nodup (h : Nat) : (List.finRange h).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij heq
  apply Nat.ne_of_lt hij
  simpa using congrArg Fin.val heq

theorem nodup_pairs (h : Nat) : (pairs h).Nodup := by
  induction h with
  | zero => simp [pairs]
  | succ h ih =>
    apply List.nodup_cons.mpr
    constructor
    · intro hm
      rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨j, _, heq⟩ := List.mem_map.mp hm
        exact Nat.noConfusion (congrArg (fun p : PairCode (h + 1) => p.val.2.val) heq)
      · obtain ⟨p, _, heq⟩ := List.mem_map.mp hm
        exact Nat.noConfusion (congrArg (fun p : PairCode (h + 1) => p.val.1.val) heq)
    · apply List.pairwise_append.mpr
      refine ⟨?_, ?_, ?_⟩
      · apply map_nodup (fun a b heq => ?_) (finRange_nodup h)
        exact Fin.ext (Nat.succ.inj (congrArg (fun p : PairCode (h + 1) => p.val.2.val) heq))
      · apply map_nodup (fun a b heq => ?_) ih
        apply Subtype.ext
        apply Prod.ext
        · exact Fin.ext (Nat.succ.inj (congrArg (fun p : PairCode (h + 1) => p.val.1.val) heq))
        · exact Fin.ext (Nat.succ.inj (congrArg (fun p : PairCode (h + 1) => p.val.2.val) heq))
      · intro a ha b hb heq
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
        obtain ⟨p, _, rfl⟩ := List.mem_map.mp hb
        exact Nat.noConfusion (congrArg (fun p : PairCode (h + 1) => p.val.1.val) heq)

private def weight (p : PairCode h) : Nat := if p.val.1 = p.val.2 then 1 else 2

private theorem weight_shift (p : PairCode h) : weight (shift p) = weight p := by
  simp [weight, shift, Fin.ext_iff]

private theorem weight_firstRow (i : Fin h) : weight (firstRow i) = 2 := by
  simp [weight, firstRow, Fin.ext_iff]

private theorem sum_append_nat (l r : List Nat) : (l ++ r).sum = l.sum + r.sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, Nat.add_assoc]

theorem sum_pairs (h : Nat) :
    ((pairs h).map (fun p => if p.val.1 = p.val.2 then 1 else 2)).sum = h * h := by
  change ((pairs h).map weight).sum = h * h
  induction h with
  | zero => rfl
  | succ h ih =>
    have hd : weight (diagonal h) = 1 := rfl
    simp only [pairs, List.map_cons, List.map_append, List.map_map, Function.comp_def,
      hd, weight_firstRow, weight_shift, List.sum_cons, sum_append_nat, List.map_const',
      List.sum_replicate_nat, List.length_finRange, ih]
    simp only [Nat.succ_mul, Nat.mul_succ]
    omega

/-- Keep the last occurrence of each value. -/
private def distinct [DecidableEq β] : List β → List β
  | [] => []
  | x :: xs => if x ∈ xs then distinct xs else x :: distinct xs

private theorem mem_distinct [DecidableEq β] (b : β) (xs : List β) :
    b ∈ distinct xs ↔ b ∈ xs := by
  induction xs with
  | nil => simp [distinct]
  | cons x xs ih =>
    by_cases hx : x ∈ xs
    · simp only [distinct, if_pos hx, ih, List.mem_cons]
      exact ⟨Or.inr, fun | .inl e => e.symm ▸ hx | .inr hb => hb⟩
    · simp [distinct, hx, ih]

private theorem nodup_distinct [DecidableEq β] (xs : List β) :
    (distinct xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    by_cases hx : x ∈ xs <;> simp [distinct, hx, ih, mem_distinct]

private theorem distinct_of_nodup [DecidableEq β] {xs : List β} (hn : xs.Nodup) :
    distinct xs = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hx, ht⟩ := List.nodup_cons.mp hn
    simp [distinct, hx, ih ht]

/-- The distinct values of the map on the triangular table. -/
noncomputable def imageList (h : Nat) {β : Type} (g : PairCode h → β) : List β := by
  classical
  exact distinct ((pairs h).map g)

theorem mem_imageList {h : Nat} {β : Type} (g : PairCode h → β) (b : β) :
    b ∈ imageList h g ↔ ∃ p, g p = b := by
  classical
  simp [imageList, mem_distinct, List.mem_map, mem_pairs]

theorem nodup_imageList (h : Nat) {β : Type} (g : PairCode h → β) :
    (imageList h g).Nodup := by
  classical
  exact nodup_distinct _

theorem imageList_of_injective {h : Nat} {β : Type} (g : PairCode h → β)
    (hinj : ∀ p q, g p = g q → p = q) :
    imageList h g = (pairs h).map g := by
  classical
  apply distinct_of_nodup
  exact map_nodup hinj (nodup_pairs h)

/-- Sum the doubled mass once per distinct image. -/
noncomputable def imageMass2 (h : Nat) {β : Type} (g : PairCode h → β)
    (mass₂ : β → Nat) : Nat :=
  ((imageList h g).map mass₂).sum

theorem imageMass2_eq (h : Nat) {β : Type} (g : PairCode h → β) (mass₂ : β → Nat)
    (hinj : ∀ p q, g p = g q → p = q)
    (hweight : ∀ p : PairCode h, mass₂ (g p) = if p.val.1 = p.val.2 then 1 else 2) :
    imageMass2 h g mass₂ = h * h := by
  rw [imageMass2, imageList_of_injective g hinj, List.map_map]
  simp only [Function.comp_def, hweight]
  exact sum_pairs h

-- The identity image retains both coordinates of every pair.
private theorem identityImage (h : Nat) :
    imageList h id = pairs h := by
  simpa using imageList_of_injective (h := h) id (fun _ _ he => he)

example : (imageList 0 id).length = 0 ∧ imageMass2 0 id weight = 0 := by
  simp only [imageMass2, identityImage]
  decide

example : (imageList 1 id).length = 1 ∧ imageMass2 1 id weight = 1 := by
  simp only [imageMass2, identityImage]
  decide

example : (imageList 3 id).length = 6 ∧ imageMass2 3 id weight = 9 := by
  simp only [imageMass2, identityImage]
  decide

example : ((pairs 3).filter (fun p => decide (p.val.1 = p.val.2))).length = 3 ∧
    ((pairs 3).filter (fun p => decide (p.val.1 ≠ p.val.2))).length = 3 := by
  decide

-- With the constant map, all six entries land in the same image.
example : imageList 3 (fun _ => ()) = [()] := by
  classical
  have table : (pairs 3).map (fun _ => ()) = [(), (), (), (), (), ()] := by decide
  simp [imageList, table, distinct]

-- Identifying equal weights preserves the weight law but loses multiplicities.
example : imageMass2 3 weight id = 3 := by
  classical
  have table : (pairs 3).map weight = [1, 2, 2, 1, 2, 1] := by decide
  simp [imageMass2, imageList, table, distinct]

end R108.AtomPairs.Count
