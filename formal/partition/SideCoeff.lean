import SideSpec

namespace R108.Side.Coeff

private theorem mem_ids {n : Nat} (a : Fin n) : a ∈ List.finRange n := by
  exact List.mem_iff_getElem.mpr ⟨a.val, by simp, by simp⟩

private theorem ids_nodup (n : Nat) : (List.finRange n).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij heq
  have h := congrArg Fin.val heq
  simp at h
  omega

theorem mem_words_iff_length (s : Side) (r : Nat) (xs : Word s) :
    xs ∈ words s r ↔ xs.length = r := by
  induction r generalizing xs with
  | zero => simp [words]
  | succ r ih =>
    cases xs with
    | nil => simp [words, List.mem_flatMap, List.mem_map]
    | cons a ys =>
      simp [words, List.mem_flatMap, List.mem_map, mem_ids, ih]

theorem words_nodup (s : Side) (r : Nat) : (words s r).Nodup := by
  induction r with
  | zero => simp [words]
  | succ r ih =>
    unfold words
    apply List.pairwise_flatMap.mpr
    constructor
    · intro a ha
      simpa [List.Nodup, List.pairwise_map] using ih
    · apply (ids_nodup s.n).imp
      intro a b hab l hl t ht
      obtain ⟨as, _, rfl⟩ := List.mem_map.mp hl
      obtain ⟨bs, _, rfl⟩ := List.mem_map.mp ht
      intro h
      exact hab (List.cons.inj h).1

/-- Distributivity enumerates the same ordered choices of concrete IDs as words. -/
theorem powPoly_eq_map_comp (s : Side) (r : Nat) :
    powPoly (atomPoly s) r = (words s r).map (comp s) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [powPoly, ih]
    simp only [mulPoly, words, atomPoly, List.flatMap_map, List.map_flatMap,
      List.map_map, Function.comp_def, comp]

private theorem count_comp_eq_length_filter (s : Side) (u : Degree) (ws : List (Word s)) :
    (ws.map (comp s)).count u = (ws.filter fun w => decide (comp s w = u)).length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    by_cases h : comp s w = u
    · simp [h, ih, List.count_cons, Nat.add_comm]
    · simp [h, Ne.symm h, ih, List.count_cons]

theorem powerCoeff_eq_bucket_length (s : Side) (u : Degree) (r : Nat) :
    powerCoeff s u r = (bucket s u r).length := by
  rw [powerCoeff, powPoly_eq_map_comp]
  exact count_comp_eq_length_filter s u (words s r)

private theorem foldMul_pos (rs : List Nat) (h : ∀ r ∈ rs, 0 < r) :
    0 < rs.foldr Nat.mul 1 := by
  induction rs with
  | nil => decide
  | cons a rs ih =>
    exact Nat.mul_pos (h a (by simp)) (ih (fun r hr => h r (by simp [hr])))

private theorem dvd_foldMul_of_mem (rs : List Nat) (r : Nat) (h : r ∈ rs) :
    r ∣ rs.foldr Nat.mul 1 := by
  induction rs with
  | nil => simp at h
  | cons a rs ih =>
    rcases List.mem_cons.mp h with heq | htail
    · subst r
      exact ⟨_, rfl⟩
    · obtain ⟨q, hq⟩ := ih htail
      refine ⟨a * q, ?_⟩
      change a * rs.foldr Nat.mul 1 = r * (a * q)
      rw [hq, Nat.mul_left_comm]

theorem denom_pos (u : Degree) : 0 < denom u := by
  apply foldMul_pos
  intro r hr
  exact (List.mem_range'_1.mp hr).1

theorem denom_div_mul (u : Degree) (r : Nat) (hr : r ∈ lengths u) :
    (denom u / r) * r = denom u :=
  Nat.div_mul_cancel (dvd_foldMul_of_mem _ _ hr)

theorem length_le_size_comp (s : Side) (xs : Word s) :
    xs.length ≤ size (comp s xs) := by
  induction xs with
  | nil => simp [comp, size]
  | cons a xs ih =>
    have h := s.positive a
    simp only [comp, size, plus, List.length_cons] at *
    omega

theorem powerCoeff_zero_above (s : Side) (u : Degree) (r : Nat) (h : size u < r) :
    powerCoeff s u r = 0 := by
  rw [powerCoeff_eq_bucket_length]
  suffices bucket s u r = [] by simp [this]
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro xs hx
  obtain ⟨hm, hu⟩ := List.mem_filter.mp hx
  have hcomp : comp s xs = u := of_decide_eq_true hu
  have hl := (mem_words_iff_length s r xs).mp hm
  have hs := length_le_size_comp s xs
  rw [hcomp] at hs
  omega

private theorem sum_append_zero (xs : List Nat) : (xs ++ [0]).sum = xs.sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

/-- Keeping the denominator fixed, extending the truncation adds only zeros. -/
theorem extended_logNum (s : Side) (u : Degree) (N : Nat) (hN : size u ≤ N) :
    ((List.range' 1 N).map fun r => powerCoeff s u r * (denom u / r)).sum = logNum s u := by
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le hN
  clear hN
  induction extra with
  | zero => rfl
  | succ e ih =>
    rw [Nat.add_succ, List.range'_concat, List.map_append]
    have hz := powerCoeff_zero_above s u (1 + (size u + e)) (by omega)
    simpa only [Nat.one_mul, List.map_cons, List.map_nil, hz, Nat.zero_mul, sum_append_zero] using ih

theorem bridge : R108.Side.CoeffSpec :=
  ⟨powerCoeff_eq_bucket_length, powerCoeff_zero_above, denom_pos, denom_div_mul⟩

#print axioms R108.Side.Coeff.bridge

namespace Attack

private def sameWeight (n : Nat) : Side where
  n := n
  wt := fun _ => half 1
  positive := fun _ => by decide

-- k = 1. Vary the number of distinct IDs with the very same weight.
private def coeffPair (n : Nat) : Nat × Nat :=
  (powerCoeff (sameWeight n) (half 1) 1, powerCoeff (sameWeight n) (full 1) 2)

example : coeffPair 2 = (2, 4) := by decide
example : coeffPair 1 = (1, 1) := by decide

-- Empty family: the constant monomial survives only in the zeroth power.
example : words (sameWeight 0) 0 = [[]] ∧ words (sameWeight 0) 1 = [] ∧
    powerCoeff (sameWeight 0) (0, 0) 0 = 1 ∧
    powerCoeff (sameWeight 0) (half 1) 0 = 0 ∧
    powerCoeff (sameWeight 0) (0, 0) 1 = 0 ∧ coeffPair 0 = (0, 0) := by decide

-- Unit-length atoms attain the last possible power. The next power is zero.
private def unitSide : Side where
  n := 1
  wt := fun _ => (1, 0)
  positive := fun _ => by decide

example : powerCoeff unitSide (3, 0) (size (3, 0)) = 1 ∧
    powerCoeff unitSide (3, 0) (size (3, 0) + 1) = 0 ∧
    powerCoeff (sameWeight 2) (half 1) (size (half 1) + 1) = 0 := by decide

-- A surviving square has rational weight 1/2 when exactly one ID is available.
example : (logNum (sameWeight 1) (full 1), denom (full 1)) = (360, 720) ∧
    (logNum (sameWeight 2) (full 1), denom (full 1)) = (1440, 720) ∧
    (logNum unitSide (0, 0), denom (0, 0)) = (0, 1) := by decide

end Attack

end R108.Side.Coeff
