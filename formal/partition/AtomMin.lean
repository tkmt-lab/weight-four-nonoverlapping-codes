import AtomPairSpec

namespace R108.AtomPairs.Min

/-- Component counts cannot decrease across a nonempty interval of atoms,
and the sum strictly increases because every atom has positive letter length. -/
private theorem counts_take_lt (A : Alphabet α) (w : Word α)
    {i j : Nat} (hij : i < j) (hj : j ≤ w.length) :
    nZeros A (w.take i) ≤ nZeros A (w.take j) ∧
    nOnes A (w.take i) ≤ nOnes A (w.take j) ∧
    nZeros A (w.take i) + nOnes A (w.take i) <
      nZeros A (w.take j) + nOnes A (w.take j) := by
  induction w generalizing i j with
  | nil => simp at hj; omega
  | cons a w ih =>
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero =>
        have hp := A.positive a
        simp [nZeros, nOnes]
        omega
      | succ i =>
        have h := ih (i := i) (j := j) (by omega) (by simpa using hj)
        simp [nZeros, nOnes] at h ⊢
        omega

private theorem boundary_lt_ne {A : Alphabet α} {k : Nat} {w : Word α}
    (hk : 1 ≤ k) (hw : Half A k w) (i j : Fin w.length) (hij : i.val < j.val) :
    height A k (w.take i.val) ≠ height A k (w.take j.val) := by
  intro he
  obtain ⟨hz, ho, hsum⟩ := counts_take_lt A w hij (Nat.le_of_lt j.isLt)
  have hend := counts_take_lt A w j.isLt (Nat.le_refl w.length)
  rw [List.take_length] at hend
  obtain ⟨hzEnd, hoEnd, hsumEnd⟩ := hend
  obtain ⟨hzw, how⟩ := hw
  have hc : ((2 * k - 1 : Nat) : Int) = 2 * (k : Int) - 1 := by omega
  have hoi : nOnes A (w.take i.val) = 0 ∨ nOnes A (w.take i.val) = 1 ∨
      nOnes A (w.take i.val) = 2 := by omega
  have hoj : nOnes A (w.take j.val) = 0 ∨ nOnes A (w.take j.val) = 1 ∨
      nOnes A (w.take j.val) = 2 := by omega
  unfold height at he
  -- Fix the two one-counts before applying linear arithmetic to the heights.
  rcases hoi with hi | hi | hi <;> rcases hoj with hj | hj | hj <;>
    simp [hi, hj, hc] at he <;> omega

private theorem boundary_ne {A : Alphabet α} {k : Nat} {w : Word α}
    (hk : 1 ≤ k) (hw : Half A k w) (i j : Fin w.length) (hij : i ≠ j) :
    height A k (w.take i.val) ≠ height A k (w.take j.val) := by
  have hn : i.val ≠ j.val := fun h => hij (Fin.ext h)
  by_cases h : i.val < j.val
  · exact boundary_lt_ne hk hw i j h
  · exact Ne.symm (boundary_lt_ne hk hw j i (by omega))

private theorem split_of_orbit {w u : Word α} (hu : orbit w u) :
    ∃ x y : Word α, w = x ++ y ∧ u = y ++ x := by
  obtain ⟨i, rfl⟩ := hu
  exact ⟨_, _, (List.take_append_drop i.val w).symm, rfl⟩

private theorem orbit_append_swap (x y : Word α) (h : 0 < (x ++ y).length) :
    orbit (x ++ y) (y ++ x) := by
  cases y with
  | nil =>
    refine ⟨⟨0, h⟩, ?_⟩
    simp [rot]
  | cons a ys =>
    refine ⟨⟨x.length, by simp⟩, ?_⟩
    simp [rot, List.drop_left, List.take_left]

private theorem length_pos_of_orbit {w u : Word α} (hu : orbit w u) : 0 < w.length := by
  obtain ⟨i, _⟩ := hu
  have := i.isLt
  omega

private theorem orbit_symm {w u : Word α} (hu : orbit w u) : orbit u w := by
  have hn := length_pos_of_orbit hu
  obtain ⟨x, y, rfl, rfl⟩ := split_of_orbit hu
  exact orbit_append_swap y x (by simpa [Nat.add_comm] using hn)

private theorem orbit_trans {w u v : Word α} (hu : orbit w u) (hv : orbit u v) :
    orbit w v := by
  have hn := length_pos_of_orbit hu
  obtain ⟨x, y, rfl, rfl⟩ := split_of_orbit hu
  obtain ⟨p, q, he, rfl⟩ := split_of_orbit hv
  rcases List.append_eq_append_iff.mp he with ⟨m, rfl, rfl⟩ | ⟨m, rfl, rfl⟩
  · simpa [List.append_assoc] using
      orbit_append_swap m (q ++ y) (by simpa [List.append_assoc] using hn)
  · simpa [List.append_assoc] using
      orbit_append_swap (x ++ p) m (by simpa [List.append_assoc] using hn)

private theorem sum_map_append (f : α → Nat) (x y : Word α) :
    ((x ++ y).map f).sum = (x.map f).sum + (y.map f).sum := by
  induction x with
  | nil => simp
  | cons a x ih => simp only [List.cons_append, List.map_cons, List.sum_cons, ih, Nat.add_assoc]

private theorem half_orbit {A : Alphabet α} {k : Nat} {w u : Word α}
    (hw : Half A k w) (hu : orbit w u) : Half A k u := by
  obtain ⟨x, y, rfl, rfl⟩ := split_of_orbit hu
  simpa only [Half, nZeros, nOnes, sum_map_append, Nat.add_comm] using hw

private theorem height_append (A : Alphabet α) (k : Nat) (x y : Word α) :
    height A k (x ++ y) = height A k x + height A k y := by
  simp only [height, nZeros, nOnes, sum_map_append, Int.natCast_add, Int.mul_add]
  omega

private theorem height_half {A : Alphabet α} {k : Nat} {w : Word α} (hw : Half A k w) :
    height A k w = 0 := by
  simp [height, hw.1, hw.2, Int.mul_comm]

private theorem strict_left_positive {A : Alphabet α} {k : Nat} {x y : Word α}
    (hs : Strict A k (x ++ y)) (hx : 0 < x.length) (hy : 0 < y.length) :
    0 < height A k x := by
  simpa only [List.take_left] using hs ⟨x.length, by simp; omega⟩ hx

/-- Two strict cuts of the same circle would make both complementary arcs positive. -/
private theorem strict_unique {A : Alphabet α} {k : Nat} {w u v : Word α}
    (hw : Half A k w) (hu : orbit w u) (hv : orbit w v)
    (su : Strict A k u) (sv : Strict A k v) : u = v := by
  have hz := height_half (half_orbit hw hu)
  obtain ⟨x, y, rfl, rfl⟩ := split_of_orbit (orbit_trans (orbit_symm hu) hv)
  by_cases hx : x = []
  · simp [hx]
  by_cases hy : y = []
  · simp [hy]
  have px : 0 < x.length := List.length_pos_iff.mpr hx
  have py : 0 < y.length := List.length_pos_iff.mpr hy
  have h₁ := strict_left_positive su px py
  have h₂ := strict_left_positive sv py px
  rw [height_append] at hz
  omega

/-- Rebase each proper boundary height at the unique minimum. -/
private theorem strict_rot_min {A : Alphabet α} {k : Nat} {w : Word α}
    (hw : Half A k w) (m : Fin w.length)
    (h : ∀ j : Fin w.length, j ≠ m →
      height A k (w.take m.val) < height A k (w.take j.val)) :
    Strict A k (rot w m.val) := by
  have hz : height A k w = 0 := height_half hw
  intro i hi
  have hm := m.isLt
  have hlen : (rot w m.val).length = w.length := by
    simp [rot, Nat.min_eq_left (Nat.le_of_lt hm)]
  have hil : i.val < w.length := by simpa only [hlen] using i.isLt
  change 0 < height A k ((w.drop m.val ++ w.take m.val).take i.val)
  -- The new prefix either stops before the old endpoint or continues from zero.
  by_cases hwrap : m.val + i.val < w.length
  · let j : Fin w.length := ⟨m.val + i.val, hwrap⟩
    have hj : j ≠ m := by
      intro he
      have he' := congrArg Fin.val he
      change m.val + i.val = m.val at he'
      omega
    have hh := h j hj
    change height A k (w.take m.val) < height A k (w.take (m.val + i.val)) at hh
    rw [List.take_add, height_append] at hh
    rw [List.take_append_of_le_length (by simp; omega)]
    omega
  · let j := i.val - (w.drop m.val).length
    have hjm : j < m.val := by
      simp only [j, List.length_drop]
      omega
    let b : Fin w.length := ⟨j, by omega⟩
    have hb : b ≠ m := by
      intro he
      have he' : j = m.val := congrArg Fin.val he
      omega
    have hh := h b hb
    change height A k (w.take m.val) < height A k (w.take j) at hh
    have hd : (w.drop m.val).length ≤ i.val := by simp; omega
    have hi' : i.val = (w.drop m.val).length + j := by dsimp [j]; omega
    rw [hi', List.take_append, List.take_take, Nat.min_eq_left (Nat.le_of_lt hjm),
        height_append]
    have htotal := height_append A k (w.take m.val) (w.drop m.val)
    rw [List.take_append_drop, hz] at htotal
    omega

/-- Index attaining the smallest value on the inclusive range from 0 to n. -/
private def best (f : Nat → Int) : Nat → Nat
  | 0 => 0
  | n+1 =>
    let b := best f n
    if f (n+1) < f b then n+1 else b

private theorem best_spec (f : Nat → Int) (n : Nat) :
    best f n ≤ n ∧ ∀ j, j ≤ n → f (best f n) ≤ f j := by
  induction n with
  | zero => simp [best]
  | succ n ih =>
    obtain ⟨hb, h⟩ := ih
    simp only [best]
    split <;> rename_i hc
    · refine ⟨by omega, ?_⟩
      intro j hj
      by_cases he : j = n + 1
      · simp [he]
      · have := h j (by omega)
        omega
    · refine ⟨by omega, ?_⟩
      intro j hj
      by_cases he : j = n + 1
      · rw [he]
        omega
      · exact h j (by omega)

private def cut (A : Alphabet α) (k : Nat) (w : Word α) : Nat :=
  best (fun i => height A k (w.take i)) (w.length - 1)

private theorem cut_spec (A : Alphabet α) (k : Nat) (w : Word α)
    (hw : Half A k w) :
    ∃ m : Fin w.length, m.val = cut A k w ∧ IsMin A k w m := by
  have hn : 0 < w.length := by
    cases w with
    | nil => simp [Half, nOnes] at hw
    | cons a w => simp
  have ⟨hb, h⟩ := best_spec (fun i => height A k (w.take i)) (w.length - 1)
  change cut A k w ≤ w.length - 1 at hb
  refine ⟨⟨cut A k w, by omega⟩, rfl, ?_⟩
  intro j
  exact h j.val (by have := j.isLt; omega)

/-- Read the original atoms from the first minimum among the proper boundaries. -/
def rep (A : Alphabet α) (k : Nat) (w : Word α) : Word α :=
  rot w (cut A k w)

/-- The terminal boundary is excluded by the type of the witness. -/
theorem exists_unique_min (A : Alphabet α) (k : Nat) (w : Word α)
    (hk : 1 ≤ k) (hw : Half A k w) :
    ∃ m : Fin w.length, IsMin A k w m ∧ ∀ j, IsMin A k w j → j = m := by
  obtain ⟨m, _, hm⟩ := cut_spec A k w hw
  refine ⟨m, hm, ?_⟩
  intro j hj
  by_cases h : j = m
  · exact h
  · exact False.elim (boundary_ne hk hw j m h (Int.le_antisymm (hj m) (hm j)))

theorem rep_spec (A : Alphabet α) (k : Nat) (w : Word α)
    (hk : 1 ≤ k) (hw : Half A k w) :
    orbit w (rep A k w) ∧ Half A k (rep A k w) ∧ Strict A k (rep A k w) := by
  obtain ⟨m, hm, hmin⟩ := cut_spec A k w hw
  unfold rep
  rw [← hm]
  have ho : orbit w (rot w m.val) := ⟨m, rfl⟩
  refine ⟨ho, half_orbit hw ho, strict_rot_min hw m ?_⟩
  intro j hj
  have := hmin j
  have := boundary_ne hk hw m j (Ne.symm hj)
  omega

theorem rep_rotate (A : Alphabet α) (k : Nat) (w u : Word α)
    (hk : 1 ≤ k) (hw : Half A k w) (hu : orbit w u) :
    rep A k u = rep A k w := by
  obtain ⟨hrw, _, hsw⟩ := rep_spec A k w hk hw
  obtain ⟨hru, _, hsu⟩ := rep_spec A k u hk (half_orbit hw hu)
  exact strict_unique hw (orbit_trans hu hru) hrw hsu hsw

namespace Attack

-- A concrete atom is a nonempty binary word, stored as its head and tail.
private abbrev Atom := Bool × List Bool
private def bits (a : Atom) := a.1 :: a.2
private def alphabet : Alphabet Atom where
  zeros a := (bits a).count false
  ones a := (bits a).count true
  positive := by
    intro ⟨b, bs⟩
    cases b <;> simp [bits, List.count_cons] <;> omega

private abbrev a00011 : Atom := (false, [false, false, true, true])
private abbrev a00101 : Atom := (false, [false, true, false, true])
private abbrev a1 : Atom := (true, [])
private abbrev a00 : Atom := (false, [false])
private abbrev a01 : Atom := (false, [true])

example : Half alphabet 2 [a00011] ∧ Half alphabet 2 [a00101] := by
  unfold Half
  decide

example : ∀ a ∈ [a00011, a00101], (∀ i : Fin [a].length, i.val = 0) ∧
    IsMin alphabet 2 [a] ⟨0, by simp⟩ ∧ rep alphabet 2 [a] = [a] := by
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl <;> unfold IsMin <;> decide

example : orbit [a00011] ≠ orbit [a00101] := by
  intro he
  have h : orbit [a00011] [a00011] := ⟨⟨0, by decide⟩, rfl⟩
  rw [he] at h
  obtain ⟨i, hi⟩ := h
  have h0 : i.val = 0 := by have h1 : i.val < 1 := i.isLt; omega
  rw [h0] at hi
  contradiction

private abbrev w : Word Atom := [a1, a00, a01]
private abbrev u : Word Atom := [a01, a1, a00]

example : Half alphabet 2 w ∧ rot w 2 = u ∧ cut alphabet 2 w = 1 ∧ cut alphabet 2 u = 2 ∧
    rep alphabet 2 w = [a00, a01, a1] ∧ rep alphabet 2 u = rep alphabet 2 w := by
  unfold Half
  decide

end Attack

end R108.AtomPairs.Min
