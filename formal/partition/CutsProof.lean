import StrictSpec

namespace R108.FullCount

private theorem cuts_false_tail (w : Word) (n t : Nat) :
    weight ((w ++ List.replicate n false).take t) = weight (w.take t) := by
  rw [List.take_append_eq_append_take, weight_append]
  simp [weight, List.take_replicate, List.count_replicate]

private theorem cuts_true_tail (w : Word) (t : Nat) :
    weight ((w ++ [true]).take t) = weight (w.take t) + (if w.length < t then 1 else 0) := by
  rw [List.take_append_eq_append_take, weight_append]
  congr 1
  cases h : t - w.length with
  | zero => simp [weight, show ¬ w.length < t by omega]
  | succ n => simp [weight, show w.length < t by omega]

private theorem cuts_layer {k q} (v : Valid k q) : Layer (full k) 4 (encode k q) := by
  obtain ⟨ha, hab, hbc, hcd, hd⟩ := v
  constructor
  · simp [encode]
    omega
  · simp [encode, weight, List.count_replicate]

private theorem cuts_weight {k q} (v : Valid k q) (t : Nat) :
    weight ((encode k q).take t) =
      (if t < q.a then 0 else if t < q.b then 1 else if t < q.c then 2 else
        if t < q.d then 3 else 4) := by
  obtain ⟨ha, hab, hbc, hcd, hd⟩ := v
  simp only [encode, cuts_false_tail, cuts_true_tail, List.length_append,
    List.length_replicate, List.length_cons, List.length_nil]
  simp [weight, List.take_replicate, List.count_replicate]
  repeat' first | omega | split

private theorem cuts_height {k : Nat} {q : Quad} (v : Valid k q)
    {t : Nat} (ht : t ≤ full k) :
    height k ((encode k q).take t) =
      4 * (t : Int) - (full k : Int) *
        ((if t < q.a then 0 else if t < q.b then 1 else
          if t < q.c then 2 else if t < q.d then 3 else 4 : Nat) : Int) := by
  have len := (cuts_layer v).1
  simp only [height, List.length_take, len, Nat.min_eq_left ht, cuts_weight v]

/-- Positive height at every nonempty proper cut is decided by the four
one-based positions of the ones. -/
theorem fullStrict_encode_iff_good {k : Nat} (_hk : 1 ≤ k) {q : Quad} (v : Valid k q) :
    FullStrict k (encode k q) ↔ good k q = true := by
  have order := v
  obtain ⟨ha, hab, hbc, hcd, hd⟩ := order
  have hn : full k = 4*k + 2 := by unfold full half; omega
  have layer := cuts_layer v
  simp only [good, decide_eq_true_eq]
  constructor
  · intro hs
    have pos (t : Nat) (hp : 0 < t) (hlt : t < full k) := by
      have h : 0 < height k ((encode k q).take t) :=
        hs.2 ⟨t, layer.1.symm ▸ hlt⟩ hp
      exact (cuts_height v (Nat.le_of_lt hlt)) ▸ h
    have atA := pos q.a (by omega) (by omega)
    have atB := pos q.b (by omega) (by omega)
    have atC := pos q.c (by omega) (by omega)
    simp (disch := omega) only [if_pos, if_neg] at atA atB atC
    have D : q.d = full k := by
      by_cases h : q.d = full k
      · exact h
      have atD := pos q.d (by omega) (by omega)
      simp (disch := omega) only [if_neg] at atD
      omega
    exact ⟨by omega, by omega, by omega, D⟩
  · rintro ⟨ga, gb, gc, gd⟩
    refine ⟨layer, ?_⟩
    intro i hi
    have hlt : i.val < full k := layer.1 ▸ i.isLt
    rw [cuts_height v (Nat.le_of_lt hlt)]
    repeat' split
    all_goals omega

/-- For a recovered word the length equation itself forces the four positions
to be valid, even though the subtractions in `encode` are truncated. -/
theorem fullStrict_word_iff_good {k : Nat} (hk : 1 ≤ k) {w : Word} {q : Quad}
    (hw : Layer (full k) 4 w) (he : w = encode k q) :
    FullStrict k w ↔ good k q = true := by
  subst w
  have hl := hw.1
  simp [encode, List.length_append] at hl
  have v : Valid k q := by
    unfold Valid
    omega
  exact fullStrict_encode_iff_good hk v

#print axioms fullStrict_encode_iff_good
#print axioms fullStrict_word_iff_good

end R108.FullCount
