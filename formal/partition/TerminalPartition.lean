import R108TerminalBase

namespace R108.Terminal

/-- Recovery at a specified cut, including both factors of the ordered pair. -/
theorem part_recover {i : Nat} {a b x y : Word}
    (ha : a.length = i) (hx : x.length = i) (h : a ++ b = x ++ y) :
    a = x ∧ b = y := by
  constructor
  · simpa only [List.take_left' ha, List.take_left' hx] using congrArg (List.take i) h
  · simpa only [List.drop_left' ha, List.drop_left' hx] using congrArg (List.drop i) h

private theorem part_joins_nodup {n : Nat} (p : Split n) (d i : Nat) :
    (joins p.l p.r d i).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro a ha
    apply List.pairwise_map.mpr
    apply (p.nodupR (d-i)).imp
    intro b y hby heq
    exact hby (part_recover (p.lenL i a ha).2.2 (p.lenL i a ha).2.2 heq).2
  · apply (p.nodupL i).imp_of_mem
    intro a x ha hx hax w hw w' hw' heq
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hw
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hw'
    exact hax (part_recover (p.lenL i a ha).2.2 (p.lenL i x hx).2.2 heq).1

/-- Different cut positions are the only place where cut uniqueness is needed. -/
theorem part_candidates_nodup {n : Nat} (p : Split n) (u : CutUnique p) (d : Nat)
    (hd : 2 ≤ d) (hn : d ≤ n) : (candidates p.l p.r d).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro j _
    exact part_joins_nodup p d (j+1)
  · apply List.nodup_range.imp_of_mem
    intro j k hj hk hne w hw w' hw' heq
    subst w'
    have hj' := List.mem_range.mp hj
    have hk' := List.mem_range.mp hk
    have h := u d hd hn (j+1) (k+1) (by omega) (by omega)
      (by omega) (by omega) w hw hw'
    exact hne (Nat.succ.inj h)

private theorem part_eraseLoop (ws seen : List Word) (h : ws.Nodup)
    (disj : ∀ w ∈ ws, w ∉ seen) :
    List.eraseDups.loop ws seen = seen.reverse ++ ws := by
  induction ws generalizing seen with
  | nil => simp [List.eraseDups.loop]
  | cons a ws ih =>
    have ha := disj a (by simp)
    have he : seen.elem a = false := by simpa using ha
    rw [List.eraseDups.loop, he]
    have htail := List.nodup_cons.mp h
    rw [ih (a :: seen) htail.2]
    · simp
    · intro w hw
      simp only [List.mem_cons, not_or]
      exact ⟨fun eq => htail.1 (eq ▸ hw), disj w (by simp [hw])⟩

theorem part_erase_eq (ws : List Word) (h : ws.Nodup) : ws.eraseDups = ws := by
  simpa only [List.eraseDups, List.reverse_nil, List.nil_append] using
    part_eraseLoop ws [] h (by simp)

private theorem part_sum_congr {N : Nat} {f g : Nat → Nat}
    (h : ∀ a, a < N → f a = g a) : sumLt f N = sumLt g N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [sumLt]
    rw [ih (fun a ha => h a (by omega)), h N (by omega)]

private theorem part_sum_single (f : Nat → Nat) (N a : Nat) :
    sumLt (fun b => if b = a then f b else 0) N = if a < N then f a else 0 := by
  induction N with
  | zero => simp [sumLt]
  | succ N ih =>
    rw [sumLt, ih]
    by_cases h : N = a
    · subst a
      simp
    · by_cases h' : a < N
      · simp [h, h', Nat.lt.step h']
      · have hs : ¬a < N+1 := by omega
        simp [h, h', hs]

private theorem part_sum_add (f g : Nat → Nat) (N : Nat) :
    sumLt (fun a => f a + g a) N = sumLt f N + sumLt g N := by
  induction N with
  | zero => rfl
  | succ N ih => simp only [sumLt, ih]; omega

private theorem part_sum_zero (N : Nat) : sumLt (fun _ => 0) N = 0 := by
  induction N with
  | zero => rfl
  | succ N ih => simp [sumLt, ih]

private theorem part_sum_swap (f : Nat → Nat → Nat) (M N : Nat) :
    sumLt (fun a => sumLt (f a) N) M =
    sumLt (fun b => sumLt (fun a => f a b) M) N := by
  induction M with
  | zero => simp [sumLt, part_sum_zero]
  | succ M ih =>
    simp only [sumLt, ih]
    exact (part_sum_add _ _ _).symm

private theorem fiber_cons (w : Word) (ws : List Word) (z o : Nat) :
    fiber (w :: ws) z o =
      (if w.count false = z ∧ w.count true = o then 1 else 0) + fiber ws z o := by
  by_cases h : w.count false = z ∧ w.count true = o
  · simp [fiber, h.1, h.2, Nat.add_comm]
  · have e : ((w.count false == z) && (w.count true == o)) = false := by
      cases h₁ : (w.count false == z) <;> cases h₂ : (w.count true == o) <;>
        simp_all
    simp [fiber, h, e]

private theorem fiber_append (a b : List Word) (z o : Nat) :
    fiber (a ++ b) z o = fiber a z o + fiber b z o := by
  simp [fiber, List.filter_append]

private theorem fiber_prepend_word (w : Word) (bs : List Word) (z o : Nat) :
    fiber (bs.map (fun v => w ++ v)) z o =
    if w.count false ≤ z ∧ w.count true ≤ o then
      fiber bs (z - w.count false) (o - w.count true) else 0 := by
  induction bs with
  | nil => simp [fiber]
  | cons b bs ih =>
    simp only [List.map_cons, fiber_cons, List.count_append, ih]
    by_cases h : w.count false ≤ z ∧ w.count true ≤ o
    · have eqv : (w.count false + b.count false = z ∧ w.count true + b.count true = o) ↔
          (b.count false = z - w.count false ∧ b.count true = o - w.count true) := by omega
      simp [h, eqv]
    · have ne : ¬(w.count false + b.count false = z ∧ w.count true + b.count true = o) := by omega
      simp [ne, h]

private theorem fiber_single_left (w : Word) (bs : List Word) (z o : Nat) :
    (sumLt (fun i => sumLt (fun j =>
      (if w.count false = i ∧ w.count true = j then 1 else 0) *
        fiber bs (z-i) (o-j)) (o+1)) (z+1)) =
    fiber (bs.map (fun v => w ++ v)) z o := by
  rw [fiber_prepend_word]
  calc
    _ = sumLt (fun i => if i = w.count false then
        (if w.count true < o+1 then fiber bs (z-i) (o-w.count true) else 0)
        else 0) (z+1) := by
      apply part_sum_congr
      intro i hi
      calc
        _ = sumLt (fun j => if j = w.count true then
              (if i = w.count false then fiber bs (z-i) (o-j) else 0)
              else 0) (o+1) := by
            apply part_sum_congr
            intro j hj
            by_cases h : i = w.count false <;> by_cases g : j = w.count true <;>
              simp [h, g, eq_comm]
        _ = _ := by
            rw [part_sum_single]
            by_cases h : i = w.count false <;> by_cases g : w.count true < o+1 <;> simp [h,g]
    _ = _ := by
      rw [part_sum_single]
      simp only [Nat.lt_succ_iff]
      by_cases hf : w.count false ≤ z <;> by_cases ht : w.count true ≤ o <;> simp [hf, ht]

private theorem fiber_pairs (a b : List Word) (z o : Nat) :
    fiber (a.flatMap (fun w => b.map (fun v => w ++ v))) z o =
      sumLt (fun i => sumLt (fun j => fiber a i j * fiber b (z-i) (o-j)) (o+1)) (z+1) := by
  induction a with
  | nil =>
    simp only [List.flatMap_nil, fiber, List.filter_nil, List.length_nil, Nat.zero_mul]
    simp [part_sum_zero]
  | cons w ws ih =>
    simp only [List.flatMap_cons, fiber_append, ih, fiber_cons, Nat.add_mul]
    rw [← fiber_single_left w b z o, ← part_sum_add]
    apply part_sum_congr
    intro i hi
    rw [part_sum_add]

private theorem counts_sum_length (w : Word) : w.count false + w.count true = w.length := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [List.count_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] at * <;> omega

private theorem fiber_wrong_length (ws : List Word) (z o k : Nat)
    (h : ∀ w ∈ ws, w.length = k) (ne : z+o ≠ k) : fiber ws z o = 0 := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have len := h w (by simp)
    have counts := counts_sum_length w
    have no : ¬(w.count false = z ∧ w.count true = o) := by omega
    rw [fiber_cons, if_neg no, Nat.zero_add]
    exact ih (fun v hv => h v (by simp [hv]))

/-- At cut k only left compositions of degree k contribute. Each list entry counts once. -/
theorem part_join_fiber {n : Nat} (p : Split n) (z o k : Nat) (hk : k ≤ z+o) :
    fiber (joins p.l p.r (z+o) k) z o =
      sumLt (fun i => sumLt (fun j =>
        if i+j=k then lhs p i j * rhs p (z-i) (o-j) else 0) (o+1)) (z+1) := by
  unfold joins
  rw [fiber_pairs]
  apply part_sum_congr
  intro i hi
  apply part_sum_congr
  intro j hj
  by_cases e : i+j=k
  · have re : z-i+(o-j) = z+o-k := by omega
    simp [e, re, lhs, rhs]
  · have v := fiber_wrong_length (p.l k) i j k (fun w h => (p.lenL k w h).2.2) e
    simp [e, v]

private theorem part_flat_range (f : Nat → List Word) (N z o : Nat) :
    fiber ((List.range N).flatMap f) z o = sumLt (fun k => fiber (f k) z o) N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [List.range_succ, List.flatMap_append]
    simp only [List.flatMap_singleton]
    rw [fiber_append, ih, sumLt]

private theorem part_pick_cut {n} (p : Split n) (z o i j : Nat)
    (hi : i ≤ z) (hj : j ≤ o) :
    sumLt (fun t => if i+j=t+1 then lhs p i j * rhs p (z-i) (o-j) else 0) (z+o-1) =
    lhs p i j * rhs p (z-i) (o-j) := by
  let v := lhs p i j * rhs p (z-i) (o-j)
  change sumLt (fun t => if i+j=t+1 then v else 0) (z+o-1) = v
  cases h : i+j with
  | zero =>
    have hL : p.l 0 = [] := List.eq_nil_iff_forall_not_mem.mpr fun w hw => by
      have := (p.lenL 0 w hw).1
      omega
    have hv : v = 0 := by simp [v, lhs, h, hL, fiber]
    simp [hv, part_sum_zero]
  | succ s =>
    simp only [Nat.succ.injEq]
    rw [show (fun t => if s = t then v else 0) =
             (fun t => if t = s then (fun _ : Nat => v) t else 0) by
          funext t; simp only [eq_comm]]
    rw [part_sum_single]
    split
    · rfl
    · have e1 : i = z := by omega
      have e2 : j = o := by omega
      have hR : p.r 0 = [] := List.eq_nil_iff_forall_not_mem.mpr fun w hw => by
        have := (p.lenR 0 w hw).1
        omega
      simp [v, rhs, e1, e2, hR, fiber]

/-- Before deduplication the product counts all ordered concrete pairs, with multiplicity. -/
theorem part_mul_fiber {n} (p : Split n) (z o : Nat) :
    mul (lhs p) (rhs p) z o = fiber (candidates p.l p.r (z+o)) z o := by
  symm
  unfold candidates mul
  rw [part_flat_range]
  let terms := fun k i j => if i+j=k+1 then lhs p i j * rhs p (z-i) (o-j) else 0
  calc
    _ = sumLt (fun k => sumLt (fun i => sumLt (terms k i) (o+1)) (z+1)) (z+o-1) := by
      apply part_sum_congr
      intro k hk
      exact part_join_fiber p z o (k+1) (by omega)
    _ = sumLt (fun i => sumLt (fun k => sumLt (terms k i) (o+1)) (z+o-1)) (z+1) :=
      part_sum_swap _ _ _
    _ = sumLt (fun i => sumLt (fun j => sumLt (fun k => terms k i j) (z+o-1)) (o+1)) (z+1) := by
      apply part_sum_congr
      intro i _
      exact part_sum_swap _ _ _
    _ = _ := by
      apply part_sum_congr
      intro i hi
      apply part_sum_congr
      intro j hj
      exact part_pick_cut p z o i j (by omega) (by omega)

private theorem part_minLength {n : Nat} (p : Split n) : 2 ≤ n := by
  rcases p.firstLayer with ⟨hl, _⟩ | ⟨hl, _⟩
  · exact (p.lenL 1 [false] (by simp [hl])).2.1
  · exact (p.lenL 1 [true] (by simp [hl])).2.1

private theorem part_candidate_length {n : Nat} (p : Split n) {d : Nat} {w : Word}
    (hw : w ∈ candidates p.l p.r d) : w.length = d := by
  unfold candidates at hw
  obtain ⟨j, hj, hjw⟩ := List.mem_flatMap.mp hw
  unfold joins at hjw
  obtain ⟨a, ha, haw⟩ := List.mem_flatMap.mp hjw
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp haw
  have hj' := List.mem_range.mp hj
  rw [List.length_append, (p.lenL _ a ha).2.2, (p.lenR _ b hb).2.2]
  omega

private theorem part_count_of_nodup {α : Type} [DecidableEq α] (ws : List α) (h : ws.Nodup) (w : α) :
    ws.count w = if w ∈ ws then 1 else 0 := by
  induction ws with
  | nil => simp
  | cons a ws ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp h
    by_cases he : a = w
    · subst a
      simp [List.count_eq_zero_of_not_mem ha]
    · simp [List.count_cons_of_ne he, ih ht, Ne.symm he]

private theorem part_middle {n : Nat} (p : Split n) {d : Nat} (hd : 2 ≤ d) (hn : d < n)
    (hc : (candidates p.l p.r d).Nodup) (z o : Nat) :
    fiber (candidates p.l p.r d) z o = fiber (p.l d) z o + fiber (p.r d) z o := by
  have hlr : (p.l d ++ p.r d).Nodup :=
    List.pairwise_append.mpr ⟨p.nodupL d, p.nodupR d,
      fun w hw _ hv he => p.disjoint d w hw (he.symm ▸ hv)⟩
  have perm : (candidates p.l p.r d).Perm (p.l d ++ p.r d) := by
    apply List.perm_iff_count.mpr
    intro w
    rw [part_count_of_nodup _ hc, part_count_of_nodup _ hlr]
    by_cases hw : w ∈ candidates p.l p.r d <;>
      simp [List.mem_append, p.cover d hd hn w, hw]
  simpa [fiber, List.filter_append] using
    (perm.filter (fun w => (w.count false == z) && (w.count true == o))).length_eq

private theorem part_first {n : Nat} (p : Split n) {z o : Nat} (h : z+o = 1) :
    lhs p z o + rhs p z o = 1 := by
  rcases (show z = 0 ∧ o = 1 ∨ z = 1 ∧ o = 0 by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases p.firstLayer with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;>
    simp [lhs, rhs, hl, hr, fiber, List.count_cons]

/-- The set cover of the internal layers and the terminal image give the coefficient identity. -/
theorem partitionData {n : Nat} (p : Split n) (u : CutUnique p) :
    DataThrough n (lhs p) (rhs p) (terminalCoeff p) := by
  have hmin := part_minLength p
  have emptyL {d : Nat} (h : d = 0 ∨ n ≤ d) : p.l d = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro w hw
    obtain ⟨hp, hn, _⟩ := p.lenL d w hw
    omega
  have emptyR {d : Nat} (h : d = 0 ∨ n ≤ d) : p.r d = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro w hw
    obtain ⟨hp, hn, _⟩ := p.lenR d w hw
    omega
  have hl0 : lhs p 0 0 = 0 := by simp [lhs, emptyL (Or.inl rfl), fiber]
  have hr0 : rhs p 0 0 = 0 := by simp [rhs, emptyR (Or.inl rfl), fiber]
  have he : ends p = candidates p.l p.r n :=
    part_erase_eq _ (part_candidates_nodup p u n hmin (Nat.le_refl n))
  have outside (z o : Nat) (h : z+o ≠ n) : terminalCoeff p z o = 0 := by
    unfold terminalCoeff
    rw [he]
    exact fiber_wrong_length _ z o n (fun _ hw => part_candidate_length p hw) h
  refine ⟨hl0, hr0, outside, ?_⟩
  intro z o hd
  rw [part_mul_fiber]
  by_cases ht : z+o = n
  · simp [lhs, rhs, ht, letters, Nat.ne_of_gt hmin, terminalCoeff, he,
      emptyL (Or.inr (Nat.le_refl n)), emptyR (Or.inr (Nat.le_refl n)), fiber]
  rw [outside z o ht, Nat.add_zero]
  by_cases h0 : z+o = 0
  · obtain ⟨rfl, rfl⟩ : z = 0 ∧ o = 0 := by omega
    simp [hl0, hr0, candidates, fiber, letters]
  by_cases h1 : z+o = 1
  · rw [part_first p h1]
    simp [candidates, h1, letters, fiber]
  have h2 : 2 ≤ z+o := by omega
  have hlt : z+o < n := by omega
  simpa [letters, h1, lhs, rhs] using
    part_middle p h2 hlt (part_candidates_nodup p u _ h2 hd) z o

end R108.Terminal
