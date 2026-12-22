import AtomPairSpec

/-!
# Recovery of two strict half words

All positions and rotations are measured in concrete atoms. The alphabet maps
each atom to its composition only for the height comparisons. List equality
in the reconstruction and the stabilizer retains the original atom IDs.
-/

namespace R108.AtomPairs.Recover

variable {α : Type} {A : Alphabet α} {k : Nat} {x y u v w : Word α} {i j : Nat}

private theorem sum_append_nat (u v : List Nat) : (u ++ v).sum = u.sum + v.sum := by
  induction u with
  | nil => simp
  | cons a u ih => simp [ih, Nat.add_assoc]

theorem height_append (A : Alphabet α) (k : Nat) (x y : Word α) :
    height A k (x ++ y) = height A k x + height A k y := by
  simp only [height, nZeros, nOnes, List.map_append, sum_append_nat,
    Int.natCast_add, Int.mul_add]
  omega

theorem height_half (hx : Half A k x) : height A k x = 0 := by
  simp [height, hx.1, hx.2, Int.mul_comm]

theorem half_pos (hx : Half A k x) : 0 < x.length := by
  cases x with
  | nil => simp [Half, nOnes] at hx
  | cons a l => simp

private theorem join_prefix (hx : Half A k x) (sx : Strict A k x)
    (sy : Strict A k y) (i : Fin (x ++ y).length) :
    (i.val = 0 ∨ i.val = x.length) ∧ height A k ((x ++ y).take i.val) = 0 ∨
    (i.val ≠ 0 ∧ i.val ≠ x.length) ∧ 0 < height A k ((x ++ y).take i.val) := by
  by_cases hzero : i.val = 0
  · exact Or.inl ⟨Or.inl hzero, by simp [hzero, height, nZeros, nOnes]⟩
  by_cases hmid : i.val = x.length
  · exact Or.inl ⟨Or.inr hmid, by
      simpa [hmid, List.take_append_of_le_length (Nat.le_refl _)] using (height_half hx)⟩
  right
  refine ⟨⟨hzero, hmid⟩, ?_⟩
  by_cases hleft : i.val < x.length
  · rw [List.take_append_of_le_length (Nat.le_of_lt hleft)]
    exact sx ⟨i.val, hleft⟩ (by dsimp; omega)
  · have hi : i.val < x.length + y.length := by simpa only [List.length_append] using i.isLt
    have hj : i.val - x.length < y.length := by omega
    have hs := sy ⟨i.val - x.length, hj⟩ (by dsimp; omega)
    have he : i.val = x.length + (i.val - x.length) := by omega
    calc
      0 < height A k (y.take (i.val - x.length)) := hs
      _ = height A k (x ++ y.take (i.val - x.length)) := by rw [height_append, height_half hx, Int.zero_add]
      _ = height A k ((x ++ y).take i.val) := by
        rw [← List.take_append]
        exact congrArg (fun n => height A k ((x ++ y).take n)) he.symm

/-- A balanced strict join attains its minimum precisely at its two starts. -/
theorem min_join (_hk : 1 ≤ k) (hx : Half A k x) (sx : Strict A k x)
    (hy : Half A k y) (sy : Strict A k y) (i : Fin (x ++ y).length) :
    IsMin A k (x ++ y) i ↔ i.val = 0 ∨ i.val = x.length := by
  have hlen : 0 < (x ++ y).length := by
    rw [List.length_append]
    have := half_pos hy
    omega
  constructor
  · intro hm
    rcases join_prefix hx sx sy i with ⟨h, _⟩ | ⟨_, hp⟩
    · exact h
    · have hz := hm ⟨0, hlen⟩
      change height A k ((x ++ y).take i.val) ≤ height A k [] at hz
      have hempty : height A k [] = 0 := by simp [height, nZeros, nOnes]
      rw [hempty] at hz
      omega
  · intro h j
    rcases join_prefix hx sx sy i with ⟨_, hi⟩ | ⟨hne, _⟩
    · rw [hi]
      rcases join_prefix hx sx sy j with ⟨_, hj⟩ | ⟨_, hj⟩ <;> omega
    · exact False.elim (h.elim hne.1 hne.2)

theorem seams (hk : 1 ≤ k) (hx : Half A k x) (sx : Strict A k x)
    (hy : Half A k y) (sy : Strict A k y) :
    ∃ p q : Fin (x ++ y).length, p.val = 0 ∧ q.val = x.length ∧
      p ≠ q ∧ IsMin A k (x ++ y) p ∧ IsMin A k (x ++ y) q := by
  have hxp := half_pos hx
  have hyp := half_pos hy
  let p : Fin (x ++ y).length := ⟨0, by simp; omega⟩
  let q : Fin (x ++ y).length := ⟨x.length, by simp [hyp]⟩
  refine ⟨p, q, rfl, rfl, ?_, (min_join hk hx sx hy sy p).2 (.inl rfl),
    (min_join hk hx sx hy sy q).2 (.inr rfl)⟩
  intro he
  have hval : 0 = x.length := congrArg Fin.val he
  omega

theorem length_rot (w : Word α) (i : Nat) : (rot w i).length = w.length := by
  simp [rot]
  omega

theorem rot_seam (a b : Word α) : rot (a ++ b) a.length = b ++ a := by
  simp [rot]

private theorem cutThree (w : Word α) (s t : Nat) (h : s + t ≤ w.length) :
    ∃ a b c : Word α, w = (a ++ b) ++ c ∧ s = a.length ∧ t = b.length := by
  refine ⟨w.take s, (w.drop s).take t, (w.drop s).drop t, ?_, ?_, ?_⟩
  · rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
  · simp only [List.length_take]
    omega
  · simp only [List.length_take, List.length_drop]
    omega

/-- The cuts are in one of two circular orders. The third block may be empty. -/
private theorem cutOrder (hi : i < w.length) (hj : j < w.length) :
    (∃ a b c : Word α, w = (a ++ b) ++ c ∧ i = a.length ∧ j = b.length ∧
        (i+j)%w.length = (a ++ b).length) ∨
    (∃ a b c : Word α, w = (a ++ b) ++ c ∧ i = (a ++ b).length ∧ j = (c ++ a).length ∧
        (i+j)%w.length = a.length) := by
  by_cases h : i + j < w.length
  · obtain ⟨a,b,c, hw, ha,hb⟩ := cutThree w i j (by omega)
    exact Or.inl ⟨a,b,c,hw,ha,hb, by rw [Nat.mod_eq_of_lt h,ha,hb,List.length_append]⟩
  · let d := i + j - w.length
    have hd : d ≤ i := by dsimp [d]; omega
    obtain ⟨a,b,c,hw,ha,hb⟩ := cutThree w d (i-d) (by omega)
    have hn := congrArg List.length hw
    simp only [List.length_append] at hn
    have hmod : (i+j)%w.length = d := by
      rw [Nat.mod_eq_sub_mod (by omega : w.length ≤ i+j), Nat.mod_eq_of_lt (by dsimp [d] at *; omega)]
    exact Or.inr ⟨a,b,c,hw,by simp only [List.length_append]; omega,
      by simp only [List.length_append]; dsimp [d] at *; omega, hmod.trans ha⟩

theorem rot_rot (hi : i < w.length) (hj : j < w.length) :
    rot (rot w i) j = rot w ((i+j)%w.length) := by
  rcases cutOrder hi hj with ⟨a,b,c,hw,hi',hj',hd⟩ | ⟨a,b,c,hw,hi',hj',hd⟩
  · rw [hd,hi',hj',hw,rot_seam]
    rw [List.append_assoc,rot_seam,List.append_assoc,rot_seam,List.append_assoc]
  · rw [hd,hi',hj',hw,rot_seam,← List.append_assoc c a b,rot_seam,
      List.append_assoc,rot_seam,List.append_assoc]

private theorem undoRotation (w : Word α) (i : Nat) :
    rot (rot w i) (w.length-i) = w := by
  change rot (w.drop i ++ w.take i) (w.length-i) = w
  rw [← List.length_drop,rot_seam,List.take_append_drop]

theorem rot_fixed_iff (hi : i < w.length) (hj : j < w.length) :
    rot (rot w i) j = rot w i ↔ rot w j = w := by
  have commutes : rot (rot w i) j = rot (rot w j) i := by
    rw [rot_rot hi hj,rot_rot hj hi,Nat.add_comm i j]
  rw [commutes]
  constructor
  · intro h
    calc
      rot w j = rot (rot (rot w j) i) ((rot w j).length-i) := (undoRotation _ _).symm
      _ = rot (rot w i) (w.length-i) := by rw [h,length_rot]
      _ = w := undoRotation _ _
  · intro h
    rw [h]

private theorem rotatedPrefixHeight (hz : height A k w = 0)
    (hi : i < w.length) (hj : j < w.length) :
    height A k ((rot w i).take j) =
      height A k (w.take ((i+j)%w.length)) - height A k (w.take i) := by
  rcases cutOrder hi hj with ⟨a,b,c,hw,hi',hj',hd⟩ | ⟨a,b,c,hw,hi',hj',hd⟩
  · rw [hd,hi',hj',hw]
    have hr : rot ((a++b)++c) a.length = b ++ (c ++ a) := by
      rw [List.append_assoc,rot_seam,List.append_assoc]
    rw [hr]
    simp [List.take_append,height_append]
    omega
  · rw [hd,hi',hj',hw]
    have hr : rot ((a++b)++c) (a++b).length = (c ++ a) ++ b := by
      rw [rot_seam,List.append_assoc]
    rw [hr]
    rw [hw,height_append,height_append] at hz
    simp [List.take_append,height_append]
    omega

private theorem offsetPreimage {n i p : Nat} (hi : i < n) (hp : p < n) :
    ∃ j, j < n ∧ (i+j)%n = p := by
  by_cases h : i ≤ p
  · exact ⟨p-i,by omega,by rw [show i+(p-i)=p by omega,Nat.mod_eq_of_lt hp]⟩
  · refine ⟨n-i+p,by omega,?_⟩
    rw [show i+(n-i+p)=p+n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hp]

theorem min_rot_iff (hz : height A k w = 0) (hi : i < w.length)
    (j : Fin (rot w i).length) :
    IsMin A k (rot w i) j ↔ IsMin A k w ⟨(i+j.val)%w.length,Nat.mod_lt _ (by omega)⟩ := by
  have hj : j.val < w.length := Nat.lt_of_lt_of_eq j.isLt (length_rot _ _)
  constructor
  · intro h p
    obtain ⟨l,hl,he⟩ := offsetPreimage hi p.isLt
    have hl' : l < (rot w i).length := by rwa [length_rot]
    have hp := h ⟨l,hl'⟩
    change height A k ((rot w i).take j.val) ≤ height A k ((rot w i).take l) at hp
    rw [rotatedPrefixHeight hz hi hj,rotatedPrefixHeight hz hi hl,he] at hp
    exact (Int.sub_le_sub_right_iff).mp hp
  · intro h q
    have hq : q.val < w.length := Nat.lt_of_lt_of_eq q.isLt (length_rot _ _)
    have hp := h ⟨(i+q.val)%w.length, Nat.mod_lt _ (by omega)⟩
    change height A k (w.take ((i+j.val)%w.length)) ≤ height A k (w.take ((i+q.val)%w.length)) at hp
    rw [rotatedPrefixHeight hz hi hj,rotatedPrefixHeight hz hi hq]
    omega

private theorem arc_mod {a n : Nat} (h : a < n + n) :
    a % n = if a < n then a else a - n := by
  split
  · exact Nat.mod_eq_of_lt ‹_›
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

-- Translate the original seams 0 and m to positions relative to origin r.
private theorem arc_positions {r m n : Nat} (hr : r < n) (hm : 0 < m) (hmn : m < n) :
    ∃ p q : Fin n, p ≠ q ∧ (r + p.val) % n = 0 ∧ (r + q.val) % n = m ∧
      (∀ j : Fin n, ((r+j.val) % n = 0 ∨ (r+j.val) % n = m) ↔ j = p ∨ j = q) ∧
      (p.val + m) % n = q.val ∧ (q.val + (n - m)) % n = p.val := by
  let p := if r = 0 then 0 else n - r
  let q := if r ≤ m then m - r else n + m - r
  have hp : p < n := by dsimp [p]; split <;> omega
  have hq : q < n := by dsimp [q]; split <;> omega
  refine ⟨⟨p,hp⟩, ⟨q,hq⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e
    have eq : p = q := congrArg Fin.val e
    dsimp [p,q] at eq
    split at eq <;> split at eq <;> omega
  · change (r + p) % n = 0
    rw [arc_mod (by omega)]
    dsimp [p]
    split <;> split <;> omega
  · change (r + q) % n = m
    rw [arc_mod (by omega)]
    dsimp [q]
    split <;> split <;> omega
  · intro j
    rw [arc_mod (by have := j.isLt; omega), Fin.ext_iff, Fin.ext_iff]
    change ((_ = 0 ∨ _ = m) ↔ j.val = p ∨ j.val = q)
    dsimp [p,q]
    have := j.isLt
    split <;> split <;> split <;> omega
  · change (p + m) % n = q
    rw [arc_mod (by omega)]
    dsimp [p,q]
    split <;> split <;> split <;> omega
  · change (q + (n-m)) % n = p
    rw [arc_mod (by omega)]
    dsimp [p,q]
    split <;> split <;> split <;> omega

/-- In any reading the two minima delimit the original atom lists in circular order. -/
theorem arcs_read (hk : 1 ≤ k) (hx : Half A k x) (sx : Strict A k x)
    (hy : Half A k y) (sy : Strict A k y) {t : Word α} (ht : orbit (x ++ y) t) :
    ∃ p q : Fin t.length, p ≠ q ∧
      (∀ j, IsMin A k t j ↔ j = p ∨ j = q) ∧
      (p.val + x.length) % t.length = q.val ∧
      (q.val + y.length) % t.length = p.val ∧
      rot t p.val = x ++ y ∧ rot t q.val = y ++ x := by
  obtain ⟨r, rfl⟩ := ht
  have hlen := length_rot (x ++ y) r.val
  have hm : x.length < (x ++ y).length := by
    have := half_pos hy
    simp only [List.length_append]
    omega
  obtain ⟨p,q,hpq,hp,hq,hmj,hdp,hdq⟩ := arc_positions r.isLt (half_pos hx) hm
  let p' : Fin (rot (x ++ y) r.val).length := ⟨p.val, hlen.symm ▸ p.isLt⟩
  let q' : Fin (rot (x ++ y) r.val).length := ⟨q.val, hlen.symm ▸ q.isLt⟩
  refine ⟨p', q', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have he := congrArg Fin.val h
    exact hpq (Fin.ext he)
  · intro j
    have hz : height A k (x ++ y) = 0 := by
      rw [height_append, height_half hx, height_half hy, Int.zero_add]
    rw [min_rot_iff hz r.isLt j, min_join hk hx sx hy sy]
    exact (hmj ⟨j.val, by simpa only [← hlen] using j.isLt⟩).trans (by simp [Fin.ext_iff, p', q'])
  · simpa only [p', q', hlen] using hdp
  · have hd : (x ++ y).length - x.length = y.length := by rw [List.length_append]; omega
    simpa only [p', q', hlen, hd] using hdq
  · change rot (rot (x ++ y) r.val) p.val = _
    rw [rot_rot r.isLt p.isLt, hp]
    simp [rot]
  · change rot (rot (x ++ y) r.val) q.val = _
    rw [rot_rot r.isLt q.isLt, hq, rot_seam]

private theorem transportMin {a b : Word α} (e : a = b) {j : Nat}
    {ha : j < a.length} {hb : j < b.length} :
    IsMin A k a ⟨j, ha⟩ → IsMin A k b ⟨j, hb⟩ := by
  cases e
  exact id

private theorem aligned (hk : 1 ≤ k) (hx : Half A k x) (sx : Strict A k x)
    (hy : Half A k y) (sy : Strict A k y) (hu : Half A k u) (su : Strict A k u)
    (hv : Half A k v) (sv : Strict A k v) (e : x ++ y = u ++ v) :
    x = u ∧ y = v := by
  have px := half_pos hx
  have py := half_pos hy
  have ix : x.length < (x ++ y).length := by simp; omega
  have iu : x.length < (u ++ v).length := e ▸ ix
  have hmin := (min_join hk hx sx hy sy ⟨_, ix⟩).2 (Or.inr rfl)
  have hmin' : IsMin A k (u ++ v) ⟨_, iu⟩ := transportMin e hmin
  have cases' := (min_join hk hu su hv sv _).1 hmin'
  change x.length = 0 ∨ x.length = u.length at cases'
  have l : x.length = u.length := by omega
  constructor
  · simpa [l] using congrArg (List.take x.length) e
  · simpa [l] using congrArg (List.drop x.length) e

private theorem start_seam (hk : 1 ≤ k) (hx : Half A k x) (sx : Strict A k x)
    (hy : Half A k y) (sy : Strict A k y) (hu : Half A k u) (su : Strict A k u)
    (hv : Half A k v) (sv : Strict A k v) (i : Fin (x ++ y).length)
    (e : rot (x ++ y) i.val = u ++ v) : i.val = 0 ∨ i.val = x.length := by
  have hz : height A k (x ++ y) = 0 := by rw [height_append, height_half hx, height_half hy]; rfl
  have pu := half_pos hu
  have pn : 0 < (u ++ v).length := by simp; omega
  have pr : 0 < (rot (x ++ y) i.val).length := e ▸ pn
  have hzero := (min_join hk hu su hv sv ⟨0, pn⟩).2 (Or.inl rfl)
  have hmin : IsMin A k (rot (x ++ y) i.val) ⟨0, pr⟩ := transportMin e.symm hzero
  have translated := (min_rot_iff hz i.isLt ⟨0, pr⟩).1 hmin
  simpa only [Nat.add_zero, Nat.mod_eq_of_lt i.isLt] using (min_join hk hx sx hy sy _).1 translated

/-- Equality of oriented circles determines the unordered pair of atom lists. -/
theorem recoverPair (hk : 1 ≤ k) (hx : Half A k x) (sx : Strict A k x)
    (hy : Half A k y) (sy : Strict A k y) (hu : Half A k u) (su : Strict A k u)
    (hv : Half A k v) (sv : Strict A k v) (e : orbit (x ++ y) = orbit (u ++ v)) :
    (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  have pu := half_pos hu
  have pn : 0 < (u ++ v).length := by simp; omega
  have mem : orbit (u ++ v) (u ++ v) := ⟨⟨0, pn⟩, by simp [rot]⟩
  rw [← e] at mem
  obtain ⟨i, hi⟩ := mem
  rcases start_seam hk hx sx hy sy hu su hv sv i hi with h | h
  · have eqJoin : x ++ y = u ++ v := by simpa [h, rot] using hi
    exact Or.inl (aligned hk hx sx hy sy hu su hv sv eqJoin)
  · have eqJoin : y ++ x = u ++ v := by simpa only [h, rot_seam] using hi
    have swapped := aligned hk hy sy hx sx hu su hv sv eqJoin
    exact Or.inr ⟨swapped.2, swapped.1⟩

theorem fixed_iff (hk : 1 ≤ k) (hx : Half A k x) (sx : Strict A k x)
    (hy : Half A k y) (sy : Strict A k y) (i : Fin (x ++ y).length) :
    rot (x ++ y) i.val = x ++ y ↔ i.val = 0 ∨ (x = y ∧ i.val = x.length) := by
  constructor
  · intro e
    rcases start_seam hk hx sx hy sy hx sx hy sy i e with h | h
    · exact Or.inl h
    · rw [h, rot_seam] at e
      exact Or.inr ⟨(aligned hk hy sy hx sx hx sx hy sy e).1.symm, h⟩
  · rintro (h | ⟨rfl, h⟩)
    · simp [h, rot]
    · rw [h, rot_seam]

/-- Count the distinguished offsets in an initial segment. The induction also
covers the intermediate segments which have not yet reached the second seam. -/
private theorem countSeams (p : Nat → Bool) (a : Nat) (ha : 0 < a)
    (diagonal : Prop) [Decidable diagonal] (n : Nat)
    (h : ∀ i < n, p i = true ↔ i = 0 ∨ (diagonal ∧ i = a)) :
    ((List.range n).filter p).length =
      (if 0 < n then 1 else 0) + (if diagonal ∧ a < n then 1 else 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append,
        ih (fun i hi => h i (Nat.lt_succ_of_lt hi))]
    have hn := h n (Nat.lt_succ_self n)
    by_cases hp : p n = true
    · have hp' := hn.mp hp
      simp only [List.filter_cons, hp, if_true, List.filter_nil, List.length_cons,
                 List.length_nil]
      by_cases hd : diagonal <;> simp [hd] at hp' ⊢ <;>
        (repeat' split) <;> omega
    · have hp' : ¬ (n = 0 ∨ (diagonal ∧ n = a)) := fun hh => hp (hn.mpr hh)
      simp only [List.filter_cons, hp, if_false, List.filter_nil, List.length_nil]
      by_cases hd : diagonal <;> simp [hd] at hp' ⊢ <;>
        (repeat' split) <;> omega

/-- Every reading of the oriented circle has the same fixed atom offsets. -/
theorem stab_read [DecidableEq α] (hk : 1 ≤ k) (hx : Half A k x)
    (sx : Strict A k x) (hy : Half A k y) (sy : Strict A k y)
    {t : Word α} (ht : orbit (x ++ y) t) :
    stabSize t = (if x = y then 2 else 1) := by
  obtain ⟨r, rfl⟩ := ht
  have hxpos := half_pos hx
  have hypos := half_pos hy
  unfold stabSize
  rw [length_rot]
  have classified (i : Nat) (hi : i < (x ++ y).length) :
      decide (rot (rot (x ++ y) r.val) i = rot (x ++ y) r.val) = true ↔
        i = 0 ∨ (x = y ∧ i = x.length) := by
    rw [decide_eq_true_eq]
    exact (rot_fixed_iff r.isLt hi).trans (fixed_iff hk hx sx hy sy ⟨i, hi⟩)
  rw [countSeams _ x.length hxpos (x = y) _ classified]
  have hpos : 0 < (x ++ y).length := by simp only [List.length_append]; omega
  have hseam : x.length < (x ++ y).length := by simp [hypos]
  rw [if_pos hpos]
  by_cases hxy : x = y
  · rw [if_pos ⟨hxy, hseam⟩, if_pos hxy]
  · rw [if_neg (fun h => hxy h.1), if_neg hxy]

/-- The integer twice the coefficient of the orbit, including square words. -/
theorem mass [DecidableEq α] (hk : 1 ≤ k) (hx : Half A k x)
    (sx : Strict A k x) (hy : Half A k y) (sy : Strict A k y) :
    twiceMass (orbit (x ++ y)) = (if x = y then 1 else 2) := by
  have hxpos := half_pos hx
  have hpos : 0 < (x ++ y).length := by simp only [List.length_append]; omega
  have inhabit : ∃ w, orbit (x ++ y) w :=
    ⟨_, ⟨⟨0, hpos⟩, rfl⟩⟩
  unfold twiceMass
  rw [dif_pos inhabit, stab_read hk hx sx hy sy (Classical.choose_spec inhabit)]
  by_cases hxy : x = y <;> simp [hxy]

end R108.AtomPairs.Recover
