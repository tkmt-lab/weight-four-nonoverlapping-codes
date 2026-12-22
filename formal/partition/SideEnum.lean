import SideSpec

/-! Enumeration of oriented circles of concrete atom IDs. The partition is
proved for every positive atom count. Only the common-divisor calculation
uses the special half and full compositions. -/

namespace R108.Side.Enum

theorem nodup_flatMap {l : List α} {f : α → List β}
    (hl : l.Nodup) (hf : ∀ a ∈ l, (f a).Nodup)
    (huniq : ∀ a ∈ l, ∀ b ∈ l, ∀ x ∈ f a, x ∈ f b → a = b) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := List.nodup_cons.mp hl
    simp only [List.flatMap_cons, List.Nodup, List.pairwise_append]
    refine ⟨hf a (by simp), ih ha.2 (fun b hb => hf b (by simp [hb])) ?_, ?_⟩
    · intro b hb c hc
      exact huniq b (by simp [hb]) c (by simp [hc])
    · intro x hx y hy he
      subst y
      obtain ⟨b, hb, hxb⟩ := List.mem_flatMap.mp hy
      have hab := huniq a (by simp) b (by simp [hb]) x hx hxb
      exact ha.1 (hab.symm ▸ hb)

private theorem mem_finRange (a : Fin n) : a ∈ List.finRange n := by
  exact List.mem_iff_getElem.mpr ⟨a.val, by simp, by simp⟩

private theorem finRange_nodup (n : Nat) : (List.finRange n).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij eq
  have hv := congrArg Fin.val eq
  simp at hv
  omega

theorem mem_words {s : Side} {r : Nat} {xs : Word s} :
    xs ∈ words s r ↔ xs.length = r := by
  induction r generalizing xs with
  | zero => simp [words]
  | succ r ih =>
    cases xs with
    | nil => simp [words]
    | cons x xs => simp [words, List.mem_flatMap, ih, mem_finRange]

theorem words_nodup (s : Side) (r : Nat) : (words s r).Nodup := by
  induction r with
  | zero => simp [words]
  | succ r ih =>
    unfold words
    apply nodup_flatMap
    · exact finRange_nodup _
    · intro a _
      refine List.Pairwise.map _ ?_ ih
      intro x y h eq
      exact h (List.cons.inj eq).2
    · intro a _ b _ x hxa hxb
      obtain ⟨xs, _, rfl⟩ := List.mem_map.mp hxa
      obtain ⟨ys, _, he⟩ := List.mem_map.mp hxb
      exact (List.cons.inj he).1.symm

theorem mem_bucket {s : Side} {u : Degree} {r : Nat} {xs : Word s} :
    xs ∈ bucket s u r ↔ xs.length = r ∧ comp s xs = u := by
  simp [bucket, mem_words]

theorem bucket_nodup (s : Side) (u : Degree) (r : Nat) : (bucket s u r).Nodup :=
  (words_nodup s r).filter _

theorem length_le_size_comp (s : Side) (xs : Word s) : xs.length ≤ size (comp s xs) := by
  induction xs with
  | nil => simp [comp, size]
  | cons a xs ih =>
    have ha := s.positive a
    simp only [List.length_cons, comp, plus, size] at *
    omega

theorem mem_lengths {u : Degree} {r : Nat} : r ∈ lengths u ↔ 1 ≤ r ∧ r ≤ size u := by
  simp only [lengths, List.mem_range'_1]
  omega

theorem lengths_nodup (u : Degree) : (lengths u).Nodup := by
  exact List.nodup_range'

private theorem eraseDups_loop_spec [BEq α] [LawfulBEq α] (l acc : List α) (ha : acc.Nodup) :
    (List.eraseDups.loop l acc).Nodup ∧
      (∀ x, x ∈ List.eraseDups.loop l acc ↔ x ∈ l ∨ x ∈ acc) := by
  induction l generalizing acc with
  | nil =>
    constructor
    · exact List.pairwise_reverse.mpr (ha.imp Ne.symm)
    · simp [List.eraseDups.loop]
  | cons a l ih =>
    by_cases h : a ∈ acc
    · simp only [List.eraseDups.loop, List.elem_eq_mem, h, decide_true]
      have hrec := ih acc ha
      refine ⟨hrec.1, fun x => ?_⟩
      rw [hrec.2, List.mem_cons]
      constructor
      · exact fun hx => hx.imp Or.inr id
      · rintro ((rfl | hx) | hx)
        · exact Or.inr h
        · exact Or.inl hx
        · exact Or.inr hx
    · simp only [List.eraseDups.loop, List.elem_eq_mem, h, decide_false]
      have hrec := ih (a :: acc) (List.nodup_cons.mpr ⟨h, ha⟩)
      refine ⟨hrec.1, fun x => ?_⟩
      rw [hrec.2]
      simp only [List.mem_cons]
      exact (or_left_comm ..).trans or_assoc.symm

theorem mem_eraseDups [BEq α] [LawfulBEq α] {x : α} {l : List α} :
    x ∈ l.eraseDups ↔ x ∈ l := by
  simpa [List.eraseDups] using (eraseDups_loop_spec l [] (by simp)).2 x

theorem eraseDups_nodup [BEq α] [LawfulBEq α] (l : List α) : l.eraseDups.Nodup :=
  (eraseDups_loop_spec l [] (by simp)).1

theorem reads_nodup {s : Side} (xs : Word s) : (reads xs).Nodup :=
  eraseDups_nodup _

-- A cut remembers the orientation and moves only whole IDs across the boundary.
private def Cut {s : Side} (xs ys : Word s) : Prop :=
  ∃ a b : Word s, xs = a ++ b ∧ ys = b ++ a

private theorem cut_refl {s : Side} (xs : Word s) : Cut xs xs :=
  ⟨[], xs, by simp, by simp⟩

private theorem cut_symm {s : Side} {xs ys : Word s} : Cut xs ys → Cut ys xs := by
  rintro ⟨a, b, h, g⟩
  exact ⟨b, a, g, h⟩

private theorem cut_trans {s : Side} {xs ys zs : Word s} :
    Cut xs ys → Cut ys zs → Cut xs zs := by
  rintro ⟨a, b, rfl, rfl⟩ ⟨c, d, h, rfl⟩
  rcases List.append_eq_append_iff.mp h with ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩
  · exact ⟨t, d ++ b, by simp [List.append_assoc], by simp [List.append_assoc]⟩
  · exact ⟨a ++ c, t, by simp [List.append_assoc], by simp [List.append_assoc]⟩

private theorem cut_length {s : Side} {xs ys : Word s} (h : Cut xs ys) :
    xs.length = ys.length := by
  obtain ⟨a, b, rfl, rfl⟩ := h
  simp [Nat.add_comm]

private theorem comp_append_enum {s : Side} (xs ys : Word s) :
    comp s (xs ++ ys) = plus (comp s xs) (comp s ys) := by
  induction xs with
  | nil => simp [comp, plus]
  | cons a xs ih => simp [comp, plus, ih, Nat.add_assoc]

private theorem cut_comp {s : Side} {xs ys : Word s} (h : Cut xs ys) :
    comp s xs = comp s ys := by
  obtain ⟨a, b, rfl, rfl⟩ := h
  simp [comp_append_enum, plus, Nat.add_comm]

private theorem cut_rotate {s : Side} (xs : Word s) (i : Nat) :
    Cut xs (xs.rotateLeft i) := by
  simp only [List.rotateLeft]
  split
  · exact cut_refl _
  · exact ⟨_, _, (List.take_append_drop _ _).symm, rfl⟩

private theorem cut_of_mem_rotations {s : Side} {xs ys : Word s}
    (h : ys ∈ rotations xs) : Cut xs ys := by
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
  exact cut_rotate _ _

private theorem self_rotation {s : Side} (xs : Word s) (h : xs ≠ []) :
    xs ∈ rotations xs := by
  apply List.mem_map.mpr
  refine ⟨0, List.mem_range.mpr (List.length_pos_iff.mpr h), ?_⟩
  simp [List.rotateLeft]

private theorem mem_rotations_of_cut {s : Side} {xs ys : Word s}
    (hx : xs ≠ []) (h : Cut xs ys) : ys ∈ rotations xs := by
  obtain ⟨a, b, rfl, rfl⟩ := h
  by_cases ha : a = []
  · subst a
    simpa using self_rotation b (by simpa using hx)
  by_cases hb : b = []
  · subst b
    simpa using self_rotation a (by simpa using hx)
  have pa := List.length_pos_iff.mpr ha
  have pb := List.length_pos_iff.mpr hb
  have bound : a.length < (a ++ b).length := by simp; omega
  have big : ¬ (a ++ b).length ≤ 1 := by simp; omega
  apply List.mem_map.mpr
  exact ⟨a.length, List.mem_range.mpr bound, by
    simp only [List.rotateLeft, if_neg big, Nat.mod_eq_of_lt bound, List.take_left, List.drop_left]⟩

section LexicographicMinimum

variable {n : Nat}

local instance : Std.Irrefl (· < · : Fin n → Fin n → Prop) :=
  ⟨fun a => by omega⟩

local instance : Std.Asymm (· < · : Fin n → Fin n → Prop) :=
  ⟨fun a b => by omega⟩

local instance : Std.Antisymm (¬ · < · : Fin n → Fin n → Prop) :=
  ⟨fun a b h₁ h₂ => Fin.ext (by omega)⟩

local instance : Std.Total (¬ · < · : Fin n → Fin n → Prop) :=
  ⟨fun a b => by omega⟩

local instance : Trans (¬ · < · : Fin n → Fin n → Prop)
    (¬ · < · : Fin n → Fin n → Prop) (¬ · < · : Fin n → Fin n → Prop) :=
  ⟨fun {_ _ _} h₁ h₂ => by omega⟩

private theorem fold_minimum {s : Side} (l : List (Word s)) (a : Word s) :
    let f := l.foldl (fun x y => if x ≤ y then x else y) a
    f ∈ a :: l ∧ ∀ z ∈ a :: l, f ≤ z := by
  induction l generalizing a with
  | nil => simp only [List.foldl_nil, List.mem_singleton, forall_eq, true_and]; exact List.le_refl _
  | cons b l ih =>
    simp only [List.foldl_cons]
    by_cases hab : a ≤ b
    · simp only [if_pos hab]
      obtain ⟨hm, hle⟩ := ih a
      constructor
      · simp only [List.mem_cons] at hm ⊢
        exact hm.elim Or.inl (fun h => Or.inr (Or.inr h))
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hle _ (by simp)
        rcases List.mem_cons.mp hz with rfl | hz
        · exact List.le_trans (hle a (by simp)) hab
        · exact hle _ (List.mem_cons_of_mem _ hz)
    · simp only [if_neg hab]
      obtain ⟨hm, hle⟩ := ih b
      constructor
      · exact List.mem_cons_of_mem _ hm
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact List.le_trans (hle b (by simp)) ((List.le_total _ _).resolve_left hab)
        · exact hle _ hz

private theorem cut_repr {s : Side} (xs : Word s) : Cut xs (repr xs) := by
  rcases List.mem_cons.mp (fold_minimum (rotations xs) xs).1 with h | h
  · change repr xs = xs at h
    rw [h]
    exact cut_refl _
  · exact cut_of_mem_rotations h

private theorem repr_le_cut {s : Side} {xs ys : Word s} (h : Cut xs ys) :
    repr xs ≤ ys := by
  by_cases he : xs = []
  · have hl := cut_length h
    subst xs
    have hy : ys = [] := List.length_eq_zero_iff.mp (by simpa using hl.symm)
    subst ys
    exact List.nil_le _
  · exact (fold_minimum (rotations xs) xs).2 _ (List.mem_cons_of_mem _ (mem_rotations_of_cut he h))

theorem repr_le_rotation {s : Side} (xs : Word s) (j : Nat) :
    repr xs ≤ xs.rotateLeft j := repr_le_cut (cut_rotate xs j)

private theorem eq_repr_of_cut {s : Side} {xs ys : Word s} (h : Cut xs ys) :
    repr xs = repr ys :=
  List.le_antisymm (repr_le_cut (cut_trans h (cut_repr ys)))
    (repr_le_cut (cut_trans (cut_symm h) (cut_repr xs)))

end LexicographicMinimum

theorem repr_length {s : Side} (xs : Word s) : (repr xs).length = xs.length :=
  (cut_length (cut_repr xs)).symm

theorem repr_comp {s : Side} (xs : Word s) : comp s (repr xs) = comp s xs :=
  (cut_comp (cut_repr xs)).symm

theorem repr_idem {s : Side} (xs : Word s) : repr (repr xs) = repr xs :=
  (eq_repr_of_cut (cut_repr xs)).symm

theorem mem_reads_iff_repr {s : Side} {xs ys : Word s} (hy : ys ≠ []) :
    xs ∈ reads ys ↔ repr xs = repr ys := by
  rw [reads, mem_eraseDups]
  constructor
  · intro h
    exact (eq_repr_of_cut (cut_of_mem_rotations h)).symm
  · intro h
    apply mem_rotations_of_cut hy
    have hc := cut_repr xs
    rw [h] at hc
    exact cut_trans (cut_repr ys) (cut_symm hc)

theorem mem_reps {s : Side} {u : Degree} {r : Nat} {p : Word s} :
    p ∈ reps s u r ↔ p.length = r ∧ comp s p = u ∧ repr p = p := by
  unfold reps
  rw [mem_eraseDups, List.mem_map]
  constructor
  · rintro ⟨xs, hxs, rfl⟩
    obtain ⟨hlen, hcomp⟩ := mem_bucket.mp hxs
    exact ⟨(repr_length xs).trans hlen, (repr_comp xs).trans hcomp, repr_idem xs⟩
  · rintro ⟨hlen, hcomp, hfix⟩
    exact ⟨p, mem_bucket.mpr ⟨hlen, hcomp⟩, hfix⟩

theorem reps_nodup (s : Side) (u : Degree) (r : Nat) : (reps s u r).Nodup :=
  eraseDups_nodup _

private theorem rep_ne_nil {s : Side} {u : Degree} {r : Nat} {p : Word s}
    (hr : 0 < r) (hp : p ∈ reps s u r) : p ≠ [] := by
  have hlen := (mem_reps.mp hp).1
  intro h
  simp [h] at hlen
  omega

private theorem count_one_of_nodup [DecidableEq α] {x : α} {l : List α}
    (hd : l.Nodup) (hx : x ∈ l) : l.count x = 1 := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp hd
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [List.count_cons_self, List.count_eq_zero.mpr ha]
    · have hne : a ≠ x := by rintro rfl; exact ha hx
      rw [List.count_cons_of_ne hne]
      exact ih ht hx

private theorem nodup_perm_of_mem [DecidableEq α] {l₁ l₂ : List α}
    (hl : l₁.Nodup) (hr : l₂.Nodup) (hm : ∀ x, x ∈ l₁ ↔ x ∈ l₂) :
    l₁.Perm l₂ := by
  apply List.perm_iff_count.mpr
  intro x
  by_cases hx : x ∈ l₁
  · rw [count_one_of_nodup hl hx, count_one_of_nodup hr ((hm x).mp hx)]
  · rw [List.count_eq_zero.mpr hx, List.count_eq_zero.mpr (fun h => hx ((hm x).mpr h))]

/-- Reading all the representatives partitions the fixed-length bucket, even when
the side is empty or when a single word has several identical rotations. -/
theorem bucket_reads_perm (s : Side) (u : Degree) (r : Nat) (hr : 0 < r) :
    (bucket s u r).Perm ((reps s u r).flatMap reads) := by
  have hnd : ((reps s u r).flatMap reads).Nodup := by
    apply nodup_flatMap (reps_nodup s u r)
    · exact fun p _ => reads_nodup p
    · intro p hp q hq xs hxp hxq
      have h₁ := (mem_reads_iff_repr (rep_ne_nil hr hp)).mp hxp
      have h₂ := (mem_reads_iff_repr (rep_ne_nil hr hq)).mp hxq
      rw [(mem_reps.mp hp).2.2] at h₁
      rw [(mem_reps.mp hq).2.2] at h₂
      exact h₁.symm.trans h₂
  apply nodup_perm_of_mem (bucket_nodup s u r) hnd
  intro xs
  constructor
  · intro hx
    obtain ⟨hlen, hcomp⟩ := mem_bucket.mp hx
    have hp : repr xs ∈ reps s u r :=
      mem_reps.mpr ⟨(repr_length xs).trans hlen, (repr_comp xs).trans hcomp, repr_idem xs⟩
    exact List.mem_flatMap.mpr
      ⟨repr xs, hp, (mem_reads_iff_repr (rep_ne_nil hr hp)).mpr (repr_idem xs).symm⟩
  · intro hx
    obtain ⟨p, hp, hread⟩ := List.mem_flatMap.mp hx
    obtain ⟨hlen, hcomp, hfix⟩ := mem_reps.mp hp
    have heq := (mem_reads_iff_repr (rep_ne_nil hr hp)).mp hread
    rw [hfix] at heq
    exact mem_bucket.mpr
      ⟨(repr_length xs).symm.trans ((congrArg List.length heq).trans hlen),
       (repr_comp xs).symm.trans ((congrArg (comp s) heq).trans hcomp)⟩

theorem bucket_reads_length (s : Side) (u : Degree) (r : Nat) (hr : 0 < r) :
    (bucket s u r).length = ((reps s u r).map fun p => (reads p).length).sum := by
  rw [(bucket_reads_perm s u r hr).length_eq, List.length_flatMap]

theorem common_divisor (k d : Nat) (hk : 1 ≤ k) (hd : 0 < d)
    (u : Degree) (h₁ : d ∣ u.1) (h₂ : d ∣ u.2) :
    (u = half k → d = 1) ∧ (u = full k → d = 1 ∨ d = 2) := by
  constructor
  · rintro rfl
    change d ∣ 2 * k - 1 at h₁
    change d ∣ 2 at h₂
    have hb := Nat.le_of_dvd (by decide : 0 < 2) h₂
    have h : d = 1 ∨ d = 2 := by omega
    rcases h with h | rfl
    · exact h
    · omega
  · rintro rfl
    change d ∣ (2 * k - 1) + (2 * k - 1) at h₁
    change d ∣ 4 at h₂
    have hb := Nat.le_of_dvd (by decide : 0 < 4) h₂
    have h : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by omega
    rcases h with h | h | rfl | rfl
    · exact Or.inl h
    · exact Or.inr h
    · omega
    · omega

theorem gcd_half (k : Nat) (hk : 1 ≤ k) : Nat.gcd (half k).1 (half k).2 = 1 := by
  apply (common_divisor k _ hk _ (half k) (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)).1 rfl
  exact Nat.gcd_pos_of_pos_right _ (by decide : 0 < 2)

theorem gcd_full (k : Nat) (hk : 1 ≤ k) : Nat.gcd (full k).1 (full k).2 = 2 := by
  have h := (common_divisor k _ hk (Nat.gcd_pos_of_pos_right _ (by decide : 0 < 4))
    (full k) (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)).2 rfl
  have heven : 2 ∣ Nat.gcd (full k).1 (full k).2 := by
    apply Nat.dvd_gcd
    · refine ⟨2 * k - 1, ?_⟩
      change (2 * k - 1) + (2 * k - 1) = 2 * (2 * k - 1)
      omega
    · exact (by decide : 2 ∣ 4)
  rcases h with h | h
  · change 2 ∣ Nat.gcd (full k).1 4 at heven
    rw [h] at heven
    omega
  · exact h

private theorem mem_circles {s : Side} {u : Degree} {p : Word s} :
    p ∈ circles s u ↔ p ≠ [] ∧ comp s p = u ∧ repr p = p := by
  constructor
  · intro hp
    obtain ⟨r, hr, hpr⟩ := List.mem_flatMap.mp hp
    obtain ⟨hsize, hc, hfix⟩ := mem_reps.mp hpr
    have hpos := (mem_lengths.mp hr).1
    exact ⟨fun he => by simp [he] at hsize; omega, hc, hfix⟩
  · rintro ⟨hne, hc, hfix⟩
    have hpos : 0 < p.length := List.length_pos_iff.mpr hne
    have hbound := length_le_size_comp s p
    rw [hc] at hbound
    exact List.mem_flatMap.mpr
      ⟨p.length, mem_lengths.mpr ⟨hpos, hbound⟩, mem_reps.mpr ⟨rfl, hc, hfix⟩⟩

private theorem circles_nodup (s : Side) (u : Degree) : (circles s u).Nodup := by
  apply nodup_flatMap (lengths_nodup u) (fun r _ => reps_nodup s u r)
  intro r _ t _ p hpr hpt
  exact (mem_reps.mp hpr).1.symm.trans (mem_reps.mp hpt).1

private theorem unique_circle (s : Side) (u : Degree) (xs : Word s)
    (hne : xs ≠ []) (hc : comp s xs = u) :
    ∃ p ∈ circles s u, xs ∈ reads p ∧ ∀ q ∈ circles s u, xs ∈ reads q → q = p := by
  have hpos := List.length_pos_iff.mpr hne
  have hlen := repr_length xs
  have hp : repr xs ≠ [] := fun he => by simp [he] at hlen; omega
  refine ⟨repr xs, mem_circles.mpr ⟨hp, (repr_comp xs).trans hc, repr_idem xs⟩,
    (mem_reads_iff_repr hp).mpr (repr_idem xs).symm, ?_⟩
  intro q hq hx
  obtain ⟨hqne, _, hfix⟩ := mem_circles.mp hq
  exact hfix.symm.trans ((mem_reads_iff_repr hqne).mp hx).symm

theorem bridge : R108.Side.EnumSpec := by
  refine ⟨?_, common_divisor⟩
  intro s k hk u hu
  refine ⟨circles_nodup s u, fun _ => mem_circles, unique_circle s u, ?_⟩
  intro r hr
  refine ⟨List.all_eq_true.mpr ?_, bucket_reads_length s u r (mem_lengths.mp hr).1⟩
  intro p hp
  obtain ⟨hlen, hc, _⟩ := mem_reps.mp hp
  exact decide_eq_true ⟨hlen, hc⟩

end R108.Side.Enum

#print axioms R108.Side.Enum.bridge
