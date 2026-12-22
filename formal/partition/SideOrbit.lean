import SideSpec

namespace R108.Side.Orbit

/-- A shift cuts at an atom boundary, even for empty and one-atom words. -/
theorem rot_split (xs : List α) (i : Nat) :
    xs.rotateLeft i = xs.drop (i % xs.length) ++ xs.take (i % xs.length) := by
  cases xs with
  | nil => simp
  | cons a t =>
    cases t with
    | nil => simp [List.rotateLeft, Nat.mod_one]
    | cons b t => simp [List.rotateLeft]

theorem rot_length (xs : List α) (i : Nat) : (xs.rotateLeft i).length = xs.length := by
  simp only [rot_split, List.length_append, List.length_drop, List.length_take]
  omega

theorem rot_full (xs : List α) : xs.rotateLeft xs.length = xs := by simp [rot_split]

theorem rot_zero (xs : List α) : xs.rotateLeft 0 = xs := List.rotateLeft_zero

theorem rot_mod (xs : List α) (i : Nat) :
    xs.rotateLeft (i % xs.length) = xs.rotateLeft i := by simp [rot_split]

/-- The atom at new position j occupied position (i+j) mod length. -/
theorem rot_elem (xs : List α) (i j : Nat) (hj : j < (xs.rotateLeft i).length) :
    (xs.rotateLeft i)[j]'hj = xs[(i+j) % xs.length]'(by
      rw [rot_length] at hj
      exact Nat.mod_lt _ (by omega)) := by
  have hj' : j < xs.length := by simpa [rot_length] using hj
  have hd : i % xs.length < xs.length := Nat.mod_lt _ (by omega)
  simp only [rot_split, List.getElem_append, List.length_drop]
  split
  · rename_i h
    simp only [List.getElem_drop]
    congr 1
    rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt (by omega : i % xs.length + j < xs.length)]
  · rename_i h
    simp only [List.getElem_take]
    congr 1
    rw [← Nat.mod_add_mod, Nat.mod_eq_sub_mod (by omega : xs.length ≤ i % xs.length + j),
      Nat.mod_eq_of_lt (by omega : i % xs.length + j - xs.length < xs.length)]
    omega

theorem rot_add (xs : List α) (i j : Nat) :
    (xs.rotateLeft i).rotateLeft j = xs.rotateLeft (i+j) := by
  apply List.ext_getElem (by simp only [rot_length])
  intro k hk₁ hk₂
  simp only [rot_elem, rot_length, Nat.add_mod_mod, Nat.add_assoc]

private theorem mem_rot_forward {s : Side} (xs ys : Word s) (i : Nat)
    (hy : ys ∈ rotations (xs.rotateLeft i)) : ys ∈ rotations xs := by
  obtain ⟨j, hj, e⟩ := List.mem_map.mp hy
  have hj' : j < xs.length := by simpa [rot_length] using List.mem_range.mp hj
  apply List.mem_map.mpr
  refine ⟨(i+j) % xs.length, List.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
  simpa only [rot_add, rot_mod] using e

private theorem rot_undo (xs : List α) (i : Nat) :
    (xs.rotateLeft i).rotateLeft (xs.length - i % xs.length) = xs := by
  cases xs with
  | nil => simp
  | cons a t =>
    let xs := a :: t
    change (xs.rotateLeft i).rotateLeft (xs.length - i % xs.length) = xs
    have hd : i % xs.length < xs.length := Nat.mod_lt _ (by simp [xs])
    conv => lhs; arg 1; rw [← rot_mod xs i]
    rw [rot_add, show i % xs.length + (xs.length - i % xs.length) = xs.length by omega, rot_full]

theorem mem_rotations_rotate {s : Side} (xs ys : Word s) (i : Nat) :
    ys ∈ rotations (xs.rotateLeft i) ↔ ys ∈ rotations xs := by
  refine ⟨mem_rot_forward xs ys i, ?_⟩
  intro h
  apply mem_rot_forward (xs.rotateLeft i) ys (xs.length - i % xs.length)
  simpa only [rot_undo] using h

private theorem mem_dedup_loop {α : Type} [BEq α] [LawfulBEq α] (x : α) (l acc : List α) :
    x ∈ List.eraseDups.loop l acc ↔ x ∈ acc ∨ x ∈ l := by
  induction l generalizing acc with
  | nil => simp [List.eraseDups.loop]
  | cons a l ih =>
    by_cases ha : a ∈ acc
    · simp only [List.eraseDups.loop, List.elem_eq_mem, ha, decide_true, ih, List.mem_cons]
      exact ⟨fun h => h.imp_right Or.inr, fun h => h.elim Or.inl
        (fun h' => h'.elim (fun e => Or.inl (by simpa [e] using ha)) Or.inr)⟩
    · simp only [List.eraseDups.loop, List.elem_eq_mem, ha, decide_false, ih, List.mem_cons]
      simp only [or_assoc, or_left_comm, or_comm]

private theorem nodup_dedup_loop {α : Type} [BEq α] [LawfulBEq α] (l acc : List α)
    (h : acc.Nodup) : (List.eraseDups.loop l acc).Nodup := by
  induction l generalizing acc with
  | nil => exact (List.reverse_perm acc).symm.nodup h
  | cons a l ih =>
    by_cases ha : a ∈ acc
    · simpa only [List.eraseDups.loop, List.elem_eq_mem, ha, decide_true] using ih acc h
    · simpa only [List.eraseDups.loop, List.elem_eq_mem, ha, decide_false] using
        ih (a :: acc) (List.nodup_cons.mpr ⟨ha, h⟩)

theorem mem_eraseDups_iff {α : Type} [BEq α] [LawfulBEq α] {x : α} {l : List α} :
    x ∈ l.eraseDups ↔ x ∈ l := by
  simpa [List.eraseDups] using mem_dedup_loop x l []

theorem nodup_eraseDups {α : Type} [BEq α] [LawfulBEq α] (l : List α) :
    l.eraseDups.Nodup :=
  nodup_dedup_loop l [] .nil

private theorem count_nodup_eq_indicator {α : Type} [BEq α] [LawfulBEq α]
    (l : List α) (h : l.Nodup) (x : α) : l.count x = if x ∈ l then 1 else 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp h
    by_cases e : x = a
    · subst x
      simp [ih ht, ha]
    · simp [List.count_cons, ih ht, e, Ne.symm e]

theorem length_eq_of_nodup_mem {α : Type} [DecidableEq α] {l₁ l₂ : List α}
    (h₁ : l₁.Nodup) (h₂ : l₂.Nodup) (hm : ∀ x, x ∈ l₁ ↔ x ∈ l₂) :
    l₁.length = l₂.length := by
  apply List.Perm.length_eq
  apply List.perm_iff_count.mpr
  intro x
  rw [count_nodup_eq_indicator _ h₁, count_nodup_eq_indicator _ h₂]
  simp only [hm]

/-- Descend from one witness until no smaller witness exists. -/
private theorem least_witness (P : Nat → Prop) (n : Nat) (h : P n) :
    ∃ p, P p ∧ ∀ q, P q → p ≤ q := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases smaller : ∃ q, q < n ∧ P q
    · obtain ⟨q, hqn, hq⟩ := smaller
      exact ih q hqn hq
    · refine ⟨n, h, fun q hq => ?_⟩
      exact Nat.le_of_not_gt (fun hqn => smaller ⟨q, hqn, hq⟩)

/-- Equality of two atom rotations is precisely equality of their residues
modulo the least positive fixing shift. -/
theorem exists_period {s : Side} (xs : Word s) (hn : xs ≠ []) :
    ∃ p : Nat, 0 < p ∧ p ∣ xs.length ∧ xs.rotateLeft p = xs ∧
      ∀ i j : Nat, xs.rotateLeft i = xs.rotateLeft j ↔ i % p = j % p := by
  have lengthPos : 0 < xs.length := List.length_pos_iff.mpr hn
  obtain ⟨p, ⟨hp, fix⟩, least⟩ := least_witness
    (fun j => 0 < j ∧ xs.rotateLeft j = xs) xs.length ⟨lengthPos, rot_full xs⟩
  have add_period (n : Nat) : xs.rotateLeft (p+n) = xs.rotateLeft n := by
    rw [← rot_add, fix]
  have reduce_multiple (q n : Nat) :
      xs.rotateLeft (p*q+n) = xs.rotateLeft n := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, show p*q+p+n = p+(p*q+n) by omega, add_period, ih]
  have reduce (n : Nat) : xs.rotateLeft n = xs.rotateLeft (n % p) := by
    calc
      _ = xs.rotateLeft (p*(n/p) + n%p) := congrArg _ (Nat.div_add_mod n p).symm
      _ = _ := reduce_multiple _ _
  have short_ne {i j : Nat} (hij : i < j) (hjp : j < p) :
      xs.rotateLeft i ≠ xs.rotateLeft j := by
    intro eq
    have shifted := congrArg (fun w : Word s => w.rotateLeft (p-i)) eq
    change (xs.rotateLeft i).rotateLeft (p-i) = (xs.rotateLeft j).rotateLeft (p-i) at shifted
    rw [rot_add, rot_add, show i+(p-i) = p by omega, fix,
        show j+(p-i) = p+(j-i) by omega, add_period] at shifted
    have := least (j-i) ⟨by omega, shifted.symm⟩
    omega
  have classify (i j : Nat) : xs.rotateLeft i = xs.rotateLeft j ↔ i % p = j % p := by
    rw [reduce i, reduce j]
    constructor
    · intro eq
      have hi := Nat.mod_lt i hp
      have hj := Nat.mod_lt j hp
      by_cases h : i % p < j % p
      · exact False.elim (short_ne h hj eq)
      · by_cases g : j % p < i % p
        · exact False.elim (short_ne g hi eq.symm)
        · omega
    · exact congrArg _
  have hd := (classify xs.length 0).mp ((rot_full xs).trans (rot_zero xs).symm)
  exact ⟨p, hp, Nat.dvd_of_mod_eq_zero (by simpa using hd), fix, classify⟩

/-- Each successive block of `p` shifts contributes the same list of readings. -/
private theorem count_periods {α : Type} [BEq α] (f : Nat → α) (p : Nat)
    (heq : ∀ i j, i % p = j % p → f i = f j) (y : α) (q : Nat) :
    ((List.range (q * p)).map f).count y = q * (((List.range p).map f).count y) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have shift : ((List.range p).map (fun i => f (q * p + i))) = (List.range p).map f := by
      apply List.map_congr_left
      intro i _
      apply heq
      simp [Nat.add_mod]
    rw [Nat.succ_mul, List.range_add, List.map_append, List.map_map, List.count_append, ih,
      Nat.succ_mul]
    exact congrArg (_ + ·) (congrArg (List.count y) shift)

/-- The first period enumerates the distinct linear readings once; each occurs
`xs.length / p` times among the shifts. -/
theorem period_counts {s : Side} (xs : Word s) (hne : xs ≠ []) (p : Nat)
    (hp : 0 < p) (hd : p ∣ xs.length)
    (heq : ∀ i j : Nat, xs.rotateLeft i = xs.rotateLeft j ↔ i % p = j % p) :
    (reads xs).length = p ∧ stab xs = xs.length / p ∧
      ∀ y ∈ reads xs, (rotations xs).count y = stab xs := by
  let first := (List.range p).map (fun i => xs.rotateLeft i)
  have hp_le := Nat.le_of_dvd (List.length_pos_iff.mpr hne) hd
  have first_nodup : first.Nodup := by
    change List.Pairwise (· ≠ ·) ((List.range p).map _)
    rw [List.pairwise_map]
    apply List.Pairwise.imp_of_mem (p := @List.nodup_range p)
    intro a b ha hb hab e
    have em := (heq a b).mp e
    apply hab
    simpa only [Nat.mod_eq_of_lt (List.mem_range.mp ha),
      Nat.mod_eq_of_lt (List.mem_range.mp hb)] using em
  have same (y : Word s) : y ∈ reads xs ↔ y ∈ first := by
    change y ∈ (rotations xs).eraseDups ↔ y ∈ (List.range p).map _
    rw [mem_eraseDups_iff]
    change y ∈ (List.range xs.length).map _ ↔ _
    constructor
    · intro h
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
      exact List.mem_map.mpr ⟨i % p, List.mem_range.mpr (Nat.mod_lt _ hp),
        (heq _ _).mpr (Nat.mod_mod ..)⟩
    · intro h
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
      exact List.mem_map.mpr ⟨i, List.mem_range.mpr
        (Nat.lt_of_lt_of_le (List.mem_range.mp hi) hp_le), rfl⟩
  have hlength := length_eq_of_nodup_mem (nodup_eraseDups (rotations xs)) first_nodup same
  obtain ⟨q, hsize⟩ := hd
  have hq : xs.length / p = q := by rw [hsize, Nat.mul_div_cancel_left _ hp]
  have hfiber (y : Word s) (hy : y ∈ first) : (rotations xs).count y = q := by
    have h1 : first.count y = 1 := by rw [count_nodup_eq_indicator first first_nodup, if_pos hy]
    change ((List.range xs.length).map _).count y = q
    rw [hsize, Nat.mul_comm p q, count_periods (fun i => xs.rotateLeft i) p
      (fun i j => (heq i j).mpr) y q]
    change q * first.count y = q
    simp [h1]
  have hself : xs ∈ first := List.mem_map.mpr
    ⟨0, List.mem_range.mpr hp, by simp [List.rotateLeft]⟩
  have hs : stab xs = q := hfiber xs hself
  exact ⟨by simpa [first] using hlength, hs.trans hq.symm,
    fun y hy => (hfiber y ((same y).mp hy)).trans hs.symm⟩

-- Cancel one complete block from the commutation equation at each step.
private theorem copies_of_commute {α : Type} (b : List α) (q : Nat) (ys : List α)
    (hlen : ys.length = b.length * q) (hc : b ++ ys = ys ++ b) :
    ys = (List.replicate q b).flatten := by
  induction q generalizing ys with
  | zero =>
    have hz : ys.length = 0 := by simpa using hlen
    simp [List.length_eq_zero_iff.mp hz]
  | succ q ih =>
    rw [Nat.mul_succ] at hlen
    have hle : b.length ≤ ys.length := by omega
    have hp := congrArg (List.take b.length) hc
    have htake : ys.take b.length = b := by
      simpa [List.take_append_eq_append_take, Nat.sub_eq_zero_of_le hle] using hp.symm
    let zs := ys.drop b.length
    have hsplit : b ++ zs = ys := by
      change b ++ ys.drop b.length = ys
      exact (congrArg (· ++ ys.drop b.length) htake.symm).trans
        (List.take_append_drop b.length ys)
    have hzlen : zs.length = b.length * q := by
      dsimp [zs]
      rw [List.length_drop]
      omega
    have hcz : b ++ zs = zs ++ b := by
      rw [← hsplit, List.append_assoc] at hc
      exact List.append_cancel_left hc
    rw [← hsplit, ih zs hzlen hcz, List.replicate_succ, List.flatten_cons]

theorem copies_of_rotation {α : Type} (xs : List α) (p q : Nat)
    (hp : 0 < p) (hlen : p * q = xs.length) (hfix : xs.rotateLeft p = xs) :
    xs = (List.replicate q (xs.take p)).flatten := by
  by_cases hsmall : xs.length ≤ p
  · cases q with
    | zero =>
      have hz : xs.length = 0 := by simpa using hlen.symm
      simp [List.length_eq_zero_iff.mp hz]
    | succ q =>
      rw [Nat.mul_succ] at hlen
      have hzero : p * q = 0 := by omega
      have hq : q = 0 := (Nat.mul_eq_zero.mp hzero).resolve_left (by omega)
      subst q
      simp [List.take_of_length_le hsmall]
  · have hlt : p < xs.length := by omega
    have hrot : xs.drop p ++ xs.take p = xs := by
      have hlong : ¬ xs.length ≤ 1 := by omega
      simpa [List.rotateLeft, hlong, Nat.mod_eq_of_lt hlt] using hfix
    apply copies_of_commute
    · simpa [List.length_take, Nat.min_eq_left (Nat.le_of_lt hlt)] using hlen.symm
    · calc
        xs.take p ++ xs = xs.take p ++ (xs.drop p ++ xs.take p) :=
          congrArg (xs.take p ++ ·) hrot.symm
        _ = xs ++ xs.take p := by rw [← List.append_assoc, List.take_append_drop]

private theorem comp_append (s : Side) (xs ys : Word s) :
    comp s (xs ++ ys) = plus (comp s xs) (comp s ys) := by
  induction xs with
  | nil => simp [comp, plus]
  | cons a xs ih => simp [comp, plus, ih, Nat.add_assoc]

private theorem comp_blocks (s : Side) (block : Word s) (d : Nat) :
    comp s (List.replicate d block).flatten =
      (d * (comp s block).1, d * (comp s block).2) := by
  induction d with
  | zero => simp [comp]
  | succ d ih =>
    simp [List.replicate_succ, comp_append, ih, plus, Nat.succ_mul, Nat.add_comm]

private theorem blocks_length {α : Type} (block : List α) (d : Nat) :
    (List.replicate d block).flatten.length = d * block.length := by
  induction d with
  | zero => simp
  | succ d ih => simp [List.replicate_succ, ih, Nat.succ_mul, Nat.add_comm]

/-- Composition is independent of the chosen atom boundary. -/
theorem comp_rotate (s : Side) (xs : Word s) (j : Nat) :
    comp s (xs.rotateLeft j) = comp s xs := by
  rw [rot_split, comp_append]
  let i := j % xs.length
  calc
    _ = plus (comp s (xs.take i)) (comp s (xs.drop i)) := by
      simp [i, plus, Nat.add_comm]
    _ = comp s xs := by rw [← comp_append, List.take_append_drop]

theorem mem_reads_rotate {s : Side} (xs ys : Word s) (i : Nat) :
    ys ∈ reads (xs.rotateLeft i) ↔ ys ∈ reads xs := by
  unfold reads
  rw [mem_eraseDups_iff, mem_eraseDups_iff, mem_rotations_rotate]

/-- The length of the shortest repeating block in atoms and the number
    of copies are both witnessed by the shared counting definitions. -/
theorem repetition {s : Side} (xs : Word s) (hn : xs ≠ []) :
    ∃ block : Word s, block.length = (reads xs).length ∧
      xs = (List.replicate (stab xs) block).flatten := by
  obtain ⟨p, hp, hd, hf, he⟩ := exists_period xs hn
  obtain ⟨hr, hs, _⟩ := period_counts xs hn p hp hd he
  have hprod : p * stab xs = xs.length := by
    rw [hs, Nat.mul_comm, Nat.div_mul_cancel hd]
  have hle : p ≤ xs.length := Nat.le_of_dvd (List.length_pos_iff.mpr hn) hd
  exact ⟨xs.take p, by simp [hr, Nat.min_eq_left hle],
    copies_of_rotation xs p (stab xs) hp hprod hf⟩

/-- Each distinct linear reading has as many cut positions as the fixed reading. -/
theorem fiber_count {s : Side} (xs : Word s) (hn : xs ≠ []) :
    ∀ ys ∈ reads xs, (rotations xs).count ys = stab xs := by
  obtain ⟨p, hp, hd, _, he⟩ := exists_period xs hn
  exact (period_counts xs hn p hp hd he).2.2

theorem bridge : R108.Side.OrbitSpec := by
  intro s xs hn
  obtain ⟨block, hlen, hrep⟩ := repetition xs hn
  have hl : 0 < xs.length := List.length_pos_iff.mpr hn
  have product := congrArg List.length hrep
  rw [blocks_length] at product
  have hc := (congrArg (comp s) hrep).trans (comp_blocks s block (stab xs))
  exact ⟨by
    apply Nat.pos_of_ne_zero
    intro h
    rw [h, Nat.zero_mul] at product
    exact (Nat.ne_of_gt hl) product,
    by simpa [hlen, Nat.mul_comm] using product.symm,
    ⟨(comp s block).1, congrArg Prod.fst hc⟩,
    ⟨(comp s block).2, congrArg Prod.snd hc⟩⟩

#print axioms R108.Side.Orbit.bridge

namespace Attack

-- The two IDs can label 01 and 10. Each represents two letters.
private def side : Side := ⟨2, fun _ => (1, 1), fun _ => by exact Nat.zero_lt_succ 1⟩
private def a : Fin side.n := ⟨0, by decide⟩
private def b : Fin side.n := ⟨1, by decide⟩

-- Positions and multiplicities are computed from the shared definitions.
-- The fraction num / den is certified by positive denominators and
-- cross multiplication of |reads| / |xs| with num / den.
private def check (xs : Word side) (n d r num den : Nat) : Prop :=
  (reads xs).length = n ∧ stab xs = d ∧ xs.length = r ∧
  0 < xs.length ∧ 0 < den ∧ (reads xs).length * den = num * xs.length

example : a ≠ b ∧ side.wt a = side.wt b ∧ size (side.wt a) = 2 := by decide
example : check [a, b] 2 1 2 1 1 := by unfold check; decide
example : check [a, b, a, b] 2 2 4 1 2 := by unfold check; decide
example : check [a] 1 1 1 1 1 ∧ rotations [a] = [[a]] := by unfold check; decide

private def emptySide : Side := ⟨0, Fin.elim0, fun a => a.elim0⟩
example : rotations ([] : Word emptySide) = [] ∧ stab ([] : Word emptySide) = 0 := by decide

end Attack

end R108.Side.Orbit
