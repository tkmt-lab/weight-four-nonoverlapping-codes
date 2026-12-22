import Std

namespace CardsP

/-- Distances (zero based) of the four ones from the right end. -/
structure Word where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  deriving DecidableEq, Repr

def width (k : Nat) := 4*k+2
def half (k : Nat) := 2*k+1
def valid (n : Nat) (w : Word) := w.a < w.b ∧ w.b < w.c ∧ w.c < w.d ∧ w.d < n
def bit (w : Word) (i : Nat) := i = w.a ∨ i = w.b ∨ i = w.c ∨ i = w.d

def overlap (n : Nat) (u v : Word) (l : Nat) :=
  ∀ i, i < l → (bit u (n-l+i) ↔ bit v i)

def admissible (k : Nat) (C : List Word) :=
  C.Nodup ∧ (∀ u ∈ C, valid (width k) u) ∧
    ∀ u ∈ C, ∀ v ∈ C, ∀ l, 0 < l → l < width k → ¬overlap (width k) u v l

def value (k : Nat) := (16*k^3 - 3*k^2 - k)/6 + (k/2)*(k-k/2)

def P := ∀ k, 0 < k →
  (∀ C, admissible k C → C.length ≤ value k) ∧
  (∃ C, admissible k C ∧ C.length = value k)

-- The two types of words differ only at the possible half-length return.
def member (k : Nat) (w : Word) :=
  w.a = 0 ∧ 0 < w.b ∧ w.b ≤ k ∧ w.b < w.c ∧ w.c < w.d ∧ w.d ≤ 3*k+1 ∧
  (w.c ≤ 2*k ∨ (w.c = half k ∧ w.b ≤ k/2 ∧ w.d > half k + k/2))

theorem no_overlap {k l : Nat} {u v : Word} (U : member k u) (V : member k v)
    (hl : 0 < l) (hn : l < width k) : ¬overlap (width k) u v l := by
  rcases U with ⟨ua, ub₀, ub, ubc, ucd, ud, uc⟩
  rcases V with ⟨va, vb₀, vb, vbc, vcd, vd, vc⟩
  unfold half at *
  unfold width at *
  intro h
  have atZero := (h 0 hl).2 (Or.inl va.symm)
  simp only [Nat.add_zero, bit] at atZero
  have nextB (h' : v.b < l) := (h v.b h').2 (Or.inr (Or.inl rfl))
  have nextC (h' : v.c < l) := (h v.c h').2 (Or.inr (Or.inr (Or.inl rfl)))
  have nextD (h' : v.d < l) := (h v.d h').2 (Or.inr (Or.inr (Or.inr rfl)))
  simp only [bit] at nextB nextC nextD
  rcases atZero with ha|hb|hc|hd
  · omega
  · have B := nextB (by omega)
    have E := nextC (by omega)
    have D := nextD (by omega)
    omega
  · have B := nextB (by omega)
    have eq : v.c = l := by
      by_cases q : v.c < l
      · have E := nextC q
        omega
      · omega
    omega
  · have B := nextB (by omega)
    omega

def interval (lo hi : Nat) := List.range' lo (hi + 1 - lo)
theorem in_interval {a lo hi} : a ∈ interval lo hi ↔ lo ≤ a ∧ a ≤ hi := by
  simp only [interval, List.mem_range', Nat.one_mul]
  constructor
  · rintro ⟨i, hi', rfl⟩
    omega
  · intro h
    exact ⟨a-lo, by omega, by omega⟩

def strictRows (k : Nat) := (interval 1 k).flatMap fun x =>
  (interval (x+1) (2*k)).flatMap fun y =>
    (interval (y+1) (3*k+1)).map fun z => Word.mk 0 x y z

def joinedRows (k : Nat) := (interval 1 (k/2)).flatMap fun x =>
  (interval (half k + k/2 + 1) (3*k+1)).map fun z => Word.mk 0 x (half k) z

def construction (k : Nat) := strictRows k ++ joinedRows k

theorem strict_mem {k w} : w ∈ strictRows k ↔
    w.a = 0 ∧ 0 < w.b ∧ w.b ≤ k ∧ w.b < w.c ∧ w.c ≤ 2*k ∧
    w.c < w.d ∧ w.d ≤ 3*k+1 := by
  cases w with | mk a b c d =>
    simp [strictRows, in_interval, List.mem_flatMap, List.mem_map, Word.mk.injEq]
    constructor
    · rintro ⟨x, X, y, Y, z, Z, ha, hb, hc, hd⟩
      omega
    · intro h
      exact ⟨b, by omega, c, by omega, d, by omega, by omega, rfl, rfl, rfl⟩

theorem joined_mem {k w} : w ∈ joinedRows k ↔
    w.a = 0 ∧ 0 < w.b ∧ w.b ≤ k/2 ∧ w.c = half k ∧
    half k + k/2 < w.d ∧ w.d ≤ 3*k+1 := by
  cases w with | mk a b c d =>
    simp [joinedRows, in_interval, List.mem_flatMap, List.mem_map, Word.mk.injEq]
    constructor
    · rintro ⟨x, X, z, Z, ha, hb, hc, hd⟩
      omega
    · intro h
      exact ⟨b, by omega, d, by omega, by omega, rfl, by omega, rfl⟩

theorem construction_mem {k w} (h : w ∈ construction k) : member k w := by
  simp [construction, strict_mem, joined_mem, half] at h
  unfold member half
  omega

private theorem map_unique {α β : Type} (f : α → β) (key : β → α)
    (left : ∀ x, key (f x) = x) {xs : List α} (hx : xs.Nodup) : (xs.map f).Nodup := by
  apply List.pairwise_map.mpr
  exact hx.imp (fun {x y} h e => h (by simpa only [left] using congrArg key e))

private theorem rows_unique {α β : Type} {xs : List α} (hx : xs.Nodup)
    (rows : α → List β) (key : β → α) (hr : ∀ a, (rows a).Nodup)
    (hk : ∀ a b, b ∈ rows a → key b = a) : (xs.flatMap rows).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun a _ => hr a, hx.imp ?_⟩
  intro a c h b hb d hd e
  subst d
  exact h ((hk a b hb).symm.trans (hk c b hd))

private theorem interval_unique (lo hi) : (interval lo hi).Nodup := List.nodup_range'

theorem construction_unique (k : Nat) : (construction k).Nodup := by
  apply List.pairwise_append.mpr
  refine ⟨?_, ?_, ?_⟩
  · apply rows_unique (interval_unique _ _) _ Word.b
    · intro x
      apply rows_unique (interval_unique _ _) _ Word.c
      · intro y
        exact map_unique _ Word.d (fun _ => rfl) (interval_unique _ _)
      · intro y w h
        obtain ⟨z, _, rfl⟩ := List.mem_map.mp h
        rfl
    · intro x w h
      obtain ⟨y, _, hw⟩ := List.mem_flatMap.mp h
      obtain ⟨z, _, rfl⟩ := List.mem_map.mp hw
      rfl
  · apply rows_unique (interval_unique _ _) _ Word.b
    · intro x
      exact map_unique _ Word.d (fun _ => rfl) (interval_unique _ _)
    · intro x w h
      obtain ⟨z, _, rfl⟩ := List.mem_map.mp h
      rfl
  · intro u hu v hv e
    subst v
    have h := strict_mem.mp hu
    have q := joined_mem.mp hv
    unfold half at q
    omega

theorem construction_admissible (k : Nat) : admissible k (construction k) := by
  refine ⟨construction_unique k, ?_, ?_⟩
  · intro w hw
    have h := construction_mem hw
    unfold member half at h
    unfold valid width
    omega
  · intro u hu v hv l hl hn
    exact no_overlap (construction_mem hu) (construction_mem hv) hl hn

-- Discrete summation with an explicit integer antiderivative.
private theorem telescope {α : Type} (rows : Nat → List α) (F : Nat → Int) (s : Int)
    (start count : Nat)
    (step : ∀ t, start ≤ t → t < start+count →
      F (t+1) - F t = s * ((rows (t+1)).length : Int)) :
    s * (((List.range' (start+1) count).flatMap rows).length : Int) =
      F (start+count) - F start := by
  induction count with
  | zero => simp
  | succ count ih =>
    have prev := ih (fun t h h' => step t h (by omega))
    have last := step (start+count) (by omega) (by omega)
    rw [List.range'_1_concat, List.flatMap_append, List.length_append, Int.natCast_add,
      Int.mul_add, show start+1+count = start+count+1 by omega]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [← Nat.add_assoc]
    omega

private theorem interval_total {α : Type} (rows : Nat → List α) (F : Nat → Int) (s : Int)
    {lo hi : Nat} (le : lo ≤ hi)
    (step : ∀ t, lo ≤ t → t < hi → F (t+1) - F t = s * ((rows (t+1)).length : Int)) :
    s * (((interval (lo+1) hi).flatMap rows).length : Int) = F hi - F lo := by
  have h := telescope rows F s lo (hi-lo) (fun t a b => step t a (by omega))
  simpa only [interval, show hi+1-(lo+1) = hi-lo by omega,
    show lo+(hi-lo) = hi by omega] using h

private def F (k t : Int) := 2*(3*k+1)*t - t*(t+1)
private def G (k t : Int) := 3*F k (2*k)*t - 3*(3*k+1)*t*(t+1) + t*(t+1)*(t+2)

local macro "polynomial" : tactic => `(tactic|
  (simp [F, G, Int.pow_succ, Int.natCast_add, Int.natCast_mul,
    Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_assoc,
    Int.mul_left_comm, Int.mul_comm] <;> simp only [← Int.mul_assoc] <;> omega))

private def middle (k x : Nat) := (interval (x+1) (2*k)).flatMap fun y =>
  (interval (y+1) (3*k+1)).map fun z => Word.mk 0 x y z

private theorem middle_count {k x} (hx : x ≤ 2*k) :
    2 * ((middle k x).length : Int) = F k (2*k) - F k x := by
  unfold middle
  have h := interval_total
    (fun y => (interval (y+1) (3*k+1)).map fun z => Word.mk 0 x y z)
    (fun t => F k t) 2 hx (by
      intro t _ ht
      simp only [List.length_map, interval, List.length_range']
      rw [Int.ofNat_sub (by omega)]
      polynomial)
  simpa only [Int.natCast_mul] using h

theorem strict_count (k : Nat) :
    6 * ((strictRows k).length : Int) = 16*(k:Int)^3 - 3*(k:Int)^2 - k := by
  change 6 * (((interval (0+1) k).flatMap (middle k)).length : Int) = _
  rw [interval_total _ (fun t => G k t) 6 (Nat.zero_le k) ?_]
  · polynomial
  · intro t ht htk
    change G k (↑(t+1 : Nat)) - G k t = _
    have m := middle_count (k := k) (x := t+1) (by omega)
    have step : G k (↑(t+1 : Nat)) - G k t =
        3 * (F k (2*k) - F k (↑(t+1 : Nat))) := by polynomial
    omega

private theorem joined_count (k : Nat) :
    (joinedRows k).length = (k/2)*(k-k/2) := by
  have h := interval_total
    (fun x => (interval (half k+k/2+1) (3*k+1)).map fun z => Word.mk 0 x (half k) z)
    (fun t => (t:Int)*((k-k/2:Nat):Int)) 1 (Nat.zero_le (k/2)) (by
      intro t _ _
      simp only [Int.natCast_succ, Int.add_mul, Int.one_mul, List.length_map, interval,
        List.length_range', half]
      omega)
  unfold joinedRows
  simpa only [Int.one_mul, Nat.zero_add, Int.ofNat_zero, Int.zero_mul, Int.sub_zero,
    ← Int.natCast_mul, Int.ofNat_inj] using h

theorem construction_length (k : Nat) : (construction k).length = value k := by
  have s := strict_count k
  simp only [← Int.natCast_pow, ← Int.natCast_mul] at s
  simp [construction, value, joined_count]
  omega

-- Each word claims a representative. Different words cannot claim the same one.
private theorem allocation {α β : Type} [DecidableEq β] {xs : List α} {ys : List β}
    (r : α → β → Prop) (distinct : xs.Nodup)
    (covers : ∀ x ∈ xs, ∃ y ∈ ys, r x y)
    (unique : ∀ x ∈ xs, ∀ z ∈ xs, ∀ y, r x y → r z y → x = z) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp distinct
    obtain ⟨b, hb, ab⟩ := covers a (by simp)
    have pos := List.length_pos_of_mem hb
    have h := ih (ys := ys.erase b) rest (by
      intro x hx
      obtain ⟨y, hy, xy⟩ := covers x (by simp [hx])
      have ne : y ≠ b := by
        rintro rfl
        have e := unique a (by simp) x (by simp [hx]) y ab xy
        exact fresh (e ▸ hx)
      exact ⟨y, (List.mem_erase_of_ne ne).mpr hy, xy⟩)
      (fun x hx z hz => unique x (by simp [hx]) z (by simp [hz]))
    rw [List.length_erase_of_mem hb] at h
    simpa using (show xs.length+1 ≤ ys.length by omega)

/-- Gaps, in order from the right, include one endpoint each. -/
private structure Gaps where
  p : Nat
  q : Nat
  r : Nat
  s : Nat
  deriving DecidableEq

private def gaps (n : Nat) (w : Word) : Gaps := ⟨w.b, w.c-w.b, w.d-w.c, n-w.d⟩
private def word (g : Gaps) := Word.mk 0 g.p (g.p+g.q) (g.p+g.q+g.r)
private def turn (g : Gaps) : Gaps := ⟨g.q,g.r,g.s,g.p⟩
private def orbit (g : Gaps) := [g, turn g, turn (turn g), turn (turn (turn g))]
private def fits (n : Nat) (g : Gaps) :=
  0 < g.p ∧ 0 < g.q ∧ 0 < g.r ∧ 0 < g.s ∧ g.p+g.q+g.r+g.s = n

private theorem unroll {n w} (hw : valid n w) (ha : w.a = 0) :
    word (gaps n w) = w ∧ fits n (gaps n w) := by
  cases w
  simp [word, gaps, fits, valid, Word.mk.injEq] at *
  omega

private theorem recover {n g} (hg : fits n g) : gaps n (word g) = g := by
  cases g
  simp [word, gaps, fits, Gaps.mk.injEq] at *
  omega

private theorem good_turn {n g} (h : fits n g) : fits n (turn g) := by
  simp [fits, turn] at *
  omega

private theorem orbit_fits {n g h} (hg : fits n g) (hh : h ∈ orbit g) : fits n h := by
  simp [orbit] at hh
  rcases hh with e|e|e|e <;> subst h
  · exact hg
  · exact good_turn hg
  · exact good_turn (good_turn hg)
  · exact good_turn (good_turn (good_turn hg))

private theorem same_circle {a b z : Gaps} (ha : z ∈ orbit a) (hb : z ∈ orbit b) :
    b ∈ orbit a := by
  simp [orbit] at *
  rcases ha with rfl|rfl|rfl|rfl <;> rcases hb with h|h|h|h <;>
    have h₁ := congrArg turn h <;> have h₂ := congrArg turn h₁ <;>
    have h₃ := congrArg turn h₂ <;>
    first | (left; symm; assumption) |
      (right; left; symm; assumption) | (right; right; left; symm; assumption) |
      (right; right; right; symm; assumption)

private theorem turns_overlap {g : Gaps} {n} (f : fits n g) :
    overlap n (word (turn g)) (word g) g.p ∧
    overlap n (word (turn (turn g))) (word g) (g.p+g.q) ∧
    overlap n (word (turn (turn (turn g)))) (word g) (g.p+g.q+g.r) := by
  unfold fits at f
  simp only [overlap, word, turn, bit]
  exact ⟨fun i hi => by omega, fun i hi => by omega, fun i hi => by omega⟩

private theorem circle_injective {k C} (H : admissible k C) {u v : Word}
    (hu : u ∈ C) (hv : v ∈ C) (au : u.a = 0) (av : v.a = 0)
    (h : gaps (width k) v ∈ orbit (gaps (width k) u)) : u = v := by
  let g := gaps (width k) u
  obtain ⟨eu, f⟩ := unroll (H.2.1 u hu) au
  have ev := (unroll (H.2.1 v hv) av).1
  change word g = u at eu
  change fits (width k) g at f
  change gaps (width k) v ∈ orbit g at h
  have ban := H.2.2 v hv u hu
  rw [← eu, ← ev] at ban
  obtain ⟨o₁,o₂,o₃⟩ := turns_overlap f
  unfold fits at f
  simp [orbit] at h
  rcases h with e|e|e|e
  · rw [← eu, ← ev, e]
  · rw [e] at ban
    exact False.elim (ban _ (by omega) (by omega) o₁)
  · rw [e] at ban
    exact False.elim (ban _ (by omega) (by omega) o₂)
  · rw [e] at ban
    exact False.elim (ban _ (by omega) (by omega) o₃)

-- In an end-1 word the leading run of zeros is longer than the run before the last one.
private theorem ends_order {k C w} (H : admissible k C) (hw : w ∈ C) (a : w.a = 0) :
    w.b < width k - w.d := by
  have f := H.2.1 w hw
  unfold valid at f
  apply Classical.byContradiction
  intro h
  apply H.2.2 w hw w hw (width k-w.d) (by omega) (by omega)
  intro i hi
  unfold bit
  omega

private def exceptional (k : Nat) (w : Word) :=
  w.b ≤ k ∧ w.c = half k ∧ w.d ≤ 3*k+1

private theorem classify {k g} (h : fits (width k) g) (ordered : g.p < g.s) :
    exceptional k (word g) ∨ ∃ z ∈ orbit g, word z ∈ strictRows k := by
  simp only [orbit, List.mem_cons, List.not_mem_nil, or_false]
  unfold fits width at h
  -- At the four possible endpoints the three proper partial sums are linear.
  by_cases h₀ : word g ∈ strictRows k
  · exact Or.inr ⟨g, Or.inl rfl, h₀⟩
  by_cases h₁ : word (turn g) ∈ strictRows k
  · exact Or.inr ⟨turn g, Or.inr (Or.inl rfl), h₁⟩
  by_cases h₂ : word (turn (turn g)) ∈ strictRows k
  · exact Or.inr ⟨_, Or.inr (Or.inr (Or.inl rfl)), h₂⟩
  by_cases h₃ : word (turn (turn (turn g))) ∈ strictRows k
  · exact Or.inr ⟨_, Or.inr (Or.inr (Or.inr rfl)), h₃⟩
  left
  simp only [exceptional, word, half]
  simp [strict_mem, word, turn] at h₀ h₁ h₂ h₃
  omega

private def rectangle (m : Nat) (X Y : List Nat) :=
  X.flatMap fun x => Y.map fun y => Word.mk 0 x m (m+y)

private theorem rectangle_length (m : Nat) (X Y : List Nat) :
    (rectangle m X Y).length = X.length * Y.length := by
  induction X with
  | nil => simp [rectangle]
  | cons x xs ih =>
    change ((Y.map _) ++ rectangle m xs Y).length = _
    simp [ih, Nat.add_mul, Nat.add_comm]

private theorem filter_partition (p : Nat → Bool) (xs : List Nat) :
    (xs.filter p).length + (xs.filter (fun x => !(p x))).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases h : p a <;> simp [List.filter_cons, h] <;> omega

private theorem balanced_product {x y k : Nat} (h : x+y=k) :
    x*y ≤ (k/2)*(k-k/2) := by
  let a := k/2
  let b := k-a
  change x*y ≤ a*b
  have near : a ≤ b ∧ b ≤ a+1 := by dsimp [a,b]; omega
  have total : x+y = a+b := by dsimp [b,a]; omega
  have small (i j : Nat) (le : i ≤ a) (sum : i+j=a+b) : i*j ≤ a*b := by
    let d := a-i
    have ea : a = i+d := by dsimp [d]; omega
    have ej : j = b+d := by omega
    have ord : i ≤ b := by omega
    have bound := Nat.mul_le_mul_right d ord
    rw [ea, ej, Nat.mul_add, Nat.add_mul, Nat.mul_comm d b]
    omega
  by_cases h' : x ≤ a
  · exact small x y h' total
  · rw [Nat.mul_comm]
    exact small y x (by omega) (by omega)

private theorem aligned_upper {k C} (H : admissible k C) (lastOne : ∀ w ∈ C, w.a=0) :
    C.length ≤ value k := by
  classical
  let color := fun x : Nat => decide (∃ w ∈ C, w.c = half k ∧ w.b=x)
  let labels := interval 1 k
  let X := labels.filter color
  let Y := labels.filter fun x => !(color x)
  let budget := strictRows k ++ rectangle (half k) X Y
  let represents := fun u v : Word =>
    ∃ g ∈ orbit (gaps (width k) u), word g = v
  have size : C.length ≤ budget.length := by
    apply allocation represents H.1
    · intro u hu
      let g := gaps (width k) u
      obtain ⟨eu,fg⟩ := unroll (H.2.1 u hu) (lastOne u hu)
      change word g = u at eu
      change fits (width k) g at fg
      have ord : g.p < g.s := ends_order H hu (lastOne u hu)
      rcases classify fg ord with ex | ⟨z,hz,sz⟩
      · rw [eu] at ex
        obtain ⟨ub, uc, ud⟩ := ex
        have au := lastOne u hu
        have vu := H.2.1 u hu
        unfold valid at vu
        let y := u.d - half k
        have uy : u.d = half k + y := by dsimp [y]; omega
        have sx : u.b ∈ X := by
          apply List.mem_filter.mpr
          exact ⟨in_interval.mpr (by omega), by
            simp only [color, decide_eq_true_eq]
            exact ⟨u, hu, uc, rfl⟩⟩
        have sy : y ∈ Y := by
          apply List.mem_filter.mpr
          constructor
          · apply in_interval.mpr
            dsimp [y,half] at *
            omega
          · simp only [color, Bool.not_eq_true', decide_eq_false_iff_not]
            rintro ⟨v,hv,vc,vb⟩
            have av := lastOne v hv
            have vv := H.2.1 v hv
            unfold valid at vv
            apply H.2.2 u hu v hv (half k) (by unfold half; omega) (by unfold half width; omega)
            intro i hi
            unfold bit width half at *
            omega
        have er : Word.mk 0 u.b (half k) (half k+y) = u := by
          cases u
          simp_all
        refine ⟨u, List.mem_append_right _ ?_, g, by simp [g,orbit], eu⟩
        apply List.mem_flatMap.mpr
        exact ⟨u.b,sx,List.mem_map.mpr ⟨y,sy,er⟩⟩
      · exact ⟨word z, List.mem_append_left _ sz, z, hz, rfl⟩
    · intro u hu v hv z uz vz
      obtain ⟨a,ha,ea⟩ := uz
      obtain ⟨b,hb,eb⟩ := vz
      have fu := (unroll (H.2.1 u hu) (lastOne u hu)).2
      have fv := (unroll (H.2.1 v hv) (lastOne v hv)).2
      have e : a = b := by
        rw [← recover (orbit_fits fu ha), ← recover (orbit_fits fv hb), ea, eb]
      exact circle_injective H hu hv (lastOne u hu) (lastOne v hv)
        (same_circle (e ▸ ha) hb)
  have sum : X.length + Y.length = k := by
    have h := filter_partition color labels
    simpa only [labels, interval, List.length_range', Nat.add_sub_cancel] using h
  have prod := balanced_product sum
  change C.length ≤ (strictRows k ++ rectangle (half k) X Y).length at size
  rw [List.length_append, rectangle_length] at size
  have count := construction_length k
  rw [construction, List.length_append, joined_count] at count
  omega

private def reflect (n : Nat) (w : Word) := Word.mk
  (n-1-w.d) (n-1-w.c) (n-1-w.b) (n-1-w.a)

private theorem reflect_valid {n w} (h : valid n w) : valid n (reflect n w) := by
  simp [valid, reflect] at *
  omega

private theorem reflect_twice {n w} (h : valid n w) : reflect n (reflect n w) = w := by
  cases w
  simp [valid, reflect, Word.mk.injEq] at *
  omega

private theorem reflect_bit {n w i} (h : valid n w) (hi : i<n) :
    bit (reflect n w) i ↔ bit w (n-1-i) := by
  simp [bit, valid, reflect] at *
  omega

private theorem reflect_code {k C} (H : admissible k C) :
    admissible k (C.map (reflect (width k))) := by
  refine ⟨?_,?_,?_⟩
  · apply List.pairwise_map.mpr
    apply H.1.imp_of_mem
    intro u v hu hv ne e
    exact ne (by simpa only [reflect_twice (H.2.1 u hu), reflect_twice (H.2.1 v hv)]
      using congrArg (reflect (width k)) e)
  · intro u hu
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
    exact reflect_valid (H.2.1 v hv)
  · intro u hu v hv l hl hn o
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hu
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hv
    apply H.2.2 t ht s hs l hl hn
    intro i hi
    have h := o (l-1-i) (by omega)
    rw [reflect_bit (H.2.1 s hs) (by omega), reflect_bit (H.2.1 t ht) (by omega)] at h
    rw [show width k-1-(width k-l+(l-1-i)) = i by omega,
      show width k-1-(l-1-i) = width k-l+i by omega] at h
    exact h.symm

theorem upper (k : Nat) (C : List Word) (H : admissible k C) : C.length ≤ value k := by
  classical
  by_cases h : ∀ w ∈ C, w.a=0
  · exact aligned_upper H h
  · have ex : ∃ w ∈ C, w.a ≠ 0 := by
      apply Classical.byContradiction
      intro no
      exact h (fun w hw => Classical.byContradiction (fun ne => no ⟨w,hw,ne⟩))
    obtain ⟨w,hw,wa⟩ := ex
    have vw := H.2.1 w hw
    unfold valid at vw
    have startOne (u : Word) (hu : u ∈ C) : width k = u.d+1 := by
      have vu := H.2.1 u hu
      unfold valid at vu
      apply Classical.byContradiction
      intro no
      apply H.2.2 u hu w hw 1 (by decide) (by unfold width; omega)
      intro i hi
      unfold bit
      omega
    have rev := aligned_upper (reflect_code H) (by
      intro u hu
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
      simp [reflect, startOne v hv])
    simpa using rev

theorem exact_value : P := fun k _ =>
  ⟨upper k, construction k, construction_admissible k, construction_length k⟩

#print axioms exact_value

end CardsP
