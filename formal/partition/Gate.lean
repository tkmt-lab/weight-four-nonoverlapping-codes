import R108SharedWord

namespace R108

abbrev Family := Word → Prop

def half (k : Nat) := 2*k + 1
def full (k : Nat) := 2 * half k
def weight (w : Word) : Nat := w.count true
def height (k : Nat) (w : Word) : Int :=
  4 * (w.length : Int) - (full k : Int) * (weight w : Int)

def Layer (n t : Nat) (w : Word) := w.length = n ∧ weight w = t
def FixedLength (n : Nat) (C : Family) := ∀ w, C w → w.length = n
def ProperPrefix (p w : Word) :=
  0 < p.length ∧ p.length < w.length ∧ w.take p.length = p
def ProperSuffix (s w : Word) :=
  0 < s.length ∧ s.length < w.length ∧ w.drop (w.length - s.length) = s

/-- Cuts are indexed by length. The two words can be equal. -/
def PairOK (n : Nat) (x y : Word) :=
  ∀ j : Fin n, 0 < j.val → x.take j.val ≠ y.drop (y.length - j.val)
def NonOverlap (n : Nat) (C : Family) :=
  ∀ x, C x → ∀ y, C y → PairOK n x y

theorem pairOK_iff_no_border {n : Nat} {x y : Word} (hx : x.length = n)
    (hy : y.length = n) :
    PairOK n x y ↔ ¬ ∃ z, ProperPrefix z x ∧ ProperSuffix z y := by
  constructor
  · intro h ⟨z, ⟨hp, hl, he⟩, ⟨_, _, hs⟩⟩
    exact h ⟨z.length, by omega⟩ hp (he.trans hs.symm)
  · intro h j hp he
    have hl : (x.take j.val).length = j.val := by
      simp [List.length_take, Nat.min_eq_left (by omega : j.val ≤ x.length)]
    apply h
    exact ⟨x.take j.val, ⟨by omega, by omega, by rw [hl]⟩,
      ⟨by omega, by omega, by rw [hl]; exact he.symm⟩⟩

theorem weight_append (a b : Word) : weight (a ++ b) = weight a + weight b := by
  simp [weight]

theorem height_append (k : Nat) (a b : Word) :
    height k (a ++ b) = height k a + height k b := by
  simp [height, weight_append, Int.mul_add]
  omega

def Strict (k : Nat) (w : Word) :=
  ∀ i : Fin w.length, 0 < i.val → 0 < height k (w.take i.val)
def FullStrict (k : Nat) (w : Word) := Layer (full k) 4 w ∧ Strict k w
def HalfStrict (k : Nat) (w : Word) := Layer (half k) 2 w ∧ Strict k w

def Joined (A B : Family) (w : Word) := ∃ a b, A a ∧ B b ∧ w = a ++ b
def Construction (k : Nat) (A B : Family) (w : Word) := FullStrict k w ∨ Joined A B w
def Separate (A B : Family) := ∀ w, A w → B w → False

theorem full_return {k w} (hw : Layer (full k) 4 w) : height k w = 0 := by
  simp [height, hw.1, hw.2, Int.mul_comm]
theorem half_return {k w} (hw : Layer (half k) 2 w) : height k w = 0 := by
  simp [height, hw.1, hw.2, full]
  omega

/-- At a zero cut we record the actual left and right pieces. -/
structure Cuts (k : Nat) (A B : Family) (w : Word) : Prop where
  length_eq : w.length = full k
  returns : height k w = 0
  atCut : ∀ i, 0 < i → i < w.length →
    0 ≤ height k (w.take i) ∧
    (height k (w.take i) = 0 → i = half k ∧ A (w.take i) ∧ B (w.drop i))

theorem strict_cuts {k A B w} (hw : FullStrict k w) : Cuts k A B w := by
  refine ⟨hw.1.1, full_return hw.1, ?_⟩
  intro i hi hil
  have h : 0 < height k (w.take i) := hw.2 ⟨i, hil⟩ hi
  exact ⟨Int.le_of_lt h, fun hz => False.elim ((Int.ne_of_gt h) hz)⟩

theorem joined_cuts {k : Nat} {A B : Family} {a b : Word}
    (ha : HalfStrict k a) (hb : HalfStrict k b) (hA : A a) (hB : B b) :
    Cuts k A B (a ++ b) := by
  have al := ha.1.1
  have bl := hb.1.1
  have ar := half_return ha.1
  have br := half_return hb.1
  refine ⟨by simp [al, bl, full]; omega, by simp [height_append, ar, br], ?_⟩
  intro i hi hil
  rw [List.length_append] at hil
  by_cases lt : i < a.length
  · have ht : 0 < height k (a.take i) := ha.2 ⟨i, lt⟩ hi
    rw [List.take_append_of_le_length (Nat.le_of_lt lt)]
    exact ⟨Int.le_of_lt ht, fun hz => False.elim ((Int.ne_of_gt ht) hz)⟩
  by_cases eq : i = a.length
  · subst i
    rw [List.take_left, List.drop_left, ar]
    exact ⟨by decide, fun _ => ⟨al, hA, hB⟩⟩
  · have ht : 0 < height k (b.take (i - a.length)) :=
      hb.2 ⟨i - a.length, by omega⟩ (show 0 < i - a.length by omega)
    have happ : (a ++ b).take i = a ++ b.take (i - a.length) := by
      rw [List.take_append_eq_append_take, List.take_of_length_le (by omega : a.length ≤ i)]
    rw [happ, height_append, ar, Int.zero_add]
    exact ⟨Int.le_of_lt ht, fun hz => False.elim ((Int.ne_of_gt ht) hz)⟩

theorem join_injective {a b c d : Word} (hl : a.length = c.length)
    (eq : a ++ b = c ++ d) : a = c ∧ b = d := by
  have left := congrArg (List.take a.length) eq
  have right := congrArg (List.drop a.length) eq
  simp only [List.take_left, List.drop_left] at left right
  rw [hl, List.take_left] at left
  rw [hl, List.drop_left] at right
  exact ⟨left, right⟩

theorem strict_excludes_join {k a b} (ha : HalfStrict k a) (hb : HalfStrict k b) :
    ¬ FullStrict k (a ++ b) := by
  intro hs
  have hp : 0 < half k := by simp [half]
  have la := ha.1.1
  have lb := hb.1.1
  have proper : a.length < (a ++ b).length := by rw [List.length_append]; omega
  have pos : 0 < height k ((a ++ b).take a.length) :=
    hs.2 ⟨a.length, proper⟩ (show 0 < a.length by omega)
  simp only [List.take_left] at pos
  have ar := half_return ha.1
  omega

theorem construction_layer {k : Nat} {A B : Family} (left : ∀ a, A a → HalfStrict k a)
    (right : ∀ b, B b → HalfStrict k b) {w} (hw : Construction k A B w) :
    Layer (full k) 4 w := by
  rcases hw with hs | ⟨a, b, ha, hb, rfl⟩
  · exact hs.1
  · have la := (left a ha).1
    have lb := (right b hb).1
    constructor
    · simp [la.1, lb.1, full]; omega
    · simp [weight_append, la.2, lb.2]

theorem construction_cuts {k : Nat} {A B : Family} (left : ∀ a, A a → HalfStrict k a)
    (right : ∀ b, B b → HalfStrict k b) {w} (hw : Construction k A B w) :
    Cuts k A B w := by
  rcases hw with hs | ⟨a, b, ha, hb, rfl⟩
  · exact strict_cuts hs
  · exact joined_cuts (left a ha) (right b hb) ha hb

theorem suffix_height {k A B w} (hw : Cuts k A B w) {i : Nat}
    (hi : 0 < i) (hil : i < w.length) :
    height k (w.drop i) ≤ 0 ∧
    (height k (w.drop i) = 0 → i = half k ∧ B (w.drop i)) := by
  have sum := height_append k (w.take i) (w.drop i)
  rw [List.take_append_drop, hw.returns] at sum
  obtain ⟨hp, hz⟩ := hw.atCut i hi hil
  exact ⟨by omega, fun eq => ⟨(hz (by omega)).1, (hz (by omega)).2.2⟩⟩

/-- A reusable height criterion. The midpoint comparison is required only for
zero-height halves, so a strict word needs no group membership there. -/
theorem pair_of_boundary {k : Nat} {x y : Word}
    (prefixSign : ∀ j : Fin (full k), 0 < j.val → 0 ≤ height k (x.take j.val))
    (suffixSign : ∀ j : Fin (full k), 0 < j.val →
      height k (y.drop (y.length - j.val)) ≤ 0)
    (zeroOnly : ∀ j : Fin (full k), 0 < j.val → height k (x.take j.val) = 0 → j.val = half k)
    (mid : height k (x.take (half k)) = 0 →
      height k (y.drop (y.length - half k)) = 0 →
      x.take (half k) ≠ y.drop (y.length - half k)) : PairOK (full k) x y := by
  intro j hj overlap
  have l := prefixSign j hj
  have r := suffixSign j hj
  have eq := congrArg (height k) overlap
  have hz : height k (x.take j.val) = 0 := by omega
  have sz : height k (y.drop (y.length - j.val)) = 0 := by omega
  have hm := zeroOnly j hj hz
  rw [hm] at hz sz overlap
  exact mid hz sz overlap

theorem pair_of_cuts {k A B x y} (sep : Separate A B)
    (hx : Cuts k A B x) (hy : Cuts k A B y) : PairOK (full k) x y := by
  have xlen := hx.length_eq
  have ylen := hy.length_eq
  apply pair_of_boundary
  · exact fun j hj => (hx.atCut j.val hj (by omega)).1
  · exact fun j hj => (suffix_height hy (i := y.length - j.val) (by omega) (by omega)).1
  · exact fun j hj hz => ((hx.atCut j.val hj (by omega)).2 hz).1
  · intro l r overlap
    have hp : 0 < half k := by simp [half]
    have hlt : half k < full k := by unfold full; omega
    have p := (hx.atCut (half k) hp (by omega)).2 l
    have s := (suffix_height hy (i := y.length - half k) (by omega) (by omega)).2 r
    exact sep _ p.2.1 (overlap.symm ▸ s.2)

/-- Every disjoint choice of the half families works, including an empty side. -/
theorem construction_code {k : Nat} {A B : Family}
    (left : ∀ a, A a → HalfStrict k a) (right : ∀ b, B b → HalfStrict k b)
    (sep : Separate A B) :
    FixedLength (full k) (Construction k A B) ∧ NonOverlap (full k) (Construction k A B) :=
  ⟨fun _ hw => (construction_layer left right hw).1,
    fun _ hx _ hy => pair_of_cuts sep (construction_cuts left right hx) (construction_cuts left right hy)⟩

/-- Conversely, a half in both groups creates its own forbidden square. -/
theorem nonOverlap_iff_separate {k : Nat} {A B : Family}
    (left : ∀ a, A a → HalfStrict k a) (right : ∀ b, B b → HalfStrict k b) :
    NonOverlap (full k) (Construction k A B) ↔ Separate A B := by
  refine ⟨?_, fun sep => (construction_code left right sep).2⟩
  intro code w ha hb
  have len := (left w ha).1.1
  have hp : 0 < half k := by simp [half]
  have lt : w.length < full k := by unfold full; omega
  have member : Construction k A B (w ++ w) := Or.inr ⟨w, w, ha, hb, rfl⟩
  have forbidden := code _ member _ member ⟨w.length, lt⟩ (show 0 < w.length by omega)
  apply forbidden
  change (w ++ w).take w.length = (w ++ w).drop ((w ++ w).length - w.length)
  simp [List.take_left, List.drop_left]

/-- This arithmetic fact also applies to fragments outside the construction. -/
theorem zero_height_length {k : Nat} {z : Word} (hp : 0 < z.length)
    (hl : z.length < full k) (hz : height k z = 0) : z.length = half k := by
  let n : Int := full k
  let t : Int := weight z
  have hn : n = 4*(k : Int) + 2 := by simp [n, full, half]; omega
  have hpos : (0 : Int) < z.length := by omega
  have hlen : (z.length : Int) < n := by dsimp [n]; omega
  have he : 4 * (z.length : Int) - n*t = 0 := hz
  have ht : 0 ≤ t := by dsimp [t]; omega
  have bound : t < 4 := by
    by_cases h : 4 ≤ t
    · have hm := Int.mul_le_mul_of_nonneg_left h (show 0 ≤ n by omega)
      omega
    · omega
  have casesT : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
  unfold half
  rcases casesT with h | h | h | h <;> rw [h] at he <;> omega

theorem joined_empty_right (A : Family) (w : Word) :
    ¬ Joined A (fun _ => False) w := by
  intro ⟨_, _, _, impossible, _⟩
  exact impossible

theorem k_one_empty_side (w : Word) :
    Construction 1 (HalfStrict 1) (fun _ => False) w ↔ FullStrict 1 w :=
  ⟨fun h => h.elim id (fun j => False.elim (joined_empty_right _ _ j)), Or.inl⟩

section Examples

private abbrev o := false
private abbrev i := true
private abbrev u : Word := [o,o,i,i,i,i]
private abbrev v : Word := [o,i,o,i,i,i]
private abbrev h : Word := [o,i,i]
private abbrev a : Word := [o,o,o,i,i]
private abbrev b : Word := [o,o,i,o,i]

theorem one_half_iff (w : Word) : HalfStrict 1 w ↔ w = h := by
  constructor
  · intro hw
    have hl : w.length = 3 := hw.1.1
    cases w with
    | nil => simp at hl
    | cons x w =>
      cases w with
      | nil => simp at hl
      | cons y w =>
        cases w with
        | nil => simp at hl
        | cons z w =>
          cases w with
          | cons _ _ => simp at hl
          | nil =>
            cases x <;> cases y <;> cases z <;>
              first | rfl | exact absurd hw (by unfold HalfStrict Layer Strict; decide)
  · rintro rfl
    unfold HalfStrict Layer Strict
    decide

theorem one_empty_group {A B : Family} (left : ∀ a, A a → HalfStrict 1 a)
    (right : ∀ b, B b → HalfStrict 1 b) (sep : Separate A B) :
    (∀ w, ¬ A w) ∨ (∀ w, ¬ B w) := by
  by_cases ha : A h
  · right
    intro w hb
    have eq := (one_half_iff w).1 (right w hb)
    exact sep h ha (eq ▸ hb)
  · left
    intro w hw
    have eq := (one_half_iff w).1 (left w hw)
    exact ha (eq ▸ hw)

/-- The four ordered pairs of two distinct strict words, at every proper length. -/
theorem positive_six : FullStrict 1 u ∧ FullStrict 1 v ∧
    PairOK 6 u u ∧ PairOK 6 u v ∧ PairOK 6 v u ∧ PairOK 6 v v := by
  unfold FullStrict Layer Strict PairOK
  decide

theorem positive_ten : HalfStrict 2 a ∧ HalfStrict 2 b ∧ a ≠ b ∧
    PairOK 10 (a ++ b) (a ++ b) ∧ PairOK 10 (b ++ a) (b ++ a) := by
  unfold HalfStrict Layer Strict PairOK
  decide

/-- Instantiate the general theorem with two inhabited, disjoint families. -/
theorem split_example :
    Construction 2 (· = a) (· = b) (a ++ b) ∧
    NonOverlap 10 (Construction 2 (· = a) (· = b)) := by
  refine ⟨Or.inr ⟨a, b, rfl, rfl, rfl⟩, ?_⟩
  apply (construction_code (k := 2) (A := (· = a)) (B := (· = b)) ?_ ?_ ?_).2
  · rintro _ rfl
    exact positive_ten.1
  · rintro _ rfl
    exact positive_ten.2.1
  · rintro _ rfl eq
    exact positive_ten.2.2.1 eq

/-- Allowing the sole half on both sides causes a self-border of length three. -/
theorem self_attack : Joined (· = h) (· = h) (h ++ h) ∧ ¬ PairOK 6 (h ++ h) (h ++ h) := by
  refine ⟨⟨h, h, rfl, rfl, rfl⟩, ?_⟩
  intro ok
  exact ok ⟨3, by decide⟩ (by decide) rfl

/-- Each word separately passes, but their indicated ordered pair has a border. -/
theorem cross_attack : ¬ PairOK 10 (a ++ b) (b ++ a) := by
  intro ok
  exact ok ⟨5, by decide⟩ (by decide) rfl

end Examples

#print axioms pairOK_iff_no_border
#print axioms height_append
#print axioms zero_height_length
#print axioms strict_cuts
#print axioms joined_cuts
#print axioms suffix_height
#print axioms pair_of_boundary
#print axioms pair_of_cuts
#print axioms join_injective
#print axioms strict_excludes_join
#print axioms construction_layer
#print axioms construction_code
#print axioms nonOverlap_iff_separate
#print axioms one_half_iff
#print axioms one_empty_group
#print axioms k_one_empty_side
#print axioms positive_six
#print axioms positive_ten
#print axioms split_example
#print axioms self_attack
#print axioms cross_attack

end R108
