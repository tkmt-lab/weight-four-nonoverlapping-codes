import R108TerminalBase

namespace R108.Terminal
namespace FiniteLogProof

/-! Signed bivariate coefficients, convolution, and the total-degree Euler operator. -/

abbrev IC := Nat → Nat → Int
def liftC (a : Coeff) : IC := fun z o => (a z o : Int)
def iz : IC := fun _ _ => 0
def ia (a b : IC) : IC := fun z o => a z o + b z o
def iscale (k : Int) (a : IC) : IC := fun z o => k * a z o
def iu : IC := liftC unitCoeff
def eu (a : IC) : IC := fun z o => ((z+o : Nat) : Int) * a z o

/-- Sum over ordered splits of a single coordinate. Both summands remain visible. -/
def splits : (n : Nat) → (Nat → Nat → Int) → Int
  | 0, f => f 0 0
  | n+1, f => f 0 (n+1) + splits n (fun i j => f (i+1) j)

theorem splits_congr (n : Nat) (f g : Nat → Nat → Int)
    (h : ∀ i j, i+j=n → f i j = g i j) : splits n f = splits n g := by
  induction n generalizing f g with
  | zero => exact h 0 0 rfl
  | succ n ih =>
    simp only [splits]
    rw [h 0 (n+1) (by omega)]
    exact congrArg _ (ih _ _ fun i j hij => h _ _ (by omega))

theorem splits_add (n : Nat) (f g : Nat → Nat → Int) :
    splits n (fun i j => f i j + g i j) = splits n f + splits n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [splits, ih]; ac_rfl

theorem splits_scale (n : Nat) (c : Int) (f : Nat → Nat → Int) :
    splits n (fun i j => c * f i j) = c * splits n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [splits, ih, Int.mul_add]

theorem splits_scale_right (n : Nat) (f : Nat → Nat → Int) (c : Int) :
    splits n (fun i j => f i j * c) = splits n f * c := by
  simpa only [Int.mul_comm _ c] using splits_scale n c f

theorem splits_zero (n : Nat) : splits n (fun _ _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [splits, ih]

theorem splits_right (n : Nat) (f : Nat → Nat → Int) :
    splits (n+1) f = splits n (fun i j => f i (j+1)) + f (n+1) 0 := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    change f 0 (n+2) + splits (n+1) _ = (f 0 (n+2) + splits n _) + f (n+2) 0
    rw [ih]; exact (Int.add_assoc _ _ _).symm

theorem splits_flip (n : Nat) (f : Nat → Nat → Int) :
    splits n (fun i j => f j i) = splits n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [splits, splits_right n f]
    rw [ih (fun i j => f i (j+1))]
    exact Int.add_comm _ _

theorem splits_swap (n m : Nat) (f : Nat → Nat → Nat → Nat → Int) :
    splits n (fun i j => splits m (fun k l => f i j k l)) =
    splits m (fun k l => splits n (fun i j => f i j k l)) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    change splits m _ + splits n _ =
      splits m (fun k l => f 0 (n+1) k l + splits n (fun i j => f (i+1) j k l))
    rw [splits_add, ih]

theorem splits_assoc (n : Nat) (f : Nat → Nat → Nat → Int) :
    splits n (fun u k => splits u (fun i j => f i j k)) =
    splits n (fun i v => splits v (fun j k => f i j k)) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    change f 0 0 (n+1) +
      splits n (fun u k => f 0 (u+1) k + splits u (fun i j => f (i+1) j k)) =
      (f 0 0 (n+1) + splits n (fun j k => f 0 (j+1) k)) +
      splits n (fun i v => splits v (fun j k => f (i+1) j k))
    rw [splits_add, ih (fun i j k => f (i+1) j k)]
    exact (Int.add_assoc _ _ _).symm

def im (a b : IC) : IC := fun z o =>
  splits z (fun i k => splits o (fun j l => a i j * b k l))

theorem im_congr_coeff {a b c d : IC} {z o : Nat}
    (h : ∀ i j k l, i+k=z → j+l=o → a i j * b k l = c i j * d k l) :
    im a b z o = im c d z o := by
  apply splits_congr; intro i k hik
  apply splits_congr; intro j l hjl
  exact h i j k l hik hjl

/-- Flip both splits and commute their integer factors. -/
theorem im_comm (a b : IC) : im a b = im b a := by
  funext z o
  unfold im
  rw [← splits_flip z (fun i k => splits o (fun j l => b i j * a k l))]
  apply splits_congr; intro i k _
  rw [← splits_flip o (fun j l => b k j * a i l)]
  simp only [Int.mul_comm]

theorem im_add (a b c : IC) : im a (ia b c) = ia (im a b) (im a c) := by
  funext z o
  simp only [im, ia, Int.mul_add, splits_add]

theorem im_scale (a : IC) (k : Int) (b : IC) : im a (iscale k b) = iscale k (im a b) := by
  funext z o
  simp only [im, iscale, Int.mul_left_comm (a _ _) k, splits_scale]

theorem im_zero (a : IC) : im a iz = iz := by
  funext z o
  simp [im, iz, splits_zero]

private theorem splits_delta (n : Nat) (f : Nat → Int) :
    splits n (fun i j => if j=0 then f i else 0) = f n := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simpa only [splits, Nat.succ_ne_zero, if_false, Int.zero_add] using ih (fun i => f (i+1))

theorem im_unit (a : IC) : im a iu = a := by
  funext z o
  unfold im
  calc
    _ = splits z (fun i k => if k=0 then a i o else 0) := by
      apply splits_congr; intro i k _
      by_cases hk : k = 0
      · subst k
        simp only [if_pos rfl]
        rw [← splits_delta o (fun j => a i j)]
        apply splits_congr; intro j l _
        by_cases hl : l=0 <;> simp [iu, liftC, unitCoeff, hl]
      · simp [iu, liftC, unitCoeff, hk, splits_zero]
    _ = _ := splits_delta z _

/-- The same rectangular antidiagonal sum may be grouped by either pair in a triple. -/
theorem im_assoc (a b c : IC) : im (im a b) c = im a (im b c) := by
  funext z o
  unfold im
  let f := fun i j k p q r => a i p * (b j q * c k r)
  calc
    _ = splits z (fun u k => splits u (fun i j =>
          splits o (fun v r => splits v (fun p q => f i j k p q r)))) := by
      apply splits_congr; intro u k _
      rw [← splits_swap o u (fun v r i j => splits v (fun p q => f i j k p q r))]
      apply splits_congr; intro v r _
      simp only [f, ← Int.mul_assoc, splits_scale_right]
    _ = splits z (fun i w => splits w (fun j k =>
          splits o (fun p s => splits s (fun q r => f i j k p q r)))) := by
      rw [splits_assoc z]
      apply splits_congr; intro i w _
      apply splits_congr; intro j k _
      exact splits_assoc o _
    _ = _ := by
      apply splits_congr; intro i w _
      rw [splits_swap w o (fun j k p s => splits s (fun q r => f i j k p q r))]
      apply splits_congr; intro p s _
      simp only [f, splits_scale]

/-- The Euler derivative preserves total degree. On each split, the two partial
    degrees add to the target degree, giving Leibniz coefficient by coefficient. -/
theorem eu_mul (a b : IC) : eu (im a b) = ia (im (eu a) b) (im a (eu b)) := by
  funext z o
  simp only [eu, ia, im, ← splits_scale, ← splits_add]
  apply splits_congr; intro i k hik
  apply splits_congr; intro j l hjl
  have h : ((z+o : Nat) : Int) = ((i+j : Nat) : Int) + ((k+l : Nat) : Int) := by omega
  rw [h, Int.add_mul]
  simp only [Int.mul_assoc, Int.mul_left_comm (a i j) ((k+l : Nat) : Int)]

/-- A last-index recursion aligns the signed antidiagonal with the shared Nat sum. -/
private theorem cast_sum (m : Nat) (f : Nat → Nat) :
    ((sumLt f (m+1) : Nat) : Int) =
      (splits m (fun i _ => (f i : Int))) := by
  induction m with
  | zero => simp [sumLt, splits]
  | succ m ih =>
    rw [splits_right]
    simp only [sumLt, Int.natCast_add] at *
    rw [← ih]

private theorem cast_split (n : Nat) (f : Nat → Nat → Nat) :
    ((sumLt (fun i => f i (n-i)) (n+1) : Nat) : Int) =
    splits n (fun i j => (f i j : Int)) := by
  rw [cast_sum n _]
  apply splits_congr; intro i j hij
  have : n-i = j := by omega
  rw [this]

theorem lift_mul (a b : Coeff) : liftC (mul a b) = im (liftC a) (liftC b) := by
  funext z o
  unfold liftC mul im
  rw [cast_split z (fun i k => sumLt (fun j => a i j * b k (o-j)) (o+1))]
  apply splits_congr; intro i k _
  simpa only [Int.natCast_mul] using cast_split o (fun j l => a i j * b k l)

def ipow (a : IC) : Nat → IC
  | 0 => iu
  | j+1 => im (ipow a j) a

theorem im_const (a b : IC) : im a b 0 0 = a 0 0 * b 0 0 := rfl
theorem iu_const : iu 0 0 = 1 := rfl

theorem im_add_left (a b c : IC) : im (ia a b) c = ia (im a c) (im b c) := by
  rw [im_comm, im_add, im_comm c a, im_comm c b]

theorem im_scale_left (k : Int) (a b : IC) : im (iscale k a) b = iscale k (im a b) := by
  rw [im_comm, im_scale, im_comm b a]

theorem im_unit_left (a : IC) : im iu a = a := by rw [im_comm, im_unit]

theorem eu_zero : eu iz = iz := by funext z o; simp [eu, iz]
theorem eu_scale (k : Int) (a : IC) : eu (iscale k a) = iscale k (eu a) := by
  funext z o; exact Int.mul_left_comm _ _ _
theorem eu_add (a b : IC) : eu (ia a b) = ia (eu a) (eu b) := by
  funext z o; exact Int.mul_add _ _ _

/-! Positive denominators and the exact interpretation of the integer log weights. -/

theorem den_pos (n : Nat) : 0 < den n := by
  induction n with
  | zero => decide
  | succ k ih => exact Nat.mul_pos (Nat.succ_pos k) ih

theorem dvd_den {n j : Nat} (hj : 0 < j) (hjn : j ≤ n) : j ∣ den n := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases h : j = k+1
    · subst j
      exact ⟨den k, rfl⟩
    · obtain ⟨c, hc⟩ := ih (by omega)
      exact ⟨(k+1)*c, by rw [den, hc]; ac_rfl⟩

theorem den_weight_mul {n j : Nat} (hj : 0 < j) (hjn : j ≤ n) :
    (den n / j) * j = den n :=
  Nat.div_mul_cancel (dvd_den hj hjn)

theorem lift_power (a : Coeff) (j : Nat) : liftC (power a j) = ipow (liftC a) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [power, ipow, lift_mul, ih]

/-- Zero beyond the cutoff. In the retained range, dvd_den certifies the quotient. -/
def logWeight (n k : Nat) : Nat := if k < n then den n / (k+1) else 0

theorem logWeight_spec {n k : Nat} (h : k < n) : logWeight n k * (k+1) = den n := by
  simpa only [logWeight, if_pos h] using den_weight_mul (Nat.succ_pos k) h

/-- The scaled finite logarithm of a signed coefficient table. -/
def zMassAux (n : Nat) (a : IC) : Nat → IC
  | 0 => iz
  | k+1 => ia (zMassAux n a k) (iscale (logWeight n k : Int) (ipow a (k+1)))

def zMass (n : Nat) (a : IC) : IC := zMassAux n a n

private theorem cast_partial_mass (n : Nat) (a : Coeff) (z o k : Nat) (hk : k ≤ n) :
    (sumLt (fun j => (den n / (j+1)) * power a (j+1) z o) k : Int) =
      zMassAux n (liftC a) k z o := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sumLt, zMassAux, ia, iscale, Int.natCast_add, Int.natCast_mul]
    rw [ih (by omega), ← lift_power, logWeight, if_pos (show k < n by omega)]
    rfl

theorem cast_mass (n : Nat) (a : Coeff) : liftC (mass n a) = zMass n (liftC a) := by
  funext z o
  exact cast_partial_mass n a z o n (Nat.le_refl n)

/-! Total-degree truncation and terminal support. -/

/-- Coefficientwise equality in the triangle of total degrees at most `n`. -/
def Thru (n : Nat) (a b : IC) : Prop :=
  ∀ z o, z + o ≤ n → a z o = b z o

/-- No coefficient of total degree strictly below `p`. -/
def Ord (p : Nat) (a : IC) : Prop :=
  ∀ z o, z + o < p → a z o = 0

theorem Thru.refl {n : Nat} (a : IC) : Thru n a a := fun _ _ _ => rfl

theorem Thru.add {n : Nat} {a b c d : IC} (h : Thru n a b) (g : Thru n c d) :
    Thru n (ia a c) (ia b d) := by
  intro z o hd
  simp only [ia, h z o hd, g z o hd]

theorem Thru.scale {n : Nat} {a b : IC} (h : Thru n a b) (s : Int) :
    Thru n (iscale s a) (iscale s b) := by
  intro z o hd
  simp only [iscale, h z o hd]

theorem Thru.mul {n : Nat} {a b c d : IC} (h : Thru n a b) (g : Thru n c d) :
    Thru n (im a c) (im b d) := by
  intro z o hd
  apply im_congr_coeff
  intro i j k l hz ho
  rw [h i j (by omega), g k l (by omega)]

theorem Thru.pow {n : Nat} {a b : IC} (h : Thru n a b) (j : Nat) :
    Thru n (ipow a j) (ipow b j) := by
  induction j with
  | zero => exact Thru.refl _
  | succ j ih => exact ih.mul h

theorem Ord.one_of_const {a : IC} (h : a 0 0 = 0) : Ord 1 a := by
  intro z o hd
  obtain rfl : z = 0 := by omega
  obtain rfl : o = 0 := by omega
  exact h

theorem Ord.mul {p q : Nat} {a b : IC} (h : Ord p a) (g : Ord q b) :
    Ord (p + q) (im a b) := by
  intro z o hd
  change im a b z o = iz z o
  rw [← im_zero a]
  apply im_congr_coeff
  intro i j k l hz ho
  by_cases hij : i + j < p
  · simp [h i j hij, iz]
  · simp [g k l (by omega), iz]

theorem Ord.pow {a : IC} (h : Ord 1 a) (j : Nat) : Ord j (ipow a j) := by
  induction j with
  | zero => intro _ _ hd; omega
  | succ j ih => exact ih.mul h

theorem Ord.thruZero {n : Nat} {a : IC} (h : Ord (n+1) a) : Thru n a iz :=
  fun z o hd => h z o (by omega)

/-- A term with a terminal factor and a further positive-degree factor has
zero coefficient at every retained bidegree, including total degree n. -/
theorem terminal_mul_thru {n : Nat} {T a : IC} (hT : Ord n T) (ha : Ord 1 a) :
    Thru n (im T a) iz := (hT.mul ha).thruZero

theorem Ord.add {p : Nat} {a b : IC} (ha : Ord p a) (hb : Ord p b) :
    Ord p (ia a b) := by
  intro z o hd
  simp [ia, ha z o hd, hb z o hd]

theorem Ord.scale {p : Nat} {a : IC} (h : Ord p a) (s : Int) : Ord p (iscale s a) := by
  intro z o hd
  simp [iscale, h z o hd]

theorem Ord.weaken {p q : Nat} {a : IC} (h : Ord p a) (hle : q ≤ p) : Ord q a :=
  fun z o hd => h z o (by omega)

/-- A product with at least two positive-order factors cannot see a change
confined to degree n in either factor through the boundary degree n. -/
private theorem mul_thru_of_below {n : Nat} {a b c d : IC}
    (ha : Ord 1 a) (hb : Ord 1 b) (hc : Ord 1 c) (hd : Ord 1 d)
    (hab : ∀ z o, z+o < n → a z o = b z o)
    (hcd : ∀ z o, z+o < n → c z o = d z o) : Thru n (im a c) (im b d) := by
  intro z o hzo
  apply im_congr_coeff
  intro i j k l hz ho
  by_cases hij : i+j = 0
  · simp [ha i j (by omega), hb i j (by omega)]
  by_cases hkl : k+l = 0
  · simp [hc k l (by omega), hd k l (by omega)]
  rw [hab i j (by omega), hcd k l (by omega)]

theorem terminal_powers_thru {n : Nat} (hn : 0 < n) {L T : IC}
    (hL : Ord 1 L) (hT : Ord n T) (j : Nat) :
    Thru n (ipow (ia L (iscale (-1) T)) (j+2)) (ipow L (j+2)) := by
  let F := ia L (iscale (-1) T)
  have hF : Ord 1 F := hL.add ((hT.weaken hn).scale _)
  have hFL : ∀ z o, z+o < n → F z o = L z o := by
    intro z o hd
    simp [F, ia, iscale, hT z o hd]
  have hpow : ∀ z o, z+o < n → ipow F (j+1) z o = ipow L (j+1) z o := by
    intro z o hzo
    have h : Thru (n-1) F L := fun z o hd => hFL z o (by omega)
    exact h.pow (j+1) z o (by omega)
  exact mul_thru_of_below ((hF.pow (j+1)).weaken (by omega))
    ((hL.pow (j+1)).weaken (by omega)) hF hL hpow hFL

private theorem massAux_thru {n : Nat} {a b : IC} (h : Thru n a b) (cutoff j : Nat) :
    Thru n (zMassAux cutoff a j) (zMassAux cutoff b j) := by
  induction j with
  | zero => exact Thru.refl _
  | succ j ih => exact ih.add ((h.pow (j+1)).scale _)

theorem Thru.mass {n : Nat} {a b : IC} (h : Thru n a b) :
    Thru n (zMass n a) (zMass n b) := massAux_thru h _ _

/-- The first power contributes the full denominator times T. Every power
from two through the chosen cutoff is unchanged in the retained triangle. -/
theorem terminal_mass_thru {n : Nat} (hn : 0 < n) {L T : IC}
    (hL : Ord 1 L) (hT : Ord n T) :
    Thru n (ia (zMass n (ia L (iscale (-1) T))) (iscale (↑(den n)) T)) (zMass n L) := by
  let F := ia L (iscale (-1) T)
  have aux (j : Nat) : Thru n (ia (zMassAux n F (j+1)) (iscale (↑(den n)) T))
      (zMassAux n L (j+1)) := by
    induction j with
    | zero =>
      intro z o hd
      simp [zMassAux, logWeight, hn, ipow, im_unit_left, F, ia, iscale, iz, Int.mul_add, Int.mul_neg] <;> omega
    | succ j ih =>
      intro z o hd
      have hi := ih z o hd
      have hp := terminal_powers_thru hn hL hT j z o hd
      change ipow F (j+2) z o = ipow L (j+2) z o at hp
      change (zMassAux n F (j+1) z o + (logWeight n (j+1) : Int) * ipow F (j+2) z o) +
        (den n : Int) * T z o = zMassAux n L (j+1) z o + (logWeight n (j+1) : Int) * ipow L (j+2) z o
      rw [hp]
      change zMassAux n F (j+1) z o + (den n : Int) * T z o = zMassAux n L (j+1) z o at hi
      omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  simpa only [zMass, hk] using aux k

/-- A lowest-degree nonzero difference survives multiplication by a series
whose constant coefficient is one. Its positive-degree terms only see
coefficients of the difference that have already vanished. -/
theorem cancelUnitThrough {n : Nat} (u x y : IC) (hu : u 0 0 = 1)
    (h : Thru n (im u x) (im u y)) : Thru n x y := by
  let δ := ia x (iscale (-1) y)
  have hδ (z o : Nat) (hd : z+o ≤ n) : im u δ z o = 0 := by
    dsimp only [δ]
    rw [im_add, im_scale]
    simp only [ia, iscale, Int.neg_one_mul, h z o hd, Int.add_right_neg]
  have vanish (d : Nat) : ∀ z o, z+o=d → d ≤ n → δ z o = 0 := by
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro z o hzo hdn
      have hcut : im u δ z o = im iu δ z o := by
        apply im_congr_coeff
        intro i j k l hik hjl
        by_cases hzero : i=0 ∧ j=0
        · obtain ⟨rfl,rfl⟩ := hzero
          rw [hu]
          rfl
        · have small : k+l < d := by omega
          rw [ih (k+l) small k l rfl (by omega)]
          simp
      rw [im_comm iu δ, im_unit] at hcut
      exact hcut.symm.trans (hδ z o (by omega))
  intro z o hd
  have hz := vanish (z+o) z o rfl hd
  simp only [δ, ia, iscale, Int.neg_one_mul] at hz
  omega

theorem Thru.cancelUnit {n : Nat} {A X Y : IC} (hA : Ord 1 A)
    (h : Thru n (im (ia iu (iscale (-1) A)) X)
      (im (ia iu (iscale (-1) A)) Y)) : Thru n X Y := by
  apply cancelUnitThrough _ X Y _ h
  have h0 := hA 0 0 (by decide)
  simp [ia, iu, liftC, unitCoeff, iscale, h0]

/-! The finite logarithmic product rule via Euler differentiation. -/

/-- The factor 1−a in the signed coefficient algebra. -/
def complSeries (a : IC) := ia iu (iscale (-1) a)

private theorem im_swap_tail (a b c : IC) : im (im a b) c = im (im a c) b := by
  rw [im_assoc, im_comm b c, ← im_assoc]

/-- Commutativity collects the marked factor in each of the j+1 positions. -/
theorem euler_ipow_succ (a : IC) (j : Nat) :
    eu (ipow a (j+1)) = iscale ((j+1 : Nat) : Int) (im (ipow a j) (eu a)) := by
  induction j with
  | zero =>
    funext z o
    simp [ipow, im_unit_left, iscale]
  | succ j ih =>
    change eu (im (ipow a (j+1)) a) = _
    rw [eu_mul, ih, im_scale_left, im_swap_tail (ipow a j) (eu a) a]
    change ia (iscale _ (im (ipow a (j+1)) (eu a))) (im (ipow a (j+1)) (eu a)) = _
    funext z o
    simp [ia, iscale, Int.add_mul]

private theorem telescoping_term (a g : IC) (j : Nat) :
    im (complSeries a) (im (ipow a j) g) =
      ia (im (ipow a j) g) (iscale (-1) (im (ipow a (j+1)) g)) := by
  unfold complSeries
  rw [im_add_left, im_unit_left, im_scale_left, ← im_assoc, im_comm a (ipow a j)]
  rfl

/-- Exact Euler identity before truncation. The final power records the discarded tail. -/
theorem euler_logAux {n : Nat} (a : IC) (k : Nat) (hk : k ≤ n) :
    im (complSeries a) (eu (zMassAux n a k)) =
    iscale (den n) (ia (eu a) (iscale (-1) (im (ipow a k) (eu a)))) := by
  induction k with
  | zero =>
    funext z o
    simp [zMassAux, eu_zero, im_zero, ipow, im_unit_left, ia, iscale, iz, Int.add_right_neg]
  | succ k ih =>
    rw [zMassAux, eu_add, im_add, ih (by omega), eu_scale, euler_ipow_succ,
        im_scale, im_scale, telescoping_term]
    have hw : (logWeight n k : Int) * ((k+1 : Nat) : Int) = (den n : Int) := by
      rw [← Int.ofNat_mul, logWeight_spec hk]
    funext z o
    simp only [iscale, ia, ← Int.mul_assoc, hw, Int.neg_one_mul, Int.mul_add,
      Int.mul_neg]
    omega

private theorem euler_log_thru {n : Nat} (a : IC) (ha : Ord 1 a) :
    Thru n (im (complSeries a) (eu (zMass n a))) (iscale (den n) (eu a)) := by
  have he : Ord 1 (eu a) := Ord.one_of_const (by simp [eu])
  have ht := Ord.mul (Ord.pow ha n) he
  rw [zMass, euler_logAux a n (Nat.le_refl n)]
  intro z o h
  have hz := ht z o (by omega)
  simp only [iscale, ia, hz, Int.mul_zero, Int.add_zero]

private theorem mass_const_aux (n : Nat) (a : IC) (ha : a 0 0 = 0) (k : Nat) :
    zMassAux n a k 0 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [zMassAux, ia, iscale, ipow, im_const, ha, ih]

/-- The zero constant is recovered separately since the Euler operator kills it. -/
theorem zMass_const (n : Nat) (a : IC) (ha : a 0 0 = 0) : zMass n a 0 0 = 0 :=
  mass_const_aux _ _ ha _

private def combined (a b : IC) := ia (ia a b) (iscale (-1) (im a b))

private theorem compl_combined (a b : IC) :
    complSeries (combined a b) = im (complSeries a) (complSeries b) := by
  unfold complSeries combined
  rw [im_add_left, im_unit_left, im_scale_left, im_add, im_unit, im_scale]
  funext z o
  simp only [ia, iscale, Int.neg_one_mul]
  omega

/-- Zero constants of both inputs force the product of their complements to have
constant coefficient one. -/
theorem complement_product_const {a b : IC} (ha : a 0 0 = 0) (hb : b 0 0 = 0) :
    im (complSeries a) (complSeries b) 0 0 = 1 := by
  rw [im_const]
  simp [complSeries, ia, iscale, iu_const, ha, hb]

/-- Leibniz on the product of the two unit-constant factors. -/
private theorem euler_combined (a b : IC) :
    eu (combined a b) = ia (im (complSeries b) (eu a)) (im (complSeries a) (eu b)) := by
  unfold combined complSeries
  rw [eu_add, eu_add, eu_scale, eu_mul, im_add_left, im_add_left, im_unit_left,
      im_unit_left, im_scale_left, im_scale_left, im_comm b (eu a)]
  funext z o
  simp only [ia, iscale, Int.neg_one_mul]
  omega

private theorem factor_times_logs (n : Nat) (a b : IC) (ha : Ord 1 a) (hb : Ord 1 b) :
    Thru n (im (complSeries (combined a b)) (eu (ia (zMass n a) (zMass n b))))
      (iscale (den n) (eu (combined a b))) := by
  have aux (p q : IC) (hp : Ord 1 p) :
      Thru n (im (im (complSeries p) (complSeries q)) (eu (zMass n p)))
        (iscale (den n) (im (complSeries q) (eu p))) := by
    rw [im_comm (complSeries p) (complSeries q), im_assoc, ← im_scale]
    exact Thru.mul (fun _ _ _ => rfl) (euler_log_thru p hp)
  have h1 := aux a b ha
  have h2 := aux b a hb
  rw [im_comm (complSeries b) (complSeries a)] at h2
  rw [compl_combined, eu_add, im_add, euler_combined]
  intro z o hd
  change _ + _ = _ * (_ + _)
  rw [h1 z o hd, h2 z o hd, Int.mul_add]
  rfl

/-- A zero constant and equal Euler derivatives through n determine every coefficient
through n. At positive total degree the common integer multiplier is nonzero. -/
theorem recover_euler {n : Nat} {p q : IC} (hc : p 0 0 = q 0 0)
    (h : Thru n (eu p) (eu q)) : Thru n p q := by
  intro z o hd
  by_cases hz : z+o = 0
  · have hz' : z = 0 := by omega
    have ho' : o = 0 := by omega
    simpa [hz', ho'] using hc
  · have eq' := h z o hd
    unfold eu at eq'
    exact Int.eq_of_mul_eq_mul_left (by omega) eq'

/-- Coefficientwise, truncated at total degree n. Vanishing constants bound the
powers in the Euler identity and are used again for constant coefficient recovery. -/
theorem logProduct {n : Nat} {a b : IC} (ha : a 0 0 = 0) (hb : b 0 0 = 0) :
    Thru n (zMass n (ia (ia a b) (iscale (-1) (im a b)))) (ia (zMass n a) (zMass n b)) := by
  change Thru n (zMass n (combined a b)) _
  have hc : combined a b 0 0 = 0 := by simp [combined, ia, iscale, im_const, ha, hb]
  apply recover_euler
  · simp [ia, zMass_const _ _ ha, zMass_const _ _ hb, zMass_const _ _ hc]
  · apply Thru.cancelUnit (Ord.one_of_const hc)
    have h₁ := euler_log_thru (n := n) _ (Ord.one_of_const hc)
    have h₂ := factor_times_logs n a b (Ord.one_of_const ha) (Ord.one_of_const hb)
    exact fun z o hd => (h₁ z o hd).trans (h₂ z o hd).symm

/-- Signed rational coefficients, with explicit positive denominators. -/
structure LogFrac where
  num : Int
  denom : Nat
  pos : 0 < denom

def LogFrac.Equiv (p q : LogFrac) : Prop := p.num * q.denom = q.num * p.denom

def LogFrac.plus (p q : LogFrac) : LogFrac :=
  ⟨p.num*q.denom + q.num*p.denom, p.denom*q.denom, Nat.mul_pos p.pos q.pos⟩

def logFracAt (n : Nat) (s : Int) : LogFrac := ⟨s, den n, den_pos n⟩

def logPowerFrac (a : IC) (z o j : Nat) : LogFrac :=
  ⟨ipow a (j+1) z o, j+1, Nat.succ_pos j⟩

/-- Restore each original denominator j+1 using its exact divisibility into n!. -/
theorem signed_weight_fraction {n j : Nat} (hj : j < n) (a : IC) (z o : Nat) :
    (logFracAt n (((den n / (j+1) : Nat) : Int) * ipow a (j+1) z o)).Equiv
      (logPowerFrac a z o j) := by
  have hw : ((den n / (j+1) : Nat) : Int) * ((j+1 : Nat) : Int) = (den n : Int) := by
    rw [← Int.ofNat_mul, den_weight_mul (Nat.succ_pos j) hj]
  change (_ * _) * ((j+1 : Nat) : Int) = _ * (den n : Int)
  calc
    _ = ipow a (j+1) z o * (((den n / (j+1) : Nat) : Int) * ((j+1 : Nat) : Int)) := by ac_rfl
    _ = _ := by rw [hw]; rfl

/-- Ordinary sum of signed power coefficients over their original denominators. -/
def logFractionSum (a : IC) (z o : Nat) : Nat → LogFrac
  | 0 => ⟨0, 1, by decide⟩
  | k+1 => (logFractionSum a z o k).plus (logPowerFrac a z o k)

private theorem common_frac_add {n : Nat} {x y : Int} {p q : LogFrac}
    (hx : (logFracAt n x).Equiv p) (hy : (logFracAt n y).Equiv q) :
    (logFracAt n (x+y)).Equiv (p.plus q) := by
  change x * (p.denom : Int) = p.num * (den n : Int) at hx
  change y * (q.denom : Int) = q.num * (den n : Int) at hy
  change (x+y) * ((p.denom*q.denom : Nat) : Int) =
    (p.num*q.denom + q.num*p.denom) * (den n : Int)
  rw [Int.natCast_mul, Int.add_mul, Int.add_mul]
  congr 1
  · calc
      _ = (x * p.denom) * q.denom := by ac_rfl
      _ = _ := by rw [hx]; ac_rfl
  · calc
      _ = (y * q.denom) * p.denom := by ac_rfl
      _ = _ := by rw [hy]; ac_rfl

private theorem partial_signed_fraction (n : Nat) (a : IC) (z o k : Nat) (hk : k ≤ n) :
    (logFracAt n (zMassAux n a k z o)).Equiv (logFractionSum a z o k) := by
  induction k with
  | zero => simp [LogFrac.Equiv, logFracAt, zMassAux, iz, logFractionSum]
  | succ k ih =>
    simpa only [zMassAux, ia, iscale, logWeight, if_pos (show k < n by omega)] using
      common_frac_add (ih (by omega)) (signed_weight_fraction hk a z o)

theorem signed_mass_eq_fraction_sum (n : Nat) (a : IC) (z o : Nat) :
    (logFracAt n (zMass n a z o)).Equiv (logFractionSum a z o n) :=
  partial_signed_fraction n a z o n (Nat.le_refl n)

/-- The natural mass has precisely the same rational value. -/
theorem mass_eq_fraction_sum (n : Nat) (a : Coeff) (z o : Nat) :
    (logFracAt n (mass n a z o : Int)).Equiv (logFractionSum (liftC a) z o n) := by
  change (logFracAt n (liftC (mass n a) z o)).Equiv _
  rw [cast_mass]
  exact signed_mass_eq_fraction_sum _ _ _ _

private theorem common_frac_eq {r p q : LogFrac} (hp : r.Equiv p) (hq : r.Equiv q) :
    p.Equiv q := by
  have hd : (r.denom : Int) ≠ 0 := by have := r.pos; omega
  apply (Int.mul_eq_mul_left_iff hd).mp
  unfold LogFrac.Equiv at hp hq
  calc
    _ = (p.num * r.denom) * q.denom := by ac_rfl
    _ = (r.num * p.denom) * q.denom := by rw [hp]
    _ = (r.num * q.denom) * p.denom := by ac_rfl
    _ = (q.num * r.denom) * p.denom := by rw [hq]
    _ = _ := by ac_rfl

/-- Coefficient by coefficient, the two finite rational logarithms of the
factors add to the finite rational logarithm of their product. -/
theorem fraction_log_product {n : Nat} {a b : IC} (ha : a 0 0 = 0) (hb : b 0 0 = 0)
    (z o : Nat) (hd : z+o ≤ n) :
    (logFractionSum (ia (ia a b) (iscale (-1) (im a b))) z o n).Equiv
      ((logFractionSum a z o n).plus (logFractionSum b z o n)) := by
  apply common_frac_eq (signed_mass_eq_fraction_sum n _ z o)
  rw [logProduct ha hb z o hd]
  exact common_frac_add (signed_mass_eq_fraction_sum n a z o) (signed_mass_eq_fraction_sum n b z o)

/-- Rearrange the bounded natural-number product equation in integers. -/
theorem signedSubstitution {n : Nat} {a b t : Coeff} (hd : DataThrough n a b t) :
    Thru n (ia (ia (liftC a) (liftC b)) (iscale (-1) (im (liftC a) (liftC b))))
      (ia (liftC letters) (iscale (-1) (liftC t))) := by
  intro z o hdg
  have he := hd.2.2.2 z o hdg
  rw [← lift_mul]
  simp only [ia, iscale, Int.neg_one_mul, liftC]
  omega

end FiniteLogProof

open FiniteLogProof

/-- Coefficientwise finite logarithmic product rule with a single terminal
correction. All natural-number equalities are recovered after the signed
calculation; the common positive denominator is den n. -/
theorem finiteLog {n : Nat} (hn : 0 < n) (a b t : Coeff)
    (hd : DataThrough n a b t) : Balance n a b t := by
  have ha : liftC a 0 0 = 0 := by simp [liftC, hd.1]
  have hb : liftC b 0 0 = 0 := by simp [liftC, hd.2.1]
  have hL : Ord 1 (liftC letters) := by
    intro i j h
    simp [liftC, letters, show i+j ≠ 1 by omega]
  have hT : Ord n (liftC t) := by
    intro i j h
    simp [liftC, hd.2.2.1 i j (by omega)]
  have hprod := logProduct (n := n) ha hb
  have hsub := (signedSubstitution hd).mass
  have hterm := terminal_mass_thru hn hL hT
  intro z o hg
  have h1 := hprod z o hg
  have h2 := hsub z o hg
  have h3 := hterm z o hg
  dsimp only [ia] at h1
  dsimp only [ia, iscale] at h3
  rw [← h2, h1] at h3
  -- replace the three signed mass coefficients by the shared natural mass
  simp only [← cast_mass, liftC] at h3
  rw [← Int.ofNat_mul] at h3
  unfold both
  omega

/-- Below the terminal layer the two log masses already sum to the letter mass. -/
theorem finiteLog_below {n : Nat} (hn : 0 < n) {a b t : Coeff} (hd : DataThrough n a b t)
    {z o : Nat} (h : z+o < n) : both n a b z o = mass n letters z o := by
  simpa [hd.2.2.1 z o (by omega)] using finiteLog hn a b t hd z o (by omega)

/-- On the terminal layer the signed difference is exactly one terminal term,
scaled by the common positive denominator. -/
theorem finiteLog_boundary {n : Nat} (hn : 0 < n) {a b t : Coeff} (hd : DataThrough n a b t)
    {z o : Nat} (h : z+o = n) :
    (both n a b z o : Int) = (mass n letters z o : Int) - (den n : Int) * (t z o : Int) := by
  have he := finiteLog hn a b t hd z o (by omega)
  rw [← Int.ofNat_mul]
  omega

end R108.Terminal
