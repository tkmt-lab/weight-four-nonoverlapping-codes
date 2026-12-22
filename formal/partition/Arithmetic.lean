import Attainment
import Counting

namespace R108.Maximum

private theorem choose_one (n : Nat) : Terminal.choose n 1 = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Terminal.choose n 0 + Terminal.choose n 1 = n+1
    have hz : Terminal.choose n 0 = 1 := by cases n <;> rfl
    omega

private theorem choose_two (n : Nat) :
    2 * Terminal.choose n 2 + n = n * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change 2 * (Terminal.choose n 1 + Terminal.choose n 2) + (n+1) = (n+1)*(n+1)
    rw [choose_one]
    simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]
    omega

/-- Four times the cross term is bounded by the square even for an odd total. -/
theorem product_floor (a b : Nat) : a*b ≤ (a+b)^2 / 4 := by
  have ordered (x y : Nat) (h : x ≤ y) : x*y ≤ (x+y)^2 / 4 := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.pow_two, Nat.mul_add, Nat.add_mul, Nat.mul_comm d x]
    omega
  rcases Nat.le_total a b with h | h
  · exact ordered a b h
  · simpa only [Nat.mul_comm b a, Nat.add_comm b a] using ordered b a h

/-- The periodic words consist of two identical halves, with two ones in the half. -/
theorem short_correction (k : Nat) :
    Terminal.full k * k = 2 * Terminal.choose (Terminal.full k / 2) 2 := by
  have hh : Terminal.full k / 2 = 2*k+1 := by unfold Terminal.full; omega
  rw [hh, Terminal.choose_half_two, ← Nat.mul_assoc]
  rw [show Terminal.full k = 2 * (2*k+1) by unfold Terminal.full; omega]

private theorem mark_one (n j : Nat) :
    (j+1) * Terminal.choose (n+1) (j+1) = (n+1) * Terminal.choose n j := by
  induction n generalizing j with
  | zero =>
    cases j with
    | zero => rfl
    | succ j => cases j <;> rfl
  | succ n ih =>
    cases j with
    | zero =>
      have hz : Terminal.choose (n+1) 0 = 1 := rfl
      rw [choose_one, hz, Nat.one_mul, Nat.mul_one]
    | succ j =>
      have h₁ := ih j
      have h₂ := ih (j+1)
      change (j+1+1) * (Terminal.choose (n+1) (j+1) + Terminal.choose (n+1) (j+1+1)) =
        (n+1+1) * Terminal.choose (n+1) (j+1)
      rw [Nat.mul_add, h₂, Nat.succ_mul, h₁, Nat.succ_mul (n+1)]
      change _ = (n+1)*(Terminal.choose n j + Terminal.choose n (j+1)) + _
      rw [Nat.mul_add]
      omega

private theorem cubic_remainder (k : Nat) :
    ∃ m : Nat, Terminal.choose (4*k+1) 3 = 4*m+2*k := by
  induction k with
  | zero => exact ⟨0,rfl⟩
  | succ k ih =>
    obtain ⟨m, hm⟩ := ih
    let n := 4*k+1
    have htwo (i : Nat) : Terminal.choose (i+1) 2 = i + Terminal.choose i 2 := by
      change Terminal.choose i 1 + _ = _
      rw [choose_one]
    have hthree (i : Nat) : Terminal.choose (i+1) 3 =
        Terminal.choose i 2 + Terminal.choose i 3 := rfl
    refine ⟨m + Terminal.choose n 2 + 6*k + 2, ?_⟩
    rw [show 4*(k+1)+1 = n+1+1+1+1 by dsimp [n]; omega]
    simp only [hthree, htwo]
    change Terminal.choose n 3 = _ at hm
    dsimp only [n] at *
    omega

/-- The corrected numerator is an exact multiple of the positive word length. -/
theorem primitive_balance (k : Nat) :
    Terminal.full k * P k + Terminal.choose (Terminal.full k / 2) 2 =
      Terminal.choose (Terminal.full k) 4 := by
  let n := Terminal.full k
  obtain ⟨q, hq⟩ := cubic_remainder k
  have h := mark_one (4*k+1) 3
  change 4 * Terminal.choose n 4 = n * Terminal.choose (4*k+1) 3 at h
  rw [hq, Nat.mul_add, Nat.mul_left_comm n 4, Nat.mul_left_comm n 2,
      show n*k = 2 * Terminal.choose (n/2) 2 from short_correction k] at h
  have eqn : n*q + Terminal.choose (n/2) 2 = Terminal.choose n 4 := by omega
  have num : Terminal.choose n 4 - Terminal.choose (n/2) 2 = n*q := by omega
  have hn : 0 < n := by dsimp [n, Terminal.full]; omega
  have hp : P k = q := by
    change (Terminal.choose n 4 - Terminal.choose (n/2) 2) / n = q
    rw [num, Nat.mul_div_cancel_left _ hn]
  rw [hp]
  exact eqn

/-- A concrete accepted strict word makes the subtraction in M nontruncated. -/
theorem primitive_gt_choose (k : Nat) (hk : 1 ≤ k) : Terminal.choose k 2 < P k := by
  let q : FullCount.Quad := ⟨k+1, 2*k+2, 3*k+2, full k⟩
  have hq : q ∈ FullCount.accepted k := by
    apply (FullCount.accepted_mem k hk q).mpr
    simp only [q, FullCount.Valid, FullCount.good, decide_eq_true_eq, full_eq]
    repeat' apply And.intro
    all_goals first | trivial | omega
  have hpos := List.length_pos_of_mem hq
  rw [FullCount.accepted_length k hk, target_eq] at hpos
  omega

/-- Assemble the integer coefficient equality and the two side estimates on a single split. -/
theorem coefficientUpper {k a b l r c t : Nat} (hk : 1 ≤ k) (hab : a+b=k)
    (hl : a*a ≤ l) (hr : b*b ≤ r) (hc : c ≤ t)
    (ht : Terminal.full k * (l+r) + 2 * Terminal.full k * t =
        2 * Terminal.choose (Terminal.full k) 4) :
    c ≤ M k := by
  let n := Terminal.full k
  let d := Terminal.choose a 2 + Terminal.choose b 2
  have hn : 0 < n := by dsimp [n, Terminal.full]; omega
  have sq : a*a + b*b = 2*d + k := by
    have ha := choose_two a
    have hb := choose_two b
    dsimp [d]
    omega
  have split : d + a*b = Terminal.choose k 2 := by
    have hx := choose_two (a+b)
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm b a] at hx
    rw [hab] at hx
    omega
  have cross := product_floor a b
  rw [hab] at cross
  have bound : n*(2*d+k+2*c) ≤ 2*Terminal.choose n 4 := calc
    _ ≤ n*(l+r+2*t) := Nat.mul_le_mul_left _ (by omega)
    _ = n*(l+r) + 2*n*t := by rw [Nat.mul_add]; ac_rfl
    _ = 2*Terminal.choose n 4 := ht
  have reduced : n*(c+d) + Terminal.choose (n/2) 2 ≤ Terminal.choose n 4 := by
    have rearrange : n*(2*d+k+2*c) = 2*(n*(c+d)) + n*k := by
      simp only [Nat.mul_add]
      ac_rfl
    rw [rearrange, show n*k = 2 * Terminal.choose (n/2) 2 from short_correction k] at bound
    omega
  have primitive : c+d ≤ P k := by
    rw [← show n*P k + Terminal.choose (n/2) 2 = Terminal.choose n 4 from
      primitive_balance k] at reduced
    exact Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_right reduced) hn
  have pair_ok := primitive_gt_choose k hk
  unfold M
  omega

end R108.Maximum
