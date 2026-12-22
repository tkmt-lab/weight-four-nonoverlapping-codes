import Binary
import Maximum

namespace CardsPStage2

open R108 FullCount

-- Pascal's recurrence clears the denominators without subtraction in Nat.
private theorem choose_one (n : Nat) : binom n 1 = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [binom, ih, Nat.add_comm]

private theorem choose_two (n : Nat) : 2 * binom n 2 + n = n*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change 2 * (binom n 1 + binom n 2) + (n+1) = (n+1)*(n+1)
    rw [choose_one]
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega

private theorem choose_three (n : Nat) :
    6 * binom n 3 + 3*(n*n) = n*n*n + 2*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have pair := choose_two n
    change 6 * (binom n 2 + binom n 3) + 3*((n+1)*(n+1)) =
      (n+1)*(n+1)*(n+1) + 2*(n+1)
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega

-- Apply the public row-sum identity from SumProof to the three binomials.
private theorem strict_scaled (k : Nat) :
    6 * rowSum k k + 3*(k*k) + k = 16*(k*k*k) := by
  have rows := rows_telescope k
  have pair := congrArg (fun t : Nat => k*t) (choose_two (k+1))
  have left := choose_three (2*k+1)
  have right := choose_three (3*k+1)
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one,
    Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] at rows pair left right ⊢
  simp only [Nat.reduceMul, ← Nat.mul_assoc] at rows pair left right ⊢
  simp only [Nat.mul_right_comm k 2 (binom (k+1) 2)] at pair
  omega

/-- The orbit expression and the blind cubic give the same natural number. -/
theorem value_eq (k : Nat) (hk : 0 < k) : Maximum.M k = CardsP.value k := by
  have rows := target_of_sum hk (rows_telescope k)
  have scaled := strict_scaled k
  have strict : rowSum k k = (16*k^3 - 3*k^2 - k)/6 := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    omega
  have product := BalanceCount.length_product (List.range k)
  simp only [BalanceCount.length_left, BalanceCount.length_right, List.length_range] at product
  unfold Maximum.M CardsP.value
  rw [← Maximum.target_eq, ← rows, strict, ← product]

end CardsPStage2
