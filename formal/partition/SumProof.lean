import StrictSpec

namespace R108.FullCount

/-- Choices for the first position at a fixed pair of later positions. -/
private def firstPositions (k b c : Nat) : Nat → List Quad
  | 0 => []
  | i+1 => ⟨k+1+i, b, c, full k⟩ :: firstPositions k b c i

private theorem mem_firstPositions (k b c i : Nat) (q : Quad) :
    q ∈ firstPositions k b c i ↔
    k+1 ≤ q.a ∧ q.a < k+1+i ∧ q.b = b ∧ q.c = c ∧ q.d = full k := by
  induction i with
  | zero => simp [firstPositions] <;> omega
  | succ i ih =>
    rw [firstPositions, List.mem_cons, ih]
    constructor
    · rintro (rfl | h)
      · simp <;> omega
      · omega
    · intro h
      by_cases ha : q.a = k+1+i
      · left
        rcases q with ⟨a,b',c',d'⟩
        simp_all
      · right
        omega

private theorem nodup_firstPositions (k b c i : Nat) :
    (firstPositions k b c i).Nodup := by
  induction i with
  | zero => simp [firstPositions]
  | succ i ih =>
    rw [firstPositions, List.nodup_cons]
    refine ⟨?_, ih⟩
    intro h
    have hl := (mem_firstPositions _ _ _ _ _).mp h
    exact (Nat.lt_irrefl _) hl.2.1

private theorem length_firstPositions (k b c i : Nat) :
    (firstPositions k b c i).length = i := by
  induction i with
  | zero => rfl
  | succ i ih => simp [firstPositions, ih]

/-- Enumerate second positions starting at 2k+2, with all admissible first positions. -/
private def cols (k c : Nat) : Nat → List Quad
  | 0 => []
  | m+1 => cols k c m ++ firstPositions k (2*k+2+m) c (k+1+m)

private theorem mem_cols (k c m : Nat) (q : Quad) :
    q ∈ cols k c m ↔ k+1 ≤ q.a ∧ q.a < q.b ∧ 2*k+2 ≤ q.b ∧
      q.b < 2*k+2+m ∧ q.c = c ∧ q.d = full k := by
  induction m with
  | zero => simp [cols] <;> omega
  | succ m ih =>
    rw [cols, List.mem_append, ih, mem_firstPositions]
    omega

private theorem nodup_cols (k c m : Nat) : (cols k c m).Nodup := by
  induction m with
  | zero => simp [cols]
  | succ m ih =>
    rw [cols]
    apply List.pairwise_append.mpr
    refine ⟨ih, nodup_firstPositions _ _ _ _, ?_⟩
    intro x hx y hy heq
    subst y
    have h₁ := (mem_cols _ _ _ _).mp hx
    have h₂ := (mem_firstPositions _ _ _ _ _).mp hy
    omega

private theorem binom_one (v : Nat) : binom v 1 = v := by
  induction v with
  | zero => rfl
  | succ v ih => simp [binom, ih, Nat.add_comm]

private theorem length_cols (k c m : Nat) :
    (cols k c m).length + binom (k+1) 2 = binom (k+1+m) 2 := by
  induction m with
  | zero => simp [cols]
  | succ m ih =>
    rw [cols, List.length_append, length_firstPositions]
    change _ = binom (k+1+m) 1 + binom (k+1+m) 2
    rw [binom_one]
    omega

/-- Concatenate the rows with third position from `3*k+2` through
`3*k+2+m-1`.  Within each row the second position is strictly smaller. -/
private def rows (k : Nat) : Nat → List Quad
  | 0 => []
  | j + 1 => rows k j ++ cols k (3*k+2+j) (k+j)

private theorem mem_rows (k m : Nat) (q : Quad) :
    q ∈ rows k m ↔
      k+1 ≤ q.a ∧ q.a < q.b ∧ 2*k+2 ≤ q.b ∧ q.b < q.c ∧
      3*k+2 ≤ q.c ∧ q.c < 3*k+2+m ∧ q.d = full k := by
  induction m with
  | zero => simp [rows] <;> omega
  | succ j ih =>
    simp only [rows, List.mem_append, ih, mem_cols]
    omega

private theorem nodup_rows (k m : Nat) : (rows k m).Nodup := by
  induction m with
  | zero => simp [rows]
  | succ j ih =>
    unfold rows
    rw [List.Nodup, List.pairwise_append]
    refine ⟨ih, nodup_cols _ _ _, ?_⟩
    intro p hp q hq heq
    subst q
    have h₁ := (mem_rows _ _ _).mp hp
    have h₂ := (mem_cols _ _ _ _).mp hq
    omega

def accepted (k : Nat) : List Quad := rows k k

theorem accepted_mem (k : Nat) (_hk : 1 ≤ k) (q : Quad) :
    q ∈ accepted k ↔ Valid k q ∧ good k q = true := by
  simp only [accepted, mem_rows, Valid, good, decide_eq_true_eq, full, half]
  omega

theorem accepted_nodup (k : Nat) : (accepted k).Nodup :=
  nodup_rows k k

/-- Sum of the row cardinalities up to, but excluding, row index `m`. -/
def rowSum (k : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => rowSum k j + (binom (2*k+1+j) 2 - binom (k+1) 2)

private theorem rows_length (k m : Nat) : (rows k m).length = rowSum k m := by
  induction m with
  | zero => rfl
  | succ j ih =>
    simp only [rows, rowSum, List.length_append, ih]
    have h := length_cols k (3*k+2+j) (k+j)
    rw [show k+1+(k+j) = 2*k+1+j by omega] at h
    omega

theorem accepted_length_rows (k : Nat) : (accepted k).length = rowSum k k :=
  rows_length k k

private theorem chooseTwo_mono_add (n d : Nat) :
    binom n 2 ≤ binom (n + d) 2 := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    change binom n 2 ≤ binom (n + d) 1 + binom (n + d) 2
    omega

theorem row_subtrahend_le (k j : Nat) :
    binom (k + 1) 2 ≤ binom (2*k + 1 + j) 2 := by
  have h := chooseTwo_mono_add (k + 1) (k + j)
  rwa [show k + 1 + (k + j) = 2*k + 1 + j by omega] at h

private theorem rows_partial_telescope (k j : Nat) :
    rowSum k j + j * binom (k+1) 2 + binom (2*k+1) 3 =
      binom (2*k+1+j) 3 := by
  induction j with
  | zero => simp [rowSum]
  | succ j ih =>
    have hle := row_subtrahend_le k j
    have hpascal : binom (2*k+1+(j+1)) 3 =
        binom (2*k+1+j) 2 + binom (2*k+1+j) 3 := rfl
    rw [rowSum, Nat.succ_mul j, hpascal]
    omega

theorem rows_telescope (k : Nat) :
    rowSum k k + k * binom (k+1) 2 + binom (2*k+1) 3 =
      binom (3*k+1) 3 := by
  have h := rows_partial_telescope k k
  rwa [show 2*k+1+k = 3*k+1 by omega] at h

-- Expand only the successor. Each induction step then uses a linear
-- combination of the preceding Pascal identities in the monomials of x.
private theorem binom_scale_two (x : Nat) : 2 * binom x 2 + x = x*x := by
  induction x with
  | zero => rfl
  | succ x ih =>
    change 2 * (binom x 1 + binom x 2) + (x+1) = (x+1)*(x+1)
    rw [binom_one]
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega

private theorem binom_scale_three (x : Nat) :
    6 * binom x 3 + 3*(x*x) = x*x*x + 2*x := by
  induction x with
  | zero => rfl
  | succ x ih =>
    have lower := binom_scale_two x
    change 6 * (binom x 2 + binom x 3) + 3*((x+1)*(x+1)) =
      (x+1)*(x+1)*(x+1) + 2*(x+1)
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega

private theorem binom_scale_four (x : Nat) :
    24 * binom x 4 + 6*(x*x*x) + 6*x = x*x*x*x + 11*(x*x) := by
  induction x with
  | zero => rfl
  | succ x ih =>
    have lower := binom_scale_three x
    change 24 * (binom x 3 + binom x 4) + 6*((x+1)*(x+1)*(x+1)) + 6*(x+1) =
      (x+1)*(x+1)*(x+1)*(x+1) + 11*((x+1)*(x+1))
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega

-- Pascal's cubic difference, with the common factorial kept on both sides.
private theorem strict_scaled {k S : Nat}
    (h : S + k * binom (k+1) 2 + binom (2*k+1) 3 = binom (3*k+1) 3) :
    6*S + 3*(k*k) + k = 16*(k*k*k) := by
  have low := congrArg (fun t : Nat => k*t) (binom_scale_two (k+1))
  have left := binom_scale_three (2*k+1)
  have right := binom_scale_three (3*k+1)
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one,
    Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] at low left right h ⊢
  simp only [Nat.reduceMul, ← Nat.mul_assoc] at low left right h ⊢
  simp only [Nat.mul_right_comm k 2 (binom (k+1) 2)] at low
  omega

-- The multiplicative identity is integral before either subtraction is taken.
private theorem strict_balance {k S : Nat}
    (hs : 6*S + 3*(k*k) + k = 16*(k*k*k)) :
    full k * (S + binom k 2) + binom (full k / 2) 2 = binom (full k) 4 := by
  have he : full k = 4*k+2 := by unfold full half; omega
  have hh : full k / 2 = 2*k+1 := by omega
  rw [hh, he]
  have mult := congrArg (fun t : Nat => (4*k+2)*t) hs
  have pair := congrArg (fun t : Nat => (4*k+2)*t) (binom_scale_two k)
  have halfPair := binom_scale_two (2*k+1)
  have allFour := binom_scale_four (4*k+2)
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one,
    Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] at mult pair halfPair allFour ⊢
  simp only [Nat.reduceMul, ← Nat.mul_assoc] at mult pair halfPair allFour ⊢
  simp only [Nat.mul_right_comm k 4 (binom k 2), Nat.mul_right_comm k 8 (binom k 2)] at pair ⊢
  omega

theorem target_of_sum {k S : Nat} (hk : 1 ≤ k)
    (h : S + k * binom (k+1) 2 + binom (2*k+1) 3 = binom (3*k+1) 3) :
    S = target k := by
  have bal := strict_balance (strict_scaled h)
  have pos : 0 < full k := by unfold full half; omega
  have sub₁ : binom (full k / 2) 2 ≤ binom (full k) 4 := by omega
  have numerator : binom (full k) 4 - binom (full k / 2) 2 =
      full k * (S + binom k 2) := by omega
  have divides : full k ∣ binom (full k) 4 - binom (full k / 2) 2 :=
    ⟨S + binom k 2, numerator⟩
  have quotient : (binom (full k) 4 - binom (full k / 2) 2) / full k =
      S + binom k 2 := by rw [numerator, Nat.mul_div_cancel_left _ pos]
  have sub₂ : binom k 2 ≤ (binom (full k) 4 - binom (full k / 2) 2) / full k := by omega
  dsimp only [target]
  rw [quotient, Nat.add_sub_cancel]

/-- Pascal's sum with both subtractions interpreted in Nat. -/
theorem accepted_length_binom (k : Nat) :
    (accepted k).length = binom (3*k+1) 3 - binom (2*k+1) 3 - k * binom (k+1) 2 := by
  rw [accepted_length_rows]
  have h := rows_telescope k
  omega

theorem accepted_length (k : Nat) (hk : 1 ≤ k) :
    (accepted k).length = target k := by
  rw [accepted_length_rows]
  exact target_of_sum hk (rows_telescope k)

#print axioms accepted_mem
#print axioms accepted_nodup
#print axioms accepted_length_rows
#print axioms row_subtrahend_le
#print axioms rows_telescope
#print axioms accepted_length_binom
#print axioms target_of_sum
#print axioms accepted_length

end R108.FullCount
