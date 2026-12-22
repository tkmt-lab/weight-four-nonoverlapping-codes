import SideFiberSpec
import SideIntegration
import FixedTerminalCoefficients

namespace R108.SideFibers

private def polyCount (p : List Side.Degree) : Terminal.Coeff :=
  fun z o => p.count (z, o)

/-- A singleton contribution in one coordinate of the convolution rectangle. -/
private theorem sumAt (f : Nat → Nat) (x n : Nat) :
    Terminal.sumLt (fun i => if i = x then f i else 0) n =
      if x < n then f x else 0 := by
  induction n with
  | zero => simp [Terminal.sumLt]
  | succ n ih =>
    rw [Terminal.sumLt, ih]
    by_cases h : n = x
    · subst n; simp
    · by_cases hlt : x < n
      · simp [h, hlt, Nat.lt.step hlt]
      · simp [h, hlt, show ¬x < n + 1 by omega]

private theorem sumOfAdd (f g : Nat → Nat) (n : Nat) :
    Terminal.sumLt (fun i => f i + g i) n =
      Terminal.sumLt f n + Terminal.sumLt g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Terminal.sumLt, ih]; omega

private theorem sumOfZero (n : Nat) : Terminal.sumLt (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Terminal.sumLt, ih]

private theorem shiftCount (x y : Nat) (q : List Side.Degree) (z o : Nat) :
    ((q.map (Side.plus (x,y))).count (z,o)) =
      if x ≤ z ∧ y ≤ o then polyCount q (z-x) (o-y) else 0 := by
  induction q with
  | nil => simp [polyCount]
  | cons u q ih =>
    obtain ⟨i,j⟩ := u
    simp only [List.map_cons, List.count_cons, ih, Side.plus, polyCount]
    by_cases h : x ≤ z ∧ y ≤ o
    · have eqv : ((x+i, y+j) = (z,o)) ↔ ((i,j) = (z-x,o-y)) := by
        simp only [Prod.mk.injEq]; omega
      simp [h, beq_iff_eq, eqv]
    · have ne : (x+i,y+j) ≠ (z,o) := by
        intro he
        simp only [Prod.mk.injEq] at he
        omega
      simp [h, ne]

private theorem mulCountCons (x y : Nat) (p : List Side.Degree) (b : Terminal.Coeff)
    (z o : Nat) :
    Terminal.mul (polyCount ((x,y) :: p)) b z o =
      (if x ≤ z ∧ y ≤ o then b (z-x) (o-y) else 0) + Terminal.mul (polyCount p) b z o := by
  have term (i j : Nat) :
      polyCount ((x,y)::p) i j * b (z-i) (o-j) =
      (if i = x then (if j = y then b (z-i) (o-j) else 0) else 0) +
        polyCount p i j * b (z-i) (o-j) := by
    by_cases he : (x,y) = (i,j)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      simp [polyCount, List.count_cons, Nat.add_mul, Nat.add_comm]
    · by_cases hi : i = x
      · have hj : j ≠ y := by rintro rfl; exact he (by rw [hi])
        simp [hi, hj, polyCount, List.count_cons, Ne.symm hj]
      · simp [hi, he, polyCount, List.count_cons]
  unfold Terminal.mul
  simp only [term, sumOfAdd]
  congr 1
  have row (i : Nat) :
      Terminal.sumLt (fun j => if i = x then (if j = y then b (z-i) (o-j) else 0) else 0)
        (o+1) = if i = x then (if y < o+1 then b (z-i) (o-y) else 0) else 0 := by
    by_cases hi : i = x <;> simp [hi, sumAt, sumOfZero]
  simp only [row, sumAt, Nat.lt_succ_iff]
  by_cases hx : x ≤ z <;> by_cases hy : y ≤ o <;> simp [hx, hy]

/-- Group the list product by the degree of its first monomial, retaining multiplicity. -/
private theorem mulCount (p q : List Side.Degree) (z o : Nat) :
    Terminal.mul (polyCount p) (polyCount q) z o = polyCount (Side.mulPoly p q) z o := by
  induction p with
  | nil => simp [Terminal.mul, polyCount, Side.mulPoly, sumOfZero]
  | cons w p ih =>
    obtain ⟨x,y⟩ := w
    rw [mulCountCons, ih]
    simp only [Side.mulPoly, List.flatMap_cons, polyCount, List.count_append]
    rw [shiftCount]
    rfl

open Terminal.FiniteLogProof in
private theorem mulFlip (a b : Terminal.Coeff) :
    Terminal.mul a b = Terminal.mul b a := by
  have h : liftC (Terminal.mul a b) = liftC (Terminal.mul b a) := by
    rw [lift_mul, lift_mul, im_comm]
  funext z o
  exact Int.ofNat_inj.mp (congrFun (congrFun h z) o)

/-- Both conventions count the same ordered powers, including the empty product. -/
theorem power_eq {s : Side.Side} {a : Terminal.Coeff} (h : Matches s a) (r z o : Nat) :
    Terminal.power a r z o = Side.powerCoeff s (z,o) r := by
  have ha : a = polyCount (Side.atomPoly s) := funext fun i => funext fun j => (h i j).symm
  induction r generalizing z o with
  | zero => cases z <;> cases o <;> simp [Terminal.power, Terminal.unitCoeff, Side.powerCoeff,
                                          Side.powPoly, List.count_cons]
  | succ r ih =>
    have hp : Terminal.power a r = polyCount (Side.powPoly (Side.atomPoly s) r) :=
      funext fun i => funext fun j => ih i j
    rw [Terminal.power, mulFlip, hp, ha, mulCount]
    rfl

private theorem fold_mul_snoc (xs : List Nat) (x : Nat) :
    (xs ++ [x]).foldr Nat.mul 1 = x * xs.foldr Nat.mul 1 := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    simp only [List.cons_append, List.foldr_cons, ih]
    exact Nat.mul_left_comm _ _ _

/-- Both denominator presentations compute the factorial of the target length. -/
theorem denom_eq_den (u : Side.Degree) : Side.denom u = Terminal.den (Side.size u) := by
  unfold Side.denom Side.lengths
  induction Side.size u with
  | zero => rfl
  | succ m ih =>
    rw [List.range'_concat, fold_mul_snoc, ih, Terminal.den]
    simp [Nat.add_comm]

private theorem sum_snoc_nat (xs : List Nat) (x : Nat) :
    (xs ++ [x]).sum = xs.sum + x := by
  induction xs with
  | nil => simp
  | cons y ys ih => simp [ih, Nat.add_assoc]

/-- Compare the recursive terminal sum on indices `0,…,N-1` with the list sum
on powers `1,…,N`, distributing the two constant multipliers. -/
private theorem scaled_range_sum (D E : Nat) (f g : Nat → Nat) (N : Nat)
    (h : ∀ r, 1 ≤ r → r ≤ N → D * f r = E * g r) :
    D * Terminal.sumLt (fun j => f (j+1)) N =
      E * ((List.range' 1 N).map g).sum := by
  induction N with
  | zero => simp [Terminal.sumLt]
  | succ i ih =>
    rw [Terminal.sumLt, List.range'_concat, List.map_append]
    simp only [Nat.one_mul, List.map_cons, List.map_nil, sum_snoc_nat, Nat.mul_add]
    rw [ih (fun r hr hi => h r hr (by omega)), Nat.add_comm 1 i]
    exact congrArg (_ + ·) (h (i+1) (by omega) (by omega))

/-- Transport from the terminal factorial numerator to the local factorial
numerator, for every degree through the common truncation. -/
theorem mass_eq {s : Side.Side} {a : Terminal.Coeff} (h : Matches s a)
    (n z o : Nat) (hle : z+o ≤ n) :
    Side.denom (z,o) * Terminal.mass n a z o =
      Terminal.den n * Side.logNum s (z,o) := by
  let u : Side.Degree := (z,o)
  change Side.denom u * Terminal.mass n a z o = Terminal.den n * Side.logNum s u
  rw [← Side.Coeff.extended_logNum s u n hle]
  unfold Terminal.mass
  apply scaled_range_sum (Side.denom u) (Terminal.den n)
    (fun r => Terminal.den n / r * Terminal.power a r z o)
    (fun r => Side.powerCoeff s u r * (Side.denom u / r))
  intro r hr hrn
  rw [power_eq h r z o]
  change Side.denom u * (Terminal.den n / r * Side.powerCoeff s u r) =
    Terminal.den n * (Side.powerCoeff s u r * (Side.denom u / r))
  by_cases hm : r ≤ Side.size u
  · have hd := Side.Coeff.denom_div_mul u r (Side.Enum.mem_lengths.mpr ⟨hr, hm⟩)
    have he := Terminal.FiniteLogProof.den_weight_mul hr hrn
    calc
      _ = ((Side.denom u / r) * r) * (Terminal.den n / r * Side.powerCoeff s u r) := by rw [hd]
      _ = ((Terminal.den n / r) * r) * (Side.powerCoeff s u r * (Side.denom u / r)) := by ac_rfl
      _ = _ := by rw [he]
  · rw [Side.Coeff.powerCoeff_zero_above s u r (by omega)]
    simp

/-- Cancel the local factorial after scaling a circle weight. -/
private theorem cancel_local_scale {d D M L t W : Nat} (hd : 0 < d)
    (hm : d * M = D * L) (hw : t * L = d * W) : t * M = D * W := by
  apply Nat.eq_of_mul_eq_mul_left hd
  calc d * (t * M) = t * (d * M) := by ac_rfl
       _ = D * (t * L) := by rw [hm]; ac_rfl
       _ = d * (D * W) := by rw [hw]; ac_rfl

private theorem circle_masses (k : Nat) (hk : 1 ≤ k)
    {s : Side.Side} {a : Terminal.Coeff} (h : Matches s a) :
    let z := Terminal.zerosHalf k
    let n := Terminal.full k
    Terminal.mass n a z 2 = Terminal.den n * halfCount s k ∧
      2 * Terminal.mass n a (2 * z) 4 = Terminal.den n * fullTwice s k := by
  let z := Terminal.zerosHalf k
  let n := Terminal.full k
  have hh : z + 2 ≤ n := by dsimp [z, n, Terminal.zerosHalf, Terminal.full]; omega
  have hf : 2 * z + 4 = n := by dsimp [z, n, Terminal.zerosHalf, Terminal.full]; omega
  have hu : Side.full k = (2 * z, 4) := by
    unfold Side.full Side.plus Side.half
    apply Prod.ext
    · change z + z = 2 * z
      omega
    · rfl
  obtain ⟨ih, iu⟩ := Side.identification s k hk
  constructor
  · have hscaled := cancel_local_scale (Side.Coeff.denom_pos (Side.half k))
        (mass_eq h n z 2 hh) (t := 1) (by simpa only [Nat.one_mul] using ih)
    simpa only [Nat.one_mul] using hscaled
  · have hmass := mass_eq h n (2 * z) 4 (Nat.le_of_eq hf)
    rw [← hu] at hmass
    exact cancel_local_scale (Side.Coeff.denom_pos _) hmass iu

/-- A fixed split, with both sides supplied through their composition counts. -/
theorem transport (k : Nat) (hk : 1 ≤ k) (p : Terminal.Split (Terminal.full k))
    (sL sR : Side.Side) (hL : Matches sL (Terminal.lhs p))
    (hR : Matches sR (Terminal.rhs p)) : CircleResult k p sL sR := by
  let n := Terminal.full k
  let z := Terminal.zerosHalf k
  let D := Terminal.den n
  let T := Terminal.terminalCoeff p (2 * z) 4
  obtain ⟨mhL, mfL⟩ := circle_masses k hk hL
  obtain ⟨mhR, mfR⟩ := circle_masses k hk hR
  obtain ⟨hh, hf⟩ := FixedSplit.fixedTerminalCoefficients k hk p
  unfold Terminal.both at hh hf
  constructor
  · apply Nat.eq_of_mul_eq_mul_left (Terminal.den_positive n)
    rw [Nat.mul_add, ← mhL, ← mhR]
    exact hh
  · apply Nat.eq_of_mul_eq_mul_left (Terminal.den_positive n)
    calc
      D * (n * (fullTwice sL k + fullTwice sR k) + 2 * n * T) =
          n * (D * fullTwice sL k + D * fullTwice sR k) + 2 * (n * D * T) := by
              simp only [Nat.mul_add]; ac_rfl
      _ = 2 * (n * (Terminal.mass n (Terminal.lhs p) (2*z) 4 +
                    Terminal.mass n (Terminal.rhs p) (2*z) 4) + n * D * T) := by
              rw [← mfL, ← mfR]
              simp only [Nat.mul_add]; ac_rfl
      _ = D * (2 * Terminal.choose n 4) := by rw [hf]; ac_rfl

end R108.SideFibers
