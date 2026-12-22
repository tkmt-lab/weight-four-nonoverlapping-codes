import R108TerminalBase

namespace R108.Terminal

private theorem sumLt_congr {f g : Nat → Nat} (n : Nat)
    (h : ∀ i, i < n → f i = g i) : sumLt f n = sumLt g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumLt]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

private theorem sumLt_add (f g : Nat → Nat) (n : Nat) :
    sumLt (fun i => f i + g i) n = sumLt f n + sumLt g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumLt, ih]; omega

private theorem sumLt_zero (n : Nat) : sumLt (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumLt, ih]

private theorem sumLt_single (x c n : Nat) :
    sumLt (fun i => if i = x then c else 0) n = if x < n then c else 0 := by
  induction n with
  | zero => simp [sumLt]
  | succ n ih =>
    simp only [sumLt, ih]
    by_cases he : n = x
    · subst x; simp
    · by_cases hl : x < n
      · simp [he, hl, show x < n+1 by omega]
      · simp [he, hl, show ¬ x < n+1 by omega]

-- The sum of a single point in the convolution rectangle.
private def pointMass (x y c i j : Nat) := if i = x ∧ j = y then c else 0

private theorem sumLt_pointMass (x y c z o : Nat) (hx : x ≤ z) (hy : y ≤ o) :
    sumLt (fun i => sumLt (pointMass x y c i) (o+1)) (z+1) = c := by
  have row (i : Nat) : sumLt (pointMass x y c i) (o+1) = if i = x then c else 0 := by
    change sumLt (fun j => if i = x ∧ j = y then c else 0) _ = _
    by_cases hi : i = x
    · simp [hi, sumLt_single, show y < o+1 by omega]
    · simp [hi, sumLt_zero]
  calc
    _ = sumLt (fun i => if i = x then c else 0) (z+1) :=
      sumLt_congr _ fun i _ => row i
    _ = c := by rw [sumLt_single, if_pos (by omega)]

private theorem mul_letters (a : Coeff) (z o : Nat) :
    mul a letters z o = (if 0 < z then a (z-1) o else 0) +
                        (if 0 < o then a z (o-1) else 0) := by
  let u := if 0 < z then a (z-1) o else 0
  let v := if 0 < o then a z (o-1) else 0
  have term (i j : Nat) (hi : i ≤ z) (hj : j ≤ o) :
      a i j * letters (z-i) (o-j) =
        pointMass (z-1) o u i j + pointMass z (o-1) v i j := by
    by_cases hs : z-i+(o-j) = 1
    · rcases (show (0 < z ∧ i = z-1 ∧ j = o ∧ i ≠ z) ∨
                    (0 < o ∧ i = z ∧ j = o-1 ∧ j ≠ o) by omega) with
          ⟨hz, hi', hj', hne⟩ | ⟨ho, hi', hj', hne⟩
      · subst i; subst j; simp [letters, show z-(z-1) = 1 by omega, pointMass, u, hz, hne]
      · subst i; subst j; simp [letters, show o-(o-1) = 1 by omega, pointMass, v, ho, hne]
    · have hl : pointMass (z-1) o u i j = 0 := by
        by_cases hz : 0 < z
        · have hm : ¬ (i = z-1 ∧ j = o) := by omega
          simp [pointMass, hm]
        · simp [pointMass, u, hz]
      have hr : pointMass z (o-1) v i j = 0 := by
        by_cases ho : 0 < o
        · have hm : ¬ (i = z ∧ j = o-1) := by omega
          simp [pointMass, hm]
        · simp [pointMass, v, ho]
      simp [hl, hr, letters, hs]
  unfold mul
  calc
    _ = sumLt (fun i => sumLt (fun j =>
            pointMass (z-1) o u i j + pointMass z (o-1) v i j) (o+1)) (z+1) := by
      apply sumLt_congr
      intro i hi
      apply sumLt_congr
      intro j hj
      exact term i j (by omega) (by omega)
    _ = _ := by
      simp only [sumLt_add]
      rw [sumLt_pointMass _ _ _ _ _ (by omega) (by omega),
          sumLt_pointMass _ _ _ _ _ (by omega) (by omega)]

private theorem choose_above {d t : Nat} (ht : d < t) : choose d t = 0 := by
  induction d generalizing t with
  | zero => cases t <;> simp_all [choose]
  | succ d ih =>
    cases t with
    | zero => omega
    | succ t => rw [choose, ih (t := t) (by omega), ih (t := t+1) (by omega)]

private theorem choose_zero (d : Nat) : choose d 0 = 1 := by
  cases d <;> rfl

/-- Counts all binary words of composition (z,o), including the empty word. -/
theorem power_letters (j z o : Nat) :
    power letters j z o = if j = z+o then choose j o else 0 := by
  induction j generalizing z o with
  | zero => cases z <;> cases o <;> simp [power, unitCoeff, choose]
  | succ j ih =>
    rw [power, mul_letters]
    cases z <;> cases o
    case zero.zero => simp
    case zero.succ o =>
      by_cases h : j = o
      · subst j
        simp [ih, choose, choose_above (show o < o+1 by omega)]
      · simp [ih, h]
    case succ.zero z =>
      simp [ih, choose_zero]
    case succ.succ z o =>
      by_cases h : j+1 = (z+1)+(o+1)
      · have hz : j = z+(o+1) := by omega
        have ho : j = (z+1)+o := by omega
        simp only [Nat.zero_lt_succ, if_true, Nat.succ_sub_one, ih,
          if_pos h, if_pos hz, if_pos ho, choose]
        exact Nat.add_comm _ _
      · have hz : j ≠ z+(o+1) := by omega
        have ho : j ≠ (z+1)+o := by omega
        simp [ih, h, hz, ho]

private theorem eraseDups_origin {α : Type} [BEq α] (x : α) (xs acc : List α)
    (hx : x ∈ List.eraseDups.loop xs acc) : x ∈ xs ∨ x ∈ acc := by
  induction xs generalizing acc with
  | nil => right; simpa [List.eraseDups.loop] using hx
  | cons a xs ih =>
    cases he : acc.elem a with
    | false =>
      simp only [List.eraseDups.loop, he] at hx
      simpa [List.mem_cons, or_assoc, or_left_comm, or_comm] using ih _ hx
    | true =>
      simp only [List.eraseDups.loop, he] at hx
      rcases ih _ hx with hx | hx
      · exact Or.inl (List.mem_cons_of_mem _ hx)
      · exact Or.inr hx

private theorem counts_length (w : Word) : w.count false + w.count true = w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [List.count_cons] <;> omega

theorem terminalCoeff_off {n : Nat} (p : Split n) (z o : Nat) (hne : z+o ≠ n) :
    terminalCoeff p z o = 0 := by
  rw [terminalCoeff, fiber, List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro w hw hcounts
  simp only [Bool.and_eq_true_iff, beq_iff_eq] at hcounts
  have hc : w ∈ candidates p.l p.r n := by
    simpa using eraseDups_origin w (candidates p.l p.r n) [] hw
  rcases List.mem_flatMap.mp hc with ⟨j, hj, hjoin⟩
  rcases List.mem_flatMap.mp hjoin with ⟨u, hu, huv⟩
  rcases List.mem_map.mp huv with ⟨v, hv, rfl⟩
  have hj' := List.mem_range.mp hj
  have hu' := (p.lenL _ _ hu).2.2
  have hv' := (p.lenR _ _ hv).2.2
  have hlen := counts_length (u ++ v)
  rw [List.length_append, hu', hv', hcounts.1, hcounts.2] at hlen
  omega

-- Only the term with j+1 = z+o survives in the logarithmic mass.
private theorem mass_letters_at (n z o d : Nat) (hs : z+o = d+1) (hd : d < n) :
    mass n letters z o = den n / (d+1) * choose (d+1) o := by
  unfold mass
  have term : (fun j => den n / (j+1) * power letters (j+1) z o) =
      (fun j => if j = d then den n / (d+1) * choose (d+1) o else 0) := by
    funext j
    rw [power_letters, hs]
    by_cases hj : j = d
    · subst j
      simp
    · simp [hj]
  rw [term, sumLt_single, if_pos hd]

theorem den_positive (n : Nat) : 0 < den n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos (Nat.zero_lt_succ n) ih

private theorem divides_den {d n : Nat} (hd : 0 < d) (hle : d ≤ n) : d ∣ den n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases he : d = n+1
    · subst d
      exact ⟨den n, rfl⟩
    · obtain ⟨q, hq⟩ := ih (by omega)
      exact ⟨(n+1)*q, by rw [den, hq]; ac_rfl⟩

private theorem choose_one (d : Nat) : choose d 1 = d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change choose d 0 + choose d 1 = d+1
    rw [choose_zero, ih, Nat.add_comm]

-- A positive-denominator formulation of choose (2*k+1) 2 / (2*k+1) = k.
theorem choose_half_two (k : Nat) : choose (2*k+1) 2 = (2*k+1)*k := by
  have step (m : Nat) : choose (m+2) 2 = (m+1) + (m + choose m 2) := by
    change choose (m+1) 1 + (choose m 1 + choose m 2) = _
    rw [choose_one, choose_one]
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2*(k+1)+1 = (2*k+1)+2 by omega, step, ih]
    simp only [Nat.mul_succ, Nat.add_mul]
    omega

/-- Evaluate one balance at the half and full compositions of the same split. -/
theorem fromBalance (k : Nat) (hk : 1 ≤ k) (p : Split (full k))
    (hb : Balance (full k) (lhs p) (rhs p) (terminalCoeff p)) : Result k p := by
  let z := zerosHalf k
  let n := full k
  let h := 2*k+1
  have halfLen : z+2 = h := by dsimp [z, h, zerosHalf]; omega
  have halfLt : h < n := by dsimp [h, n, full]; omega
  have fullLen : 2*z+4 = n := by dsimp [z, n, zerosHalf, full]; omega
  have halfDen : den n / h * h = den n :=
    Nat.div_mul_cancel (divides_den (Nat.zero_lt_succ _) (Nat.le_of_lt halfLt))
  have fullDen : den n / n * n = den n :=
    Nat.div_mul_cancel (divides_den (by omega) (Nat.le_refl n))
  have mh := mass_letters_at n z 2 (2*k) halfLen (by omega)
  have mf := mass_letters_at n (2*z) 4 (n-1) (by omega) (by omega)
  rw [show n-1+1 = n by omega] at mf
  have bh := hb z 2 (by omega)
  have bf := hb (2*z) 4 (by omega)
  change both n (lhs p) (rhs p) z 2 + den n * terminalCoeff p z 2 = mass n letters z 2 at bh
  change both n (lhs p) (rhs p) (2*z) 4 + den n * terminalCoeff p (2*z) 4 =
      mass n letters (2*z) 4 at bf
  constructor
  · rw [terminalCoeff_off p z 2 (by change z+2 ≠ n; omega), Nat.mul_zero, Nat.add_zero] at bh
    calc
      both n (lhs p) (rhs p) z 2 = mass n letters z 2 := bh
      _ = den n / h * (h*k) := by rw [mh, choose_half_two]
      _ = den n * k := by rw [← Nat.mul_assoc, halfDen]
  · calc
      n * both n (lhs p) (rhs p) (2*z) 4 + n * den n * terminalCoeff p (2*z) 4 =
          n * (both n (lhs p) (rhs p) (2*z) 4 + den n * terminalCoeff p (2*z) 4) := by
        rw [Nat.mul_add, Nat.mul_assoc]
      _ = n * (den n / n * choose n 4) := by rw [bf, mf]
      _ = den n * choose n 4 := by
        rw [← Nat.mul_assoc, Nat.mul_comm n (den n / n), fullDen]

/-- Denominators for the letter coefficient and both scaled identities. -/
theorem coefficient_denominators (k : Nat) :
    0 < 2*k+1 ∧ 0 < full k ∧ 0 < den (full k) ∧ 0 < full k * den (full k) := by
  have hn : 0 < full k := by unfold full; omega
  exact ⟨by omega, hn, den_positive _, Nat.mul_pos hn (den_positive _)⟩

-- At k=1 natural subtraction gives z=1. Both conclusions still use one p.
example (p : Split 6) (hb : Balance 6 (lhs p) (rhs p) (terminalCoeff p)) :
    both 6 (lhs p) (rhs p) 1 2 = 720 ∧
    6 * both 6 (lhs p) (rhs p) 2 4 + 4320 * terminalCoeff p 2 4 = 10800 :=
  fromBalance 1 (by decide) p hb

end R108.Terminal
