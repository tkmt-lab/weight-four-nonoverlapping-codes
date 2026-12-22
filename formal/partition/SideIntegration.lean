import SideCoeff
import SideOrbit
import SideEnum

namespace R108.Side

private theorem scaled_sum (xs : List α) (a b : Nat) (f g : α → Nat)
    (h : ∀ x ∈ xs, a * f x = b * g x) :
    a * (xs.map f).sum = b * (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

private theorem sum_append (xs ys : List Nat) : (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_assoc]

private theorem sum_blocks (xs : List α) (block : α → List β) (f : β → Nat) :
    ((xs.flatMap block).map f).sum = (xs.map fun x => ((block x).map f).sum).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [List.map_append, sum_append, ih]

private theorem sum_ones (xs : List α) : (xs.map fun _ => 1).sum = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih, Nat.add_comm]

-- A scale t clears the stabilizer denominators when w(p) * stab(p) = t.
private theorem sum_circle_weights (hc : CoeffSpec) (ho : OrbitSpec) (he : EnumSpec)
    (s : Side) (k : Nat) (hk : 1 ≤ k) (u : Degree) (hu : u = half k ∨ u = full k)
    (t : Nat) (w : Word s → Nat)
    (hw : ∀ p : Word s, 0 < stab p → stab p ∣ u.1 → stab p ∣ u.2 → w p * stab p = t) :
    t * logNum s u = denom u * ((circles s u).map w).sum := by
  unfold logNum circles
  rw [sum_blocks]
  apply scaled_sum
  intro r hr
  obtain ⟨hall, hcount⟩ := (he.1 s k hk u hu).2.2.2 r hr
  rw [hc.1 s u r, hcount]
  have hsum : (t * (denom u / r)) * ((reps s u r).map fun p => (reads p).length).sum =
      denom u * ((reps s u r).map w).sum := by
    apply scaled_sum
    intro p hp
    obtain ⟨hlen, hcomp⟩ : p.length = r ∧ comp s p = u :=
      of_decide_eq_true (List.all_eq_true.mp hall p hp)
    have hpCircle : p ∈ circles s u := List.mem_flatMap.mpr ⟨r, hr, hp⟩
    have hne := ((he.1 s k hk u hu).2.1 p |>.mp hpCircle).1
    obtain ⟨hd, hread, h₁, h₂⟩ := ho s p hne
    rw [hcomp] at h₁ h₂
    rw [hlen] at hread
    calc
      (t * (denom u / r)) * (reads p).length =
          ((w p * stab p) * (denom u / r)) * (reads p).length := by rw [hw p hd h₁ h₂]
      _ = ((denom u / r) * ((reads p).length * stab p)) * w p := by ac_rfl
      _ = denom u * w p := by rw [hread, hc.2.2.2 u r hr]
  exact (by ac_rfl : t * (((reps s u r).map fun p => (reads p).length).sum * (denom u / r)) =
    (t * (denom u / r)) * ((reps s u r).map fun p => (reads p).length).sum).trans hsum

/-- Identification over all finite sides with strictly positive atom lengths. -/
theorem identification : Identification := by
  intro s k hk
  constructor
  · have h := sum_circle_weights Coeff.bridge Orbit.bridge Enum.bridge s k hk (half k)
        (Or.inl rfl) 1 (fun _ => 1) (by
          intro p hd h₁ h₂
          rw [(Enum.bridge.2 k (stab p) hk hd (half k) h₁ h₂).1 rfl, Nat.one_mul])
    simpa only [Nat.one_mul, sum_ones] using h
  · apply sum_circle_weights Coeff.bridge Orbit.bridge Enum.bridge s k hk (full k) (Or.inr rfl)
    intro p hd h₁ h₂
    rcases (Enum.bridge.2 k (stab p) hk hd (full k) h₁ h₂).2 rfl with h | h <;> rw [h] <;> decide

#print axioms identification

end R108.Side
