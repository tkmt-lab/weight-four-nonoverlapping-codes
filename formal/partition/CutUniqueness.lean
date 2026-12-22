import Factors

namespace R108

/-- A witness stores the position and the two actual words. -/
abbrev Cut := Nat × Word × Word

def IsCut {N : Nat} (D : Partition N) (t : Nat) (w : Word) (c : Cut) : Prop :=
  1 ≤ c.1 ∧ c.1 < t ∧ D.L c.1 c.2.1 ∧ D.R (t - c.1) c.2.2 ∧ w = c.2.1 ++ c.2.2

/-- Cutting an append at the length of its first factor recovers both factors. -/
theorem fixed_factors {i : Nat} {w u v : Word} (hu : u.length = i)
    (hw : w = u ++ v) : w.take i = u ∧ w.drop i = v := by
  subst i
  subst w
  simp

theorem position_unique {N t i j : Nat} (D : Partition N) (htN : t ≤ N)
    {w : Word} (hi : 1 ≤ i) (hit : i < t) (hj : 1 ≤ j) (hjt : j < t)
    (pi : P D.L D.R t i w) (pj : P D.L D.R t j w) : i = j := by
  obtain ⟨u, v, hu, hv, hiw⟩ := pi
  obtain ⟨x, y, hx, hy, hjw⟩ := pj
  have lu := D.leftLength hi (by omega : i < N) hu
  have lv := D.rightLength (by omega : 1 ≤ t-i) (by omega : t-i < N) hv
  have lx := D.leftLength hj (by omega : j < N) hx
  have ly := D.rightLength (by omega : 1 ≤ t-j) (by omega : t-j < N) hy
  have ri := factorsReach D htN hi hit hu hv
  have rj := factorsReach D htN hj hjt hx hy
  rw [← hiw] at ri
  rw [← hjw] at rj
  have eq := normal_unique ri rj
    (pair_normal (by simp only [List.length_append, lu, lv]; omega))
    (pair_normal (by simp only [List.length_append, lx, ly]; omega))
  have hux : u = x := by simpa using (congrArg List.head? eq)
  exact lu.symm.trans ((congrArg List.length hux).trans lx)

/-- Pointwise disjointness of the two products, including at the terminal layer. -/
theorem cut_disjoint {N t i j : Nat} (D : Partition N) (_ht : 2 ≤ t) (htN : t ≤ N)
    (hi : 1 ≤ i) (hij : i < j) (hjt : j < t) (w : Word) :
    ¬ (P D.L D.R t i w ∧ P D.L D.R t j w) := by
  rintro ⟨pi, pj⟩
  have := position_unique D htN hi (by omega) (by omega) hjt pi pj
  omega

theorem unique_cut {N t : Nat} (D : Partition N) (_ht : 2 ≤ t) (htN : t ≤ N)
    {w : Word} (hw : C D.L D.R t w) :
    ∃ c : Cut, IsCut D t w c ∧ ∀ d : Cut, IsCut D t w d → d = c := by
  obtain ⟨i, hi, hit, u, v, hu, hv, hw⟩ := hw
  refine ⟨(i, u, v), ⟨hi, hit, hu, hv, hw⟩, ?_⟩
  rintro ⟨j, x, y⟩ ⟨hj, hjt, hx, hy, hw'⟩
  change 1 ≤ j at hj
  change j < t at hjt
  change D.L j x at hx
  change D.R (t-j) y at hy
  change w = x ++ y at hw'
  have e := position_unique D htN hj hjt hi hit ⟨x, y, hx, hy, hw'⟩ ⟨u, v, hu, hv, hw⟩
  subst j
  have a := fixed_factors (D.leftLength hi (by omega) hu) hw
  have b := fixed_factors (D.leftLength hi (by omega) hx) hw'
  exact congrArg (fun p : Word × Word => (i, p)) (Prod.ext (b.1.symm.trans a.1) (b.2.symm.trans a.2))

#print axioms Step.shorter
#print axioms step_diamond
#print axioms normal_unique
#print axioms pair_normal
#print axioms memberReach
#print axioms factorsReach
#print axioms fixed_factors
#print axioms position_unique
#print axioms cut_disjoint
#print axioms unique_cut

end R108
