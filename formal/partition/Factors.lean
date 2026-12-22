import CutReduction

namespace R108

/-- Product of the two indexed languages at a specified cut. -/
def P (L R : Nat → Word → Prop) (t i : Nat) (w : Word) : Prop :=
  ∃ u v, L i u ∧ R (t - i) v ∧ w = u ++ v

/-- Candidate words at a layer, including the terminal layer. -/
def C (L R : Nat → Word → Prop) (t : Nat) (w : Word) : Prop :=
  ∃ i, 1 ≤ i ∧ i < t ∧ P L R t i w

structure Partition (N : Nat) where
  b : Bool
  L : Nat → Word → Prop
  R : Nat → Word → Prop
  leftLength : ∀ {s : Nat} {w : Word}, 1 ≤ s → s < N → L s w → w.length = s
  rightLength : ∀ {s : Nat} {w : Word}, 1 ≤ s → s < N → R s w → w.length = s
  firstLeft : ∀ w, L 1 w ↔ w = [b]
  firstRight : ∀ w, R 1 w ↔ w = [!b]
  disjoint : ∀ {s w}, 2 ≤ s → s < N → L s w → R s w → False
  cover : ∀ {s w}, 2 ≤ s → s < N → ((L s w ∨ R s w) ↔ C L R s w)

def letters (b : Bool) (w : Word) : List Block :=
  w.map (fun a => if a = b then .left [a] else .right [a])

/-- Only its values on actual factor words are used. -/
noncomputable def Partition.color {N : Nat} (D : Partition N) (w : Word) : Bool := by
  classical
  exact decide (D.L w.length w)

theorem paintLeft {N s : Nat} (D : Partition N) {w : Word}
    (hs : 1 ≤ s) (hsN : s < N) (hl : D.L s w) :
    paint D.color w = .left w := by
  classical
  simp [paint, Partition.color, D.leftLength hs hsN hl, hl]

theorem paintRight {N s : Nat} (D : Partition N) {w : Word}
    (hs : 1 ≤ s) (hsN : s < N) (hr : D.R s w) :
    paint D.color w = .right w := by
  classical
  have hnot : ¬D.L s w := by
    intro hl
    by_cases h1 : s = 1
    · subst s
      have heq := ((D.firstLeft w).mp hl).symm.trans ((D.firstRight w).mp hr)
      cases h : D.b <;> simp [h] at heq
    · exact D.disjoint (by omega) hsN hl hr
  simp [paint, Partition.color, D.rightLength hs hsN hr, hnot]

private theorem pairReach {t : Nat} {color : Word → Bool} {b : Bool} {u v : Word}
    (hu : Steps t color (letters b u) [.left u])
    (hv : Steps t color (letters b v) [.right v]) :
    Steps t color (letters b (u ++ v)) [.left u, .right v] := by
  have h := (hu.append_right (letters b v)).trans (Steps.append_left [.left u] hv)
  simpa [letters] using h

/-- Strong induction uses the length of the member. Its two factors occur at
strictly smaller, positive indices and can be reduced inside their contexts. -/
theorem memberReach {N t : Nat} (D : Partition N) (htN : t ≤ N) (s : Nat) :
    ∀ (w : Word), 1 ≤ s → s < t → (D.L s w ∨ D.R s w) →
      Steps t D.color (letters D.b w) [paint D.color w] := by
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro w hs hst hw
    have hsN : s < N := by omega
    by_cases h1 : s = 1
    · subst s
      rcases hw with hl | hr
      · rw [paintLeft D hs hsN hl, (D.firstLeft w).mp hl]
        simpa [letters] using (Steps.refl [Block.left [D.b]] : Steps t D.color _ _)
      · rw [paintRight D hs hsN hr, (D.firstRight w).mp hr]
        have hne : (!D.b) ≠ D.b := by cases D.b <;> decide
        simpa [letters, hne] using (Steps.refl [Block.right [!D.b]] : Steps t D.color _ _)
    · obtain ⟨i, hi, his, u, v, hu, hv, rfl⟩ := (D.cover (by omega) hsN).mp hw
      have hj : 1 ≤ s - i := by omega
      have hjs : s - i < s := by omega
      have hul := D.leftLength hi (by omega) hu
      have hvl := D.rightLength hj (by omega) hv
      have hlen : (u ++ v).length < t := by
        rw [List.length_append, hul, hvl]
        omega
      have ur := ih i his u hi (by omega) (Or.inl hu)
      have vr := ih (s-i) hjs v hj (by omega) (Or.inr hv)
      rw [paintLeft D hi (by omega) hu] at ur
      rw [paintRight D hj (by omega) hv] at vr
      exact (pairReach ur vr).trans (Steps.single (Step.head hlen))

/-- At the target length we stop after constructing the two factors. -/
theorem factorsReach {N t i : Nat} (D : Partition N) (htN : t ≤ N)
    (hi : 1 ≤ i) (hit : i < t) {u v : Word} (hu : D.L i u) (hv : D.R (t-i) v) :
    Steps t D.color (letters D.b (u ++ v)) [.left u, .right v] := by
  have hj : 1 ≤ t-i := by omega
  have ur := memberReach D htN i u hi hit (Or.inl hu)
  have vr := memberReach D htN (t-i) v hj (by omega) (Or.inr hv)
  rw [paintLeft D hi (by omega) hu] at ur
  rw [paintRight D hj (by omega) hv] at vr
  exact pairReach ur vr

end R108
