import R108TerminalBase
import FullStrictOutput
import ConstructionCount

namespace R108.Maximum

/-- Number of primitive weight-four word orbits under rotation. -/
def P (k : Nat) : Nat :=
  let n := 4*k+2
  (Terminal.choose n 4 - Terminal.choose (n/2) 2) / n

def M (k : Nat) : Nat :=
  P k - Terminal.choose k 2 + k^2/4

def Admissible (k : Nat) (C : List Word) : Prop :=
  C.Nodup ∧ (∀ w ∈ C, Layer (4*k+2) 4 w) ∧ NonOverlap (4*k+2) (fun w => w ∈ C)

theorem choose_eq_binom (n r : Nat) : Terminal.choose n r = FullCount.binom n r := by
  induction n generalizing r with
  | zero => cases r <;> rfl
  | succ n ih =>
    cases r with
    | zero => rfl
    | succ j => simp only [Terminal.choose, FullCount.binom, ih]

theorem full_eq (k : Nat) : full k = 4*k+2 := by
  unfold full half
  omega

theorem target_eq (k : Nat) : FullCount.target k = P k - Terminal.choose k 2 := by
  simp only [FullCount.target, P, full_eq, choose_eq_binom]

/-- The witness is the list returned by the balanced construction on all strict words. -/
theorem attainment (k : Nat) (hk : 1 ≤ k) :
    ∃ C : List Word, Admissible k C ∧ C.length = M k := by
  obtain ⟨enumF, hF, hs⟩ := FullCount.fullStrict_output k hk
  obtain ⟨nd, _, layer, overlaps, size⟩ :=
    ConstructionCount.balanced_construction k hk (FullCount.F k) (FullCount.target k) enumF hF hs
  rw [full_eq] at layer overlaps
  exact ⟨_, ⟨nd, layer, overlaps⟩, by simpa only [M, target_eq] using size⟩

end R108.Maximum
