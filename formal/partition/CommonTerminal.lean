import R108CommonDictionary
import R108CommonTransport

namespace R108.Common

theorem commonTerminal (k : Nat) (hk : 1 ≤ k) (C : R108.Family)
    (hw : ∀ w, C w → R108.Layer (4*k+2) 4 w)
    (ho : R108.NonOverlap (4*k+2) C) :
    ∃ p : R108.Terminal.Split (4*k+2), ∀ w, C w →
      w ∈ R108.Terminal.ends p ∧ R108.Layer (4*k+2) 4 w :=
  containingWith (@makeDict) k hk C hw ho

#check @commonTerminal
#print axioms commonTerminal

/-- The common split also exists for the empty code at every admissible length. -/
theorem emptyCommonTerminal (k : Nat) (hk : 1 ≤ k) :
    ∃ p : Terminal.Split (4*k+2), ∀ w : Word, False →
      w ∈ Terminal.ends p ∧ Layer (4*k+2) 4 w :=
  commonTerminal k hk (fun _ => False) (fun _ h => h.elim) (fun _ h => h.elim)

#check @emptyCommonTerminal
#print axioms emptyCommonTerminal

end R108.Common
