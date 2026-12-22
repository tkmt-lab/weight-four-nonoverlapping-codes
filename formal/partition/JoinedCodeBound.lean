import R108CodeInclusion
import R108CodeBound

namespace R108.CodeFiber

/-- The same split witnesses containment, the half identity, the bound and saturation. -/
theorem joinedCodeBound (k : Nat) (hk : 1 ≤ k) (C : List R108.Word) (hd : C.Nodup)
    (hw : ∀ w, w ∈ C → R108.Layer (Terminal.full k) 4 w)
    (ho : R108.NonOverlap (Terminal.full k) (fun w => w ∈ C)) :
    let n := Terminal.full k
    let h := Terminal.zerosHalf k
    let z := 2 * h
    let D := Terminal.den n
    ∃ p : Terminal.Split n,
      let B := Terminal.both n (Terminal.lhs p) (Terminal.rhs p)
      (∀ w, w ∈ C → w ∈ Terminal.ends p) ∧
      B h 2 = D * k ∧
      n * B z 4 + n * D * C.length ≤ D * Terminal.choose n 4 ∧
      (n * B z 4 + n * D * C.length = D * Terminal.choose n 4 ↔
        ∀ w, w ∈ Terminal.ends p → R108.Layer n 4 w → w ∈ C) :=
  codeBoundWith @fixedFiber k hk C hd hw ho

#check @fixedFiber
#print axioms fixedFiber
#check @commonFiber
#print axioms commonFiber
#check @codeBound
#print axioms codeBound
#check @joinedCodeBound
#print axioms joinedCodeBound

end R108.CodeFiber
