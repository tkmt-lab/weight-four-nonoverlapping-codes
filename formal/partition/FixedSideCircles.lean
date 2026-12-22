import FiberRepresentation
import FiberTransport

namespace R108.SideFibers

/-- Both circle counts and the terminal word count use the same legal split. -/
theorem fixedSideCircles (k : Nat) (hk : 1 ≤ k) (p : Terminal.Split (Terminal.full k)) :
    CircleResult k p (leftSide p) (rightSide p) :=
  transport k hk p (leftSide p) (rightSide p) (leftMatches p) (rightMatches p)

end R108.SideFibers
