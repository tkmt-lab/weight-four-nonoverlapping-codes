import R108TerminalBase
import SideSpec

namespace R108.SideFibers

/-- Increasing length, then the order of the words in the supplied layer. -/
def layerWords (n : Nat) (layer : Terminal.Layer) : List Terminal.Word :=
  (List.range' 1 (n - 1)).flatMap layer

def degree (w : Terminal.Word) : Side.Degree :=
  (w.count false, w.count true)

def Matches (s : Side.Side) (a : Terminal.Coeff) : Prop :=
  ∀ z o : Nat, (Side.atomPoly s).count (z, o) = a z o

def halfCount (s : Side.Side) (k : Nat) : Nat :=
  (Side.circles s (Side.half k)).length

def fullTwice (s : Side.Side) (k : Nat) : Nat :=
  ((Side.circles s (Side.full k)).map fun xs => 2 / Side.stab xs).sum

def CircleResult (k : Nat) (p : Terminal.Split (Terminal.full k))
    (sL sR : Side.Side) : Prop :=
  let n := Terminal.full k
  let z := Terminal.zerosHalf k
  halfCount sL k + halfCount sR k = k ∧
    n * (fullTwice sL k + fullTwice sR k) +
      2 * n * Terminal.terminalCoeff p (2 * z) 4 = 2 * Terminal.choose n 4

end R108.SideFibers
