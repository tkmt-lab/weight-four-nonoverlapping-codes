import FixedRepresentation
import FixedProof
open R108.Terminal
namespace R108.FixedSplit

theorem fixedTerminalCoefficients (k : Nat) (hk : 1 ≤ k)
    (p : Split (full k)) : Result k p :=
  _root_.terminalCoefficients k hk p
    (cutUniqueOf p (toPartition p) (joins_iff p))

#check fixedTerminalCoefficients
#print axioms fixedTerminalCoefficients
end R108.FixedSplit
