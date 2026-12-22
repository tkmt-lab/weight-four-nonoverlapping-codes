import TerminalPartition
import FiniteLog
import Counting
open R108.Terminal
theorem terminalCoefficients (k : Nat) (hk : 1 ≤ k)
    (p : Split (full k)) (u : CutUnique p) : Result k p :=
  fromBalance k hk p (finiteLog (n := full k) (by unfold full; omega)
    (lhs p) (rhs p) (terminalCoeff p) (partitionData p u))
