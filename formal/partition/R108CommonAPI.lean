import Containing
import R108TerminalBase

namespace R108.Common

structure Dict {n : Nat} (π : Containing.Partition n) where
  l : Terminal.Layer
  r : Terminal.Layer
  memL : ∀ s w, w ∈ l s ↔ π.left s w
  memR : ∀ s w, w ∈ r s ↔ π.right s w
  nodupL : ∀ s, (l s).Nodup
  nodupR : ∀ s, (r s).Nodup

abbrev Factory := ∀ {n : Nat} (π : Containing.Partition n),
  Containing.Legal π → Dict π

example : R108.Word = Terminal.Word := rfl

end R108.Common
