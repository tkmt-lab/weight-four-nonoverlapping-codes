import Words
import CutsProof
import SumProof

namespace R108.FullCount

/-- Enumerate the strict full-length words in Gate's orientation. -/
def F (k : Nat) : List Word := (accepted k).map (encode k)

theorem fullStrict_output (k : Nat) (hk : 1 ≤ k) :
    (∀ w : Word, w ∈ F k ↔ FullStrict k w) ∧
    (F k).Nodup ∧ (F k).length = target k := by
  refine ⟨?_, ?_, ?_⟩
  · intro w
    change w ∈ (accepted k).map (encode k) ↔ FullStrict k w
    constructor
    · intro h
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
      obtain ⟨hv, hg⟩ := (accepted_mem k hk q).mp hq
      exact (fullStrict_encode_iff_good hk hv).mpr hg
    · intro hs
      obtain ⟨q, _, hv, he⟩ := recover_of_layer hs.1
      have hg := (fullStrict_word_iff_good hk hs.1 he.symm).mp hs
      exact List.mem_map.mpr ⟨q, (accepted_mem k hk q).mpr ⟨hv, hg⟩, he⟩
  · unfold F
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem (p := accepted_nodup k)
    intro q r hq hr hne he
    exact hne (encode_injective_of_valid ((accepted_mem k hk q).mp hq).1
      ((accepted_mem k hk r).mp hr).1 he)
  · simpa only [F, List.length_map] using accepted_length k hk

#print axioms fullStrict_output

end R108.FullCount
