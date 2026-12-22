import SideIntegration
import AtomIntegration

namespace R108.Maximum

private theorem rot_eq_rotate (s : Side.Side) (x : Side.Word s) (i : Nat)
    (hi : i < x.length) : AtomPairs.rot x i = x.rotateLeft i := by
  rw [Side.Orbit.rot_split, Nat.mod_eq_of_lt hi]
  rfl

/-- The two representations use the same oriented shifts on concrete atom IDs. -/
theorem orbit_iff_reads (s : Side.Side) (x y : Side.Word s) :
    AtomPairs.orbit x y ↔ y ∈ Side.reads x := by
  rw [Side.reads, Side.Enum.mem_eraseDups, Side.rotations, List.mem_map]
  constructor
  · rintro ⟨i, he⟩
    exact ⟨i.val, List.mem_range.mpr i.isLt, (rot_eq_rotate s x i i.isLt).symm.trans he⟩
  · rintro ⟨i, hi, he⟩
    have bound := List.mem_range.mp hi
    exact ⟨⟨i, bound⟩, (rot_eq_rotate s x i bound).trans he⟩

private theorem stab_eq (s : Side.Side) (x : Side.Word s) :
    AtomPairs.stabSize x = Side.stab x := by
  unfold AtomPairs.stabSize Side.stab Side.rotations
  rw [List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
  apply congrArg List.length
  apply List.filter_congr
  intro i hi
  rw [rot_eq_rotate s x i (List.mem_range.mp hi)]
  simp [Function.comp_def, Bool.beq_eq_decide_eq]

private theorem stab_reading {α : Type} [DecidableEq α] {x y : AtomPairs.Word α}
    (h : AtomPairs.orbit x y) : AtomPairs.stabSize y = AtomPairs.stabSize x := by
  obtain ⟨i, rfl⟩ := h
  simp only [AtomPairs.stabSize, AtomPairs.Recover.length_rot]
  apply congrArg List.length
  apply List.filter_congr
  intro j hj
  exact decide_eq_decide.mpr (AtomPairs.Recover.rot_fixed_iff i.isLt (List.mem_range.mp hj))

/-- Doubling the orbit coefficient gives the same weight at any nonempty reading. -/
theorem mass_orbit (s : Side.Side) (x : Side.Word s) (hx : x ≠ []) :
    AtomPairs.twiceMass (AtomPairs.orbit x) = 2 / Side.stab x := by
  have present : ∃ y, AtomPairs.orbit x y :=
    ⟨x, ⟨⟨0, List.length_pos_iff.mpr hx⟩, by simp [AtomPairs.rot]⟩⟩
  unfold AtomPairs.twiceMass
  rw [dif_pos present, stab_reading (Classical.choose_spec present), stab_eq s x]

end R108.Maximum
