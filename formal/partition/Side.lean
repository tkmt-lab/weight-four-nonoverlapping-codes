import SideWeight
import SideFiberSpec

namespace R108.Maximum

open AtomPairs

/-- Keep the concrete ID even when two atoms have equal composition. -/
def alphabet (s : Side.Side) : Alphabet (Fin s.n) :=
  ⟨fun a => (s.wt a).1, fun a => (s.wt a).2, s.positive⟩

private theorem comp_counts (s : Side.Side) (xs : Side.Word s) :
    Side.comp s xs = (nZeros (alphabet s) xs, nOnes (alphabet s) xs) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [Side.comp, ih, Side.plus, nZeros, nOnes, alphabet]

private theorem half_iff_comp (s : Side.Side) (k : Nat) (xs : Side.Word s) :
    Half (alphabet s) k xs ↔ Side.comp s xs = Side.half k := by
  rw [comp_counts]
  simp [Half, Side.half, Prod.mk.injEq]

private theorem comp_append (s : Side.Side) (x y : Side.Word s) :
    Side.comp s (x ++ y) = Side.plus (Side.comp s x) (Side.comp s y) := by
  induction x with
  | nil => simp [Side.comp, Side.plus]
  | cons a x ih => simp [Side.comp, Side.plus, ih, Nat.add_assoc]

private theorem orbit_eq_iff_repr (s : Side.Side) (x y : Side.Word s)
    (hx : x ≠ []) (hy : y ≠ []) :
    orbit x = orbit y ↔ Side.repr x = Side.repr y := by
  have read (u v : Side.Word s) (hu : u ≠ []) :
      orbit u v ↔ Side.repr v = Side.repr u :=
    (orbit_iff_reads s u v).trans (Side.Enum.mem_reads_iff_repr hu)
  constructor
  · intro e
    have h := (read x x hx).2 rfl
    rw [e] at h
    exact (read y x hy).1 h
  · intro e
    funext v
    exact propext (by rw [read _ _ hx, read _ _ hy, e])

/-- Every half reading has a unique enumerated representative.  Membership of a
    reading in its orbit uses concrete atom IDs and oriented atom boundaries. -/
theorem halfEnumeration (s : Side.Side) (k : Nat) (hk : 1 ≤ k) :
    (Side.circles s (Side.half k)).Nodup ∧
    ∀ x : Side.Word s, Half (alphabet s) k x →
      ∃ p ∈ Side.circles s (Side.half k), orbit p x ∧
        ∀ q ∈ Side.circles s (Side.half k), orbit q x → q = p := by
  have en := Side.Enum.bridge.1 s k hk (Side.half k) (Or.inl rfl)
  refine ⟨en.1, ?_⟩
  intro x hx
  have ne := List.length_pos_iff.mp (Recover.half_pos hx)
  obtain ⟨p, hp, hread, unique⟩ := en.2.2.1 x ne ((half_iff_comp s k x).1 hx)
  exact ⟨p, hp, (orbit_iff_reads s p x).2 hread,
    fun q hq hr => unique q hq ((orbit_iff_reads s q x).1 hr)⟩

private theorem get_injective {α : Type} (xs : List α) (nd : xs.Nodup)
    (i j : Fin xs.length) (h : xs.get i = xs.get j) : i = j := by
  have ne := List.pairwise_iff_getElem.mp nd
  rcases Nat.lt_trichotomy i.val j.val with lt | eq | gt
  · exact False.elim (ne _ _ i.isLt j.isLt lt h)
  · exact Fin.ext eq
  · exact False.elim (ne _ _ j.isLt i.isLt gt h.symm)

/-- The complete enumeration of each side is weighted on oriented concrete-atom circles.
    A diagonal image contributes one and an off-diagonal image contributes two. -/
theorem sideSquare (s : Side.Side) (k : Nat) (hk : 1 ≤ k) :
    SideFibers.halfCount s k * SideFibers.halfCount s k ≤ SideFibers.fullTwice s k := by
  let hs := Side.circles s (Side.half k)
  let fs := Side.circles s (Side.full k)
  let w : Fin hs.length → Side.Word s := hs.get
  let A := alphabet s
  have hen := Side.Enum.bridge.1 s k hk (Side.half k) (Or.inl rfl)
  have fen := Side.Enum.bridge.1 s k hk (Side.full k) (Or.inr rfl)
  have member (i : Fin hs.length) : w i ∈ hs := List.get_mem _ _
  have spec (i : Fin hs.length) := (hen.2.1 _).1 (member i)
  have half (i : Fin hs.length) : Half A k (w i) :=
    (half_iff_comp s k _).2 (spec i).2.1
  have distinct (i j : Fin hs.length) (h : orbit (w i) = orbit (w j)) : i = j := by
    apply get_injective hs (halfEnumeration s k hk).1 i j
    have e := (orbit_eq_iff_repr s _ _ (spec i).1 (spec j).1).1 h
    simpa only [(spec i).2.2, (spec j).2.2] using e
  let ambient := fs.map orbit
  have cover (p : PairCode hs.length) : Integration.canonicalJoin A k w p ∈ ambient := by
    let x := Min.rep A k (w p.val.1)
    let y := Min.rep A k (w p.val.2)
    have hx : Half A k x := (Min.rep_spec A k _ hk (half p.val.1)).2.1
    have hy : Half A k y := (Min.rep_spec A k _ hk (half p.val.2)).2.1
    have pos := Recover.half_pos hx
    have ne : x ++ y ≠ [] := List.length_pos_iff.mp (by simp only [List.length_append]; omega)
    have comp : Side.comp s (x ++ y) = Side.full k := by
      rw [comp_append, (half_iff_comp s k _).1 hx, (half_iff_comp s k _).1 hy]
      rfl
    obtain ⟨z, hz, hread, _⟩ := fen.2.2.1 (x ++ y) ne comp
    have nz := ((fen.2.1 z).1 hz).1
    have same := (Side.Enum.mem_reads_iff_repr nz).1 hread
    exact List.mem_map.mpr ⟨z, hz, ((orbit_eq_iff_repr s _ _ ne nz).2 same).symm⟩
  have lower := Integration.sideMass2_lower w hk half distinct ambient twiceMass cover (fun _ => rfl)
  change hs.length * hs.length ≤ ((fs.map orbit).map twiceMass).sum at lower
  rw [List.map_map] at lower
  have weights (x : Side.Word s) (hx : x ∈ fs) :
      (twiceMass ∘ orbit) x = 2 / Side.stab x :=
    mass_orbit s x ((fen.2.1 x).1 hx).1
  rw [List.map_congr_left weights] at lower
  exact lower

end R108.Maximum
