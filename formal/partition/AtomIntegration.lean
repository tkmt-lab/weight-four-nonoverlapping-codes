import AtomMin
import AtomRecover
import AtomCount
import Std.Internal.Rat

namespace R108.AtomPairs.Integration

variable {α : Type} {h k : Nat} {A : Alphabet α}

/-- Joining from the two minimum boundaries gives a circle on concrete atoms. -/
def canonicalJoin (A : Alphabet α) (k : Nat) (w : Fin h → Word α) : PairCode h → Circle α :=
  joinImage (fun i => Min.rep A k (w i))

theorem canonicalJoin_read {w u : Fin h → Word α} (hk : 1 ≤ k)
    (half : ∀ i, Half A k (w i)) (read : ∀ i, orbit (w i) (u i)) :
    canonicalJoin A k u = canonicalJoin A k w := by
  have reps := funext (fun i => Min.rep_rotate A k (w i) (u i) hk (half i) (read i))
  exact congrArg joinImage reps

private theorem read_trans {x y z : Word α} (xy : orbit x y) (yz : orbit y z) :
    orbit x z := by
  obtain ⟨i, rfl⟩ := xy
  obtain ⟨j, rfl⟩ := yz
  have hj : j.val < x.length := by simpa only [Recover.length_rot] using j.isLt
  have hn : 0 < x.length := Nat.zero_lt_of_lt i.isLt
  exact ⟨⟨_, Nat.mod_lt _ hn⟩, (Recover.rot_rot i.isLt hj).symm⟩

private theorem read_reverse {x y : Word α} (read : orbit x y) : orbit y x := by
  obtain ⟨i, rfl⟩ := read
  by_cases hz : i.val = 0
  · simp only [hz, rot, List.drop_zero, List.take_zero, List.append_nil]
    exact ⟨i, by simp [rot, hz]⟩
  · have hi := i.isLt
    refine ⟨⟨x.length - i.val, ?_⟩, ?_⟩
    · rw [Recover.length_rot]
      omega
    · change rot (x.drop i.val ++ x.take i.val) (x.length - i.val) = x
      rw [← List.length_drop, Recover.rot_seam, List.take_append_drop]

private theorem orbit_eq_of_read {x y : Word α} (read : orbit x y) : orbit x = orbit y := by
  funext z
  exact propext ⟨read_trans (read_reverse read), read_trans read⟩

private theorem rep_injective {w : Fin h → Word α} (hk : 1 ≤ k)
    (half : ∀ i, Half A k (w i)) (distinct : ∀ i j, orbit (w i) = orbit (w j) → i = j)
    {i j : Fin h} (he : Min.rep A k (w i) = Min.rep A k (w j)) : i = j := by
  apply distinct
  calc
    orbit (w i) = orbit (Min.rep A k (w i)) := orbit_eq_of_read (Min.rep_spec A k _ hk (half i)).1
    _ = orbit (Min.rep A k (w j)) := congrArg orbit he
    _ = orbit (w j) := (orbit_eq_of_read (Min.rep_spec A k _ hk (half j)).1).symm

theorem canonicalJoin_injective {w : Fin h → Word α} (hk : 1 ≤ k)
    (half : ∀ i, Half A k (w i)) (distinct : ∀ i j, orbit (w i) = orbit (w j) → i = j)
    (p q : PairCode h) (eqImage : canonicalJoin A k w p = canonicalJoin A k w q) :
    p = q := by
  obtain ⟨⟨i, j⟩, hij⟩ := p
  obtain ⟨⟨u, v⟩, huv⟩ := q
  have spec := fun t => (Min.rep_spec A k _ hk (half t)).2
  rcases Recover.recoverPair hk (spec i).1 (spec i).2 (spec j).1 (spec j).2
      (spec u).1 (spec u).2 (spec v).1 (spec v).2 eqImage with ⟨e₁,e₂⟩ | ⟨e₁,e₂⟩
  · exact Subtype.ext (Prod.ext (rep_injective hk half distinct e₁)
                              (rep_injective hk half distinct e₂))
  · have hiv := rep_injective hk half distinct e₁
    have hju := rep_injective hk half distinct e₂
    subst v
    subst u
    have e : i = j := Fin.ext (Nat.le_antisymm hij huv)
    cases e
    rfl

/-- Twice the sum over distinct image circles. Only half-composition and
    distinctness of the input orbits are required of the family. -/
theorem imageMass2_eq [DecidableEq α] (w : Fin h → Word α) (hk : 1 ≤ k)
    (half : ∀ i, Half A k (w i)) (distinct : ∀ i j, orbit (w i) = orbit (w j) → i = j) :
    Count.imageMass2 h (canonicalJoin A k w) twiceMass = h * h := by
  apply Count.imageMass2_eq _ _ _ (canonicalJoin_injective hk half distinct)
  intro p
  obtain ⟨⟨i, j⟩, _⟩ := p
  have spec := fun t => (Min.rep_spec A k _ hk (half t)).2
  have mass := Recover.mass hk (spec i).1 (spec i).2 (spec j).1 (spec j).2
  by_cases eq : i = j
  · subst j
    simpa [canonicalJoin, joinImage] using mass
  · have ne : Min.rep A k (w i) ≠ Min.rep A k (w j) :=
      fun e => eq (rep_injective hk half distinct e)
    simpa [canonicalJoin, joinImage, ne, eq] using mass

/-- Convert twice the image mass to the original coefficient unit. Division
    takes place in the rationals, even when the number of circles is odd. -/
theorem imageCoefficient_eq [DecidableEq α] (w : Fin h → Word α) (hk : 1 ≤ k)
    (half : ∀ i, Half A k (w i)) (distinct : ∀ i j, orbit (w i) = orbit (w j) → i = j) :
    (Int.ofNat (Count.imageMass2 h (canonicalJoin A k w) twiceMass) : Std.Internal.Rat) / 2 =
    (Int.ofNat (h * h) : Std.Internal.Rat) / 2 := by
  rw [imageMass2_eq w hk half distinct]

private theorem sum_le_of_subset {β : Type} (wt : β → Nat) (xs ys : List β)
    (nd : xs.Nodup) (sub : xs ⊆ ys) : (xs.map wt).sum ≤ (ys.map wt).sum := by
  classical
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp nd
    have present : a ∈ ys := sub List.mem_cons_self
    have tail : xs ⊆ ys.erase a := by
      intro b hb
      have ne : b ≠ a := fun e => ha (e ▸ hb)
      apply (List.mem_erase_of_ne ne).2
      exact sub (List.mem_cons_of_mem _ hb)
    have split : (ys.map wt).sum = wt a + ((ys.erase a).map wt).sum :=
      ((List.perm_cons_erase present).map wt).foldr_eq' (f := Nat.add)
        (fun x _ y _ z => Nat.add_left_comm y x z) 0
    rw [split]
    exact Nat.add_le_add_left (ih _ ht tail) _

/-- A finite list containing the image has at least its doubled mass.
    The ambient weight may take any natural value outside the image. -/
theorem sideMass2_lower [DecidableEq α] (w : Fin h → Word α) (hk : 1 ≤ k)
    (half : ∀ i, Half A k (w i)) (distinct : ∀ i j, orbit (w i) = orbit (w j) → i = j)
    (side : List (Circle α)) (mass₂ : Circle α → Nat)
    (covered : ∀ p, canonicalJoin A k w p ∈ side)
    (onImage : ∀ p, mass₂ (canonicalJoin A k w p) = twiceMass (canonicalJoin A k w p)) :
    h * h ≤ (side.map mass₂).sum := by
  let g := canonicalJoin A k w
  have weights : ∀ c ∈ Count.imageList h g, twiceMass c = mass₂ c := by
    intro c hc
    obtain ⟨p, rfl⟩ := (Count.mem_imageList g c).1 hc
    exact (onImage p).symm
  rw [← imageMass2_eq w hk half distinct]
  change ((Count.imageList h g).map twiceMass).sum ≤ _
  rw [List.map_congr_left weights]
  apply sum_le_of_subset _ _ _ (Count.nodup_imageList h g)
  intro c hc
  obtain ⟨p, rfl⟩ := (Count.mem_imageList g c).1 hc
  exact covered p

end R108.AtomPairs.Integration

namespace R108.AtomPairs.Integration.SameComposition

-- IDs 0 and 1 name the concrete atoms 00011 and 00101.
private def A : Alphabet (Fin 2) where
  zeros _ := 3
  ones _ := 2
  positive _ := by decide
private def w (i : Fin 2) : Word (Fin 2) := [i]
example : Count.imageMass2 2 (Integration.canonicalJoin A 2 w) twiceMass = 4 := by
  apply Integration.imageMass2_eq
  · decide
  · intro i
    exact ⟨rfl, rfl⟩
  · intro i j he
    have hi : orbit (w i) [i] := ⟨⟨0, Nat.zero_lt_succ _⟩, rfl⟩
    rw [he] at hi
    obtain ⟨p, hp⟩ := hi
    have bound : p.val < 1 := p.isLt
    have zero : p.val = 0 := by omega
    simpa [zero, rot, w] using hp.symm
end R108.AtomPairs.Integration.SameComposition
