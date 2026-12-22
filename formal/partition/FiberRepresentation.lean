import SideFiberSpec

namespace R108.SideFibers

theorem degree_size (w : Terminal.Word) : Side.size (degree w) = w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b <;> simp [Side.size, degree, List.count_cons] at * <;> omega

section
variable {n : Nat} {layer : Terminal.Layer}
variable (hlen : ∀ d w, w ∈ layer d → 1 ≤ d ∧ d < n ∧ w.length = d)
variable (hnd : ∀ d, (layer d).Nodup)

include hlen

/-- A spelling belongs to the concatenation precisely when its own layer contains it. -/
theorem mem_layerWords_iff {w : Terminal.Word} :
    w ∈ layerWords n layer ↔ w ∈ layer w.length := by
  constructor
  · intro h
    obtain ⟨d, _, hd⟩ := List.mem_flatMap.mp h
    simpa only [(hlen d w hd).2.2] using hd
  · intro h
    have bounds := hlen w.length w h
    apply List.mem_flatMap.mpr
    refine ⟨w.length, ?_, h⟩
    simp only [List.mem_range'_1]
    omega

theorem get_length_bounds (i : Fin (layerWords n layer).length) :
    0 < ((layerWords n layer).get i).length ∧ ((layerWords n layer).get i).length < n := by
  have h := (mem_layerWords_iff hlen).mp (List.get_mem _ i)
  exact ⟨(hlen _ _ h).1, (hlen _ _ h).2.1⟩

include hnd

/-- Distinct layers cannot share a spelling, since their indices are actual lengths. -/
theorem layerWords_nodup : (layerWords n layer).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro d _
    exact hnd d
  · have ds : (List.range' 1 (n - 1)).Nodup := List.nodup_range'
    apply ds.imp_of_mem
    intro d e _ _ hne w hw v hv heq
    subst v
    exact hne ((hlen d w hw).2.2.symm.trans (hlen e w hv).2.2)

theorem decode_eq_iff {i j : Fin (layerWords n layer).length} :
    (layerWords n layer).get i = (layerWords n layer).get j ↔ i = j := by
  constructor
  · intro h
    apply Fin.ext
    apply List.getElem?_inj i.isLt (layerWords_nodup hlen hnd)
    rw [List.getElem?_eq_getElem i.isLt, List.getElem?_eq_getElem j.isLt]
    exact congrArg some h
  · rintro rfl
    rfl

/-- Every supplied word has exactly one position, regardless of its degree. -/
theorem member_unique_id {d : Nat} {w : Terminal.Word} (h : w ∈ layer d) :
    ∃ i : Fin (layerWords n layer).length, (layerWords n layer).get i = w ∧
      ∀ j : Fin (layerWords n layer).length, (layerWords n layer).get j = w → j = i := by
  have hm : w ∈ layerWords n layer := (mem_layerWords_iff hlen).mpr (by
    simpa only [(hlen d w h).2.2] using h)
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hm
  exact ⟨i, hi, fun _ hj => (decode_eq_iff hlen hnd).mp (hj.trans hi.symm)⟩

end

/-- Counting the projected degrees retains every occurrence of every word. -/
theorem count_map_degree_eq_fiber (ws : List Terminal.Word) (z o : Nat) :
    (ws.map degree).count (z, o) = Terminal.fiber ws z o := by
  rw [List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
  rfl

private theorem count_degrees_flatMap (layer : Terminal.Layer) (ds : List Nat)
    (hds : ds.Nodup) (z o : Nat)
    (hoff : ∀ d, d ≠ z + o → ((layer d).map degree).count (z, o) = 0) :
    ((ds.flatMap layer).map degree).count (z, o) =
      if z + o ∈ ds then ((layer (z + o)).map degree).count (z, o) else 0 := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    obtain ⟨hnot, htail⟩ := List.nodup_cons.mp hds
    rw [List.flatMap_cons, List.map_append, List.count_append, ih htail]
    by_cases hd : d = z + o
    · subst d
      simp [hnot]
    · simp [Ne.symm hd, hoff d hd]

/-- At both ends of the range, the length condition forces the entire layer to be empty. -/
theorem layer_eq_nil_outside {n : Nat} {layer : Terminal.Layer}
    (hlen : ∀ d w, w ∈ layer d → 1 ≤ d ∧ d < n ∧ w.length = d)
    (d : Nat) (hout : d = 0 ∨ n ≤ d) : layer d = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro w hw
  obtain ⟨hpos, hlt, _⟩ := hlen d w hw
  omega

/-- Only the block at the actual character length contributes to this degree. -/
theorem count_layerWords_degree (n : Nat) (layer : Terminal.Layer)
    (hlen : ∀ d w, w ∈ layer d → 1 ≤ d ∧ d < n ∧ w.length = d) (z o : Nat) :
    ((layerWords n layer).map degree).count (z, o) = Terminal.fiber (layer (z + o)) z o := by
  have hoff (d : Nat) (hd : d ≠ z + o) : ((layer d).map degree).count (z, o) = 0 := by
    apply List.count_eq_zero.mpr
    intro h
    obtain ⟨w, hw, he⟩ := List.mem_map.mp h
    apply hd
    calc
      d = w.length := (hlen d w hw).2.2.symm
      _ = Side.size (degree w) := (degree_size w).symm
      _ = z + o := congrArg Side.size he
  rw [layerWords, count_degrees_flatMap layer _ List.nodup_range' z o hoff]
  by_cases hr : z + o ∈ List.range' 1 (n - 1)
  · simpa [hr] using count_map_degree_eq_fiber (layer (z + o)) z o
  · have hout : z + o = 0 ∨ n ≤ z + o := by
      simp only [List.mem_range'_1] at hr
      omega
    simp [hr, layer_eq_nil_outside hlen _ hout, Terminal.fiber]

/-- Read the layer entries in their supplied order. Every position has its own weight. -/
def layerSide (n : Nat) (layer : Terminal.Layer)
    (hlen : ∀ d w, w ∈ layer d → 1 ≤ d ∧ d < n ∧ w.length = d) : Side.Side where
  n := (layerWords n layer).length
  wt i := degree ((layerWords n layer).get i)
  positive i := by
    rw [degree_size]
    exact (get_length_bounds hlen i).1

def leftSide {n : Nat} (p : Terminal.Split n) : Side.Side := layerSide n p.l p.lenL

def rightSide {n : Nat} (p : Terminal.Split n) : Side.Side := layerSide n p.r p.lenR

def leftDecode {n : Nat} (p : Terminal.Split n) (i : Fin (leftSide p).n) : Terminal.Word :=
  (layerWords n p.l).get i

def rightDecode {n : Nat} (p : Terminal.Split n) (i : Fin (rightSide p).n) : Terminal.Word :=
  (layerWords n p.r).get i

/-- Enumerating the positions recovers the entire degree list, in order and with repeats. -/
theorem atomPoly_layerSide (n : Nat) (layer : Terminal.Layer)
    (hlen : ∀ d w, w ∈ layer d → 1 ≤ d ∧ d < n ∧ w.length = d) :
    Side.atomPoly (layerSide n layer hlen) = (layerWords n layer).map degree := by
  let ws := layerWords n layer
  change (List.finRange ws.length).map (fun i => degree (ws.get i)) = ws.map degree
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

theorem leftMatches {n : Nat} (p : Terminal.Split n) :
    Matches (leftSide p) (Terminal.lhs p) := by
  intro z o
  change (Side.atomPoly (layerSide n p.l p.lenL)).count (z, o) = Terminal.fiber (p.l (z+o)) z o
  rw [atomPoly_layerSide]
  exact count_layerWords_degree n p.l p.lenL z o

theorem rightMatches {n : Nat} (p : Terminal.Split n) :
    Matches (rightSide p) (Terminal.rhs p) := by
  intro z o
  change (Side.atomPoly (layerSide n p.r p.lenR)).count (z, o) = Terminal.fiber (p.r (z+o)) z o
  rw [atomPoly_layerSide]
  exact count_layerWords_degree n p.r p.lenR z o

/-- An empty layer on this side contributes zero for every composition of its length. -/
theorem atomCount_of_empty_layer {n : Nat} {layer : Terminal.Layer}
    (hlen : ∀ d w, w ∈ layer d → 1 ≤ d ∧ d < n ∧ w.length = d) (z o : Nat)
    (hempty : layer (z + o) = []) : (Side.atomPoly (layerSide n layer hlen)).count (z, o) = 0 := by
  rw [atomPoly_layerSide, count_layerWords_degree n layer hlen z o, hempty]
  rfl

theorem atomCount_outside {n : Nat} {layer : Terminal.Layer}
    (hlen : ∀ d w, w ∈ layer d → 1 ≤ d ∧ d < n ∧ w.length = d) (z o : Nat)
    (hout : z + o = 0 ∨ n ≤ z + o) : (Side.atomPoly (layerSide n layer hlen)).count (z, o) = 0 :=
  atomCount_of_empty_layer hlen z o (layer_eq_nil_outside hlen _ hout)

private theorem mem_eraseLoop_subset (w : Terminal.Word) (xs seen : List Terminal.Word) :
    w ∈ List.eraseDups.loop xs seen → w ∈ xs ∨ w ∈ seen := by
  induction xs generalizing seen with
  | nil => simp [List.eraseDups.loop]
  | cons a xs ih =>
    simp only [List.eraseDups.loop, List.mem_cons]
    split
    · intro h
      exact (ih seen h).imp Or.inr id
    · intro h
      rcases ih (a :: seen) h with h | h
      · exact Or.inl (Or.inr h)
      · exact (List.mem_cons.mp h).imp Or.inl id

/-- Every uncolored terminal has the full length of the fixed split. -/
theorem end_word_length {n : Nat} (p : Terminal.Split n) {w : Terminal.Word}
    (hw : w ∈ Terminal.ends p) : w.length = n := by
  have h : w ∈ Terminal.candidates p.l p.r n := by
    simpa using mem_eraseLoop_subset w _ [] hw
  obtain ⟨j, hj, hwj⟩ := List.mem_flatMap.mp h
  obtain ⟨a, ha, hab⟩ := List.mem_flatMap.mp hwj
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hab
  have hj' := List.mem_range.mp hj
  rw [List.length_append, (p.lenL _ a ha).2.2, (p.lenR _ b hb).2.2]
  omega

/-- An uncolored terminal of this very split cannot decode from an ID on either side. -/
theorem end_not_in_sides {n : Nat} (p : Terminal.Split n) {w : Terminal.Word}
    (hw : w ∈ Terminal.ends p) : w ∉ layerWords n p.l ∧ w ∉ layerWords n p.r := by
  have h := end_word_length p hw
  constructor
  · intro hl
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hl
    exact (Nat.ne_of_lt (get_length_bounds p.lenL i).2) h
  · intro hr
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hr
    exact (Nat.ne_of_lt (get_length_bounds p.lenR i).2) h

end R108.SideFibers
