import CardsP

namespace CardsP

/-- Literal list-of-bits specification, with lengths measured from the left. -/
def BinaryAdmissible (k : Nat) (C : List (List Bool)) : Prop :=
  C.Nodup ∧ (∀ w ∈ C, w.length = width k ∧ w.count true = 4) ∧
    ∀ u ∈ C, ∀ v ∈ C, ∀ l, 0 < l → l < width k → u.take l ≠ v.drop (width k-l)

def BinaryP : Prop := ∀ k, 0 < k →
  (∀ C, BinaryAdmissible k C → C.length ≤ value k) ∧
  (∃ C, BinaryAdmissible k C ∧ C.length = value k)

-- Coordinates counted from the head of this argument; callers reverse their bit lists.
private def positions : List Bool → List Nat
  | [] => []
  | b :: bs => (if b then [0] else []) ++ (positions bs).map Nat.succ

private theorem positions_length (bs : List Bool) : (positions bs).length = bs.count true := by
  induction bs with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [positions, List.count_cons, ih, Nat.add_comm]

private theorem positions_mem {bs : List Bool} {i : Nat} :
    i ∈ positions bs ↔ bs[i]? = some true := by
  induction bs generalizing i with
  | nil => simp [positions]
  | cons b bs ih =>
    cases b <;> cases i <;> simp [positions, ih]

private theorem positions_order (bs : List Bool) : (positions bs).Pairwise (· < ·) := by
  induction bs with
  | nil => simp [positions]
  | cons b bs ih =>
    have step : ((positions bs).map Nat.succ).Pairwise (· < ·) :=
      List.pairwise_map.mpr (ih.imp (fun h => by omega))
    cases b <;> simp [positions, step]

private theorem ordered_ext {xs ys : List Nat} (X : xs.Pairwise (· < ·))
    (Y : ys.Pairwise (· < ·)) (same : ∀ i, i ∈ xs ↔ i ∈ ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons b bs => have := (same b).mpr (by simp); simp at this
  | cons a as ih =>
    cases ys with
    | nil => have := (same a).mp (by simp); simp at this
    | cons b bs =>
      obtain ⟨ha,ordA⟩ := List.pairwise_cons.mp X
      obtain ⟨hb,ordB⟩ := List.pairwise_cons.mp Y
      have ab := (same a).mp (by simp)
      have ba := (same b).mpr (by simp)
      simp only [List.mem_cons] at ab ba
      have e : a=b := by
        rcases ab with e|h
        · exact e
        · rcases ba with e|h'
          · exact e.symm
          · have := hb _ h
            have := ha _ h'
            omega
      subst b
      congr 1
      apply ih ordA ordB
      intro i
      have h := same i
      simp only [List.mem_cons] at h
      by_cases eq : i=a
      · subst i
        exact ⟨fun t => False.elim (Nat.lt_irrefl a (ha _ t)), fun t => False.elim (Nat.lt_irrefl a (hb _ t))⟩
      · simpa [eq] using h

private def coords (w : Word) := [w.a,w.b,w.c,w.d]
private def parse (bs : List Bool) := match positions bs.reverse with
  | [a,b,c,d] => Word.mk a b c d
  | _ => Word.mk 0 0 0 0

private theorem length_four {α : Type} {xs : List α} (h : xs.length = 4) :
    ∃ a b c d, xs = [a,b,c,d] := by
  rcases xs with _|⟨a,xs⟩ <;> try simp at h
  rcases xs with _|⟨b,xs⟩ <;> try simp at h
  rcases xs with _|⟨c,xs⟩ <;> try simp at h
  rcases xs with _|⟨d,xs⟩ <;> try simp at h
  exact ⟨a,b,c,d, by simp_all⟩

private theorem parse_spec {n bs} (len : bs.length=n) (wt : bs.count true=4) :
    valid n (parse bs) ∧ positions bs.reverse = coords (parse bs) := by
  have four : (positions bs.reverse).length = 4 := by simpa [positions_length] using wt
  obtain ⟨a,b,c,d,e⟩ := length_four four
  have ord := positions_order bs.reverse
  have hd : d ∈ positions bs.reverse := by rw [e]; simp
  have inBounds := List.getElem?_eq_some_iff.mp (positions_mem.mp hd)
  obtain ⟨hlt,_⟩ := inBounds
  simp only [List.length_reverse] at hlt
  rw [e] at ord
  simp [parse, e, coords, valid, List.pairwise_cons] at *
  omega

private instance (w : Word) (i : Nat) : Decidable (bit w i) := by unfold bit; infer_instance

private def render (n : Nat) (w : Word) :=
  ((List.range n).map fun i => decide (bit w i)).reverse

private theorem render_length (n w) : (render n w).length = n := by simp [render]

private theorem render_at {n w i} (h : i<n) :
    (render n w).reverse[i]? = some (decide (bit w i)) := by
  simp [render, List.getElem?_map, List.getElem?_range h]

private theorem render_coords {n w} (v : valid n w) :
    positions (render n w).reverse = coords w := by
  apply ordered_ext (positions_order _)
  · simp [coords, List.pairwise_cons, valid] at *
    omega
  · intro i
    rw [positions_mem]
    by_cases hi : i < n
    · rw [render_at hi]
      simp [coords, bit]
    · rw [List.getElem?_eq_none (by simpa [render_length] using Nat.le_of_not_gt hi)]
      simp [coords, valid] at *
      omega

private theorem render_weight {n w} (v : valid n w) : (render n w).count true = 4 := by
  have h := congrArg List.length (render_coords v)
  simpa [positions_length, coords] using h

private theorem parse_render {n w} (v : valid n w) : parse (render n w) = w := by
  simp [parse, render_coords v, coords]

private theorem parse_at {bs n i} (len : List.length bs = n) (wt : bs.count true = 4) :
    bs.reverse[i]? = some true ↔ bit (parse bs) i := by
  rw [← positions_mem, (parse_spec len wt).2]
  simp [coords,bit]

private theorem render_parse {n bs} (len : bs.length=n) (wt : bs.count true=4) :
    render n (parse bs) = bs := by
  apply List.reverse_inj.mp
  apply List.ext_getElem?
  intro i
  by_cases hi : i<n
  · rw [render_at hi]
    have atBit := parse_at (i := i) len wt
    have bound : i < bs.reverse.length := by simpa [len] using hi
    rw [List.getElem?_eq_getElem bound] at atBit ⊢
    cases h : bs.reverse[i] <;> simp_all
  · rw [List.getElem?_eq_none (by simpa [render_length] using Nat.le_of_not_gt hi),
      List.getElem?_eq_none (by simpa [len] using Nat.le_of_not_gt hi)]

private theorem segment_eq {n l : Nat} {u v : Word} (hl : l ≤ n) :
    (render n u).take l = (render n v).drop (n-l) ↔ overlap n u v l := by
  rw [← List.reverse_inj, List.reverse_take, List.reverse_drop, render_length, render_length,
    show n-(n-l)=l by omega]
  constructor
  · intro e i hi
    have h := congrArg (fun xs : List Bool => xs[i]?) e
    simpa [List.getElem?_take, List.getElem?_drop, hi,
      render_at (show n-l+i < n by omega), render_at (show i<n by omega)] using h
  · intro h
    apply List.ext_getElem?
    intro i
    by_cases hi : i<l
    · simp [List.getElem?_take, List.getElem?_drop, hi,
        render_at (show n-l+i<n by omega), render_at (show i<n by omega), h i hi]
    · rw [List.getElem?_eq_none (by simp [render_length]; omega),
          List.getElem?_eq_none (by simp [render_length]; omega)]

private theorem parsed_code {k C} (H : BinaryAdmissible k C) :
    admissible k (C.map parse) := by
  refine ⟨?_,?_,?_⟩
  · apply List.pairwise_map.mpr
    apply H.1.imp_of_mem
    intro u v hu hv ne eq
    obtain ⟨lu,wu⟩ := H.2.1 u hu
    obtain ⟨lv,wv⟩ := H.2.1 v hv
    exact ne (by simpa only [render_parse lu wu, render_parse lv wv]
      using congrArg (render (width k)) eq)
  · intro u hu
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
    obtain ⟨len,wt⟩ := H.2.1 v hv
    exact (parse_spec len wt).1
  · intro u hu v hv l hl hn hit
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hu
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hv
    obtain ⟨ls,ws⟩ := H.2.1 s hs
    obtain ⟨lt,wt⟩ := H.2.1 t ht
    have eq := (segment_eq (Nat.le_of_lt hn)).mpr hit
    exact H.2.2 s hs t ht l hl hn (by simpa only [render_parse ls ws, render_parse lt wt] using eq)

private theorem rendered_code {k C} (H : admissible k C) :
    BinaryAdmissible k (C.map (render (width k))) := by
  refine ⟨?_,?_,?_⟩
  · apply List.pairwise_map.mpr
    apply H.1.imp_of_mem
    intro u v hu hv ne e
    exact ne (by simpa only [parse_render (H.2.1 u hu), parse_render (H.2.1 v hv)]
      using congrArg parse e)
  · intro u hu
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
    exact ⟨render_length _ _, render_weight (H.2.1 v hv)⟩
  · intro u hu v hv l hl hn eq
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hu
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hv
    exact H.2.2 s hs t ht l hl hn ((segment_eq (Nat.le_of_lt hn)).mp eq)

def binaryConstruction (k : Nat) := (construction k).map (render (width k))

theorem binary_exact : BinaryP := by
  intro k hk
  obtain ⟨bound, _⟩ := exact_value k hk
  constructor
  · intro C H
    simpa using bound _ (parsed_code H)
  · refine ⟨binaryConstruction k, rendered_code (construction_admissible k), ?_⟩
    simp only [binaryConstruction, List.length_map, construction_length]

#check (binary_exact : ∀ k, 0 < k →
  (∀ C, BinaryAdmissible k C → C.length ≤ value k) ∧
  (∃ C, BinaryAdmissible k C ∧ C.length = value k))
#print axioms binary_exact

end CardsP
