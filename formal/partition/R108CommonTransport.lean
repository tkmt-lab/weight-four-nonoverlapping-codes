import R108CommonAPI

namespace R108.Common

theorem mem_joins {n : Nat} (π : Containing.Partition n) (_hπ : Containing.Legal π) (D : Dict π)
    (s i : Nat) (w : Word) :
    w ∈ Terminal.joins D.l D.r s i ↔
      ∃ a b, π.left i a ∧ π.right (s-i) b ∧ w = a ++ b := by
  unfold Terminal.joins
  constructor
  · intro h
    obtain ⟨a, ha, hab⟩ := List.mem_flatMap.mp h
    obtain ⟨b, hb, eq⟩ := List.mem_map.mp hab
    exact ⟨a, b, (D.memL _ _).mp ha, (D.memR _ _).mp hb, eq.symm⟩
  · rintro ⟨a, b, ha, hb, rfl⟩
    exact List.mem_flatMap.mpr ⟨a, (D.memL _ _).mpr ha,
      List.mem_map.mpr ⟨b, (D.memR _ _).mpr hb, rfl⟩⟩

/-- At a fixed proper cut the concrete factors are the prefix and suffix. -/
theorem mem_joins_cut {n : Nat} (π : Containing.Partition n) (hπ : Containing.Legal π)
    (D : Dict π) (s i : Nat) (_hi : 0 < i) (his : i < s) (w : Word) :
    w ∈ Terminal.joins D.l D.r s i ↔
      π.left i (w.take i) ∧ π.right (s-i) (w.drop i) ∧ w.length = s := by
  rw [mem_joins π hπ D]
  constructor
  · rintro ⟨a, b, ha, hb, rfl⟩
    have la := (hπ.leftRange _ _ ha).1
    have lb := (hπ.rightRange _ _ hb).1
    have takeEq : (a ++ b).take i = a := by simp [← la]
    have dropEq : (a ++ b).drop i = b := by simp [← la]
    rw [takeEq, dropEq, List.length_append]
    exact ⟨ha, hb, by omega⟩
  · rintro ⟨ha, hb, _⟩
    exact ⟨_, _, ha, hb, (List.take_append_drop i w).symm⟩

theorem mem_candidates {n : Nat} (π : Containing.Partition n) (hπ : Containing.Legal π)
    (D : Dict π) (s : Nat) (w : Word) :
    w ∈ Terminal.candidates D.l D.r s ↔ π.candidate s w := by
  unfold Terminal.candidates Containing.Partition.candidate
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨j, hj, h⟩
    have := List.mem_range.mp hj
    exact ⟨j+1, by omega, by omega, (mem_joins π hπ D s (j+1) w).mp h⟩
  · rintro ⟨i, hi, his, h⟩
    refine ⟨i-1, List.mem_range.mpr (by omega), ?_⟩
    have eq : i-1+1 = i := by omega
    rw [eq]
    exact (mem_joins π hπ D s i w).mpr h

theorem singleton_of_mem_iff (xs : List Word) (a : Word) (hn : xs.Nodup)
    (hm : ∀ w, w ∈ xs ↔ w = a) : xs = [a] := by
  cases xs with
  | nil => exact False.elim (by simpa using (hm a).mpr rfl)
  | cons x tail =>
    have hx : x = a := (hm x).mp (by simp)
    subst x
    cases tail with
    | nil => rfl
    | cons y ys =>
      have hy : y = a := (hm y).mp (by simp)
      subst y
      exact False.elim ((List.nodup_cons.mp hn).1 (by simp))

def toSplit {n : Nat} (π : Containing.Partition n) (hπ : Containing.Legal π)
    (D : Dict π) : Terminal.Split n where
  l := D.l
  r := D.r
  lenL s w hw := by
    obtain ⟨hlen, hpos, hlt⟩ := hπ.leftRange s w ((D.memL s w).mp hw)
    exact ⟨hpos, hlt, hlen⟩
  lenR s w hw := by
    obtain ⟨hlen, hpos, hlt⟩ := hπ.rightRange s w ((D.memR s w).mp hw)
    exact ⟨hpos, hlt, hlen⟩
  nodupL := D.nodupL
  nodupR := D.nodupR
  disjoint s w hl hr := hπ.disjoint s w ((D.memL s w).mp hl) ((D.memR s w).mp hr)
  firstLayer := by
    have hl := singleton_of_mem_iff (D.l 1) [π.bit] (D.nodupL 1)
      (fun w => (D.memL 1 w).trans (hπ.leftOne w))
    have hr := singleton_of_mem_iff (D.r 1) [!π.bit] (D.nodupR 1)
      (fun w => (D.memR 1 w).trans (hπ.rightOne w))
    cases hb : π.bit with
    | false => exact Or.inl (by simpa [hb] using And.intro hl hr)
    | true => exact Or.inr (by simpa [hb] using And.intro hl hr)
  cover s hs hlt w := by
    rw [D.memL, D.memR, mem_candidates π hπ D s w]
    exact hπ.cover s hs hlt w

theorem toSplit_l {n : Nat} (π : Containing.Partition n) (hπ : Containing.Legal π)
    (D : Dict π) : (toSplit π hπ D).l = D.l := rfl

theorem toSplit_r {n : Nat} (π : Containing.Partition n) (hπ : Containing.Legal π)
    (D : Dict π) : (toSplit π hπ D).r = D.r := rfl

theorem mem_eraseDups_loop (w : Word) (xs acc : List Word) :
    w ∈ List.eraseDups.loop xs acc ↔ w ∈ xs ∨ w ∈ acc := by
  induction xs generalizing acc with
  | nil => simp [List.eraseDups.loop]
  | cons a xs ih =>
    cases he : acc.elem a with
    | false =>
      simp only [List.eraseDups.loop, he, ih, List.mem_cons]
      simp only [or_assoc, or_left_comm, or_comm]
    | true =>
      have ha : a ∈ acc := by simpa using he
      simp only [List.eraseDups.loop, he, ih, List.mem_cons]
      constructor
      · exact fun h => h.imp_left Or.inr
      · rintro ((rfl | hx) | hacc)
        · exact Or.inr ha
        · exact Or.inl hx
        · exact Or.inr hacc

theorem mem_eraseDups (w : Word) (xs : List Word) :
    w ∈ xs.eraseDups ↔ w ∈ xs := by
  simpa [List.eraseDups] using mem_eraseDups_loop w xs []

theorem mem_ends_iff {n : Nat} (π : Containing.Partition n) (hπ : Containing.Legal π)
    (D : Dict π) (w : Word) : w ∈ Terminal.ends (toSplit π hπ D) ↔ π.terminal w :=
  (mem_eraseDups w (Terminal.candidates D.l D.r n)).trans (mem_candidates π hπ D n w)

theorem containingWith (F : Factory) (k : Nat) (hk : 1 ≤ k) (C : R108.Family)
    (hw : ∀ w, C w → R108.Layer (4*k+2) 4 w) (ho : R108.NonOverlap (4*k+2) C) :
    ∃ p : Terminal.Split (4*k+2), ∀ w, C w →
      w ∈ Terminal.ends p ∧ R108.Layer (4*k+2) 4 w := by
  obtain ⟨π, hπ, hall⟩ := Containing.containing_partition k hk C hw ho
  let D := F π hπ
  let p := toSplit π hπ D
  refine ⟨p, ?_⟩
  intro w hwC
  obtain ⟨ht, hl⟩ := hall w hwC
  exact ⟨(mem_ends_iff π hπ D w).mpr ht, hl⟩
#check @mem_joins
#print axioms mem_joins
#check @mem_joins_cut
#print axioms mem_joins_cut
#check @mem_candidates
#print axioms mem_candidates
#check @singleton_of_mem_iff
#print axioms singleton_of_mem_iff
#check @toSplit
#print axioms toSplit
#check @toSplit_l
#print axioms toSplit_l
#check @toSplit_r
#print axioms toSplit_r
#check @mem_eraseDups_loop
#print axioms mem_eraseDups_loop
#check @mem_eraseDups
#print axioms mem_eraseDups
#check @mem_ends_iff
#print axioms mem_ends_iff
#check @containingWith
#print axioms containingWith

end R108.Common
