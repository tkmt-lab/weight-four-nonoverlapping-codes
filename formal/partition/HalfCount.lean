import Gate

namespace R108.HalfCount

/-- Half word with its first one at the zero-based position `j`. -/
private def candidate (k j : Nat) : Word :=
  List.replicate j false ++ [true] ++ List.replicate (2 * k - 1 - j) false ++ [true]

/-- Enumerate in increasing order of the first one, from `k` through `2*k-1`. -/
def words (k : Nat) : List Word :=
  (List.range' k k).map (candidate k)

private theorem recover (k j : Nat) : (candidate k j).idxOf true = j := by
  simp [candidate, List.append_assoc, List.idxOf_append]

/-- Each position determines a different word. -/
theorem words_nodup (k : Nat) : (words k).Nodup := by
  apply List.Pairwise.map (R := (· ≠ ·)) (candidate k) _ (List.nodup_range' 1)
  intro a b hab he
  exact hab (by simpa only [recover] using congrArg (List.idxOf true) he)

/-- Number of entries in the enumeration. -/
theorem words_length (k : Nat) : (words k).length = k := by
  simp [words]

private theorem zero_shape {p : Word} (hp : weight p = 0) :
    p = List.replicate p.length false := by
  induction p with
  | nil => rfl
  | cons b p ih =>
    cases b with
    | false =>
      have ht : weight p = 0 := by simpa [weight, List.count_cons] using hp
      simp only [List.length_cons, List.replicate_succ, List.cons.injEq, true_and]
      exact ih ht
    | true => simp [weight, List.count_cons] at hp

private theorem one_shape {p : Word} (hp : weight p = 1) :
    ∃ j m : Nat, p = List.replicate j false ++ [true] ++ List.replicate m false := by
  induction p with
  | nil => simp [weight] at hp
  | cons b p ih =>
    cases b with
    | false =>
      have ht : weight p = 1 := by simpa [weight, List.count_cons] using hp
      obtain ⟨j, m, he⟩ := ih ht
      refine ⟨j + 1, m, ?_⟩
      simpa [List.replicate_succ] using congrArg (List.cons false) he
    | true =>
      have ht : weight p = 0 := by simpa [weight, List.count_cons] using hp
      exact ⟨0, p.length, by simpa using congrArg (List.cons true) (zero_shape ht)⟩

private theorem strict_left {k : Nat} {p s : Word} (hs : Strict k (p ++ s))
    (hp : 0 < p.length) (hr : 0 < s.length) : 0 < height k p := by
  have lt : p.length < (p ++ s).length := by simp [hr]
  have pos : 0 < height k ((p ++ s).take p.length) := hs ⟨p.length, lt⟩ hp
  simpa only [List.take_left] using pos

private theorem toShape {k : Nat} {w : Word} (hk : 1 ≤ k) (hw : HalfStrict k w) :
    ∃ j, k ≤ j ∧ j < 2 * k ∧ w = candidate k j := by
  have len := hw.1.1
  rcases List.eq_nil_or_concat w with rfl | ⟨p, b, split⟩
  · simp [half] at len
  · rw [List.concat_eq_append] at split
    subst w
    simp [half] at len
    have before : 0 < height k p := strict_left hw.2 (by omega) (by simp)
    -- Removing a final zero would leave height -4 at a proper cut.
    cases b with
    | false =>
      have returns := half_return hw.1
      have last : height k [false] = 4 := by simp [height, weight]
      rw [height_append, last] at returns
      omega
    | true =>
      have count := hw.1.2
      have wt : weight p = 1 := by
        rw [weight_append] at count
        change weight p + 1 = 2 at count
        omega
      obtain ⟨j, m, rfl⟩ := one_shape wt
      have strict : Strict k ((List.replicate j false ++ [true]) ++
          (List.replicate m false ++ [true])) := by
        simpa only [List.append_assoc] using hw.2
      -- The cut just after the first one has height 4*(j+1) - (4*k+2).
      have pos := strict_left strict (by simp) (by simp)
      simp [height, weight, List.count_replicate, full, half] at pos
      simp at len
      refine ⟨j, by omega, by omega, ?_⟩
      have gap : 2 * k - 1 - j = m := by omega
      simp [candidate, gap]

private theorem zeroRun_weight (n : Nat) : weight (List.replicate n false) = 0 := by
  simp [weight, List.count_replicate]

private theorem fromShape {k j : Nat} (hj : k ≤ j) (hu : j < 2 * k) :
    HalfStrict k (candidate k j) := by
  let a : Word := List.replicate j false ++ [true]
  let b : Word := List.replicate (2 * k - 1 - j) false
  have layout : candidate k j = (a ++ b) ++ [true] := by
    simp only [candidate, a, b, List.append_assoc]
  have len : (candidate k j).length = half k := by
    simp [candidate, half] <;> omega
  have one : weight [true] = 1 := rfl
  refine ⟨⟨len, ?_⟩, ?_⟩
  · simp only [candidate, weight_append, zeroRun_weight, one, Nat.zero_add, Nat.add_zero]
  · intro t ht
    let m := t.val
    change 0 < height k ((candidate k j).take m)
    have hm : 0 < m := ht
    have proper : m < (candidate k j).length := t.isLt
    have takeLen : ((candidate k j).take m).length = m := by
      simp [List.length_take, Nat.min_eq_left (Nat.le_of_lt proper)]
    have beforeLast : m ≤ (a ++ b).length := by
      rw [layout] at proper
      simpa only [List.length_append, List.length_singleton, Nat.lt_succ_iff] using proper
    have cut : (candidate k j).take m = (a ++ b).take m := by
      rw [layout, List.take_append_of_le_length beforeLast]
    -- A proper cut sees zero ones up to length j, and exactly one thereafter.
    by_cases early : m ≤ j
    · have ha : m ≤ a.length := by simp [a] <;> omega
      have hz : m ≤ (List.replicate j false).length := by simpa using early
      have wt : weight ((candidate k j).take m) = 0 := by
        rw [cut, List.take_append_of_le_length ha]
        change weight ((List.replicate j false ++ [true]).take m) = 0
        rw [List.take_append_of_le_length hz]
        simp only [List.take_replicate, zeroRun_weight]
      simp [height, takeLen, wt] <;> omega
    · have ha : a.length ≤ m := by simp [a] <;> omega
      have wt : weight ((candidate k j).take m) = 1 := by
        rw [cut, List.take_append_eq_append_take, List.take_of_length_le ha, weight_append]
        simp only [a, b, weight_append, one, List.take_replicate, zeroRun_weight,
          Nat.zero_add, Nat.add_zero]
      simp [height, takeLen, wt, full, half] <;> omega

/-- Membership is exactly Gate's strict half-word predicate. -/
theorem mem_words_iff (k : Nat) (hk : 1 ≤ k) (w : Word) :
    w ∈ words k ↔ HalfStrict k w := by
  simp only [words, List.mem_map, List.mem_range'_1]
  constructor
  · rintro ⟨j, ⟨lo, hi⟩, rfl⟩
    exact fromShape lo (by omega)
  · intro hw
    obtain ⟨j, lo, hi, rfl⟩ := toShape hk hw
    exact ⟨j, ⟨lo, by omega⟩, rfl⟩

/-- Length of each word in the enumeration. -/
theorem length_of_mem_words {k : Nat} (hk : 1 ≤ k) {w : Word} (hw : w ∈ words k) :
    w.length = half k :=
  ((mem_words_iff k hk w).1 hw).1.1

section Attack

example : words 1 = [[false, true, true]] := rfl

example : words 2 = [[false, false, true, false, true],
                     [false, false, false, true, true]] := rfl

private abbrev tooEarly : Word := [false, true, false, false, true]

example : candidate 2 1 = tooEarly := rfl
example : tooEarly.take 2 = [false, true] := rfl
example : height 2 (tooEarly.take 2) = -2 := rfl

example : ¬ HalfStrict 2 tooEarly := by
  intro h
  have hp := h.2 ⟨2, by decide⟩ (by decide)
  exact (by decide : ¬ 0 < height 2 (tooEarly.take 2)) hp

example : tooEarly ∉ words 2 := by decide

end Attack

end R108.HalfCount
