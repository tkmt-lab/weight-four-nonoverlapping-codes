import Gate

namespace R108.BalanceCount

variable {α : Type u}

/-- The first floor(length / 2) elements, in input order. -/
def left (xs : List α) : List α := xs.take (xs.length / 2)

/-- The remaining elements, including the extra element at odd length. -/
def right (xs : List α) : List α := xs.drop (xs.length / 2)

theorem left_append_right (xs : List α) : left xs ++ right xs = xs :=
  List.take_append_drop _ _

theorem mem_iff (xs : List α) (x : α) : x ∈ xs ↔ x ∈ left xs ∨ x ∈ right xs := by
  rw [← List.mem_append, left_append_right]

theorem nodup_left {xs : List α} (h : xs.Nodup) : (left xs).Nodup :=
  List.Pairwise.take h

theorem nodup_right {xs : List α} (h : xs.Nodup) : (right xs).Nodup :=
  List.Pairwise.drop h

theorem disjoint {xs : List α} (h : xs.Nodup) :
    ∀ x, x ∈ left xs → x ∈ right xs → False := by
  have joined : (left xs ++ right xs).Pairwise (· ≠ ·) := by
    rw [left_append_right]
    exact h
  intro x hl hr
  exact (List.pairwise_append.mp joined).2.2 x hl x hr rfl

theorem separate {xs : List R108.Word} (h : xs.Nodup) :
    R108.Separate (fun w => w ∈ left xs) (fun w => w ∈ right xs) :=
  disjoint h

theorem length_left (xs : List α) : (left xs).length = xs.length / 2 :=
  List.length_take_of_le (Nat.div_le_self _ _)

theorem length_right (xs : List α) : (right xs).length = xs.length - xs.length / 2 :=
  List.length_drop

theorem lengths_balanced (xs : List α) :
    (left xs).length ≤ (right xs).length ∧ (right xs).length ≤ (left xs).length + 1 := by
  rw [length_left, length_right]
  exact ⟨by omega, by omega⟩

theorem product_even (xs : List α) (q : Nat) (h : xs.length = 2 * q) :
    (left xs).length * (right xs).length = q * q := by
  rw [length_left, length_right, h, show 2 * q / 2 = q by omega,
    show 2 * q - q = q by omega]

theorem product_odd (xs : List α) (q : Nat) (h : xs.length = 2 * q + 1) :
    (left xs).length * (right xs).length = q * (q + 1) := by
  rw [length_left, length_right, h, show (2 * q + 1) / 2 = q by omega,
    show 2 * q + 1 - q = q + 1 by omega]

/-- Expand each square before asking omega to handle division by four. -/
theorem length_product (xs : List α) :
    (left xs).length * (right xs).length = xs.length ^ 2 / 4 := by
  let q := xs.length / 2
  have parity : xs.length = 2 * q ∨ xs.length = 2 * q + 1 := by dsimp [q]; omega
  rcases parity with even | odd
  · rw [product_even xs q even, even, Nat.two_mul, Nat.pow_two]
    simp only [Nat.add_mul, Nat.mul_add]
    omega
  · rw [product_odd xs q odd, odd, Nat.two_mul, Nat.pow_two]
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega

section Examples

private def splitAndProduct (xs : List Nat) : List Nat × List Nat × Nat :=
  (left xs, right xs, (left xs).length * (right xs).length)

example : splitAndProduct [] = ([], [], 0) := rfl
example : splitAndProduct [0] = ([], [0], 0) := rfl
example : splitAndProduct [0, 1] = ([0], [1], 1) := rfl
example : splitAndProduct [0, 1, 2] = ([0], [1, 2], 2) := rfl

example : splitAndProduct [0, 0] = ([0], [0], 1) := rfl
example : 0 ∈ left [0, 0] ∧ 0 ∈ right [0, 0] := by decide
example : ¬ (left [0, 0, 1, 2]).Nodup := by decide
example : ¬ (right [0, 1, 2, 2]).Nodup := by decide

end Examples
end R108.BalanceCount
