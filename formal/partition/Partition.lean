import Gate

namespace R108.Containing

/-- A family of layers indexed by actual word length. -/
structure Partition (n : Nat) where
  bit : Bool
  left : Nat → Family
  right : Nat → Family

/-- Membership in the union over proper cut lengths. Multiple witnesses
    for the same concrete word give just one proposition. -/
def Partition.candidate {n} (π : Partition n) (s : Nat) (w : Word) : Prop :=
  ∃ i, 0 < i ∧ i < s ∧ ∃ a c, π.left i a ∧ π.right (s-i) c ∧ w = a ++ c

def Partition.terminal {n} (π : Partition n) : Family := π.candidate n

structure Legal {n : Nat} (π : Partition n) : Prop where
  leftRange : ∀ s w, π.left s w → w.length = s ∧ 0 < s ∧ s < n
  rightRange : ∀ s w, π.right s w → w.length = s ∧ 0 < s ∧ s < n
  leftOne : ∀ w, π.left 1 w ↔ w = [π.bit]
  rightOne : ∀ w, π.right 1 w ↔ w = [!π.bit]
  cover : ∀ s, 2 ≤ s → s < n → ∀ w, (π.left s w ∨ π.right s w) ↔ π.candidate s w
  disjoint : ∀ s w, π.left s w → π.right s w → False

/-- The two singletons are the leaves. The only other formation rules
    join shorter left and right pieces below n and consult the color of
    the *whole concrete word*. Here true denotes the left side. -/
inductive Piece (n : Nat) (b : Bool) (P : Family) : Bool → Word → Prop where
  | leftBit : Piece n b P true [b]
  | rightBit : Piece n b P false [!b]
  | joinLeft {a c} : Piece n b P true a → Piece n b P false c →
      (a ++ c).length < n → P (a ++ c) → Piece n b P true (a ++ c)
  | joinRight {a c} : Piece n b P true a → Piece n b P false c →
      (a ++ c).length < n → ¬ P (a ++ c) → Piece n b P false (a ++ c)

variable {n : Nat} {b side : Bool} {P : Family} {w a c : Word}

theorem piece_pos (h : Piece n b P side w) : 0 < w.length := by
  induction h with
  | leftBit => simp
  | rightBit => simp
  | joinLeft _ _ _ _ ih _ => simp only [List.length_append]; omega
  | joinRight _ _ _ _ ih _ => simp only [List.length_append]; omega

theorem piece_lt (hn : 2 ≤ n) (h : Piece n b P side w) : w.length < n := by
  cases h with
  | leftBit => simpa using hn
  | rightBit => simpa using hn
  | joinLeft _ _ h _ => exact h
  | joinRight _ _ h _ => exact h

theorem piece_single (n : Nat) (b : Bool) (P : Family) (d : Bool) :
    Piece n b P true [d] ∨ Piece n b P false [d] := by
  cases b <;> cases d <;> first | exact Or.inl .leftBit | exact Or.inr .rightBit

theorem left_cases (h : Piece n b P true w) : w = [b] ∨ P w := by
  cases h with
  | leftBit => exact Or.inl rfl
  | joinLeft _ _ _ hp => exact Or.inr hp

theorem right_cases (h : Piece n b P false w) : w = [!b] ∨ ¬ P w := by
  cases h with
  | rightBit => exact Or.inl rfl
  | joinRight _ _ _ hp => exact Or.inr hp

theorem piece_merge (hl : Piece n b P true a) (hr : Piece n b P false c)
    (hlt : (a ++ c).length < n) :
    Piece n b P true (a ++ c) ∨ Piece n b P false (a ++ c) := by
  by_cases h : P (a ++ c)
  · exact Or.inl (.joinLeft hl hr hlt h)
  · exact Or.inr (.joinRight hl hr hlt h)

private theorem join_size (hl : Piece n b P true a) (hr : Piece n b P false c) :
    2 ≤ (a ++ c).length := by
  have := piece_pos hl
  have := piece_pos hr
  simp only [List.length_append]
  omega

private theorem left_one (h : Piece n b P true w) (hs : w.length = 1) : w = [b] := by
  cases h with
  | leftBit => rfl
  | joinLeft hl hr _ _ => have := join_size hl hr; omega

private theorem right_one (h : Piece n b P false w) (hs : w.length = 1) : w = [!b] := by
  cases h with
  | rightBit => rfl
  | joinRight hl hr _ _ => have := join_size hl hr; omega

def canonical (n : Nat) (b : Bool) (P : Family) : Partition n where
  bit := b
  left s w := w.length = s ∧ Piece n b P true w
  right s w := w.length = s ∧ Piece n b P false w

private theorem join_candidate (hl : Piece n b P true a) (hr : Piece n b P false c)
    {s : Nat} (hs : (a ++ c).length = s) : (canonical n b P).candidate s (a ++ c) := by
  have ha := piece_pos hl
  have hc := piece_pos hr
  rw [List.length_append] at hs
  exact ⟨a.length, ha, by omega, a, c, ⟨rfl, hl⟩, ⟨by omega, hr⟩, rfl⟩

private theorem compound_candidate {s : Nat} (h2 : 2 ≤ s) (hs : w.length = s)
    (h : Piece n b P side w) : (canonical n b P).candidate s w := by
  cases h with
  | leftBit => simp at hs; omega
  | rightBit => simp at hs; omega
  | joinLeft hl hr _ _ => exact join_candidate hl hr hs
  | joinRight hl hr _ _ => exact join_candidate hl hr hs

theorem mem_terminal (hl : Piece n b P true a) (hr : Piece n b P false c)
    (hlen : (a ++ c).length = n) : (canonical n b P).terminal (a ++ c) :=
  join_candidate hl hr hlen

theorem canonical_legal (hn : 2 ≤ n) (b : Bool) (P : Family) :
    Legal (canonical n b P) := by
  constructor
  · rintro s w ⟨rfl, h⟩
    exact ⟨rfl, piece_pos h, piece_lt hn h⟩
  · rintro s w ⟨rfl, h⟩
    exact ⟨rfl, piece_pos h, piece_lt hn h⟩
  · intro w
    constructor
    · rintro ⟨hs, h⟩
      exact left_one h hs
    · rintro rfl
      exact ⟨rfl, .leftBit⟩
  · intro w
    constructor
    · rintro ⟨hs, h⟩
      exact right_one h hs
    · rintro rfl
      exact ⟨rfl, .rightBit⟩
  · intro s h2 hlt w
    constructor
    · rintro (⟨hs, h⟩ | ⟨hs, h⟩) <;> exact compound_candidate h2 hs h
    · rintro ⟨i, hi, his, a, c, ⟨ha, hl⟩, ⟨hc, hr⟩, rfl⟩
      have hs : (a ++ c).length = s := by simp only [List.length_append]; omega
      rcases piece_merge hl hr (by omega) with h | h
      · exact Or.inl ⟨hs, h⟩
      · exact Or.inr ⟨hs, h⟩
  · rintro s w ⟨hs, hl⟩ ⟨_, hr⟩
    by_cases h1 : w.length = 1
    · have h := (left_one hl h1).symm.trans (right_one hr h1)
      cases b <;> simp at h
    · rcases left_cases hl with rfl | hp
      · exact h1 rfl
      rcases right_cases hr with rfl | hp'
      · exact h1 rfl
      exact hp' hp

/-- At proper intermediate lengths, the candidate and its prefix flag
    completely determine the side, including the default right color. -/
theorem canonical_colors (hn : 2 ≤ n) (b : Bool) (P : Family) {s : Nat}
    (h2 : 2 ≤ s) (hlt : s < n) (w : Word) :
    ((canonical n b P).left s w ↔ (canonical n b P).candidate s w ∧ P w) ∧
    ((canonical n b P).right s w ↔ (canonical n b P).candidate s w ∧ ¬ P w) := by
  have law := canonical_legal hn b P
  have cov := law.cover s h2 hlt w
  have leftFlag (hl : (canonical n b P).left s w) : P w := by
    rcases left_cases hl.2 with rfl | hp
    · have := hl.1
      simp at this
      omega
    · exact hp
  have rightFlag (hr : (canonical n b P).right s w) : ¬ P w := by
    rcases right_cases hr.2 with rfl | hp
    · have := hr.1
      simp at this
      omega
    · exact hp
  constructor
  · constructor
    · intro hl
      exact ⟨cov.mp (Or.inl hl), leftFlag hl⟩
    · rintro ⟨hc, hp⟩
      exact (cov.mpr hc).resolve_right (fun hr => rightFlag hr hp)
  · constructor
    · intro hr
      exact ⟨cov.mp (Or.inr hr), rightFlag hr⟩
    · rintro ⟨hc, hp⟩
      exact (cov.mpr hc).resolve_left (fun hl => hp (leftFlag hl))

end R108.Containing
