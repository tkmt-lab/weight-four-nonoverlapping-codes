import R108CommonDictionary

namespace R108.Maximum

/-- A nontrivial power of a concrete binary word. -/
def IsPower (w : Word) : Prop :=
  ∃ q : Nat, 1 < q ∧ ∃ root : Word, w = (List.replicate q root).flatten

private theorem power_data (q : Nat) (u : Word) :
    (List.replicate q u).flatten.length = q * u.length ∧
    weight (List.replicate q u).flatten = q * weight u := by
  induction q with
  | zero => simp [weight]
  | succ q ih =>
    simp only [List.replicate_succ, List.flatten_cons, List.length_append, weight_append,
      ih.1, ih.2, Nat.succ_mul, Nat.add_comm, and_self]

/-- On this exact layer every nontrivial exponent must divide both 4 and 4k+2. -/
theorem power_exponent {k q : Nat} {u : Word} (hq : 1 < q)
    (layer : Layer (4*k+2) 4 (List.replicate q u).flatten) :
    q = 2 ∧ Layer (2*k+1) 2 u := by
  obtain ⟨hlen, hwt⟩ := power_data q u
  rw [layer.1] at hlen
  rw [layer.2] at hwt
  have dn : q ∣ 4*k+2 := ⟨_, hlen⟩
  have dw : q ∣ 4 := ⟨_, hwt⟩
  have dt := Nat.dvd_sub dn (Nat.dvd_mul_right_of_dvd dw k)
  have d2 : q ∣ 2 := by rwa [show 4*k+2 - 4*k = 2 by omega] at dt
  have eq : q = 2 := Nat.le_antisymm (Nat.le_of_dvd (by decide) d2) hq
  subst q
  exact ⟨rfl, by constructor <;> omega⟩

/-- The short-period correction is exactly the squares of half-length weight-two roots. -/
theorem power_iff_square {k : Nat} {w : Word} (layer : Layer (4*k+2) 4 w) :
    IsPower w ↔ ∃ u : Word, Layer (2*k+1) 2 u ∧ w = u ++ u := by
  constructor
  · rintro ⟨q, hq, u, rfl⟩
    obtain ⟨rfl, hu⟩ := power_exponent hq layer
    exact ⟨u, hu, by simp [List.replicate_succ]⟩
  · rintro ⟨u, _, rfl⟩
    exact ⟨2, by decide, u, by simp [List.replicate_succ]⟩

theorem square_injective {u v : Word} (h : u ++ u = v ++ v) : u = v := by
  have eqlen := congrArg List.length h
  simp only [List.length_append] at eqlen
  have hl : u.length = v.length := by omega
  have ht := congrArg (List.take u.length) h
  rw [List.take_left, hl, List.take_left] at ht
  exact ht



private theorem wordCount (d t : Nat) :
    (Common.words d).countP (fun w => weight w == t) = Terminal.choose d t := by
  induction d generalizing t with
  | zero => cases t <;> rfl
  | succ d ih =>
    rw [Common.words, List.countP_append, List.countP_map, List.countP_map]
    cases t with
    | zero =>
      have hz : Terminal.choose d 0 = 1 := by cases d <;> rfl
      simpa [Function.comp_def, weight, List.count_cons, Terminal.choose, hz] using ih 0
    | succ t =>
      change _ = Terminal.choose d t + Terminal.choose d (t+1)
      simp [Function.comp_def, weight, List.count_cons, Nat.add_comm, ← ih]

def squareWords (k : Nat) : List Word :=
  (((Common.words (2*k+1)).filter fun w => weight w == 2).map fun u => u ++ u)

/-- The correction term counts distinct short-period words on the exact layer. -/
theorem short_period_correction (k : Nat) :
    (∀ w, w ∈ squareWords k ↔ Layer (4*k+2) 4 w ∧ IsPower w) ∧
    (squareWords k).Nodup ∧ (squareWords k).length = Terminal.choose (2*k+1) 2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro w
    constructor
    · intro h
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
      obtain ⟨hm, hw⟩ := List.mem_filter.mp hu
      have hl := (Common.mem_words _ _).mp hm
      have hwt := beq_iff_eq.mp hw
      have lay : Layer (4*k+2) 4 (u ++ u) := by
        constructor
        · simp only [List.length_append, hl]; omega
        · rw [weight_append, hwt]
      exact ⟨lay, (power_iff_square lay).2 ⟨u, ⟨hl,hwt⟩, rfl⟩⟩
    · rintro ⟨lay, h⟩
      obtain ⟨u, hu, rfl⟩ := (power_iff_square lay).1 h
      exact List.mem_map.mpr ⟨u, List.mem_filter.mpr
        ⟨(Common.mem_words _ _).2 hu.1, beq_iff_eq.mpr hu.2⟩, rfl⟩
  · exact List.Pairwise.map _ (fun _ _ ne eq => ne (square_injective eq))
      ((Common.words_nodup _).filter _)
  · rw [squareWords, List.length_map, ←List.countP_eq_length_filter, wordCount]

end R108.Maximum

