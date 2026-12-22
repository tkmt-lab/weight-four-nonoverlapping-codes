import StrictSpec

namespace R108.FullCount

/-- Visit precisely the positions strictly after `lo` and at most `hi`. -/
private def chooseAfter (lo hi : Nat) (f : Nat → List Quad) : List Quad :=
  (List.range' (lo + 1) (hi - lo)).flatMap f

private theorem mem_chooseAfter {lo hi : Nat} {f : Nat → List Quad} {q : Quad} :
    q ∈ chooseAfter lo hi f ↔ ∃ i, lo < i ∧ i ≤ hi ∧ q ∈ f i := by
  simp only [chooseAfter, List.mem_flatMap, List.mem_range'_1]
  constructor
  · rintro ⟨i, ⟨hl, hh⟩, hq⟩
    exact ⟨i, by omega, by omega, hq⟩
  · rintro ⟨i, hl, hh, hq⟩
    exact ⟨i, ⟨by omega, by omega⟩, hq⟩

/-- Reading the chosen coordinate distinguishes the outputs of different branches. -/
private theorem nodup_chooseAfter {lo hi : Nat} {f : Nat → List Quad} (coord : Quad → Nat)
    (inside : ∀ i, (f i).Nodup) (readCoord : ∀ i q, q ∈ f i → coord q = i) :
    (chooseAfter lo hi f).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun i _ => inside i, ?_⟩
  refine List.Pairwise.imp ?_ (List.nodup_range' (s := lo + 1) (n := hi - lo))
  intro i j hne x hx y hy eq
  subst y
  exact hne ((readCoord i x hx).symm.trans (readCoord j x hy))

/-- Enumerate the four positions in lexicographic order, with one-based coordinates. -/
def allQuads (k : Nat) : List Quad :=
  let n := full k
  chooseAfter 0 n fun a =>
    chooseAfter a n fun b =>
      chooseAfter b n fun c =>
        chooseAfter c n fun d => [⟨a, b, c, d⟩]

theorem mem_allQuads {k : Nat} {q : Quad} : q ∈ allQuads k ↔ Valid k q := by
  simp only [allQuads, mem_chooseAfter, List.mem_singleton]
  constructor
  · rintro ⟨a, ha, _, b, hb, _, c, hc, _, d, hd, hn, rfl⟩
    exact ⟨ha, hb, hc, hd, hn⟩
  · rintro ⟨ha, hab, hbc, hcd, hd⟩
    exact ⟨q.a, ha, by omega, q.b, hab, by omega, q.c, hbc, by omega, q.d, hcd, hd, rfl⟩

theorem nodup_allQuads (k : Nat) : (allQuads k).Nodup := by
  unfold allQuads
  apply nodup_chooseAfter Quad.a
  · intro a
    apply nodup_chooseAfter Quad.b
    · intro b
      apply nodup_chooseAfter Quad.c
      · intro c
        apply nodup_chooseAfter Quad.d
        · intro d
          simp
        · intro d q h
          obtain rfl := List.mem_singleton.mp h
          rfl
      · intro c q h
        simp only [mem_chooseAfter, List.mem_singleton] at h
        obtain ⟨d, _, _, rfl⟩ := h
        rfl
    · intro b q h
      simp only [mem_chooseAfter, List.mem_singleton] at h
      obtain ⟨c, _, _, d, _, _, rfl⟩ := h
      rfl
  · intro a q h
    simp only [mem_chooseAfter, List.mem_singleton] at h
    obtain ⟨b, _, _, c, _, _, d, _, _, rfl⟩ := h
    rfl

def positions : Nat → Word → List Nat
  | _, [] => []
  | p, false :: w => positions (p + 1) w
  | p, true :: w => p :: positions (p + 1) w

def decode (w : Word) : Option Quad :=
  match positions 1 w with
  | [a, b, c, d] => some ⟨a, b, c, d⟩
  | _ => none

private theorem positions_skip_false (start gap : Nat) (tail : Word) :
    positions start (List.replicate gap false ++ tail) = positions (start + gap) tail := by
  induction gap generalizing start with
  | zero => simp
  | succ gap ih =>
    rw [List.replicate_succ, List.cons_append]
    change positions (start + 1) (List.replicate gap false ++ tail) = _
    rw [ih]
    congr 1 <;> omega

private theorem positions_only_false (start gap : Nat) :
    positions start (List.replicate gap false) = [] := by
  simpa [positions] using positions_skip_false start gap []

theorem layer_encode {k : Nat} {q : Quad} (hq : Valid k q) :
    Layer (full k) 4 (encode k q) := by
  obtain ⟨ha, hab, hbc, hcd, hd⟩ := hq
  constructor
  · simp [encode] <;> omega
  · simp [weight, encode, List.count_replicate]

theorem decode_encode {k : Nat} {q : Quad} (hq : Valid k q) :
    decode (encode k q) = some q := by
  obtain ⟨ha, hab, hbc, hcd, _⟩ := hq
  have first : 1 + (q.a - 1) = q.a := by omega
  have second : q.a + 1 + (q.b - q.a - 1) = q.b := by omega
  have third : q.b + 1 + (q.c - q.b - 1) = q.c := by omega
  have fourth : q.c + 1 + (q.d - q.c - 1) = q.d := by omega
  simp only [decode, encode, List.append_assoc, List.cons_append, List.nil_append,
    positions_skip_false, positions_only_false, positions, first, second, third, fourth]

private theorem split_at_one {w : Word} {m : Nat} (hw : weight w = m + 1) :
    ∃ (z : Nat) (t : Word), w = List.replicate z false ++ true :: t ∧ weight t = m := by
  induction w generalizing m with
  | nil => simp [weight] at hw
  | cons b t ih =>
    cases b with
    | false =>
      have ht : weight t = m + 1 := by simpa [weight, List.count_cons] using hw
      obtain ⟨z, u, hu, hm⟩ := ih ht
      exact ⟨z + 1, u, by rw [hu]; simp [List.replicate_succ], hm⟩
    | true =>
      refine ⟨0, t, rfl, ?_⟩
      simpa [weight, List.count_cons] using hw

private theorem zero_word {w : Word} (hw : weight w = 0) :
    w = List.replicate w.length false := by
  induction w with
  | nil => rfl
  | cons b t ih =>
    cases b with
    | false =>
      have ht : weight t = 0 := by simpa [weight, List.count_cons] using hw
      simpa [List.replicate_succ] using congrArg (List.cons false) (ih ht)
    | true => simp [weight, List.count_cons] at hw

/-- Splitting immediately after each successive one records its preceding gap.
The word length fixes the last gap, which the four positions alone omit. -/
theorem recover_of_layer {k : Nat} {w : Word} (hw : Layer (full k) 4 w) :
    ∃ q, decode w = some q ∧ Valid k q ∧ encode k q = w := by
  obtain ⟨hlen, hwt⟩ := hw
  obtain ⟨z₁, t₁, h₁, ht₁⟩ := split_at_one (m := 3) hwt
  obtain ⟨z₂, t₂, h₂, ht₂⟩ := split_at_one (m := 2) ht₁
  obtain ⟨z₃, t₃, h₃, ht₃⟩ := split_at_one (m := 1) ht₂
  obtain ⟨z₄, t₄, h₄, ht₄⟩ := split_at_one (m := 0) ht₃
  simp only [h₁, h₂, h₃, h₄, List.length_append, List.length_replicate, List.length_cons] at hlen
  let a := z₁ + 1
  let b := a + z₂ + 1
  let c := b + z₃ + 1
  let d := c + z₄ + 1
  let q : Quad := ⟨a, b, c, d⟩
  have hq : Valid k q := by
    dsimp [Valid, q, d, c, b, a]
    exact ⟨by omega, by omega, by omega, by omega, by omega⟩
  have gap₁ : q.a - 1 = z₁ := by dsimp [q, a]
  have gap₂ : q.b - q.a - 1 = z₂ := by dsimp [q, b]; omega
  have gap₃ : q.c - q.b - 1 = z₃ := by dsimp [q, c]; omega
  have gap₄ : q.d - q.c - 1 = z₄ := by dsimp [q, d]; omega
  have gap₅ : full k - q.d = t₄.length := by dsimp [q, d, c, b, a]; omega
  have he : encode k q = w := by
    rw [encode, gap₁, gap₂, gap₃, gap₄, gap₅, ← zero_word ht₄, h₁, h₂, h₃, h₄]
    simp [List.append_assoc]
  exact ⟨q, he ▸ decode_encode hq, hq, he⟩

/-- Equality of encoded words determines a valid quadruple uniquely. -/
theorem encode_injective_of_valid {k : Nat} {q r : Quad}
    (hq : Valid k q) (hr : Valid k r) (h : encode k q = encode k r) : q = r := by
  have h' := congrArg decode h
  rw [decode_encode hq, decode_encode hr] at h'
  exact Option.some.inj h'

theorem mem_map_encode_iff_layer {k : Nat} {w : Word} :
    w ∈ (allQuads k).map (encode k) ↔ Layer (full k) 4 w := by
  constructor
  · intro h
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
    exact layer_encode (mem_allQuads.mp hq)
  · intro hw
    obtain ⟨q, _, hq, he⟩ := recover_of_layer hw
    exact List.mem_map.mpr ⟨q, mem_allQuads.mpr hq, he⟩

theorem nodup_map_encode (k : Nat) : ((allQuads k).map (encode k)).Nodup := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem (p := nodup_allQuads k)
  intro q r hq hr hne he
  exact hne (encode_injective_of_valid (mem_allQuads.mp hq) (mem_allQuads.mp hr) he)

/-- Read the four one-based positions from the other end of a word. -/
def reverseQuad (k : Nat) (q : Quad) : Quad :=
  ⟨full k + 1 - q.d, full k + 1 - q.c, full k + 1 - q.b, full k + 1 - q.a⟩

theorem valid_reverseQuad {k : Nat} {q : Quad} (hq : Valid k q) :
    Valid k (reverseQuad k q) := by
  rcases hq with ⟨ha, hab, hbc, hcd, hd⟩
  dsimp [Valid, reverseQuad]
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

theorem reverse_encode {k : Nat} {q : Quad} (hq : Valid k q) :
    (encode k q).reverse = encode k (reverseQuad k q) := by
  rcases hq with ⟨ha, hab, hbc, hcd, hd⟩
  have gap (x y : Nat) (hx : x ≤ full k) (hy : y ≤ full k) :
      (full k + 1 - x) - (full k + 1 - y) - 1 = y - x - 1 := by omega
  have first : full k + 1 - q.d - 1 = full k - q.d := by omega
  have last : full k - (full k + 1 - q.a) = q.a - 1 := by omega
  simp only [encode, reverseQuad, List.reverse_append, List.reverse_replicate,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.append_assoc,
    first, last, gap q.c q.d (by omega) hd, gap q.b q.c (by omega) (by omega),
    gap q.a q.b (by omega) (by omega)]

/-- Reversal and the factor two relate the Gate and B prefix heights. -/
theorem height_reverse_take {k : Nat} {w : Word} (hw : Layer (full k) 4 w)
    {t : Nat} (ht : t ≤ full k) :
    height k (w.reverse.take t) =
      2 * ((half k : Int) * weight (w.take (full k - t)) -
        2 * ((full k : Int) - t)) := by
  let i := full k - t
  have hi : i ≤ w.length := hw.1 ▸ Nat.sub_le _ _
  have addition := height_append k (w.take i) (w.drop i)
  rw [List.take_append_drop, full_return hw] at addition
  have prefixHeight : height k (w.take i) =
      4 * (i : Int) - 2 * ((half k : Int) * weight (w.take i)) := by
    simp [height, List.length_take_of_le hi, full, Int.mul_assoc]
  have suffixHeight : height k (w.reverse.take t) = height k (w.drop i) := by
    rw [List.take_reverse, hw.1]
    simp [height, weight, i]
  have cut : (i : Int) = (full k : Int) - t := Int.ofNat_sub ht
  change height k (w.reverse.take t) =
    2 * ((half k : Int) * weight (w.take i) - 2 * ((full k : Int) - t))
  rw [suffixHeight, ← cut, Int.mul_sub]
  omega

theorem decode_reverse_encode {k : Nat} {q : Quad} (hq : Valid k q) :
    decode (encode k q).reverse = some (reverseQuad k q) := by
  rw [reverse_encode hq]
  exact decode_encode (valid_reverseQuad hq)

theorem decode_reverse_of_layer {k : Nat} {w : Word} (hw : Layer (full k) 4 w)
    {q : Quad} (hq : decode w = some q) :
    decode w.reverse = some (reverseQuad k q) := by
  obtain ⟨p, hp, hv, he⟩ := recover_of_layer hw
  have eq : p = q := Option.some.inj (hp.symm.trans hq)
  subst q
  rw [← he, decode_reverse_encode hv]

section Attack

-- Both end positions, adjacent ones, and two interior zeros.
example : encode 1 ⟨1, 2, 3, 6⟩ = [true, true, true, false, false, true] ∧
    decode [true, true, true, false, false, true] = some ⟨1, 2, 3, 6⟩ := by decide

-- Adjacent interior ones with padding at both ends.
example : encode 1 ⟨2, 3, 4, 5⟩ = [false, true, true, true, true, false] ∧
    decode [false, true, true, true, true, false] = some ⟨2, 3, 4, 5⟩ := by decide

-- At the wrong length four recorded positions do not determine the trailing zeros.
example : decode [true, true, true, true] = some ⟨1, 2, 3, 4⟩ ∧
    encode 1 ⟨1, 2, 3, 4⟩ ≠ [true, true, true, true] := by decide

/-- Weight four alone cannot recover a word at the length supplied to encode. -/
theorem weight_only_counterexample :
    ¬ ∀ w : Word, weight w = 4 →
      ∃ q, decode w = some q ∧ Valid 1 q ∧ encode 1 q = w := by
  intro h
  obtain ⟨q, hd, _, he⟩ := h [true, true, true, true] rfl
  have same : some (⟨1, 2, 3, 4⟩ : Quad) = some q := hd
  cases Option.some.inj same
  exact (by decide : encode 1 ⟨1, 2, 3, 4⟩ ≠ [true, true, true, true]) he

-- At the correct length, a deficit or a surplus of ones is detected.
example : decode [true, true, true, false, false, false] = none ∧
    decode [true, true, true, true, true, false] = none := by decide

-- An independent six-bit enumeration checks the layer and both orientations
-- of the inverse on concrete data. Bit 5 is the leftmost position.
private def sixBits (m : Nat) : Word :=
  (List.range 6).map fun i => m.testBit (5 - i)

example : (allQuads 1).length = 15 ∧
    (List.range 64).all (fun m =>
      let w := sixBits m
      match decode w with
      | none => decide (weight w ≠ 4)
      | some q => decide (q ∈ allQuads 1 ∧ encode 1 q = w ∧ weight w = 4)) = true := by
  decide

end Attack

#print axioms allQuads
#print axioms decode
#print axioms mem_allQuads
#print axioms nodup_allQuads
#print axioms layer_encode
#print axioms decode_encode
#print axioms recover_of_layer
#print axioms encode_injective_of_valid
#print axioms mem_map_encode_iff_layer
#print axioms nodup_map_encode
#print axioms valid_reverseQuad
#print axioms reverse_encode
#print axioms height_reverse_take
#print axioms decode_reverse_encode
#print axioms decode_reverse_of_layer
#print axioms weight_only_counterexample

end R108.FullCount
