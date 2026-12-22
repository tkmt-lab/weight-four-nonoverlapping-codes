import Gate

namespace R108.JoinCount

abbrev P (L : List Word) : Family := fun w => w ∈ L

/-- The left list determines the rows; the right list determines each row's order. -/
def words (A B : List Word) : List Word :=
  A.flatMap fun a => B.map fun b => a ++ b

theorem mem_words {A B : List Word} {w : Word} :
    w ∈ words A B ↔ Joined (P A) (P B) w := by
  simp only [words, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨a, ha, b, hb, eq⟩
    exact ⟨a, b, ha, hb, eq.symm⟩
  · rintro ⟨a, b, ha, hb, eq⟩
    exact ⟨a, ha, b, hb, eq.symm⟩

/-- Cutting after a left word of length m recovers both entries of its row. -/
theorem recover {m : Nat} {a b : Word} (ha : a.length = m) :
    (a ++ b).take m = a ∧ (a ++ b).drop m = b := by
  subst m
  exact ⟨List.take_left, List.drop_left⟩

theorem midpoint {k : Nat} {A B : List Word}
    (left : FixedLength (half k) (P A)) {w : Word} (hw : w ∈ words A B) :
    w.take (half k) ∈ A ∧ w.drop (half k) ∈ B := by
  obtain ⟨a, b, ha, hb, rfl⟩ := mem_words.mp hw
  obtain ⟨ht, hd⟩ := recover (b := b) (left a ha)
  rw [ht, hd]
  exact ⟨ha, hb⟩

theorem nodup_words {m : Nat} {A B : List Word}
    (left : FixedLength m (P A)) (hA : A.Nodup) (hB : B.Nodup) :
    (words A B).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro a _
    apply List.pairwise_map.mpr
    exact hB.imp fun ne eq => ne (join_injective rfl eq).2
  · apply List.Pairwise.imp_of_mem _ hA
    intro a c ha hc ne x hx y hy eq
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp hy
    exact ne (join_injective ((left a ha).trans (left c hc).symm) eq).1

theorem length_words (A B : List Word) :
    (words A B).length = A.length * B.length := by
  induction A with
  | nil => simp [words]
  | cons a A ih =>
    change ((B.map (fun b => a ++ b)) ++ words A B).length = (A.length + 1) * B.length
    rw [List.length_append, List.length_map, ih, Nat.succ_mul, Nat.add_comm]

def C (F A B : List Word) : List Word := F ++ words A B

theorem strict_separate {k : Nat} {F A B : List Word}
    (strict : ∀ w ∈ F, FullStrict k w)
    (left : ∀ a ∈ A, HalfStrict k a) (right : ∀ b ∈ B, HalfStrict k b) :
    Separate (P F) (P (words A B)) := by
  intro w hw hj
  obtain ⟨a, b, ha, hb, rfl⟩ := mem_words.mp hj
  exact strict_excludes_join (left a ha) (right b hb) (strict _ hw)

theorem nodup_C {k : Nat} {F A B : List Word}
    (strict : ∀ w ∈ F, FullStrict k w)
    (left : ∀ a ∈ A, HalfStrict k a) (right : ∀ b ∈ B, HalfStrict k b)
    (hF : F.Nodup) (hA : A.Nodup) (hB : B.Nodup) : (C F A B).Nodup := by
  apply List.pairwise_append.mpr
  refine ⟨hF, nodup_words (m := half k) (fun a ha => (left a ha).1.1) hA hB, ?_⟩
  rintro w hw _ hj rfl
  exact strict_separate strict left right _ hw hj

theorem mem_C {k : Nat} {F A B : List Word}
    (enumF : ∀ w, w ∈ F ↔ FullStrict k w) (w : Word) :
    w ∈ C F A B ↔ Construction k (P A) (P B) w := by
  simp only [C, List.mem_append, enumF, mem_words, Construction]

theorem length_C (F A B : List Word) :
    (C F A B).length = F.length + A.length * B.length := by
  simp [C, length_words]

/-- Round two can supply its own enumeration and value of the strict word count. -/
theorem construction_count {k s : Nat} {F A B : List Word}
    (enumF : ∀ w, w ∈ F ↔ FullStrict k w) (hs : F.length = s)
    (left : ∀ a ∈ A, HalfStrict k a) (right : ∀ b ∈ B, HalfStrict k b)
    (hF : F.Nodup) (hA : A.Nodup) (hB : B.Nodup) :
    (C F A B).Nodup ∧ (∀ w, w ∈ C F A B ↔ Construction k (P A) (P B) w) ∧
      (C F A B).length = s + A.length * B.length := by
  exact ⟨nodup_C (fun w hw => (enumF w).mp hw) left right hF hA hB,
    mem_C enumF, (length_C F A B).trans (congrArg (· + A.length * B.length) hs)⟩

theorem empty_left (F B : List Word) : words [] B = [] ∧ C F [] B = F := by
  simp [C, words]

theorem empty_right (F A : List Word) : words A [] = [] ∧ C F A [] = F := by
  have h : words A [] = [] := by
    induction A with
    | nil => rfl
    | cons a A ih => simpa only [words, List.flatMap_cons, List.map_nil, List.nil_append] using ih
  exact ⟨h, by simp [C, h]⟩

section
local notation "h₁" => ([false, true, true] : Word)
local notation "j₁" => words [h₁] [h₁]

theorem shared_half_attack :
    HalfStrict 1 h₁ ∧ j₁ = [[false, true, true, false, true, true]] ∧ (j₁).Nodup ∧
    (h₁ ++ h₁).take (half 1) = (h₁ ++ h₁).drop (half 1) ∧
    ¬ NonOverlap (full 1) (P j₁) := by
  refine ⟨(one_half_iff _).mpr rfl, rfl, by decide, rfl, ?_⟩
  intro ok
  have member : P j₁ (h₁ ++ h₁) := by decide
  exact self_attack.2 (ok _ member _ member)
end

end R108.JoinCount
