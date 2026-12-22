import R108SharedWord

namespace R108


inductive Block
  | left (w : Word)
  | right (w : Word)
  deriving DecidableEq

def paint (color : Word → Bool) (w : Word) : Block :=
  if color w then .left w else .right w

/-- The final pair of total length t is left intact. -/
inductive Step (t : Nat) (color : Word → Bool) : List Block → List Block → Prop
  | head {u v : Word} {tail : List Block} (small : (u ++ v).length < t) :
      Step t color (.left u :: .right v :: tail) (paint color (u ++ v) :: tail)
  | cons (a : Block) {xs ys : List Block} (h : Step t color xs ys) :
      Step t color (a :: xs) (a :: ys)

inductive Steps (t : Nat) (color : Word → Bool) : List Block → List Block → Prop
  | refl (xs : List Block) : Steps t color xs xs
  | next {xs ys zs : List Block} (h : Step t color xs ys) (rest : Steps t color ys zs) :
      Steps t color xs zs

variable {t : Nat} {color : Word → Bool} {xs ys zs : List Block}

theorem Steps.single (h : Step t color xs ys) : Steps t color xs ys :=
  .next h (.refl _)

theorem Steps.trans (hx : Steps t color xs ys) (hy : Steps t color ys zs) :
    Steps t color xs zs := by
  induction hx with
  | refl => exact hy
  | next h _ ih => exact .next h (ih hy)

theorem Step.append_right (h : Step t color xs ys) (post : List Block) :
    Step t color (xs ++ post) (ys ++ post) := by
  induction h with
  | head small => exact .head small
  | cons a _ ih => exact .cons a ih

theorem Step.append_left (pre : List Block) (h : Step t color xs ys) :
    Step t color (pre ++ xs) (pre ++ ys) := by
  induction pre with
  | nil => exact h
  | cons a _ ih => exact .cons a ih

theorem Steps.append_right (h : Steps t color xs ys) (post : List Block) :
    Steps t color (xs ++ post) (ys ++ post) := by
  induction h with
  | refl => exact .refl _
  | next h _ ih => exact .next (h.append_right post) ih

theorem Steps.append_left (pre : List Block) (h : Steps t color xs ys) :
    Steps t color (pre ++ xs) (pre ++ ys) := by
  induction h with
  | refl => exact .refl _
  | next h _ ih => exact .next (Step.append_left pre h) ih

theorem Step.shorter (h : Step t color xs ys) : ys.length < xs.length := by
  induction h with
  | head _ => simp
  | cons _ _ ih => simpa using ih

/-- A competing step at the head agrees. Any other step starts after the
right block, since that block cannot also be a left block. -/
private theorem peak_at_head {u v : Word} {tail result : List Block}
    (small : (u ++ v).length < t)
    (other : Step t color (.left u :: .right v :: tail) result) :
    paint color (u ++ v) :: tail = result ∨
      ∃ joined, Step t color (paint color (u ++ v) :: tail) joined ∧
        Step t color result joined := by
  cases other with
  | head => exact .inl rfl
  | cons _ inner =>
    cases inner with
    | cons _ afterPair =>
      exact .inr ⟨_, .cons _ afterPair, .head small⟩

theorem step_diamond (h : Step t color xs ys) (g : Step t color xs zs) :
    ys = zs ∨ ∃ joined, Step t color ys joined ∧ Step t color zs joined := by
  induction h generalizing zs with
  | head small => exact peak_at_head small g
  | cons first inner ih =>
    cases g with
    | head small =>
      rcases peak_at_head small (.cons _ inner) with e | ⟨z, hz, hz'⟩
      · exact .inl e.symm
      · exact .inr ⟨z, hz', hz⟩
    | cons _ other =>
      rcases ih other with e | ⟨z, hz, hz'⟩
      · exact .inl (congrArg (List.cons first) e)
      · exact .inr ⟨first :: z, .cons first hz, .cons first hz'⟩

def Normal (t : Nat) (color : Word → Bool) (xs : List Block) : Prop :=
  ∀ ys, ¬ Step t color xs ys

theorem pair_normal {u v : Word} (h : (u ++ v).length = t) :
    Normal t color [.left u, .right v] := by
  intro ys step
  cases step with
  | head small => omega
  | cons _ inner =>
    cases inner with
    | cons _ emptyStep => cases emptyStep

private theorem has_normal (t : Nat) (color : Word → Bool) (xs : List Block) :
    ∃ ys, Steps t color xs ys ∧ Normal t color ys := by
  classical
  by_cases h : ∃ ys, Step t color xs ys
  · obtain ⟨ys, step⟩ := h
    obtain ⟨z, rest, normal⟩ := has_normal t color ys
    exact ⟨z, .next step rest, normal⟩
  · exact ⟨xs, .refl _, fun ys step => h ⟨ys, step⟩⟩
termination_by xs.length
decreasing_by exact step.shorter

/-- Invariant at xs: any two normal descendants are equal.
Each recursive call removes at least one block from the common ancestor. -/
theorem normal_unique {a b c : List Block} (hab : Steps t color a b)
    (hac : Steps t color a c) (hb : Normal t color b) (hc : Normal t color c) :
    b = c := by
  cases hab with
  | refl =>
    cases hac with
    | refl => rfl
    | next step _ => exact False.elim (hb _ step)
  | next first rest =>
    cases hac with
    | refl => exact False.elim (hc _ first)
    | next other otherRest =>
      rcases step_diamond first other with same | ⟨joined, leftStep, rightStep⟩
      · cases same
        exact normal_unique rest otherRest hb hc
      · obtain ⟨z, path, hn⟩ := has_normal t color joined
        exact (normal_unique rest (.next leftStep path) hb hn).trans
          (normal_unique (.next rightStep path) otherRest hn hc)
termination_by a.length
decreasing_by all_goals first | exact first.shorter | exact other.shorter

end R108
