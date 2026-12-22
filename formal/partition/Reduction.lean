import Gate

namespace R108.Containing

/-- A state records the concrete word, a positive length for every block,
and membership in one of its two colours. -/
structure BlockState (L R : Family) (w : Word) (bs : List Word) : Prop where
  joined : bs.flatten = w
  good : ∀ a ∈ bs, 0 < a.length ∧ (L a ∨ R a)

private theorem count_le_letters {bs : List Word}
    (h : ∀ a ∈ bs, 0 < a.length) : bs.length ≤ bs.flatten.length := by
  induction bs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun a ha => h a (by simp [ha]))
    simp only [List.length_cons, List.flatten_cons, List.length_append]
    omega

private theorem endsIn {xs : List Word} (hne : xs ≠ []) :
    ∃ mid last, xs = mid ++ [last] := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases ht : xs = []
    · exact ⟨[], x, by simp [ht]⟩
    · obtain ⟨mid, last, h⟩ := ih ht
      exact ⟨x :: mid, last, by simp [h]⟩

/-- Scan a row with known left and right endpoints to find a neighbouring LR. -/
theorem adjacentLR {L R : Family} {x z : Word} (mid : List Word)
    (hx : L x) (hz : R z) (hc : ∀ u ∈ mid, L u ∨ R u) :
    ∃ pre a b post, x :: (mid ++ [z]) = pre ++ a :: b :: post ∧ L a ∧ R b := by
  induction mid generalizing x with
  | nil => exact ⟨[], x, z, [], rfl, hx, hz⟩
  | cons y ys ih =>
    rcases hc y (by simp) with hy | hy
    · obtain ⟨pre, a, b, post, he, ha, hb⟩ :=
        ih hy (fun u hu => hc u (by simp [hu]))
      exact ⟨x :: pre, a, b, post, congrArg (List.cons x) he, ha, hb⟩
    · exact ⟨[], x, y, ys ++ [z], rfl, hx, hy⟩

private theorem blockEnds {L R : Family} {w x z : Word} {mid : List Word}
    (state : BlockState L R w (x :: (mid ++ [z]))) :
    ProperPrefix x w ∧ ProperSuffix z w := by
  have hx := (state.good x (by simp)).1
  have hz := (state.good z (by simp)).1
  have he : w = (x ++ mid.flatten) ++ z := by
    simpa [List.append_assoc] using state.joined.symm
  rw [he]
  constructor
  · refine ⟨hx, ?_, ?_⟩
    · simp only [List.length_append]
      omega
    · simp [List.append_assoc]
  · refine ⟨hz, ?_, ?_⟩
    · simp only [List.length_append]
      omega
    · apply List.drop_left'
      simp only [List.length_append]
      omega

/-- A merge in a row of at least three blocks preserves its word and colours.
At least one outside block remains, so the merge has proper length. -/
theorem mergeProper {L R : Family} {w a b : Word} {pre post : List Word}
    (state : BlockState L R w (pre ++ a :: b :: post))
    (outside : 0 < pre.length + post.length) (ha : L a) (hb : R b)
    (merge : ∀ u v, L u → R v → (u ++ v).length < w.length →
      L (u ++ v) ∨ R (u ++ v)) :
    BlockState L R w (pre ++ (a ++ b) :: post) := by
  have hpre := count_le_letters (bs := pre) (fun u hu => (state.good u (by simp [hu])).1)
  have hpost := count_le_letters (bs := post) (fun u hu => (state.good u (by simp [hu])).1)
  have hlen := congrArg List.length state.joined
  simp only [List.flatten_append, List.flatten_cons, List.length_append] at hlen
  have hshort : (a ++ b).length < w.length := by
    simp only [List.length_append]
    omega
  have ha_pos := (state.good a (by simp)).1
  constructor
  · simpa [List.append_assoc] using state.joined
  · intro u hu
    simp only [List.mem_append, List.mem_cons] at hu
    rcases hu with hp | he | ht
    · exact state.good u (by simp [hp])
    · subst u
      exact ⟨by simp only [List.length_append]; omega, merge a b ha hb hshort⟩
    · exact state.good u (by simp [ht])

theorem mergeCount (pre post : List Word) (a b : Word) :
    (pre ++ (a ++ b) :: post).length + 1 = (pre ++ a :: b :: post).length := by
  simp only [List.length_cons, List.length_append]
  omega

/-- Induct on the number of blocks while holding the word and colouring fixed. -/
theorem reduceBlocks {L R : Family} {w : Word}
    (atPrefix : ∀ p, ProperPrefix p w → (L p ∨ R p) → L p)
    (atSuffix : ∀ s, ProperSuffix s w → (L s ∨ R s) → R s)
    (merge : ∀ a b, L a → R b → (a ++ b).length < w.length →
      L (a ++ b) ∨ R (a ++ b))
    (bs : List Word) (state : BlockState L R w bs) (htwo : 2 ≤ bs.length) :
    ∃ a b, L a ∧ R b ∧ w = a ++ b := by
  have hends : ∃ x mid z, bs = x :: (mid ++ [z]) := by
    cases bs with
    | nil => simp at htwo
    | cons x xs =>
      have hne : xs ≠ [] := by intro h; simp [h] at htwo
      obtain ⟨mid, z, he⟩ := endsIn hne
      exact ⟨x, mid, z, by simp [he]⟩
  obtain ⟨x, mid, z, he⟩ := hends
  have st : BlockState L R w (x :: (mid ++ [z])) := he ▸ state
  obtain ⟨hp, hs⟩ := blockEnds st
  have hx := atPrefix x hp (st.good x (by simp)).2
  have hz := atSuffix z hs (st.good z (by simp)).2
  cases mid with
  | nil =>
    exact ⟨x, z, hx, hz, by simpa using st.joined.symm⟩
  | cons y ys =>
    obtain ⟨pre, a, b, post, split, ha, hb⟩ :=
      adjacentLR (y :: ys) hx hz (fun u hu => (st.good u (List.mem_cons_of_mem _ (List.mem_append_left _ hu))).2)
    have hsplit := he.trans split
    have hn := congrArg List.length split
    simp only [List.length_cons, List.length_append, List.length_singleton] at hn
    have houtside : 0 < pre.length + post.length := by omega
    have merged := mergeProper (hsplit ▸ state) houtside ha hb merge
    have hnext : 2 ≤ (pre ++ (a ++ b) :: post).length := by
      simp only [List.length_cons, List.length_append]
      omega
    exact reduceBlocks atPrefix atSuffix merge _ merged hnext
termination_by bs.length
decreasing_by
  rw [hsplit]
  have hcount := mergeCount pre post a b
  omega

private theorem flatten_letters (w : Word) :
    (w.map (fun b => [b])).flatten = w := by
  induction w with
  | nil => rfl
  | cons b bs ih => simp [ih]

/-- Begin with one positive, coloured singleton per letter. -/
theorem reduceWord {L R : Family} {w : Word} (hlen : 2 ≤ w.length)
    (letters : ∀ b : Bool, L [b] ∨ R [b])
    (atPrefix : ∀ p, ProperPrefix p w → (L p ∨ R p) → L p)
    (atSuffix : ∀ s, ProperSuffix s w → (L s ∨ R s) → R s)
    (merge : ∀ a b, L a → R b → (a ++ b).length < w.length →
      L (a ++ b) ∨ R (a ++ b)) :
    ∃ a b, L a ∧ R b ∧ w = a ++ b := by
  apply reduceBlocks atPrefix atSuffix merge (w.map (fun b => [b]))
  · constructor
    · exact flatten_letters w
    · intro u hu
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hu
      exact ⟨by simp, letters b⟩
  · simpa using hlen

end R108.Containing
