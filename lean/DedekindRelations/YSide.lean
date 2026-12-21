import DedekindRelations.Order

/-!
# The `y`-side of a set (Lemma 6.3 of the paper)

`S` is a nonempty set, `y` is a block of `S`, and `S ≠ {y}`.  The `y`-side `M` of `S` is the
set of blocks of `S` on the same side as `y`.  The proof orients the space so that `y` is an
upper bound of `S`; then `M` is the set of upper bounds.
-/

namespace DedekindRelations

open Classical

set_option linter.unusedSectionVars false

variable {Q : Type*} [LinearBetweenness Q]

/-- The `y`-side of `S`. -/
def ySide (S : Set Q) (y : Q) : Set Q := {m | SameSide S y m}

theorem sameSide_iff_mem_upperBounds [LinearOrder Q] [Oriented Q] {S : Set Q} {y s0 : Q}
    (hy : IsBlock S y) (hs0 : s0 ∈ S) (hlt : s0 < y) (m : Q) :
    SameSide S y m ↔ m ∈ upperBounds S := by
  have hyU : y ∈ upperBounds S := by
    rcases isBlock_iff_bound.1 hy with h | h
    · exact h
    · exact absurd (h hs0) (not_le.2 hlt)
  constructor
  · rintro ⟨-, hm, h1, -, h3⟩
    rcases isBlock_iff_bound.1 hm with h | h
    · exact h
    · have hms0 := h hs0
      have hb := h1 s0 hs0 m (by simp) y (by simp)
      rw [sbet_iff_lt] at hb
      have hm0 : m = s0 := by grind
      intro s hs
      have hb' := h1 s hs m (by simp) y (by simp)
      rw [sbet_iff_lt] at hb'
      have hsy := hyU hs
      by_contra hc
      have hsy' : s = y := by grind
      have : y = m := h3 ⟨hsy' ▸ hs, by simp⟩ ⟨hm0 ▸ hs0, by simp⟩
      grind
  · exact sameSide_of_upperBounds hyU

/-- Orienting so that `y` is an upper bound. -/
theorem exists_oriented_ySide {S : Set Q} {y : Q} (hne : S.Nonempty) (hy : IsBlock S y)
    (hS : S ≠ {y}) : ∃ _ : LinearOrder Q, Oriented Q ∧ ySide S y = upperBounds S := by
  obtain ⟨s0, hs0, hs0y⟩ : ∃ s0 ∈ S, s0 ≠ y := by
    by_contra hc
    push Not at hc
    apply hS
    ext s
    constructor
    · exact fun hs => hc s hs
    · rintro rfl
      obtain ⟨s, hs⟩ := hne
      exact hc s hs ▸ hs
  obtain ⟨_, _, hlt⟩ := exists_oriented_of_ne hs0y
  exact ⟨_, ‹_›, Set.ext fun m => sameSide_iff_mem_upperBounds hy hs0 hlt m⟩

/-- Lemma 6.3(a): `S ∣ M`. -/
theorem setBet_ySide {S : Set Q} {y : Q} (hne : S.Nonempty) (hy : IsBlock S y)
    (hS : S ≠ {y}) : SetBet S (ySide S y) := by
  obtain ⟨_, _, hM⟩ := exists_oriented_ySide hne hy hS
  rw [hM]
  refine ⟨?_, ?_, ?_⟩
  · intro e he b hb c hc hs
    rw [sbet_iff_lt] at hs
    have := hb he; have := hc he
    grind
  · intro f hf
    exact isBlock_iff_bound.2 (Or.inl hf)
  · intro a ha b hb
    exact le_antisymm (hb.2 ha.1) (ha.2 hb.1)

/-- Lemma 6.3(c): if `e ∉ M`, some `s ∈ S` is between `e` and every element of `M`. -/
theorem exists_bet_of_not_mem_ySide {S : Set Q} {y : Q} (hne : S.Nonempty) (hy : IsBlock S y)
    (hS : S ≠ {y}) {e : Q} (he : e ∉ ySide S y) : ∃ s ∈ S, ∀ m ∈ ySide S y, Bet e s m := by
  obtain ⟨_, _, hM⟩ := exists_oriented_ySide hne hy hS
  rw [hM] at he ⊢
  simp only [upperBounds, Set.mem_ofPred_eq, not_forall, not_le] at he
  obtain ⟨s, hs, hlt⟩ := he
  exact ⟨s, hs, fun m hm => bet_iff_le.2 (Or.inl ⟨hlt.le, hm hs⟩)⟩

/-- Lemma 6.3(b): in `Q̄`, the `y`-side contains an element of `Q`. -/
theorem Relation.exists_ofPoint_mem_ySide [DenseBetweenness Q] {S : Set (Relation Q)}
    {y : Relation Q} (hne : S.Nonempty) (hy : IsBlock S y) (hS : S ≠ {y}) :
    ∃ q : Q, Relation.ofPoint q ∈ ySide S y := by
  obtain ⟨s0, hs0, hs0y⟩ : ∃ s0 ∈ S, s0 ≠ y := by
    by_contra hc
    push Not at hc
    apply hS
    ext s
    constructor
    · exact fun hs => hc s hs
    · rintro rfl
      obtain ⟨s, hs⟩ := hne
      exact hc s hs ▸ hs
  obtain ⟨_, _⟩ := exists_oriented Q
  obtain ⟨b, hb⟩ := (max s0 y).exists_upper
  have hb' := Relation.upper_iff.1 hb
  obtain ⟨a, ha⟩ := (min s0 y).exists_lower
  have ha' := Relation.lower_iff.1 ha
  rcases lt_or_gt_of_ne hs0y with hlt | hlt
  · refine ⟨b, (sameSide_iff_mem_upperBounds hy hs0 hlt _).2 fun s hs => ?_⟩
    have hyU : y ∈ upperBounds S := by
      rcases isBlock_iff_bound.1 hy with h | h
      · exact h
      · exact absurd (h hs0) (not_le.2 hlt)
    exact le_trans (hyU hs) (le_trans (le_max_right _ _) hb')
  · -- `y` is a lower bound: the same argument for the reversed order
    have hyL : y ∈ lowerBounds S := by
      rcases isBlock_iff_bound.1 hy with h | h
      · exact absurd (h hs0) (not_le.2 hlt)
      · exact h
    have haL : Relation.ofPoint a ∈ lowerBounds S := fun s hs =>
      le_trans ha' (le_trans (min_le_right _ _) (hyL hs))
    refine ⟨a, isBlock_iff_bound.2 (Or.inr hyL), isBlock_iff_bound.2 (Or.inr haL), ?_, ?_, ?_⟩
    · intro e he p hp q hq hs
      have h1 := hyL he; have h2 := haL he
      rw [sbet_iff_lt] at hs
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
      grind
    · intro f hf
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
      rcases hf with rfl | rfl
      · exact isBlock_iff_bound.2 (Or.inr hyL)
      · exact isBlock_iff_bound.2 (Or.inr haL)
    · intro p hp q hq
      have hp' : p ∈ lowerBounds S := by
        have := hp.2; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
        rcases this with rfl | rfl <;> assumption
      have hq' : q ∈ lowerBounds S := by
        have := hq.2; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
        rcases this with rfl | rfl <;> assumption
      exact le_antisymm (hp' hq.1) (hq' hp.1)

end DedekindRelations
