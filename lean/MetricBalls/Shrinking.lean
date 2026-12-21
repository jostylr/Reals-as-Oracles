import MetricBalls.Independence

/-!
# Shrinking in place of Fine (Section 3 of `metric.tex`)

The paper lists Shrinking as the fourth property of a locating family: there is a factor
`0 < s < 1` such that every member of radius `r` has a companion member of radius at most
`s r`.  Lemma 3.1 (Fine) says that Existence and Shrinking together are the same as having
members of radius less than any `ε > 0`, which is the field `fine` of `LocatingFamily`.  So
the structure checked in `Basic.lean` is the paper's locating family.

With Shrinking the five properties are independent, the empty set being the example for
Existence.  The last example shows that the factor cannot be dropped.
-/

namespace MetricBalls

open Set Ball

set_option linter.unusedSectionVars false

variable {E : Type*} [MetricSpace E]

/-- Shrinking. -/
def PShrinking (S : Set (Ball E)) : Prop :=
  ∃ s : ℝ, 0 < s ∧ s < 1 ∧ ∀ A ∈ S, ∃ B ∈ S, B.2 ≤ s * A.2

/-- Lemma 3.1 (Fine): Existence and Shrinking hold exactly when there are members of radius
less than any `ε > 0`. -/
theorem fine_iff_existence_shrinking {S : Set (Ball E)} :
    PFine S ↔ PExistence S ∧ PShrinking S := by
  constructor
  · intro h
    refine ⟨existence_of_fine h, 1 / 2, by norm_num, by norm_num, fun A hA => ?_⟩
    by_cases hr : 0 < A.2
    · obtain ⟨B, hB, hlt⟩ := h (1 / 2 * A.2) (by positivity)
      exact ⟨B, hB, hlt.le⟩
    · exact ⟨A, hA, by linarith⟩
  · rintro ⟨⟨A, hA⟩, s, hs0, hs1, hS⟩ ε hε
    have iter : ∀ n : ℕ, ∃ B ∈ S, B.2 ≤ s ^ n * A.2 := by
      intro n
      induction n with
      | zero => exact ⟨A, hA, by simp⟩
      | succ n ih =>
        obtain ⟨B, hB, hBr⟩ := ih
        obtain ⟨C, hC, hCr⟩ := hS B hB
        refine ⟨C, hC, hCr.trans ?_⟩
        rw [pow_succ']
        nlinarith
    have hpos : 0 < ε / (|A.2| + 1) := by positivity
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos hs1
    obtain ⟨B, hB, hBr⟩ := iter n
    refine ⟨B, hB, lt_of_le_of_lt hBr ?_⟩
    have h1 : s ^ n * A.2 ≤ s ^ n * (|A.2| + 1) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith [le_abs_self A.2]
    have h2 : s ^ n * (|A.2| + 1) < ε := by
      rw [lt_div_iff₀ (by positivity)] at hn
      exact hn
    linarith

/-- The factor may be taken to be `1/2`. -/
theorem shrinking_half {S : Set (Ball E)} (hne : PExistence S) (h : PShrinking S) :
    ∀ A ∈ S, ∃ B ∈ S, B.2 ≤ 1 / 2 * A.2 := by
  intro A hA
  have hf := fine_iff_existence_shrinking.mpr ⟨hne, h⟩
  by_cases hr : 0 < A.2
  · obtain ⟨B, hB, hlt⟩ := hf (1 / 2 * A.2) (by positivity)
    exact ⟨B, hB, hlt.le⟩
  · exact ⟨A, hA, by linarith⟩

/-- Existence: the empty set satisfies the other four. -/
theorem independence_existence :
    let S : Set (Ball E) := ∅
    PConsistency S ∧ PMeeting S ∧ PShrinking S ∧ PClosed S ∧ ¬ PExistence S := by
  refine ⟨?_, ?_, ⟨1 / 2, by norm_num, by norm_num, ?_⟩, ?_, Set.not_nonempty_empty⟩
  · intro A B hB; exact absurd hB (Set.notMem_empty _)
  · intro A hA; exact absurd hA (Set.notMem_empty _)
  · intro A hA; exact absurd hA (Set.notMem_empty _)
  · intro c r _ h
    exact h (r + 1) (by linarith)

variable {p q : E}

/-- Consistency, with Shrinking in place of Fine. -/
theorem independence_consistency_shrinking (hpq : q ≠ p) :
    let S : Set (Ball E) := {A | A.1 = p ∧ 0 ≤ A.2}
    PExistence S ∧ PMeeting S ∧ PShrinking S ∧ PClosed S ∧ ¬ PConsistency S := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := independence_consistency hpq
  exact ⟨h1, h2, (fine_iff_existence_shrinking.mp h3).2, h4, h5⟩

/-- Meeting, with Shrinking in place of Fine. -/
theorem independence_meeting_shrinking (hpq : q ≠ p) :
    let S : Set (Ball E) := {A | 0 ≤ A.2}
    PExistence S ∧ PConsistency S ∧ PShrinking S ∧ PClosed S ∧ ¬ PMeeting S := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := independence_meeting hpq
  exact ⟨h1, h2, (fine_iff_existence_shrinking.mp h3).2, h4, h5⟩

/-- Shrinking: the balls `c[r]` with `r ≥ d(c, p) + 1` satisfy the other four and fail it. -/
theorem independence_shrinking (p : E) :
    let S : Set (Ball E) := {A | dist A.1 p + 1 ≤ A.2}
    PExistence S ∧ PConsistency S ∧ PMeeting S ∧ PClosed S ∧ ¬ PShrinking S := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := independence_fine p
  exact ⟨h1, h2, h3, h4, fun h => h5 (fine_iff_existence_shrinking.mpr ⟨h1, h⟩)⟩

/-- Closed, with Shrinking in place of Fine. -/
theorem independence_closed_shrinking (p : E) :
    let S : Set (Ball E) := {A | dist A.1 p < A.2}
    PExistence S ∧ PConsistency S ∧ PMeeting S ∧ PShrinking S ∧ ¬ PClosed S := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := independence_closed p
  exact ⟨h1, h2, h3, (fine_iff_existence_shrinking.mp h4).2, h5⟩

/-- The factor in Shrinking cannot be dropped.  In `ℚ`, the balls `c[r]` with
`r ≥ |c - √2| + 1` satisfy Existence, Consistency, Meeting and Closed, every member has a
strictly smaller member, and every member has radius greater than `1`. -/
theorem strictly_smaller_example :
    let S : Set (Ball ℚ) := {A | |(A.1 : ℝ) - √2| + 1 ≤ A.2}
    PExistence S ∧ PConsistency S ∧ PMeeting S ∧ PClosed S ∧
      (∀ A ∈ S, ∃ B ∈ S, B.2 < A.2) ∧ (∀ A ∈ S, 1 < A.2) ∧ ¬ PShrinking S := by
  intro S
  have hirr : ∀ c : ℚ, 0 < |(c : ℝ) - √2| := fun c =>
    abs_pos.mpr (sub_ne_zero.mpr (fun h => irrational_sqrt_two.ne_rat c h.symm))
  have hex : PExistence S :=
    ⟨((0 : ℚ), |((0 : ℚ) : ℝ) - √2| + 1), show |((0 : ℚ) : ℝ) - √2| + 1 ≤ _ from le_refl _⟩
  have hbig : ∀ A ∈ S, 1 < A.2 := fun A hA => by
    have := hirr A.1
    have hA' : |(A.1 : ℝ) - √2| + 1 ≤ A.2 := hA
    linarith
  refine ⟨hex, ?_, ?_, ?_, ?_, hbig, ?_⟩
  · intro A B hB hAB
    have hB' : |(B.1 : ℝ) - √2| + 1 ≤ B.2 := hB
    have hAB' : |(A.1 : ℝ) - B.1| + B.2 ≤ A.2 := by
      have := hAB; simp only [Encloses, Rat.dist_eq] at this; exact this
    have := abs_sub_le (A.1 : ℝ) B.1 √2
    show |(A.1 : ℝ) - √2| + 1 ≤ A.2
    linarith
  · intro A hA B hB
    have hA' : |(A.1 : ℝ) - √2| + 1 ≤ A.2 := hA
    have hB' : |(B.1 : ℝ) - √2| + 1 ≤ B.2 := hB
    have := abs_sub_le (A.1 : ℝ) √2 B.1
    rw [abs_sub_comm √2 (B.1 : ℝ)] at this
    simp only [Meets, Rat.dist_eq]
    linarith
  · intro c r _ h
    show |(c : ℝ) - √2| + 1 ≤ r
    exact le_of_forall_gt_imp_ge_of_dense fun r' hr' => h r' hr'
  · intro A hA
    have hA' : |(A.1 : ℝ) - √2| + 1 ≤ A.2 := hA
    have hpos := hirr A.1
    obtain ⟨c, hc1, hc2⟩ := exists_rat_btwn (show √2 - |(A.1 : ℝ) - √2| < √2 by linarith)
    refine ⟨(c, |(c : ℝ) - √2| + 1), show |(c : ℝ) - √2| + 1 ≤ _ from le_refl _, ?_⟩
    have : |(c : ℝ) - √2| < |(A.1 : ℝ) - √2| := by
      rw [abs_lt]; constructor <;> linarith
    show |(c : ℝ) - √2| + 1 < A.2
    linarith
  · intro h
    obtain ⟨B, hB, hlt⟩ := fine_iff_existence_shrinking.mpr ⟨hex, h⟩ 1 one_pos
    have := hbig B hB
    linarith

end MetricBalls
