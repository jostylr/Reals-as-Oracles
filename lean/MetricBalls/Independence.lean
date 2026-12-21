import MetricBalls.Basic

/-!
# The five properties one at a time (Section 3.2 of `metric.tex`)

The properties are stated for an arbitrary set of balls (pairs with nonnegative radius).
Four of the paper's five examples are checked.  The first one, the empty set for Existence,
does not work: Fine asks for a member of radius less than `ε`, so Fine implies Existence
(`existence_of_fine`), and Existence is not independent of the other four.
-/

namespace MetricBalls

open Set Ball

set_option linter.unusedSectionVars false

variable {E : Type*} [MetricSpace E]

/-- Existence. -/
def PExistence (S : Set (Ball E)) : Prop := S.Nonempty
/-- Consistency (for balls, that is, pairs with nonnegative radius). -/
def PConsistency (S : Set (Ball E)) : Prop := ∀ A B : Ball E, B ∈ S → A.Encloses B → A ∈ S
/-- Meeting. -/
def PMeeting (S : Set (Ball E)) : Prop := ∀ A ∈ S, ∀ B ∈ S, A.Meets B
/-- Fine. -/
def PFine (S : Set (Ball E)) : Prop := ∀ ε > 0, ∃ A ∈ S, A.2 < ε
/-- Closed. -/
def PClosed (S : Set (Ball E)) : Prop :=
  ∀ (c : E) (r : ℝ), 0 ≤ r → (∀ r' > r, (c, r') ∈ S) → (c, r) ∈ S

/-- Fine implies Existence, so the empty set does not satisfy "the other four". -/
theorem existence_of_fine {S : Set (Ball E)} (h : PFine S) : PExistence S := by
  obtain ⟨A, hA, _⟩ := h 1 one_pos
  exact ⟨A, hA⟩

theorem not_fine_empty : ¬ PFine (∅ : Set (Ball E)) := fun h => by
  exact Set.not_nonempty_empty (existence_of_fine h)

variable {p q : E}

/-- Consistency: the balls centered at `p` satisfy the other four and fail Consistency. -/
theorem independence_consistency (hpq : q ≠ p) :
    let S : Set (Ball E) := {A | A.1 = p ∧ 0 ≤ A.2}
    PExistence S ∧ PMeeting S ∧ PFine S ∧ PClosed S ∧ ¬ PConsistency S := by
  refine ⟨⟨(p, 0), rfl, le_rfl⟩, ?_, ?_, ?_, ?_⟩
  · rintro ⟨_, r⟩ ⟨rfl, hr⟩ ⟨_, r'⟩ ⟨rfl, hr'⟩
    simp only [Meets, dist_self]; simp only at hr hr'; linarith
  · exact fun ε hε => ⟨(p, 0), ⟨rfl, le_rfl⟩, hε⟩
  · intro c r hr h
    exact ⟨(h (r + 1) (by linarith)).1, hr⟩
  · intro h
    have := h (q, dist q p) (p, 0) ⟨rfl, le_rfl⟩ (by simp [Encloses])
    exact hpq this.1

/-- Meeting: the set of all balls satisfies the other four and fails Meeting. -/
theorem independence_meeting (hpq : q ≠ p) :
    let S : Set (Ball E) := {A | 0 ≤ A.2}
    PExistence S ∧ PConsistency S ∧ PFine S ∧ PClosed S ∧ ¬ PMeeting S := by
  refine ⟨⟨(p, 0), le_refl (0 : ℝ)⟩, ?_, ?_, ?_, ?_⟩
  · intro A B hB hAB
    have := dist_nonneg (x := A.1) (y := B.1)
    simp only [mem_ofPred_eq, Encloses] at *; linarith
  · exact fun ε hε => ⟨(p, 0), le_refl (0 : ℝ), hε⟩
  · intro c r hr _; exact hr
  · intro h
    exact hpq (point_meets_point.1 (h (q, 0) (le_refl (0 : ℝ)) (p, 0) (le_refl (0 : ℝ))))

/-- Fine: the balls `c[r]` with `r ≥ d(c, p) + 1` satisfy the other four and fail Fine. -/
theorem independence_fine (p : E) :
    let S : Set (Ball E) := {A | dist A.1 p + 1 ≤ A.2}
    PExistence S ∧ PConsistency S ∧ PMeeting S ∧ PClosed S ∧ ¬ PFine S := by
  refine ⟨⟨(p, 1), by simp⟩, ?_, ?_, ?_, ?_⟩
  · intro A B hB hAB
    have := dist_triangle A.1 B.1 p
    simp only [mem_ofPred_eq, Encloses] at *; linarith
  · intro A hA B hB
    have := dist_triangle A.1 p B.1
    have := dist_nonneg (x := A.1) (y := p)
    have := dist_nonneg (x := B.1) (y := p)
    rw [dist_comm p B.1] at *
    simp only [mem_ofPred_eq, Meets] at *; linarith
  · intro c r _ h
    simp only [mem_ofPred_eq] at *
    exact le_of_forall_gt_imp_ge_of_dense h
  · intro h
    obtain ⟨A, hA, hlt⟩ := h 1 one_pos
    have := dist_nonneg (x := A.1) (y := p)
    simp only [mem_ofPred_eq] at hA; linarith

/-- Closed: the balls `c[r]` with `r > d(c, p)` satisfy the other four and fail Closed. -/
theorem independence_closed (p : E) :
    let S : Set (Ball E) := {A | dist A.1 p < A.2}
    PExistence S ∧ PConsistency S ∧ PMeeting S ∧ PFine S ∧ ¬ PClosed S := by
  refine ⟨⟨(p, 1), by simp⟩, ?_, ?_, ?_, ?_⟩
  · intro A B hB hAB
    have := dist_triangle A.1 B.1 p
    simp only [mem_ofPred_eq, Encloses] at *; linarith
  · intro A hA B hB
    have := dist_triangle A.1 p B.1
    rw [dist_comm p B.1] at *
    simp only [mem_ofPred_eq, Meets] at *; linarith
  · exact fun ε hε => ⟨(p, ε / 2), by simp only [mem_ofPred_eq, dist_self]; linarith,
      by simp only; linarith⟩
  · intro h
    have := h p 0 le_rfl (fun r' hr' => by simpa using hr')
    simp at this

/-- The midpoint example: for two points at distance `1`, the balls of radius at least `1/2`
satisfy everything but Fine, and no point is in all of them. -/
theorem midpoint_example (hE : ∀ a b : E, a = b ∨ dist a b = 1) (hpq : dist p q = 1) :
    let S : Set (Ball E) := {A | 1 / 2 ≤ A.2}
    PExistence S ∧ PConsistency S ∧ PMeeting S ∧ PClosed S ∧ ¬ PFine S ∧
      ∀ a : E, ∃ A ∈ S, ¬ A.Has a := by
  refine ⟨⟨(p, 1 / 2), le_refl (1 / 2 : ℝ)⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro A B hB hAB
    have := dist_nonneg (x := A.1) (y := B.1)
    simp only [mem_ofPred_eq, Encloses] at *; linarith
  · intro A hA B hB
    simp only [mem_ofPred_eq, Meets] at *
    rcases hE A.1 B.1 with h | h
    · rw [h, dist_self]; linarith
    · rw [h]; linarith
  · intro c r _ h
    simp only [mem_ofPred_eq] at *
    exact le_of_forall_gt_imp_ge_of_dense h
  · intro h
    obtain ⟨A, hA, hlt⟩ := h (1 / 2) (by norm_num)
    simp only [mem_ofPred_eq] at hA; linarith
  · intro a
    rcases hE a p with rfl | h
    · exact ⟨(q, 1 / 2), le_refl (1 / 2 : ℝ), by simp only [Has]; rw [dist_comm, hpq]; norm_num⟩
    · exact ⟨(p, 1 / 2), le_refl (1 / 2 : ℝ), by simp only [Has]; rw [dist_comm, h]; norm_num⟩

end MetricBalls
