import MetricBalls.Completion

/-!
# A local test for extending a function (Section 7 of `metric.tex`)

A function `f : E → M` extends to the completions, continuously at every point outside a chosen set
`A` of old points, exactly when small balls of each such point have centers with close images.
-/

namespace MetricBalls

open Set Filter Topology LocatingFamily

variable {E M : Type*} [MetricSpace E] [MetricSpace M]

/-- The test at `x`: the centers of small `x`-balls have images within `ε` of each other. -/
def LocalTest (f : E → M) (x : LocatingFamily E) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ B ∈ x, ∀ C ∈ x, B.2 < δ → C.2 < δ → dist (f B.1) (f C.1) ≤ ε

/-- The centers of `x`-balls of radius below `δ` are the old points at distance less than `δ`. -/
theorem center_iff {x : LocatingFamily E} {c : E} {δ : ℝ} :
    (∃ B ∈ x, B.2 < δ ∧ B.1 = c) ↔ dist (point c) x < δ := by
  constructor
  · rintro ⟨⟨c, r⟩, hB, hr, rfl⟩
    exact (mem_iff_dist.1 hB).trans_lt hr
  · exact fun h => ⟨(c, dist (point c) x), mem_iff_dist.2 le_rfl, h, rfl⟩

theorem localTest_iff {f : E → M} {x : LocatingFamily E} : LocalTest f x ↔
    ∀ ε > 0, ∃ δ > 0, ∀ b c, dist (point b) x < δ → dist (point c) x < δ → dist (f b) (f c) ≤ ε := by
  refine forall₂_congr fun ε _ => exists_congr fun δ => and_congr_right fun _ => ⟨?_, ?_⟩
  · intro h b c hb hc
    obtain ⟨B, hB, hr, rfl⟩ := center_iff.2 hb
    obtain ⟨C, hC, hr', rfl⟩ := center_iff.2 hc
    exact h B hB C hC hr hr'
  · intro h B hB C hC hr hr'
    exact h _ _ (center_iff.1 ⟨B, hB, hr, rfl⟩) (center_iff.1 ⟨C, hC, hr', rfl⟩)

/-- Necessity. -/
theorem localTest_of_continuousAt {f : E → M} {g : LocatingFamily E → LocatingFamily M}
    (hg : ∀ p, g (point p) = point (f p)) {x : LocatingFamily E} (hx : ContinuousAt g x) :
    LocalTest f x := by
  refine localTest_iff.2 fun ε hε => ?_
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 hx (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun b c hb hc => ?_⟩
  have h1 := h hb
  have h2 := h hc
  rw [hg] at h1 h2
  rw [← dist_point]
  linarith [dist_triangle_right (point (f b)) (point (f c)) (g x)]

/-- **Constructed value.**  Where the test holds there is exactly one point of the completion of `M`
approached by the images of the nearby old points. -/
theorem exists_value {f : E → M} {x : LocatingFamily E} (h : LocalTest f x) :
    ∃ y : LocatingFamily M, ∀ ε > 0, ∃ δ > 0, ∀ c, dist (point c) x < δ →
      dist (point (f c)) y ≤ ε := by
  rw [localTest_iff] at h
  have near : ∀ δ > 0, ∃ c, dist (point c) x < δ := fun δ hδ => by
    obtain ⟨c, hc⟩ := x.exists_dist_point_lt hδ
    exact ⟨c, by rwa [dist_comm]⟩
  -- the balls of radius `ε` about the images of the centers of a successful pair
  let F : FineFamily M :=
    { balls := {A | 0 < A.2 ∧ ∃ δ > 0, (∀ b c, dist (point b) x < δ → dist (point c) x < δ →
        dist (f b) (f c) ≤ A.2) ∧ ∃ c, dist (point c) x < δ ∧ A.1 = f c}
      nonneg := fun A hA => hA.1.le
      meeting := by
        rintro ⟨_, ε⟩ ⟨_, δ, hδ, h1, b, hb, rfl⟩ ⟨_, ε'⟩ ⟨_, δ', hδ', h2, c, hc, rfl⟩
        obtain ⟨d, hd⟩ := near (min δ δ') (lt_min hδ hδ')
        have h3 := h1 b d hb (hd.trans_le (min_le_left _ _))
        have h4 := h2 c d hc (hd.trans_le (min_le_right _ _))
        exact Ball.meets_of_common (q := f d) h3 h4
      fine := fun ε hε => by
        obtain ⟨δ, hδ, h1⟩ := h (ε / 2) (half_pos hε)
        obtain ⟨c, hc⟩ := near δ hδ
        exact ⟨(f c, ε / 2), ⟨half_pos hε, δ, hδ, h1, c, hc, rfl⟩, half_lt_self hε⟩ }
  refine ⟨F.gen, fun ε hε => ?_⟩
  obtain ⟨δ, hδ, h1⟩ := h ε hε
  exact ⟨δ, hδ, fun c hc => mem_iff_dist.1 (F.subset_gen ⟨hε, δ, hδ, h1, c, hc, rfl⟩)⟩

/-- **A local test, with exceptions at the old points of `A`.**  `f` has an extension to the
completions that is continuous at every point other than the roots of elements of `A` exactly when
the test holds at each of those points. -/
theorem extension_iff (f : E → M) (A : Set E) :
    (∃ g : LocatingFamily E → LocatingFamily M, (∀ p, g (point p) = point (f p)) ∧
      ∀ x, (∀ a ∈ A, x ≠ point a) → ContinuousAt g x) ↔
    ∀ x, (∀ a ∈ A, x ≠ point a) → LocalTest f x := by
  classical
  refine ⟨fun ⟨g, hg, hc⟩ x hx => localTest_of_continuousAt hg (hc x hx), fun H => ?_⟩
  have hv : ∀ x : LocatingFamily E, ∃ y : LocatingFamily M, (∀ p, x = point p → y = point (f p)) ∧
      ((∀ a ∈ A, x ≠ point a) → ∀ ε > 0, ∃ δ > 0, ∀ c, dist (point c) x < δ →
        dist (point (f c)) y ≤ ε) := by
    intro x
    by_cases hx : ∀ a ∈ A, x ≠ point a
    · obtain ⟨y, hy⟩ := exists_value (H x hx)
      refine ⟨y, fun p hp => ?_, fun _ => hy⟩
      refine (dist_le_zero.1 (le_of_forall_pos_le_add fun ε hε => ?_)).symm
      obtain ⟨δ, hδ, h⟩ := hy ε hε
      simpa using h p (by rw [hp, dist_self]; exact hδ)
    · push Not at hx
      obtain ⟨a, ha, rfl⟩ := hx
      exact ⟨point (f a), fun p hp => by rw [point_injective hp], fun h => absurd rfl (h a ha)⟩
  choose g hg hg' using hv
  refine ⟨g, fun p => hg _ p rfl, fun x hx => Metric.continuousAt_iff.2 fun ε hε => ?_⟩
  obtain ⟨δ, hδ, h⟩ := hg' x hx (ε / 3) (by linarith)
  refine ⟨δ / 2, half_pos hδ, fun {y} hy => ?_⟩
  -- an old point near `y`, with image near the value at `y`
  obtain ⟨c, hc1, hc2⟩ : ∃ c, dist (point c) y < δ / 2 ∧ dist (point (f c)) (g y) ≤ ε / 3 := by
    by_cases hy' : ∃ p, y = point p
    · obtain ⟨p, rfl⟩ := hy'
      refine ⟨p, by rw [dist_self]; exact half_pos hδ, ?_⟩
      rw [hg _ p rfl, dist_self]; linarith
    · push Not at hy'
      obtain ⟨δ', hδ', h'⟩ := hg' y (fun a _ => hy' a) (ε / 3) (by linarith)
      obtain ⟨c, hc⟩ := y.exists_dist_point_lt (lt_min hδ' (half_pos hδ))
      rw [dist_comm] at hc
      exact ⟨c, hc.trans_le (min_le_right _ _), h' c (hc.trans_le (min_le_left _ _))⟩
  have h1 := h c (by linarith [dist_triangle (point c) y x])
  linarith [dist_triangle_left (g y) (g x) (point (f c))]

/-- The extension is unique, even with the exceptions. -/
theorem extension_unique {f : E → M} {A : Set E} {g g' : LocatingFamily E → LocatingFamily M}
    (hg : ∀ p, g (point p) = point (f p)) (hg' : ∀ p, g' (point p) = point (f p))
    (hc : ∀ x, (∀ a ∈ A, x ≠ point a) → ContinuousAt g x)
    (hc' : ∀ x, (∀ a ∈ A, x ≠ point a) → ContinuousAt g' x) : g = g' := by
  funext x
  by_cases hx : ∃ p, x = point p
  · obtain ⟨p, rfl⟩ := hx
    rw [hg, hg']
  · push Not at hx
    refine eq_of_forall_dist_le fun ε hε => ?_
    obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 (hc x fun a _ => hx a) (ε / 2) (half_pos hε)
    obtain ⟨δ', hδ', h'⟩ := Metric.continuousAt_iff.1 (hc' x fun a _ => hx a) (ε / 2) (half_pos hε)
    obtain ⟨c, hcx⟩ := x.exists_dist_point_lt (lt_min hδ hδ')
    rw [dist_comm] at hcx
    have h1 := h (hcx.trans_le (min_le_left _ _))
    have h2 := h' (hcx.trans_le (min_le_right _ _))
    rw [hg] at h1
    rw [hg'] at h2
    linarith [dist_triangle_left (g x) (g' x) (point (f c))]

/-- For `A = ∅`: continuous extension without a global modulus. -/
theorem continuous_extension_iff (f : E → M) :
    (∃ g : LocatingFamily E → LocatingFamily M, Continuous g ∧ ∀ p, g (point p) = point (f p)) ↔
      ∀ x, LocalTest f x := by
  have := extension_iff f ∅
  simp only [mem_empty_iff_false, false_imp_iff, implies_true, true_imp_iff] at this
  rw [← this]
  exact exists_congr fun g => by rw [continuous_iff_continuousAt, and_comm]

/-- Squaring on `ℚ` passes the test everywhere. -/
theorem localTest_sq (x : LocatingFamily ℚ) : LocalTest (fun q : ℚ => q ^ 2) x := by
  refine localTest_iff.2 fun ε hε => ?_
  obtain ⟨p, hp⟩ := x.exists_dist_point_lt one_pos
  rw [dist_comm] at hp
  set K : ℝ := 2 * (|(p : ℝ)| + 2) with hK
  have hK0 : 0 < K := by positivity
  refine ⟨min 1 (ε / (2 * K)), lt_min one_pos (by positivity), fun b c hb hc => ?_⟩
  have hbd : ∀ b : ℚ, dist (point b) x < min 1 (ε / (2 * K)) → |(b : ℝ)| ≤ |(p : ℝ)| + 2 := by
    intro b hb
    have h1 : dist (point b) (point p) < 2 := by
      linarith [dist_triangle_right (point b) (point p) x, hb.trans_le (min_le_left _ _)]
    rw [dist_point, Rat.dist_eq] at h1
    have := abs_sub_abs_le_abs_sub (b : ℝ) p
    linarith
  have h1 : |(b : ℝ) - c| < ε / K := by
    have h2 : dist (point b) (point c) < ε / K := by
      have e : ε / K = ε / (2 * K) + ε / (2 * K) := by field_simp; ring
      linarith [dist_triangle_right (point b) (point c) x, hb.trans_le (min_le_right _ _),
        hc.trans_le (min_le_right _ _)]
    rwa [dist_point, Rat.dist_eq] at h2
  rw [Rat.dist_eq]
  push_cast
  rw [show (b : ℝ) ^ 2 - c ^ 2 = (b + c) * (b - c) by ring, abs_mul]
  have h3 : |(b : ℝ) + c| ≤ K := (abs_add_le _ _).trans (by linarith [hbd b hb, hbd c hc])
  calc |(b : ℝ) + c| * |(b : ℝ) - c| ≤ K * (ε / K) := by gcongr
    _ = ε := by field_simp

end MetricBalls
