import LinearStructures.GridManifold
import LinearStructures.Observers
import LinearStructures.FlatMetric
import LinearStructures.Counts

/-!
# Examples and remarks in Sections 4, 5 and 7 of `spacetime.tex`

Which conditions fail for the crossing lines of Example 4.1, the grid of two observers in Example
4.2, the usual structure from the clocks of Example 5.2, and the passage from the integral of
Proposition 7.1 to finite counts of rational lines.
-/

namespace LinearStructures.Guarded

open Set Topology Filter

/-! ### Example 4.1 -/

/-- The readings `(f, g, h)` of the two copies of `ℚ`. -/
def crossRead (α : ℝ) (b : Bool) (q : ℚ) : ℝ × ℝ × ℝ :=
  if b then (q, q - α, q) else (q, α - q, q + 1)

/-- With the readings `f` and `g` alone Filling fails: some open rectangle with rational sides
contains no old point. -/
theorem crossing_not_filled (α : ℝ) : ∃ a₁ b₁ a₂ b₂ : ℚ, a₁ < b₁ ∧ a₂ < b₂ ∧
    ∀ b q, ¬ ((a₁ : ℝ) < (crossRead α b q).1 ∧ (crossRead α b q).1 < b₁ ∧
      (a₂ : ℝ) < (crossRead α b q).2.1 ∧ (crossRead α b q).2.1 < b₂) := by
  obtain ⟨a, h1, h2⟩ := exists_rat_btwn (sub_one_lt α)
  obtain ⟨b, h3, h4⟩ := exists_rat_btwn (lt_add_one α)
  refine ⟨a, b, 2, 3, by exact_mod_cast h2.trans h3, by norm_num, fun c q => ?_⟩
  rintro ⟨h5, h6, h7, h8⟩
  cases c <;> simp only [crossRead, ite_true, Bool.false_eq_true, ite_false] at h5 h6 h7 h8 <;>
    push_cast at h7 <;> linarith

/-- When the walls of `h` are added, Resolution fails for the chains of `f` and `g`.  There is a
pair of levels `s < t` of `h` that separates `A(q)` from `B(q)` for rational `q` near `α`, while no
finite list of pairs of levels of `f` and `g` does so for all of these `q`. -/
theorem crossing_not_resolved (α : ℝ) : ∃ s t : ℚ, s < t ∧ ∀ L : Finset (ℝ × ℝ), (∀ g ∈ L, g.1 < g.2) →
    ∀ ε > 0, ∃ q : ℚ, |q - α| < ε ∧
      (crossRead α true q).2.2 ≤ s ∧ (t : ℝ) ≤ (crossRead α false q).2.2 ∧
      ∀ g ∈ L, ∀ b c,
        ¬ ((crossRead α b q).1 ≤ g.1 ∧ g.2 ≤ (crossRead α c q).1) ∧
        ¬ ((crossRead α b q).2.1 ≤ g.1 ∧ g.2 ≤ (crossRead α c q).2.1) := by
  classical
  obtain ⟨s, h1, h2⟩ := exists_rat_btwn (show α < α + 1 / 2 by linarith)
  obtain ⟨t, h3, h4⟩ := exists_rat_btwn (show α + 1 / 2 < α + 1 by linarith)
  refine ⟨s, t, by exact_mod_cast h2.trans h3, fun L hL ε hε => ?_⟩
  obtain ⟨d, hd, hdL⟩ : ∃ d > 0, ∀ g ∈ L, d ≤ g.2 - g.1 := by
    rcases L.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, by simp⟩
    · exact ⟨L.inf' hne fun g => g.2 - g.1,
        (Finset.lt_inf'_iff hne).2 fun g hg => sub_pos.2 (hL g hg), fun g hg => Finset.inf'_le _ hg⟩
  obtain ⟨q, h5, h6⟩ := exists_rat_btwn (show α < min (min (s : ℝ) (α + ε)) (α + d / 2) by
    refine lt_min (lt_min h1 (by linarith)) (by linarith))
  rw [lt_min_iff, lt_min_iff] at h6
  obtain ⟨⟨h6, h7⟩, h8⟩ := h6
  refine ⟨q, by rw [abs_of_pos (by linarith)]; linarith, h6.le, ?_, fun g hg b c => ?_⟩
  · simp only [crossRead, Bool.false_eq_true, ite_false]; linarith
  · have h9 := hdL g hg
    constructor <;> rintro ⟨h10, h11⟩ <;> cases b <;> cases c <;>
      simp only [crossRead, ite_true, Bool.false_eq_true, ite_false] at h10 h11 <;> linarith

/-! ### Example 4.2 -/

/-- Spreading the labels in `(-2, 0)` over the line. -/
noncomputable def spread (x : ℝ) : ℝ := Real.tan (Real.pi / 2 * (x + 1))

theorem spread_mem {x : ℝ} (h : x ∈ Ioo (-2 : ℝ) 0) :
    Real.pi / 2 * (x + 1) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  have := Real.pi_pos
  constructor <;> nlinarith [h.1, h.2]

theorem spread_strictMono : StrictMonoOn spread (Ioo (-2) 0) := fun x hx y hy hxy =>
  Real.strictMonoOn_tan (spread_mem hx) (spread_mem hy)
    (mul_lt_mul_of_pos_left (by linarith) (by positivity))

/-- The two times, with their labels spread. -/
noncomputable def times (u : ℝ × ℝ) : Fin 2 → ℝ :=
  ![spread (u.1 - |u.2 - -1|), spread (u.1 - |u.2 - 1|)]

/-- The events between the observers with `|τ| + |z| < 1`. -/
def diamond : Set (ℝ × ℝ) := {u | |u.1| + |u.2| < 1}

theorem times_eq {u : ℝ × ℝ} (hu : u ∈ diamond) :
    u.1 - |u.2 - -1| = u.1 - u.2 - 1 ∧ u.1 - |u.2 - 1| = u.1 + u.2 - 1 ∧
      u.1 - |u.2 - -1| ∈ Ioo (-2 : ℝ) 0 ∧ u.1 - |u.2 - 1| ∈ Ioo (-2 : ℝ) 0 := by
  have h3 := le_abs_self u.2; have h4 := neg_abs_le u.2
  have h5 := abs_nonneg u.1
  have hu : |u.1| + |u.2| < 1 := hu
  have e1 : u.1 - |u.2 - -1| = u.1 - u.2 - 1 := by rw [abs_of_nonneg (by linarith)]; ring
  have e2 : u.1 - |u.2 - 1| = u.1 + u.2 - 1 := by rw [abs_of_nonpos (by linarith)]; ring
  refine ⟨e1, e2, ?_, ?_⟩
  · rw [e1]
    constructor <;> linarith [neg_abs_le (u.1 - u.2), le_abs_self (u.1 - u.2), abs_sub u.1 u.2]
  · rw [e2]
    constructor <;> linarith [neg_abs_le (u.1 + u.2), le_abs_self (u.1 + u.2), abs_add_le u.1 u.2]

theorem spread_surj (r : ℝ) : ∃ x ∈ Ioo (-2 : ℝ) 0, spread x = r := by
  have hpi := Real.pi_pos
  refine ⟨2 / Real.pi * Real.arctan r - 1, ⟨?_, ?_⟩, ?_⟩
  · have := Real.neg_pi_div_two_lt_arctan r
    have h1 : 2 / Real.pi * -(Real.pi / 2) < 2 / Real.pi * Real.arctan r := by gcongr
    have h2 : 2 / Real.pi * -(Real.pi / 2) = -1 := by field_simp
    linarith
  · have := Real.arctan_lt_pi_div_two r
    have h1 : 2 / Real.pi * Real.arctan r < 2 / Real.pi * (Real.pi / 2) := by gcongr
    have h2 : 2 / Real.pi * (Real.pi / 2) = 1 := by field_simp
    linarith
  · rw [spread, sub_add_cancel, ← mul_assoc, show Real.pi / 2 * (2 / Real.pi) = 1 by field_simp,
      one_mul, Real.tan_arctan]

theorem times_surj (y : Fin 2 → ℝ) : ∃ u ∈ diamond, times u = y := by
  obtain ⟨x₁, h1, h2⟩ := spread_surj (y 0)
  obtain ⟨x₂, h3, h4⟩ := spread_surj (y 1)
  have hu : ((x₁ + x₂) / 2 + 1, (x₂ - x₁) / 2) ∈ diamond := by
    change |(x₁ + x₂) / 2 + 1| + |(x₂ - x₁) / 2| < 1
    rcases abs_cases ((x₁ + x₂) / 2 + 1) with ⟨a, _⟩ | ⟨a, _⟩ <;>
      rcases abs_cases ((x₂ - x₁) / 2) with ⟨b, _⟩ | ⟨b, _⟩ <;> rw [a, b] <;>
      linarith [h1.1, h1.2, h3.1, h3.2]
  refine ⟨_, hu, ?_⟩
  obtain ⟨e1, e2, -, -⟩ := times_eq hu
  rw [times, e1, e2, show (x₁ + x₂) / 2 + 1 - (x₂ - x₁) / 2 - 1 = x₁ by ring,
    show (x₁ + x₂) / 2 + 1 + (x₂ - x₁) / 2 - 1 = x₂ by ring, h2, h4]
  funext i; fin_cases i <;> rfl

theorem continuousOn_spread : ContinuousOn spread (Ioo (-2) 0) := by
  refine Real.continuousOn_tan_Ioo.comp (f := fun x : ℝ => Real.pi / 2 * (x + 1)) (by fun_prop) ?_
  exact fun x hx => spread_mem hx

theorem continuousOn_times : ContinuousOn times diamond := by
  have h1 : ContinuousOn (fun u : ℝ × ℝ => spread (u.1 - |u.2 - -1|)) diamond :=
    continuousOn_spread.comp (by fun_prop) fun u hu => (times_eq hu).2.2.1
  have h2 : ContinuousOn (fun u : ℝ × ℝ => spread (u.1 - |u.2 - 1|)) diamond :=
    continuousOn_spread.comp (by fun_prop) fun u hu => (times_eq hu).2.2.2
  refine continuousOn_pi.2 fun i => ?_
  fin_cases i
  · exact h1
  · exact h2

theorem isOpen_diamond : IsOpen diamond :=
  isOpen_lt (f := fun u : ℝ × ℝ => |u.1| + |u.2|) (by fun_prop) continuous_const

/-- **Example 4.2.**  On the old events with `|τ| + |z| < 1` the times at which light must leave
the observers at `-1` and `1`, with the labels in `(-2, 0)` spread over the line, form a grid. -/
theorem observers_grid {S : Set (ℝ × ℝ)} (hS : Dense S) :
    let c : ↥(S ∩ diamond) → Fin 2 → ℝ := fun u => times u
    Function.Injective c ∧ Bounding (loChain c) ∧ Resolving (loChain c) ∧ Filled (loChain c) := by
  intro c
  refine ⟨fun u v h => ?_, loChain_bounding, loChain_resolving, loChain_filled fun y => ?_⟩
  · obtain ⟨a1, a2, a3, a4⟩ := times_eq u.2.2
    obtain ⟨b1, b2, b3, b4⟩ := times_eq v.2.2
    have h1 := spread_strictMono.injOn a3 b3 (congrFun h 0)
    have h2 := spread_strictMono.injOn a4 b4 (congrFun h 1)
    rw [a1, b1] at h1; rw [a2, b2] at h2
    exact Subtype.ext (Prod.ext (by linarith) (by linarith))
  · obtain ⟨u, hu, rfl⟩ := times_surj y
    rw [mem_closure_iff]
    intro U hU hz
    obtain ⟨p, ⟨hp1, hp2⟩, hpS⟩ := hS.inter_open_nonempty _
      (continuousOn_times.isOpen_inter_preimage isOpen_diamond hU) ⟨u, hu, hz⟩
    exact ⟨_, hp2, ⟨⟨p, hpS, hp1⟩, rfl⟩⟩

end LinearStructures.Guarded

namespace LinearStructures.Rulers

open Set Topology Filter
open scoped Manifold

/-- **Example 5.2.**  The structure given by the clocks is the usual one: every smooth grid of
clocks is a diffeomorphism between open sets of space-time and of `ℝ³`. -/
theorem clocks_usual {A : Set (ℝ × Pl)} (hA : Dense A) {Q : Set Pl} (hQ : Dense Q)
    {e : OpenPartialHomeomorph (ℝ × Pl) (Fin 3 → ℝ)} (he : (clocks Q).SmoothGrid A e) :
    ContDiffOn ℝ 1 e e.source ∧ ContDiffOn ℝ 1 e.symm e.target := by
  have key : ∀ e : OpenPartialHomeomorph (ℝ × Pl) (Fin 3 → ℝ), (clocks Q).Coord e →
      ContDiffOn ℝ 1 e e.source := fun e he => by
    refine contDiffOn_pi.2 fun i => ?_
    obtain ⟨k, hk, h⟩ := he i
    exact ContDiffOn.congr (fun w hw => (contDiffAt_clock (hk hw)).contDiffWithinAt) h
  refine ⟨key e he.coord, fun y hy => ContDiffAt.contDiffWithinAt ?_⟩
  set w := e.symm y with hw
  have hws : w ∈ e.source := e.map_target hy
  obtain ⟨a, h0, h1, h2⟩ := exists_three_mem hQ w.2
  obtain ⟨e₀, h3, h4, h5⟩ := clocks_grid hA h0 h1 h2
  obtain ⟨L, hL⟩ := clocks_deriv h1 h2
  have hL' : HasFDerivAt e₀ (L : (ℝ × Pl) →L[ℝ] (Fin 3 → ℝ)) w :=
    hL.congr_of_eventuallyEq (Eventually.of_forall fun z => funext fun i => h5 z i)
  have c1 : ContDiffAt ℝ 1 e₀.symm (e₀ w) :=
    e₀.contDiffAt_symm (e₀.map_source h4) (f₀' := L) (by rwa [e₀.left_inv h4])
      (by rw [e₀.left_inv h4]; exact (key e₀ h3.coord).contDiffAt (e₀.open_source.mem_nhds h4))
  have hsrc : y ∈ (e.symm ≫ₕ e₀).source := by simp [hy, ← hw, h4]
  have c2 : ContDiffAt ℝ 1 (e.symm ≫ₕ e₀) y :=
    (contDiffOn_change hA he h3.coord).contDiffAt ((e.symm ≫ₕ e₀).open_source.mem_nhds hsrc)
  have c3 : (e.symm ≫ₕ e₀) y = e₀ w := rfl
  refine (ContDiffAt.comp y (c3 ▸ c1) c2).congr_of_eventuallyEq ?_
  filter_upwards [(e.symm ≫ₕ e₀).open_source.mem_nhds hsrc] with z hz
  rw [OpenPartialHomeomorph.trans_source] at hz
  have : e.symm z ∈ e₀.source := hz.2
  simp [e₀.left_inv this]

end LinearStructures.Rulers

namespace LinearStructures.FlatMetric

open Set Counts MeasureTheory

/-! ### Proposition 7.1 as a limit of counts -/

/-- The width of the family of lines orthogonal to a direction is a multiple of a reading of an
integer vector `w`; the scaled count of its levels in the mesh `h` misses it by at most `h`. -/
theorem line_count {h : ℝ} (hh : 0 < h) {a b : ℤ} (hw : (a, b) ≠ 0) {θ : ℝ}
    (ha : (a : ℝ) = √((a : ℝ) ^ 2 + b ^ 2) * Real.cos θ)
    (hb : (b : ℝ) = √((a : ℝ) ^ 2 + b ^ 2) * Real.sin θ) (x y : ℝ) :
    |h / √((a : ℝ) ^ 2 + b ^ 2) * |(count h 0 (a * x + b * y) : ℝ)|
      - (|x * Real.cos θ + y * Real.sin θ|)| ≤ h := by
  set r := √((a : ℝ) ^ 2 + b ^ 2) with hr
  have h1 : (1 : ℝ) ≤ (a : ℝ) ^ 2 + b ^ 2 := by
    have : (1 : ℤ) ≤ a ^ 2 + b ^ 2 := by
      by_contra hc
      have h2 : a ^ 2 + b ^ 2 = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
      have h3 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
      have h4 : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
      exact hw (by simp [h3, h4])
    exact_mod_cast this
  have hr1 : 1 ≤ r := Real.one_le_sqrt.2 h1
  have hr0 : 0 < r := by linarith
  have e : |x * Real.cos θ + y * Real.sin θ| = |(a : ℝ) * x + b * y| / r := by
    rw [ha, hb, show r * Real.cos θ * x + r * Real.sin θ * y =
      r * (x * Real.cos θ + y * Real.sin θ) by ring, abs_mul, abs_of_pos hr0]
    field_simp
  have h2 := abs_count_sub_le hh 0 ((a : ℝ) * x + b * y)
  rw [sub_zero] at h2
  rw [e, div_mul_eq_mul_div, ← sub_div, abs_div, abs_of_pos hr0, div_le_iff₀ hr0,
    show h * |(count h 0 (a * x + b * y) : ℝ)| = |h * count h 0 (a * x + b * y)| by
      rw [abs_mul, abs_of_pos hh]]
  calc _ ≤ _ := abs_abs_sub_abs_le_abs_sub _ _
    _ ≤ h := h2
    _ ≤ h * r := by nlinarith

/-- **Proposition 7.1**, finite counts.  Divide `[0, π]` into cells, take in each an angle `θ j`
that is the direction of an integer vector, and weight by half the length of the cell.  The
counts of levels of mesh `h` approximate the Euclidean length, with an error of at most `π h / 2`
beyond that of the Riemann sum, which tends to zero with the cells. -/
theorem crofton_counts (x y : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ (m : ℕ) (t : ℕ → ℝ),
    Part 0 Real.pi m t → (∀ j < m, t (j + 1) - t j < δ) → ∀ θ : ℕ → ℝ,
      (∀ j < m, θ j ∈ Icc (t j) (t (j + 1))) → ∀ a b : ℕ → ℤ, (∀ j < m, (a j, b j) ≠ 0 ∧
        (a j : ℝ) = √((a j : ℝ) ^ 2 + (b j) ^ 2) * Real.cos (θ j) ∧
        (b j : ℝ) = √((a j : ℝ) ^ 2 + (b j) ^ 2) * Real.sin (θ j)) → ∀ h > 0,
      |∑ j ∈ Finset.range m, (t (j + 1) - t j) / 2 * (h / √((a j : ℝ) ^ 2 + (b j) ^ 2) *
          |(count h 0 (a j * x + b j * y) : ℝ)|) - √(x ^ 2 + y ^ 2)| ≤ ε + Real.pi * h / 2 := by
  have hpi := Real.pi_pos
  let F : ℝ → ℝ := fun θ => |x * Real.cos θ + y * Real.sin θ|
  have hF : Continuous F := by fun_prop
  obtain ⟨δ, hδ, H⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc (a := (0 : ℝ)) (b := Real.pi)).uniformContinuousOn_of_continuous hF.continuousOn)
    (2 * ε / Real.pi) (by positivity)
  refine ⟨δ, hδ, fun m t hp hm θ hθ a b hab h hh => ?_⟩
  have hFi : ∀ p q, IntervalIntegrable F volume p q := fun p q => hF.intervalIntegrable p q
  have hint : √(x ^ 2 + y ^ 2) = ∑ j ∈ Finset.range m, (∫ s in (t j)..(t (j + 1)), F s) / 2 := by
    rw [← Finset.sum_div, hp.sum_integral (hFi _ _)]
    change _ = (∫ θ in (0 : ℝ)..Real.pi, |x * Real.cos θ + y * Real.sin θ|) / 2
    rw [crofton]; ring
  have hlen : ε + Real.pi * h / 2 = ∑ j ∈ Finset.range m,
      (t (j + 1) - t j) * (ε / Real.pi + h / 2) := by
    rw [← Finset.sum_mul, hp.sum_length]; field_simp; ring
  rw [hint, hlen, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  have hj := Finset.mem_range.1 hj
  have hle := hp.mono j.le_succ
  have hle : t j ≤ t (j + 1) := hle
  have h1 := line_count hh (hab j hj).1 (hab j hj).2.1 (hab j hj).2.2 x y
  have h2 : |(t (j + 1) - t j) * F (θ j) - ∫ s in (t j)..(t (j + 1)), F s| ≤
      (t (j + 1) - t j) * (2 * ε / Real.pi) := by
    have e : (t (j + 1) - t j) * F (θ j) = ∫ _ in (t j)..(t (j + 1)), F (θ j) := by simp
    rw [e, ← intervalIntegral.integral_sub intervalIntegrable_const (hFi _ _)]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := t j) (b := t (j + 1))
      (f := fun s => F (θ j) - F s) (C := 2 * ε / Real.pi) fun s hs => by
        rw [uIoc_of_le hle] at hs
        have hs' : s ∈ Icc (t j) (t (j + 1)) := ⟨hs.1.le, hs.2⟩
        have sub : Icc (t j) (t (j + 1)) ⊆ Icc 0 Real.pi :=
          Icc_subset_Icc (hp.mem hj.le).1 (hp.mem hj).2
        have := H (θ j) (sub (hθ j hj)) s (sub hs') (by
          rw [Real.dist_eq, abs_lt]
          have := hm j hj
          constructor <;> linarith [(hθ j hj).1, (hθ j hj).2, hs'.1, hs'.2])
        rw [Real.dist_eq] at this
        exact this.le
    rw [abs_of_nonneg (by linarith : 0 ≤ t (j + 1) - t j), mul_comm] at this
    exact this
  have hnn : 0 ≤ t (j + 1) - t j := by linarith
  set c := h / √((a j : ℝ) ^ 2 + (b j) ^ 2) * |(count h 0 (a j * x + b j * y) : ℝ)|
  have h3 : |(t (j + 1) - t j) * c - (t (j + 1) - t j) * F (θ j)| ≤ (t (j + 1) - t j) * h := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hnn]; gcongr
  have e1 : (t (j + 1) - t j) * (2 * ε / Real.pi) = 2 * ((t (j + 1) - t j) * (ε / Real.pi)) := by ring
  rw [e1] at h2
  rw [abs_le] at h2 h3 ⊢
  constructor <;> linarith

/-- Directions of integer vectors occur in every interval of angles. -/
theorem exists_integer_direction {s t : ℝ} (hst : s < t) :
    ∃ θ ∈ Ioo s t, ∃ a b : ℤ, (a, b) ≠ 0 ∧ (a : ℝ) = √((a : ℝ) ^ 2 + b ^ 2) * Real.cos θ ∧
      (b : ℝ) = √((a : ℝ) ^ 2 + b ^ 2) * Real.sin θ := by
  -- a subinterval on which the cosine does not vanish
  obtain ⟨p, hp, hcos⟩ : ∃ p ∈ Ioo s t, Real.cos p ≠ 0 := by
    by_contra hc
    push Not at hc
    have hmem : ∀ p ∈ Ioo s t, Real.sin p = 0 := fun p hp => by
      have h1 : HasDerivAt Real.cos 0 p := (hasDerivAt_const p (0 : ℝ)).congr_of_eventuallyEq (by
        filter_upwards [Ioo_mem_nhds hp.1 hp.2] with z hz using hc z hz)
      have := h1.unique (Real.hasDerivAt_cos p)
      linarith
    have hm : (s + t) / 2 ∈ Ioo s t := ⟨by linarith, by linarith⟩
    have := Real.sin_sq_add_cos_sq ((s + t) / 2)
    rw [hc _ hm, hmem _ hm] at this
    norm_num at this
  have hO : IsOpen (Real.cos ⁻¹' {0}ᶜ ∩ Ioo s t) :=
    (Real.continuous_cos.isOpen_preimage _ isOpen_compl_singleton).inter isOpen_Ioo
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hO p ⟨hcos, hp⟩
  have hsub : ∀ z, |z - p| < δ → Real.cos z ≠ 0 ∧ z ∈ Ioo s t := fun z hz =>
    ⟨fun h => (hball (by rwa [Metric.mem_ball, Real.dist_eq])).1 h,
      (hball (by rwa [Metric.mem_ball, Real.dist_eq])).2⟩
  -- the tangent is strictly increasing there, so it takes a rational value
  have hIcc : ∀ z ∈ Icc p (p + δ / 2), |z - p| < δ := fun z hz => by
    rw [abs_of_nonneg (by linarith [hz.1])]; linarith [hz.2]
  have hc : ContinuousOn Real.tan (Icc p (p + δ / 2)) := fun z hz =>
    (Real.continuousAt_tan.2 (hsub z (hIcc z hz)).1).continuousWithinAt
  have hlt : Real.tan p < Real.tan (p + δ / 2) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc p (p + δ / 2)) hc (fun z hz => ?_)
      (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith)) (by linarith)
    rw [interior_Icc] at hz
    have := (hsub z (hIcc z (Ioo_subset_Icc_self hz))).1
    rw [Real.deriv_tan]; positivity
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn hlt
  obtain ⟨θ, hθ, hq⟩ := intermediate_value_Icc (by linarith) hc ⟨h1.le, h2.le⟩
  obtain ⟨hcθ, hmem⟩ := hsub θ (hIcc θ hθ)
  have hden : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  have hsin : Real.sin θ * q.den = Real.cos θ * q.num := by
    have h3 : Real.tan θ = q.num / q.den := by rw [hq]; exact_mod_cast (Rat.num_div_den q).symm
    rw [Real.tan_eq_sin_div_cos, div_eq_div_iff hcθ hden.ne'] at h3
    linarith
  have hns := Real.sin_sq_add_cos_sq θ
  have hd0 : (q.den : ℤ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
  -- choose the sign that gives the direction and not its opposite
  rcases lt_or_gt_of_ne hcθ with hneg | hpos
  · have hr : √(((-(q.den : ℤ) : ℤ) : ℝ) ^ 2 + ((-q.num : ℤ) : ℝ) ^ 2) = -(q.den / Real.cos θ) := by
      rw [Real.sqrt_eq_iff_mul_self_eq (by positivity)
        (by rw [neg_nonneg]; exact (div_neg_of_pos_of_neg hden hneg).le)]
      push_cast; field_simp
      nlinarith [congrArg (· ^ 2) hsin]
    refine ⟨θ, hmem, -(q.den : ℤ), -q.num, fun h => hd0 (by simpa using (Prod.mk.inj h).1), ?_, ?_⟩
    · rw [hr]; push_cast; field_simp
    · rw [hr]; push_cast; field_simp; linarith
  · have hr : √((((q.den : ℤ) : ℤ) : ℝ) ^ 2 + ((q.num : ℤ) : ℝ) ^ 2) = q.den / Real.cos θ := by
      rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
      push_cast; field_simp
      nlinarith [congrArg (· ^ 2) hsin]
    refine ⟨θ, hmem, (q.den : ℤ), q.num, fun h => hd0 (Prod.mk.inj h).1, ?_, ?_⟩
    · rw [hr, Int.cast_natCast]; field_simp
    · rw [hr]; field_simp; linarith

/-- In the metric `|x| + |y|` both of the other corners of a square lie on shortest paths between
opposite corners, and a shortest path along one side can be continued straight ahead or around the
corner. -/
theorem corner_paths {s : ℝ} (hs : 0 ≤ s) :
    let d : ℝ × ℝ → ℝ × ℝ → ℝ := fun p q => |p.1 - q.1| + |p.2 - q.2|
    d (0, 0) (s, 0) + d (s, 0) (s, s) = d (0, 0) (s, s) ∧
    d (0, 0) (0, s) + d (0, s) (s, s) = d (0, 0) (s, s) ∧
    d (0, 0) (s, 0) + d (s, 0) (2 * s, 0) = d (0, 0) (2 * s, 0) := by
  simp only [zero_sub, sub_self, abs_neg, abs_zero]
  rw [show s - 2 * s = -s by ring, abs_neg, abs_of_nonneg hs, abs_of_nonneg (by linarith : 0 ≤ 2 * s)]
  refine ⟨by ring, by ring, by ring⟩

end LinearStructures.FlatMetric
