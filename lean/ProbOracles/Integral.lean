import ProbOracles.MonteCarlo
import ProbOracles.More
import ProbOracles.Functions
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.UniformOn

/-!
# Monte Carlo integration as a confident generator (Section 8.1 of `probabilistic-oracles.tex`)

`riemann_bounds` and `riemann_fine` identify the number: the intervals between lower and upper
Riemann bounds of a function on the rationals contain the integral and become arbitrarily short.
`monteCarlo_generator` is the confident generator of the section, built on one sequence of
independent uniform draws for each mesh `2⁻ᴺ`, and `pi_generator` is the one for `π`.
-/

namespace ProbOracles

open MeasureTheory ProbabilityTheory Set intervalIntegral

/-! ### Riemann bounds -/

/-- The interval between a lower and an upper Riemann bound over `n` equal cells contains the
integral. -/
theorem riemann_bounds {f : ℝ → ℝ} (hf : Continuous f) {n : ℕ} (hn : 0 < n) {l u : ℕ → ℝ}
    (hl : ∀ j < n, ∀ t ∈ Icc ((j : ℝ) / n) (((j + 1 : ℕ) : ℝ) / n), l j ≤ f t ∧ f t ≤ u j) :
    (∑ j ∈ Finset.range n, l j) / n ≤ ∫ t in (0 : ℝ)..1, f t ∧
      ∫ t in (0 : ℝ)..1, f t ≤ (∑ j ∈ Finset.range n, u j) / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsum := sum_integral_adjacent_intervals (f := f) (μ := volume)
    (a := fun j : ℕ => (j : ℝ) / n) (n := n) fun j _ => hf.intervalIntegrable _ _
  simp only [Nat.cast_zero, zero_div, div_self hn'.ne'] at hsum
  have hle : ∀ j : ℕ, (j : ℝ) / n ≤ ((j + 1 : ℕ) : ℝ) / n := fun j => by
    push_cast; gcongr; linarith
  have hlen : ∀ j : ℕ, ((j + 1 : ℕ) : ℝ) / n - (j : ℝ) / n = 1 / n := fun j => by
    push_cast; field_simp; ring
  rw [← hsum, Finset.sum_div, Finset.sum_div]
  constructor
  · refine Finset.sum_le_sum fun j hj => ?_
    have := integral_mono_on (hle j) (intervalIntegrable_const (c := l j) (μ := volume))
      (hf.intervalIntegrable _ _) fun t ht => (hl j (Finset.mem_range.1 hj) t ht).1
    rw [intervalIntegral.integral_const, hlen, smul_eq_mul] at this
    linarith [show 1 / (n : ℝ) * l j = l j / n by ring]
  · refine Finset.sum_le_sum fun j hj => ?_
    have := integral_mono_on (hle j) (hf.intervalIntegrable _ _)
      (intervalIntegrable_const (c := u j) (μ := volume))
      fun t ht => (hl j (Finset.mem_range.1 hj) t ht).2
    rw [intervalIntegral.integral_const, hlen, smul_eq_mul] at this
    linarith [show 1 / (n : ℝ) * u j = u j / n by ring]

/-- For a function on the rationals with Lipschitz constant `L`, taking `g (j/n) ∓ L/n` as the
bounds on the cell `j` gives rational intervals of length `2 L / n`. -/
theorem riemann_fine {f : ℝ → ℝ} {g : ℚ → ℚ} {L : ℚ} (hfg : ∀ q : ℚ, f q = g q)
    (hL : ∀ u v, |f u - f v| ≤ L * |u - v|) {ε : ℚ} (hε : 0 < ε) :
    ∃ I : RI, I.len < ε ∧ I.Has (∫ t in (0 : ℝ)..1, f t) := by
  have hL0 : (0 : ℝ) ≤ L := by
    have := (abs_nonneg _).trans (hL 0 1); simpa using this
  have hL0' : 0 ≤ L := by exact_mod_cast hL0
  have hcont : Continuous f := by
    have : LipschitzWith ⟨L, hL0⟩ f := LipschitzWith.of_dist_le_mul fun u v => by
      rw [Real.dist_eq, Real.dist_eq]; exact hL u v
    exact this.continuous
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * L / ε)
  let n := m + 1
  have hn : 0 < n := m.succ_pos
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hbound := riemann_bounds hcont hn (l := fun j => (g (j / n) - L / n : ℚ))
    (u := fun j => (g (j / n) + L / n : ℚ)) (fun j _ t ht => by
      have h1 := hL t ((j / n : ℚ) : ℝ)
      have h2 : |t - ((j / n : ℚ) : ℝ)| ≤ 1 / n := by
        have e : ((j + 1 : ℕ) : ℝ) / n - (j : ℝ) / n = 1 / n := by push_cast; field_simp; ring
        push_cast
        rw [abs_of_nonneg (sub_nonneg.2 ht.1)]
        linarith [ht.2]
      have h3 := abs_le.1 (h1.trans (mul_le_mul_of_nonneg_left h2 hL0))
      rw [hfg, mul_one_div] at h3
      push_cast at h3 ⊢
      constructor <;> linarith [h3.1, h3.2])
  have hsum : ∀ s : ℚ, (∑ j ∈ Finset.range n, (g (j / n) + s)) / n =
      (∑ j ∈ Finset.range n, g (j / n)) / n + s := fun s => by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  refine ⟨⟨(∑ j ∈ Finset.range n, g (j / n)) / n - L / n,
    (∑ j ∈ Finset.range n, g (j / n)) / n + L / n, ?_⟩, ?_, ?_⟩
  · have : 0 ≤ L / n := by positivity
    linarith
  · change (∑ j ∈ Finset.range n, g (j / n)) / n + L / n - (_ - L / n) < ε
    have h1 : 2 * L / n < ε := by
      rw [div_lt_iff₀ hε] at hm
      rw [div_lt_iff₀ hn']
      have : (m : ℚ) < n := by exact_mod_cast m.lt_succ_self
      nlinarith
    have e : 2 * L / n = L / n + L / n := by ring
    linarith
  · have h1 := hsum (-(L / n))
    have h2 := hsum (L / n)
    simp only [← sub_eq_add_neg] at h1
    have e1 := congrArg (Rat.cast : ℚ → ℝ) h1
    have e2 := congrArg (Rat.cast : ℚ → ℝ) h2
    rw [Rat.cast_div, Rat.cast_sum, Rat.cast_natCast] at e1 e2
    exact ⟨e1.symm.trans_le hbound.1, hbound.2.trans_eq e2⟩

/-! ### The seeds: for each `N` a sequence of independent uniform cells among `2 ^ N` -/

/-- The seeds. -/
abbrev Cells : Type := (s : ℕ × ℕ) → Fin (2 ^ s.1)

instance (N : ℕ) : NeZero (2 ^ N) := ⟨by positivity⟩

/-- Independent uniform draws. -/
noncomputable abbrev cellLaw : Measure Cells :=
  Measure.infinitePi fun s : ℕ × ℕ => uniformOn (univ : Set (Fin (2 ^ s.1)))

theorem draw_uniform (N j : ℕ) (e : Fin (2 ^ N)) :
    cellLaw.real ((fun ω : Cells => ω (N, j)) ⁻¹' {e}) = 1 / ((2 ^ N : ℕ) : ℝ) := by
  rw [(measurePreserving_eval_infinitePi
    (fun s : ℕ × ℕ => uniformOn (univ : Set (Fin (2 ^ s.1)))) (N, j)).measureReal_preimage
      (measurableSet_singleton e).nullMeasurableSet, measureReal_def,
    uniformOn_univ]
  simp

theorem draw_indep (N k : ℕ) :
    iIndepFun (fun (j : Fin k) (ω : Cells) => ω (N, (j : ℕ))) cellLaw := by
  have h : iIndepFun (fun (s : ℕ × ℕ) (ω : Cells) => ω s) cellLaw :=
    iIndepFun_infinitePi (P := fun s : ℕ × ℕ => uniformOn (univ : Set (Fin (2 ^ s.1))))
      (X := fun _ s => s) fun _ => measurable_id
  exact h.precomp (g := fun j : Fin k => (N, (j : ℕ))) fun a b hab => by
    simpa [Fin.ext_iff] using hab

/-! ### The generator -/

/-- The mesh: `N` with `L h / 4 < ε / 8`. -/
theorem exists_mesh_pow {L ε : ℚ} (hε : 0 < ε) : ∃ N : ℕ, L / (4 * 2 ^ N) < ε / 8 := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (2 * L / ε) (one_lt_two (α := ℚ))
  refine ⟨N, ?_⟩
  rw [div_lt_iff₀ hε] at hN
  rw [div_lt_iff₀ (by positivity)]
  linarith

/-- The number of cells drawn. -/
noncomputable def draws (p : ℝ) (ε : ℚ) : ℕ := ⌈32 * Real.log (2 / p) / (ε : ℝ) ^ 2⌉₊ + 1

/-- The average of `g` at the midpoints of the first `k` drawn cells of the mesh `2⁻ᴺ`. -/
def sampleMean (g : ℚ → ℚ) (N k : ℕ) (ω : Cells) : ℚ :=
  (∑ j : Fin k, g (((ω (N, (j : ℕ)) : ℕ) + 1 / 2) / 2 ^ N)) / k

/-- The generator of Section 8.1: the halo of radius `ε/8 + L h/4` of the average, and `0 ∣ 0` on
the requests `ε ≤ 0`, which are not made. -/
noncomputable def mcGen (g : ℚ → ℚ) (L : ℚ) (hL : 0 ≤ L) (p : ℝ) (ε : ℚ) (ω : Cells) : RI :=
  if hε : 0 < ε then
    let N := (exists_mesh_pow (L := L) hε).choose
    ⟨sampleMean g N (draws p ε) ω - (ε / 8 + L / (4 * 2 ^ N)),
      sampleMean g N (draws p ε) ω + (ε / 8 + L / (4 * 2 ^ N)), by
        have : 0 ≤ L / (4 * 2 ^ N) := by positivity
        linarith⟩
  else RI.pt 0

/-- Section 8.1: Monte Carlo integration is a confident generator for the integral. -/
theorem monteCarlo_generator {f : ℝ → ℝ} {g : ℚ → ℚ} {L : ℚ} (hL0 : 0 ≤ L)
    (hfg : ∀ q : ℚ, f q = g q) (hL : ∀ u v, |f u - f v| ≤ L * |u - v|)
    (h01 : ∀ u, f u ∈ Icc (0 : ℝ) 1) :
    IsConfidentGen cellLaw (mcGen g L hL0) (∫ u in (0 : ℝ)..1, f u) := by
  intro p hp hp1
  constructor
  · intro ε hε _ ω
    have hN := (exists_mesh_pow (L := L) hε).choose_spec
    rw [mcGen, dite_eq_left hε]
    unfold RI.len
    simp only
    linarith
  · intro ε hε _
    set N := (exists_mesh_pow (L := L) hε).choose with hNdef
    have hεr : (0 : ℝ) < ε := by exact_mod_cast hε
    have hk : 0 < draws p ε := Nat.succ_pos _
    have hk' : (0 : ℝ) < draws p ε := by exact_mod_cast hk
    have h := monteCarlo (μ := cellLaw) hL h01 (n := 2 ^ N) (k := draws p ε) (by positivity) hk
      (fun j ω => ω (N, (j : ℕ))) (fun j => measurable_pi_apply _) (draw_indep N _)
      (fun j e => draw_uniform N j e) (t := ε / 8) (by positivity)
    refine le_trans (measureReal_mono ?_) (h.trans ?_)
    · intro ω hω hlt
      apply hω
      rw [mcGen, dite_eq_left hε]
      have e : ((sampleMean g N (draws p ε) ω : ℚ) : ℝ) =
          (∑ j : Fin (draws p ε), f (((ω (N, (j : ℕ)) : ℕ) + 1 / 2) / ((2 ^ N : ℕ) : ℝ))) /
            draws p ε := by
        unfold sampleMean
        push_cast
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← hfg]; push_cast; rfl
      rw [← e, abs_lt] at hlt
      unfold RI.Has
      simp only [← hNdef]
      push_cast at hlt ⊢
      constructor <;> linarith [hlt.1, hlt.2]
    · -- the number of draws suffices
      have h1 : 32 * Real.log (2 / p) / (ε : ℝ) ^ 2 ≤ draws p ε := by
        refine (Nat.le_ceil _).trans ?_
        rw [draws, Nat.cast_add, Nat.cast_one]; exact le_add_of_nonneg_right zero_le_one
      rw [div_le_iff₀ (by positivity)] at h1
      have h2 : -2 * (draws p ε : ℝ) * (ε / 8) ^ 2 ≤ -Real.log (2 / p) := by nlinarith
      calc 2 * Real.exp (-2 * (draws p ε : ℝ) * (ε / 8) ^ 2)
          ≤ 2 * Real.exp (-Real.log (2 / p)) := by gcongr
        _ = p := by
            rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp

/-- The integrand for `π / 4`. -/
theorem quarter_circle_lipschitz (u v : ℝ) :
    |1 / (1 + u ^ 2) - 1 / (1 + v ^ 2)| ≤ ((1 : ℚ) : ℝ) * |u - v| := by
  have h := arctan_integrand_lipschitz (abs_nonneg u) (abs_nonneg v)
  rw [sq_abs, sq_abs] at h
  rw [Rat.cast_one, one_mul]
  exact h.trans (abs_abs_sub_abs_le u v)

theorem integral_quarter_pi : ∫ u in (0 : ℝ)..1, 1 / (1 + u ^ 2) = Real.pi / 4 := by
  simp [Real.arctan_one]

/-- Section 8.1: the confident generator for `π`, the output at `ε / 4` multiplied by `4`. -/
theorem pi_generator :
    IsConfidentGen cellLaw
      (fun p ε ω => (mcGen (fun q => 1 / (1 + q ^ 2)) 1 zero_le_one p (ε / 4) ω).scale 4 four_pos)
      Real.pi := by
  intro p hp hp1
  have h := (monteCarlo_generator (f := fun u => 1 / (1 + u ^ 2)) (g := fun q => 1 / (1 + q ^ 2))
    zero_le_one (fun q => by push_cast; rfl) quarter_circle_lipschitz (fun u => by
      have : 0 ≤ u ^ 2 := sq_nonneg u
      exact ⟨by positivity, by rw [div_le_one (by positivity)]; linarith⟩) p hp hp1).scale
    (c := 4) four_pos
  rw [integral_quarter_pi] at h
  convert h using 1
  push_cast; ring

end ProbOracles
