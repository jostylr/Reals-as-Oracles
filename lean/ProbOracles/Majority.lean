import ProbOracles.Basic

/-!
# The majority hull and amplification (Section 6 of `probabilistic-oracles.tex`)
-/

namespace ProbOracles

open MeasureTheory Set RI ProbabilityTheory
open scoped NNReal

set_option linter.unusedSectionVars false

section Hull

variable {ι : Type*} [Fintype ι]

/-- The indices of the intervals that contain the rational `q`. -/
noncomputable def holders (J : ι → RI) (q : ℚ) : Finset ι :=
  open Classical in Finset.univ.filter fun j => (J j).lo ≤ q ∧ q ≤ (J j).hi

theorem mem_holders {J : ι → RI} {q : ℚ} {j : ι} :
    j ∈ holders J q ↔ (J j).lo ≤ q ∧ q ≤ (J j).hi := by
  unfold holders; simp

/-- `q` lies in more than half of the intervals: `q` is in the set `M` of Definition 6.1. -/
def InMaj (J : ι → RI) (q : ℚ) : Prop := Fintype.card ι < 2 * (holders J q).card

/-- `H` is the hull of the set `M`: its ends are in `M` and it contains `M`. -/
structure IsMajHull (J : ι → RI) (H : RI) : Prop where
  lo_mem : InMaj J H.lo
  hi_mem : InMaj J H.hi
  hull : ∀ q, InMaj J q → H.lo ≤ q ∧ q ≤ H.hi

/-- A point common to a set `S` of more than half of the intervals is in `M`. -/
theorem inMaj_of_subset {J : ι → RI} {q : ℚ} {S : Finset ι} (hS : Fintype.card ι < 2 * S.card)
    (h : ∀ j ∈ S, (J j).lo ≤ q ∧ q ≤ (J j).hi) : InMaj J q := by
  unfold InMaj
  have : S.card ≤ (holders J q).card :=
    Finset.card_le_card fun j hj => mem_holders.2 (h j hj)
  omega

/-- Lemma 6.2 (a): the majority hull is no longer than one of the intervals. -/
theorem IsMajHull.len_le {J : ι → RI} {H : RI} (hH : IsMajHull J H) : ∃ j, H.len ≤ (J j).len := by
  classical
  have h1 := hH.lo_mem
  have h2 := hH.hi_mem
  unfold InMaj at h1 h2
  have hcard := Finset.card_union_add_card_inter (holders J H.lo) (holders J H.hi)
  have hle : (holders J H.lo ∪ holders J H.hi).card ≤ Fintype.card ι := Finset.card_le_univ _
  have hpos : 0 < (holders J H.lo ∩ holders J H.hi).card := by omega
  obtain ⟨j, hj⟩ := Finset.card_pos.1 hpos
  rw [Finset.mem_inter, mem_holders, mem_holders] at hj
  refine ⟨j, ?_⟩
  unfold RI.len
  linarith [hj.1.1, hj.2.2]

/-- Lemma 6.2 (b): if more than half of the intervals are `x`-intervals, so is the majority
hull. -/
theorem IsMajHull.has {J : ι → RI} {H : RI} (hH : IsMajHull J H) {x : ℝ} {S : Finset ι}
    (hS : Fintype.card ι < 2 * S.card) (hx : ∀ j ∈ S, (J j).Has x) : H.Has x := by
  have hne : S.Nonempty := by
    by_contra h0; rw [Finset.not_nonempty_iff_eq_empty] at h0; rw [h0] at hS; simp at hS
  obtain ⟨ja, hja, ha⟩ := Finset.exists_mem_eq_sup' hne fun j => (J j).lo
  obtain ⟨jb, hjb, hb⟩ := Finset.exists_mem_eq_inf' hne fun j => (J j).hi
  set a := S.sup' hne fun j => (J j).lo with hadef
  set b := S.inf' hne fun j => (J j).hi with hbdef
  have hax : (a : ℝ) ≤ x := by rw [ha]; exact (hx ja hja).1
  have hxb : x ≤ (b : ℝ) := by rw [hb]; exact (hx jb hjb).2
  have hab : a ≤ b := by exact_mod_cast hax.trans hxb
  have hla : ∀ j ∈ S, (J j).lo ≤ a := fun j hj => Finset.le_sup' (fun j => (J j).lo) hj
  have hbh : ∀ j ∈ S, b ≤ (J j).hi := fun j hj => Finset.inf'_le (fun j => (J j).hi) hj
  have hMa : InMaj J a := inMaj_of_subset hS fun j hj => ⟨hla j hj, hab.trans (hbh j hj)⟩
  have hMb : InMaj J b := inMaj_of_subset hS fun j hj => ⟨(hla j hj).trans hab, hbh j hj⟩
  have h1 : (H.lo : ℝ) ≤ a := by exact_mod_cast (hH.hull a hMa).1
  have h2 : (b : ℝ) ≤ H.hi := by exact_mod_cast (hH.hull b hMb).2
  exact ⟨h1.trans hax, hxb.trans h2⟩

/-- If `M` is not empty, its hull exists: `M` is a finite union of intervals with ends among the
ends of the `J_j`. -/
theorem exists_isMajHull {J : ι → RI} (h : ∃ q, InMaj J q) : ∃ H, IsMajHull J H := by
  classical
  -- below each point of `M` there is a lower end in `M`, and above it an upper end in `M`
  have down : ∀ q, InMaj J q → ∃ j, InMaj J (J j).lo ∧ (J j).lo ≤ q := by
    intro q hq
    have hne : (holders J q).Nonempty := by
      by_contra h0; rw [Finset.not_nonempty_iff_eq_empty] at h0; unfold InMaj at hq; rw [h0] at hq; simp at hq
    obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_sup' hne fun j => (J j).lo
    have hjq := (mem_holders.1 hj).1
    refine ⟨j, inMaj_of_subset hq fun i hi => ⟨?_, ?_⟩, hjq⟩
    · rw [← hjeq]; exact Finset.le_sup' (fun j => (J j).lo) hi
    · exact hjq.trans (mem_holders.1 hi).2
  have up : ∀ q, InMaj J q → ∃ j, InMaj J (J j).hi ∧ q ≤ (J j).hi := by
    intro q hq
    have hne : (holders J q).Nonempty := by
      by_contra h0; rw [Finset.not_nonempty_iff_eq_empty] at h0; unfold InMaj at hq; rw [h0] at hq; simp at hq
    obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_inf' hne fun j => (J j).hi
    have hjq := (mem_holders.1 hj).2
    refine ⟨j, inMaj_of_subset hq fun i hi => ⟨?_, ?_⟩, hjq⟩
    · exact (mem_holders.1 hi).1.trans hjq
    · rw [← hjeq]; exact Finset.inf'_le (fun j => (J j).hi) hi
  obtain ⟨q₀, hq₀⟩ := h
  let T : Finset ι := Finset.univ.filter fun j => InMaj J (J j).lo
  let T' : Finset ι := Finset.univ.filter fun j => InMaj J (J j).hi
  have hT : T.Nonempty := by
    obtain ⟨j, hj, -⟩ := down q₀ hq₀; exact ⟨j, by simp [T, hj]⟩
  have hT' : T'.Nonempty := by
    obtain ⟨j, hj, -⟩ := up q₀ hq₀; exact ⟨j, by simp [T', hj]⟩
  obtain ⟨ja, hja, ha⟩ := Finset.exists_mem_eq_inf' hT fun j => (J j).lo
  obtain ⟨jb, hjb, hb⟩ := Finset.exists_mem_eq_sup' hT' fun j => (J j).hi
  have hlo : ∀ q, InMaj J q → (J ja).lo ≤ q := by
    intro q hq
    obtain ⟨j, hj, hjq⟩ := down q hq
    rw [← ha]
    exact (Finset.inf'_le (fun j => (J j).lo) (by simp [T, hj])).trans hjq
  have hhi : ∀ q, InMaj J q → q ≤ (J jb).hi := by
    intro q hq
    obtain ⟨j, hj, hjq⟩ := up q hq
    rw [← hb]
    exact hjq.trans (Finset.le_sup' (fun j => (J j).hi) (by simp [T', hj]))
  have hMa : InMaj J (J ja).lo := by simpa [T] using hja
  have hMb : InMaj J (J jb).hi := by simpa [T'] using hjb
  exact ⟨⟨(J ja).lo, (J jb).hi, hhi _ hMa⟩, hMa, hMb, fun q hq => ⟨hlo q hq, hhi q hq⟩⟩

/-- Definition 6.1: the majority hull, with a default value when `M` is empty (the paper takes
the first interval). -/
noncomputable def majHull (J : ι → RI) (default : RI) : RI :=
  open Classical in if h : ∃ q, InMaj J q then Classical.choose (exists_isMajHull h) else default

/-- Lemma 6.2 (a) for the majority hull. -/
theorem majHull_len_lt {J : ι → RI} {d : RI} {ε : ℚ} (hJ : ∀ j, (J j).len < ε) (hd : d.len < ε) :
    (majHull J d).len < ε := by
  unfold majHull
  split_ifs with h
  · obtain ⟨j, hj⟩ := (Classical.choose_spec (exists_isMajHull h)).len_le
    exact lt_of_le_of_lt hj (hJ j)
  · exact hd

/-- Lemma 6.2 (b) for the majority hull. -/
theorem majHull_has {J : ι → RI} {d : RI} {x : ℝ} {S : Finset ι}
    (hS : Fintype.card ι < 2 * S.card) (hx : ∀ j ∈ S, (J j).Has x) : (majHull J d).Has x := by
  have hne : S.Nonempty := by
    by_contra h0; rw [Finset.not_nonempty_iff_eq_empty] at h0; rw [h0] at hS; simp at hS
  obtain ⟨ja, hja, ha⟩ := Finset.exists_mem_eq_sup' hne fun j => (J j).lo
  obtain ⟨jb, hjb, hb⟩ := Finset.exists_mem_eq_inf' hne fun j => (J j).hi
  have hex : ∃ q, InMaj J q := by
    refine ⟨S.sup' hne fun j => (J j).lo, inMaj_of_subset hS fun j hj => ⟨?_, ?_⟩⟩
    · exact Finset.le_sup' (fun j => (J j).lo) hj
    · have h1 : ((S.sup' hne fun j => (J j).lo : ℚ) : ℝ) ≤ x := by rw [ha]; exact (hx ja hja).1
      have h2 : x ≤ ((J j).hi : ℝ) := (hx j hj).2
      exact_mod_cast h1.trans h2
  unfold majHull
  split_ifs
  exact (Classical.choose_spec (exists_isMajHull hex)).has hS hx

end Hull

/-! ### Amplification -/

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Theorem 6.3 (Amplification).  Let `J 0, …, J (k-1)` be `k` runs whose bad events (the output is
not an `x`-interval) are measurable, independent, and each of probability at most `p < 1/2`.
Then the majority hull of the runs fails to be an `x`-interval with probability at most
`exp(-2k(1/2 - p)²)`. -/
theorem amplification [IsProbabilityMeasure μ] {k : ℕ} (hk : 0 < k) {J : Fin k → Ω → RI}
    {d : Ω → RI} {x p : ℝ} (hp : p < 1 / 2)
    (hmeas : ∀ j, MeasurableSet {ω | ¬ (J j ω).Has x})
    (hind : iIndepSet (fun j => {ω | ¬ (J j ω).Has x}) μ)
    (hbad : ∀ j, μ.real {ω | ¬ (J j ω).Has x} ≤ p) :
    μ.real {ω | ¬ (majHull (fun j => J j ω) (d ω)).Has x} ≤
      Real.exp (-2 * k * (1 / 2 - p) ^ 2) := by
  classical
  set B : Fin k → Set Ω := fun j => {ω | ¬ (J j ω).Has x} with hB
  -- indicators of the bad events, centered
  let X : Fin k → Ω → ℝ := fun j => (B j).indicator fun _ => (1 : ℝ)
  have hXm : ∀ j, Measurable (X j) := fun j => measurable_const.indicator (hmeas j)
  have hXint : ∀ j, ∫ ω, X j ω ∂μ = μ.real (B j) := fun j => by
    have := integral_indicator_one (μ := μ) (hmeas j)
    simpa [X, Pi.one_def] using this
  have hXind : iIndepFun X μ := hind.iIndepFun_indicator
  let Y : Fin k → Ω → ℝ := fun j ω => X j ω - ∫ ω, X j ω ∂μ
  have hYind : iIndepFun Y μ :=
    hXind.comp (fun j t => t - ∫ ω, X j ω ∂μ) fun j => measurable_id.sub_const _
  have hsub : ∀ j ∈ (Finset.univ : Finset (Fin k)),
      HasSubgaussianMGF (Y j) ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2) μ := by
    intro j _
    apply hasSubgaussianMGF_of_mem_Icc (hXm j).aemeasurable
    refine Filter.Eventually.of_forall fun ω => ?_
    by_cases h : ω ∈ B j <;> simp [X, h]
  have hε : (0 : ℝ) ≤ k * (1 / 2 - p) := mul_nonneg (Nat.cast_nonneg k) (by linarith)
  have hH := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hYind hsub hε
  -- a bad output forces at least half of the runs to be bad
  have hincl : {ω | ¬ (majHull (fun j => J j ω) (d ω)).Has x} ⊆
      {ω | (k : ℝ) * (1 / 2 - p) ≤ ∑ j, Y j ω} := by
    intro ω hω
    let S : Finset (Fin k) := Finset.univ.filter fun j => (J j ω).Has x
    have hS : ¬ Fintype.card (Fin k) < 2 * S.card := fun hS =>
      hω (majHull_has hS fun j hj => (Finset.mem_filter.1 hj).2)
    rw [Fintype.card_fin] at hS
    have hsumX : ∑ j, X j ω = ((k - S.card : ℕ) : ℝ) := by
      have h1 : ∀ j, X j ω = if (J j ω).Has x then 0 else 1 := by
        intro j
        by_cases h : (J j ω).Has x <;> simp [X, B, h]
      simp_rw [h1]
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
        (fun j => (J j ω).Has x)
      simp only [Finset.card_univ, Fintype.card_fin] at this
      simp only [S]
      omega
    have hsumY : ∑ j, Y j ω = ∑ j, X j ω - ∑ j, μ.real (B j) := by
      simp only [Y, Finset.sum_sub_distrib, hXint]
    have hmean : ∑ j, μ.real (B j) ≤ k * p := by
      calc ∑ j, μ.real (B j) ≤ ∑ _j : Fin k, p := Finset.sum_le_sum fun j _ => hbad j
        _ = k * p := by simp
    have hcount : (k : ℝ) / 2 ≤ ((k - S.card : ℕ) : ℝ) := by
      have h2 : 2 * S.card ≤ k := not_lt.1 hS
      have h3 : S.card ≤ k := by omega
      rw [Nat.cast_sub h3]
      have : (2 : ℝ) * S.card ≤ k := by exact_mod_cast h2
      linarith
    simp only [mem_ofPred_eq]
    rw [hsumY, hsumX]
    linarith
  calc μ.real {ω | ¬ (majHull (fun j => J j ω) (d ω)).Has x}
      ≤ μ.real {ω | (k : ℝ) * (1 / 2 - p) ≤ ∑ j, Y j ω} := measureReal_mono hincl
    _ ≤ Real.exp (-(k * (1 / 2 - p)) ^ 2 / (2 * ∑ _j : Fin k, ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0))) :=
        hH
    _ = Real.exp (-2 * k * (1 / 2 - p) ^ 2) := by
      congr 1
      have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
      simp
      field_simp

/-- After Theorem 6.3: with `p = 1/4`, `166` runs give failure rate at most `10⁻⁹`. -/
theorem runs_for_billionth : Real.exp (-2 * (166 : ℕ) * (1 / 2 - 1 / 4) ^ 2) ≤ 1 / 10 ^ 9 := by
  have h : Real.exp (-2 * (166 : ℕ) * (1 / 2 - 1 / 4) ^ 2) =
      (Real.exp 1)⁻¹ ^ (20 : ℕ) * (Real.exp (3 / 4))⁻¹ := by
    rw [← Real.exp_neg, ← Real.exp_neg, ← Real.exp_natCast_mul, ← Real.exp_add]
    congr 1; norm_num
  rw [h]
  have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have h1 : (Real.exp 1)⁻¹ ≤ 1 / 2.7182818283 := by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) he.le
  have h3 : (2.1 : ℝ) ≤ Real.exp (3 / 4) := by
    have := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 3 / 4 by norm_num) 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at this
    norm_num at this
    linarith
  have h2 : (Real.exp (3 / 4))⁻¹ ≤ 1 / 2.1 := by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) h3
  have hpos : (0 : ℝ) < (Real.exp 1)⁻¹ := inv_pos.2 (Real.exp_pos 1)
  calc (Real.exp 1)⁻¹ ^ 20 * (Real.exp (3 / 4))⁻¹ ≤ (1 / 2.7182818283) ^ 20 * (1 / 2.1) := by
        apply mul_le_mul (pow_le_pow_left₀ hpos.le h1 20) h2 (inv_pos.2 (Real.exp_pos _)).le
          (by positivity)
    _ ≤ 1 / 10 ^ 9 := by norm_num

/-- After Theorem 6.3: `165` runs are not enough, so `166` is the least number given by the
bound. -/
theorem runs_for_billionth_sharp :
    1 / 10 ^ 9 < Real.exp (-2 * (165 : ℕ) * (1 / 2 - 1 / 4) ^ 2) := by
  have h : Real.exp (-2 * (165 : ℕ) * (1 / 2 - 1 / 4) ^ 2) =
      (Real.exp 1)⁻¹ ^ (21 : ℕ) * Real.exp (3 / 8) := by
    rw [← Real.exp_neg, ← Real.exp_natCast_mul, ← Real.exp_add]
    congr 1; norm_num
  rw [h]
  have he : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have h1 : 1 / 2.7182818286 ≤ (Real.exp 1)⁻¹ := by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (Real.exp_pos 1) he.le
  have h3 : (1.44 : ℝ) ≤ Real.exp (3 / 8) := by
    have := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 3 / 8 by norm_num) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at this
    norm_num at this
    linarith
  calc (1 : ℝ) / 10 ^ 9 < (1 / 2.7182818286) ^ 21 * 1.44 := by norm_num
    _ ≤ (Real.exp 1)⁻¹ ^ 21 * Real.exp (3 / 8) :=
        mul_le_mul (pow_le_pow_left₀ (by norm_num) h1 21) h3 (by norm_num) (by positivity)

end ProbOracles
