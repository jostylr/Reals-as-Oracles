import ProbOracles.Basic

/-!
# Combining confidence (Section 5 of `probabilistic_oracles.tex`)
-/

namespace ProbOracles

open MeasureTheory Set RI

set_option linter.unusedSectionVars false

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The output of the procedure of Theorem 5.1: evaluate `F` on the runs if they all lie in their
domains, and return `0 ∣ 0` otherwise. -/
noncomputable def unionOut {ι : Type*} (U : ι → RI) (F : (ι → RI) → RI) (J : ι → Ω → RI)
    (ω : Ω) : RI :=
  open Classical in if ∀ i, (J i ω).Sub (U i) then F (fun i => J i ω) else RI.pt 0

/-- Theorem 5.1 (Union bound), the length: the output is shorter than `ε` on every run. -/
theorem unionOut_short {ι : Type*} {U : ι → RI} {F : (ι → RI) → RI} {J : ι → Ω → RI} {t ε : ℚ}
    (hε : 0 < ε) (hshort : ∀ i ω, (J i ω).len < t)
    (hF : ∀ I : ι → RI, (∀ i, (I i).Sub (U i)) → (∀ i, (I i).len < t) → (F I).len < ε) (ω : Ω) :
    (unionOut U F J ω).len < ε := by
  unfold unionOut
  split_ifs with h
  · exact hF _ h fun i => hshort i ω
  · simpa [RI.pt, RI.len] using hε

/-- Theorem 5.1 (Union bound): the failure rate of the output is at most the sum of the failure
rates of the inputs, whatever the joint distribution of the runs. -/
theorem union_bound [IsFiniteMeasure μ] {ι : Type*} [Fintype ι] {U K : ι → RI}
    {F : (ι → RI) → RI} {J : ι → Ω → RI} {x : ι → ℝ} {z : ℝ} {p : ι → ℝ} {t g : ℚ}
    (htg : t ≤ g) (hK : ∀ i, (K i).Has (x i))
    (hU : ∀ i, (U i).lo ≤ (K i).lo - g ∧ (K i).hi + g ≤ (U i).hi)
    (hshort : ∀ i ω, (J i ω).len < t)
    (hJ : ∀ i, μ.real {ω | ¬ (J i ω).Has (x i)} ≤ p i)
    (hF : ∀ I : ι → RI, (∀ i, (I i).Sub (U i)) → (∀ i, (I i).Has (x i)) → (F I).Has z) :
    μ.real {ω | ¬ (unionOut U F J ω).Has z} ≤ ∑ i, p i := by
  have hsub : {ω | ¬ (unionOut U F J ω).Has z} ⊆ ⋃ i, {ω | ¬ (J i ω).Has (x i)} := by
    intro ω hω
    by_contra hcon
    simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_not] at hcon
    apply hω
    have hin : ∀ i, (J i ω).Sub (U i) := by
      intro i
      have hm := (hcon i).meets (hK i)
      have hs := hshort i ω
      unfold RI.len at hs; unfold Meets at hm; unfold RI.Sub
      constructor <;> linarith [hm.1, hm.2, (hU i).1, (hU i).2]
    unfold unionOut
    split_ifs
    exact hF _ hin hcon
  calc μ.real {ω | ¬ (unionOut U F J ω).Has z}
      ≤ μ.real (⋃ i, {ω | ¬ (J i ω).Has (x i)}) := measureReal_mono hsub
    _ ≤ ∑ i, μ.real {ω | ¬ (J i ω).Has (x i)} := measureReal_iUnion_fintype_le _
    _ ≤ ∑ i, p i := Finset.sum_le_sum fun i _ => hJ i

/-- The sum of two intervals. -/
def RI.add (I J : RI) : RI := ⟨I.lo + J.lo, I.hi + J.hi, add_le_add I.le J.le⟩

/-- Sums (Section 5.1): adding the outputs of a `p`-generator for `x` and a `q`-generator for
`y`, each run at `ε/2`, gives a `(p + q)`-generator for `x + y`. -/
theorem IsGen.add [IsFiniteMeasure μ] {G H : ℚ → Ω → RI} {x y : ℝ} {p q : ℝ}
    (hG : IsGen μ G x 0 p) (hH : IsGen μ H y 0 q) :
    IsGen μ (fun ε ω => (G (ε / 2) ω).add (H (ε / 2) ω)) (x + y) 0 (p + q) := by
  constructor
  · intro ε hε _ ω
    have h1 := hG.short (ε / 2) (by positivity) (by positivity) ω
    have h2 := hH.short (ε / 2) (by positivity) (by positivity) ω
    unfold RI.len RI.add at *
    simp only
    linarith
  · intro ε hε _
    have hsub : {ω | ¬ ((G (ε / 2) ω).add (H (ε / 2) ω)).Has (x + y)} ⊆
        {ω | ¬ (G (ε / 2) ω).Has x} ∪ {ω | ¬ (H (ε / 2) ω).Has y} := by
      intro ω hω
      by_contra hcon
      simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hcon
      apply hω
      obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hcon
      unfold RI.Has RI.add
      push_cast
      exact ⟨by linarith, by linarith⟩
    calc _ ≤ μ.real ({ω | ¬ (G (ε / 2) ω).Has x} ∪ {ω | ¬ (H (ε / 2) ω).Has y}) :=
          measureReal_mono hsub
      _ ≤ _ := measureReal_union_le _ _
      _ ≤ p + q := add_le_add (hG.good _ (by positivity) (by positivity))
          (hH.good _ (by positivity) (by positivity))

/-- Section 5.2, "little is lost": for two failure rates in `[0, 1]`, the independent product
rule differs from the union bound by the second-order term. -/
theorem independent_product_two (p q : ℝ) : 1 - (1 - p) * (1 - q) = p + q - p * q := by ring

/-- Section 5.2: inclusion and exclusion for three failure rates. -/
theorem independent_product_three {p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    p + q + r - (p * q + p * r + q * r) ≤ 1 - (1 - p) * (1 - q) * (1 - r) := by
  have : 0 ≤ p * q * r := mul_nonneg (mul_nonneg hp hq) hr
  nlinarith

/-- Proposition 5.2 (Probable comparison). -/
theorem probable_comparison [IsFiniteMeasure μ] {G H : ℚ → Ω → RI} {x y : ℝ} {p q : ℝ}
    (hG : IsGen μ G x 0 p) (hH : IsGen μ H y 0 q) {ε : ℚ} (hε : 0 < ε) :
    μ.real {ω | ¬ (((G ε ω).hi < (H ε ω).lo → x < y) ∧ ((H ε ω).hi < (G ε ω).lo → y < x) ∧
      ((G ε ω).Meets (H ε ω) → ((G ε ω).hull (H ε ω)).Has x ∧ ((G ε ω).hull (H ε ω)).Has y ∧
        ((G ε ω).hull (H ε ω)).len < 2 * ε))} ≤ p + q := by
  have hsub : {ω | ¬ (((G ε ω).hi < (H ε ω).lo → x < y) ∧ ((H ε ω).hi < (G ε ω).lo → y < x) ∧
      ((G ε ω).Meets (H ε ω) → ((G ε ω).hull (H ε ω)).Has x ∧ ((G ε ω).hull (H ε ω)).Has y ∧
        ((G ε ω).hull (H ε ω)).len < 2 * ε))} ⊆
      {ω | ¬ (G ε ω).Has x} ∪ {ω | ¬ (H ε ω).Has y} := by
    intro ω hω
    by_contra hcon
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hcon
    apply hω
    obtain ⟨hx, hy⟩ := hcon
    have hs1 := hG.short ε hε hε ω
    have hs2 := hH.short ε hε hε ω
    refine ⟨fun h => ?_, fun h => ?_, fun hm => ⟨?_, ?_, ?_⟩⟩
    · have : ((G ε ω).hi : ℝ) < (H ε ω).lo := by exact_mod_cast h
      linarith [hx.2, hy.1]
    · have : ((H ε ω).hi : ℝ) < (G ε ω).lo := by exact_mod_cast h
      linarith [hx.1, hy.2]
    · exact hx.mono ⟨min_le_left _ _, le_max_left _ _⟩
    · exact hy.mono ⟨min_le_right _ _, le_max_right _ _⟩
    · unfold RI.len RI.hull at *
      unfold Meets at hm
      simp only
      have h1 := (G ε ω).le
      have h2 := (H ε ω).le
      rcases max_cases (G ε ω).hi (H ε ω).hi with ⟨h, _⟩ | ⟨h, _⟩ <;>
        rcases min_cases (G ε ω).lo (H ε ω).lo with ⟨h', _⟩ | ⟨h', _⟩ <;>
        rw [h, h'] <;> linarith [hm.1, hm.2]
  calc _ ≤ μ.real ({ω | ¬ (G ε ω).Has x} ∪ {ω | ¬ (H ε ω).Has y}) := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ p + q := add_le_add (hG.good ε hε hε) (hH.good ε hε hε)

end ProbOracles
