import Mathlib

/-!
# Generators, oracles and the one-half threshold
(Sections 2 to 4 of `probabilistic_oracles.tex`)

Encoding.  A real number `x` is taken in Mathlib's `ℝ`; by fact (F5) of the paper a rational
interval `a ∣ b` is an `x`-interval exactly when `a ≤ x ≤ b`.  A random procedure is a function
of a sample point `ω` of a probability space `(Ω, μ)`.  All runs considered together live on
the same `Ω`, so nothing is assumed about their joint distribution.  "Probability at least
`1 - p` of a good run" is stated as "the bad runs have probability at most `p`".
-/

namespace ProbOracles

open MeasureTheory Set

set_option linter.unusedSectionVars false

/-- A rational inclusive interval, given by its ends in increasing order. -/
@[ext] structure RI where
  lo : ℚ
  hi : ℚ
  le : lo ≤ hi

namespace RI

/-- The singleton `q ∣ q`. -/
def pt (q : ℚ) : RI := ⟨q, q, le_rfl⟩

/-- The length. -/
def len (I : RI) : ℚ := I.hi - I.lo

/-- `I` is an `x`-interval. -/
def Has (I : RI) (x : ℝ) : Prop := (I.lo : ℝ) ≤ x ∧ x ≤ I.hi

/-- The intervals intersect. -/
def Meets (I J : RI) : Prop := I.lo ≤ J.hi ∧ J.lo ≤ I.hi

/-- `I ⊆ J`. -/
def Sub (I J : RI) : Prop := J.lo ≤ I.lo ∧ I.hi ≤ J.hi

/-- `J` lies in the exclusive `δ`-halo of `I`. -/
def InHalo (J I : RI) (δ : ℚ) : Prop := I.lo - δ < J.lo ∧ J.hi < I.hi + δ

/-- The distance between two intervals (`0` if they intersect). -/
def dist (I J : RI) : ℚ := max 0 (max (J.lo - I.hi) (I.lo - J.hi))

/-- The hull of the union of two intervals. -/
def hull (I J : RI) : RI :=
  ⟨min I.lo J.lo, max I.hi J.hi, (min_le_left _ _).trans (I.le.trans (le_max_left _ _))⟩

theorem len_nonneg (I : RI) : 0 ≤ I.len := sub_nonneg.2 I.le

/-- (F1): two `x`-intervals intersect. -/
theorem Has.meets {I J : RI} {x : ℝ} (hI : I.Has x) (hJ : J.Has x) : I.Meets J := by
  constructor
  · exact_mod_cast hI.1.trans hJ.2
  · exact_mod_cast hJ.1.trans hI.2

/-- (F2): an interval containing an `x`-interval is an `x`-interval. -/
theorem Has.mono {I J : RI} {x : ℝ} (hI : I.Has x) (h : I.Sub J) : J.Has x := by
  have h1 : (J.lo : ℝ) ≤ I.lo := by exact_mod_cast h.1
  have h2 : (I.hi : ℝ) ≤ J.hi := by exact_mod_cast h.2
  exact ⟨h1.trans hI.1, hI.2.trans h2⟩

theorem dist_eq_zero_of_meets {I J : RI} (h : I.Meets J) : I.dist J = 0 := by
  unfold dist; unfold Meets at h
  rw [max_eq_left]
  exact max_le (by linarith [h.2]) (by linarith [h.1])

/-- If `J` meets both `A` and `B`, the distance from `A` to `B` is at most the length of `J`. -/
theorem dist_le_len {A B J : RI} (hA : J.Meets A) (hB : J.Meets B) : A.dist B ≤ J.len := by
  unfold dist len; unfold Meets at hA hB
  have := J.le
  exact max_le (by linarith) (max_le (by linarith [hA.1, hB.2]) (by linarith [hA.2, hB.1]))

/-- If `x` is in `I` and `y` in `J`, then `|x - y|` is at least the distance. -/
theorem dist_le_abs {I J : RI} {x y : ℝ} (hI : I.Has x) (hJ : J.Has y) :
    ((I.dist J : ℚ) : ℝ) ≤ |x - y| := by
  unfold dist
  push_cast
  refine max_le (abs_nonneg _) (max_le ?_ ?_)
  · have := neg_abs_le (x - y); linarith [hI.2, hJ.1]
  · have := le_abs_self (x - y); linarith [hI.1, hJ.2]

end RI

open RI

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

/-- Definition 3.1: `G` is an `(η, p)`-generator for `x`.  The length requirement holds on every
run; the bad runs, those whose output is not an `x`-interval, have probability at most `p`. -/
structure IsGen (G : ℚ → Ω → RI) (x : ℝ) (η : ℚ) (p : ℝ) : Prop where
  short : ∀ ε : ℚ, 0 < ε → η < ε → ∀ ω, (G ε ω).len < ε
  good : ∀ ε : ℚ, 0 < ε → η < ε → μ.real {ω | ¬ (G ε ω).Has x} ≤ p

/-- A confident generator: for each `p`, a `p`-generator. -/
def IsConfidentGen (G : ℝ → ℚ → Ω → RI) (x : ℝ) : Prop :=
  ∀ p : ℝ, 0 < p → p < 1 → IsGen μ (G p) x 0 p

variable {μ}

/-- Two events whose complements each have probability below one half have a common point. -/
theorem exists_common [IsProbabilityMeasure μ] {A B : Set Ω} {p : ℝ} (hp : p < 1 / 2)
    (hA : μ.real Aᶜ ≤ p) (hB : μ.real Bᶜ ≤ p) : ∃ ω, ω ∈ A ∧ ω ∈ B := by
  by_contra hcon
  push Not at hcon
  have huniv : (univ : Set Ω) ⊆ Aᶜ ∪ Bᶜ := fun ω _ => by
    by_cases h : ω ∈ A
    · exact Or.inr (hcon ω h)
    · exact Or.inl h
  have h1 : μ.real univ ≤ μ.real (Aᶜ ∪ Bᶜ) := measureReal_mono huniv
  have h2 := measureReal_union_le (μ := μ) Aᶜ Bᶜ
  rw [probReal_univ] at h1
  linarith

/-- Theorem 4.1 (a), the common run: a generator for `x` and for `y` with failure rate below one
half has, at each admissible `ε`, a possible output that is an interval of both. -/
theorem IsGen.exists_both [IsProbabilityMeasure μ] {G : ℚ → Ω → RI} {x y : ℝ} {η : ℚ} {p : ℝ}
    (hp : p < 1 / 2) (hx : IsGen μ G x η p) (hy : IsGen μ G y η p) {ε : ℚ} (hε : 0 < ε)
    (hη : η < ε) : ∃ ω, (G ε ω).Has x ∧ (G ε ω).Has y ∧ (G ε ω).len < ε := by
  obtain ⟨ω, h1, h2⟩ := exists_common (A := {ω | (G ε ω).Has x}) (B := {ω | (G ε ω).Has y}) hp
    (hx.good ε hε hη) (hy.good ε hε hη)
  exact ⟨ω, h1, h2, hx.short ε hε hη ω⟩

/-- Theorem 4.1 (a): every `x`-interval is within distance less than `ε` of every
`y`-interval. -/
theorem IsGen.dist_lt [IsProbabilityMeasure μ] {G : ℚ → Ω → RI} {x y : ℝ} {η : ℚ} {p : ℝ}
    (hp : p < 1 / 2) (hx : IsGen μ G x η p) (hy : IsGen μ G y η p) {ε : ℚ} (hε : 0 < ε)
    (hη : η < ε) {A B : RI} (hA : A.Has x) (hB : B.Has y) : A.dist B < ε := by
  obtain ⟨ω, h1, h2, h3⟩ := hx.exists_both hp hy hε hη
  exact lt_of_le_of_lt (dist_le_len (h1.meets hA) (h2.meets hB)) h3

/-- Theorem 4.1 (a): `|x - y| ≤ η`. -/
theorem IsGen.abs_sub_le [IsProbabilityMeasure μ] {G : ℚ → Ω → RI} {x y : ℝ} {η : ℚ} {p : ℝ}
    (hη0 : 0 ≤ η) (hp : p < 1 / 2) (hx : IsGen μ G x η p) (hy : IsGen μ G y η p) :
    |x - y| ≤ η := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro r hr
  obtain ⟨ε, hε1, hε2⟩ := exists_rat_btwn hr
  have hηε : η < ε := by exact_mod_cast hε1
  obtain ⟨ω, h1, h2, h3⟩ := hx.exists_both hp hy (lt_of_le_of_lt hη0 hηε) hηε
  have h3' : ((G ε ω).hi : ℝ) - (G ε ω).lo < ε := by
    have : (((G ε ω).len : ℚ) : ℝ) < ε := by exact_mod_cast h3
    simpa [RI.len] using this
  have : |x - y| ≤ (G ε ω).hi - (G ε ω).lo := by
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  linarith

/-- Theorem 4.1 (b): a `p`-generator with `p < 1/2` has exactly one target. -/
theorem IsGen.unique [IsProbabilityMeasure μ] {G : ℚ → Ω → RI} {x y : ℝ} {p : ℝ}
    (hp : p < 1 / 2) (hx : IsGen μ G x 0 p) (hy : IsGen μ G y 0 p) : x = y := by
  have := hx.abs_sub_le le_rfl hp hy
  have h0 := abs_nonneg (x - y)
  have : |x - y| = 0 := le_antisymm (by simpa using this) h0
  exact sub_eq_zero.1 (abs_eq_zero.1 this)

/-- Theorem 4.1 (b): a confident generator has exactly one target. -/
theorem IsConfidentGen.unique [IsProbabilityMeasure μ] {G : ℝ → ℚ → Ω → RI} {x y : ℝ}
    (hx : IsConfidentGen μ G x) (hy : IsConfidentGen μ G y) : x = y :=
  (hx (1 / 4) (by norm_num) (by norm_num)).unique (by norm_num)
    (hy (1 / 4) (by norm_num) (by norm_num))

/-! ### Oracles -/

/-- The answers of an oracle-type: `(1, J)`, `(0, J)`, or `(-1)`.  The bare `(0)` is not used
in this paper. -/
inductive Ans
  | yes (J : RI)
  | no (J : RI)
  | fail

/-- The Range property of an answer to the question `(I, δ)`. -/
def Ans.Range (I : RI) (δ : ℚ) : Ans → Prop
  | .yes J => J.Meets I ∧ J.InHalo I δ
  | .no J => ¬ J.Meets I
  | .fail => True

/-- `x` is farther than `δ` from `I`: some `x`-interval is at distance more than `δ`. -/
def Farther (x : ℝ) (δ : ℚ) (I : RI) : Prop := ∃ K : RI, K.Has x ∧ δ < K.dist I

/-- Definition 3.2: a run of `R(I, δ)` is good for `x`. -/
def Ans.Good (x : ℝ) (I : RI) (δ : ℚ) (a : Ans) : Prop :=
  (∀ J, (a = .yes J ∨ a = .no J) → J.Has x) ∧ (I.Has x → ∃ J, a = .yes J) ∧
    (Farther x δ I → ∃ J, a = .no J)

/-- Definition 3.2: `R` is an `(η, p)`-oracle for `x`. -/
def IsOracle (μ : Measure Ω) (R : RI → ℚ → Ω → Ans) (x : ℝ) (η : ℚ) (p : ℝ) : Prop :=
  ∀ (I : RI) (δ : ℚ), 0 < δ → η < δ → μ.real {ω | ¬ (R I δ ω).Good x I δ} ≤ p

/-- The oracle-type `R_G` built from a generator. -/
noncomputable def ofGen (G : ℚ → Ω → RI) (I : RI) (δ : ℚ) (ω : Ω) : Ans :=
  open Classical in if (G δ ω).Meets I then .yes (G δ ω) else .no (G δ ω)

/-- Proposition 3.5: Range holds on every run of `R_G`. -/
theorem ofGen_range {G : ℚ → Ω → RI} {I : RI} {δ : ℚ} {ω : Ω} (hs : (G δ ω).len < δ) :
    (ofGen G I δ ω).Range I δ := by
  unfold ofGen
  split_ifs with h
  · refine ⟨h, ?_⟩
    unfold RI.len at hs; unfold Meets at h; unfold InHalo
    constructor <;> linarith [h.1, h.2]
  · exact h

/-- Proposition 3.5: a good run of `G` gives a good run of `R_G`. -/
theorem ofGen_good {G : ℚ → Ω → RI} {x : ℝ} {I : RI} {δ : ℚ} {ω : Ω} (hs : (G δ ω).len < δ)
    (hg : (G δ ω).Has x) : (ofGen G I δ ω).Good x I δ := by
  unfold ofGen
  refine ⟨?_, ?_, ?_⟩
  · intro J hJ
    split_ifs at hJ <;> rcases hJ with hJ | hJ <;> cases hJ <;> exact hg
  · intro hI
    split_ifs with h
    · exact ⟨_, rfl⟩
    · exact absurd (hg.meets hI) h
  · rintro ⟨K, hK, hd⟩
    have hmeet : ¬ (G δ ω).Meets I := fun h =>
      not_le.2 hd ((dist_le_len (hg.meets hK) h).trans hs.le)
    split_ifs
    exact ⟨_, rfl⟩

/-- Proposition 3.5 (Generator to oracle). -/
theorem IsGen.isOracle_ofGen [IsFiniteMeasure μ] {G : ℚ → Ω → RI} {x : ℝ} {η : ℚ} {p : ℝ} (hG : IsGen μ G x η p) :
    IsOracle μ (ofGen G) x η p := by
  intro I δ hδ hη
  refine le_trans (measureReal_mono (fun ω hω => ?_)) (hG.good δ hδ hη)
  exact fun hg => hω (ofGen_good (hG.short δ hδ hη ω) hg)

/-- Theorem 4.1 (c), main step: an `(η, p)`-oracle with `p < 1/2` for `x` and for `y` cannot have
`x`-intervals and `y`-intervals farther apart than a tolerance above `η`. -/
theorem IsOracle.not_far [IsProbabilityMeasure μ] {R : RI → ℚ → Ω → Ans} {x y : ℝ} {η : ℚ}
    {p : ℝ} (hp : p < 1 / 2) (hx : IsOracle μ R x η p) (hy : IsOracle μ R y η p) {A B : RI}
    (hA : A.Has x) (hB : B.Has y) {δ : ℚ} (hδ : 0 < δ) (hη : η < δ) : ¬ δ < B.dist A := by
  intro hfar
  obtain ⟨ω, h1, h2⟩ := exists_common (A := {ω | (R A δ ω).Good x A δ})
    (B := {ω | (R A δ ω).Good y A δ}) hp (hx A δ hδ hη) (hy A δ hδ hη)
  obtain ⟨J, hJ⟩ := h1.2.1 hA
  obtain ⟨J', hJ'⟩ := h2.2.2 ⟨B, hB, hfar⟩
  rw [hJ] at hJ'
  cases hJ'

/-- Theorem 4.1 (c): for an `(η, p)`-oracle with `p < 1/2`, two targets differ by at most `η`. -/
theorem IsOracle.abs_sub_le [IsProbabilityMeasure μ] {R : RI → ℚ → Ω → Ans} {x y : ℝ} {η : ℚ}
    {p : ℝ} (hη0 : 0 ≤ η) (hp : p < 1 / 2) (hx : IsOracle μ R x η p) (hy : IsOracle μ R y η p) :
    |x - y| ≤ η := by
  have key : ∀ {x y : ℝ}, IsOracle μ R x η p → IsOracle μ R y η p → x ≤ y → y - x ≤ η := by
    intro x y hx hy hxy
    by_contra hgt
    push Not at hgt
    obtain ⟨δ, hδ1, hδ2⟩ := exists_rat_btwn hgt
    have hηδ : η < δ := by exact_mod_cast hδ1
    obtain ⟨c, hc1, hc2⟩ := exists_rat_btwn (show x < x + (y - x - δ) / 2 by linarith)
    obtain ⟨d, hd1, hd2⟩ := exists_rat_btwn (show y - (y - x - δ) / 2 < y by linarith)
    obtain ⟨a, ha⟩ := exists_rat_lt x
    obtain ⟨b, hb⟩ := exists_rat_gt y
    have hac : a ≤ c := by exact_mod_cast (ha.trans hc1).le
    have hdb : d ≤ b := by exact_mod_cast (hd2.trans hb).le
    have hA : RI.Has ⟨a, c, hac⟩ x := ⟨ha.le, hc1.le⟩
    have hB : RI.Has ⟨d, b, hdb⟩ y := ⟨hd2.le, hb.le⟩
    apply hx.not_far hp hy hA hB (lt_of_le_of_lt hη0 hηδ) hηδ
    have : (δ : ℝ) < d - c := by linarith
    have hq : δ < d - c := by exact_mod_cast this
    show δ < max 0 (max (a - b) (d - c))
    exact lt_max_of_lt_right (lt_max_of_lt_right hq)
  rcases le_total x y with h | h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]; exact key hx hy h
  · rw [abs_of_nonneg (sub_nonneg.2 h)]; exact key hy hx h

/-- Theorem 4.1 (c): a `p`-oracle with `p < 1/2` has exactly one target. -/
theorem IsOracle.unique [IsProbabilityMeasure μ] {R : RI → ℚ → Ω → Ans} {x y : ℝ} {p : ℝ}
    (hp : p < 1 / 2) (hx : IsOracle μ R x 0 p) (hy : IsOracle μ R y 0 p) : x = y := by
  have := hx.abs_sub_le le_rfl hp hy
  have : |x - y| = 0 := le_antisymm (by simpa using this) (abs_nonneg _)
  exact sub_eq_zero.1 (abs_eq_zero.1 this)

end ProbOracles
