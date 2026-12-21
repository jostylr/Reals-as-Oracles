import Oracles.GuardHalo

/-!
# Oracles over a dense base (Section 10 of `oracles_short.tex`)

The definitions and results of the earlier files are already stated over a base `D`.  This file
adds what is specific to Section 10: Proposition 10.1 and the example bases.  Outward rounding
and arithmetic over `D` are in `Oracles/Arith.lean` (`exists_round`, `FineGen.round`) and
`Oracles/CoarseWork.lean` (`coarse_arith_round`); the bisection over `D` is
`OracleType.IsProto.exists_short` and `bisection_count_third`.
-/

namespace Oracles

open Classical DedekindRelations OrderedFieldBase
open DedekindRelations.Relation (ofPoint)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

namespace OracleType

variable {D : Set F} [IsBase D] [Archimedean F] {R : OracleType D}

/-- Proposition 10.1.  The certification search stops for every interval with ends in `D` if
and only if `x_R` is not rooted at an element of `D`. -/
theorem certification_base (h : R.IsProto) {P : ℕ → Ivl F} (hP : ∀ n, P n ∈ R.Pro)
    (hlen : ∀ n, (P n).len < 1 / (n + 1)) :
    (∀ I : Ivl F, I.In D → ∃ n, (P n).StrictIn I ∨ ¬ (P n).Meets I) ↔
      ∀ d ∈ D, ¬ (R.rel h).IsRoot d := by
  constructor
  · intro hall d hd
    exact ((certification h (Ivl.pt d) hP hlen).1 (hall _ ⟨hd, hd⟩)).1
  · intro hroot I hI
    exact (certification h I hP hlen).2 ⟨hroot _ hI.1, hroot _ hI.2⟩

/-- If `x_R = q̄` with `q` outside the base, every question that can be asked is settled by a
finite search. -/
theorem search_stops_of_not_mem (h : R.IsProto) {q : F} (hq : q ∉ D) (hx : R.rel h = ofPoint q)
    {P : ℕ → Ivl F} (hP : ∀ n, P n ∈ R.Pro) (hlen : ∀ n, (P n).len < 1 / (n + 1))
    (I : Ivl F) (hI : I.In D) : ∃ n, (P n).StrictIn I ∨ ¬ (P n).Meets I := by
  refine (certification_base h hP hlen).2 (fun d hd hr => ?_) I hI
  rw [hx] at hr
  have := Relation.ofPoint_injective (Relation.eq_ofPoint_of_isRoot hr)
  exact hq (this ▸ hd)

/-- If `x_R = d̄` with `d` in the base, the search for `d ∣ d` runs forever. -/
theorem search_stalls_of_mem (h : R.IsProto) {d : F} (hx : R.rel h = ofPoint d)
    {P : ℕ → Ivl F} (hP : ∀ n, P n ∈ R.Pro) (hlen : ∀ n, (P n).len < 1 / (n + 1)) (n : ℕ) :
    d ∈ P n := by
  by_contra hn
  exact (certification_pt h d hP hlen).1 ⟨n, hn⟩ (hx ▸ Relation.ofPoint_isRoot d)

end OracleType

/-! ## Example bases -/

/-- The fractions whose denominator is a power of `b`. -/
def baseFractions (b : ℕ) : Set ℚ := {q | ∃ (m : ℤ) (k : ℕ), q = m / (b : ℚ) ^ k}

theorem decimals_eq : decimals = baseFractions 10 := by
  ext q; simp [decimals, baseFractions]

theorem exists_baseFraction_between {b : ℕ} (hb : 2 ≤ b) {x y : ℚ} (h : x < y) :
    ∃ s ∈ baseFractions b, x < s ∧ s < y := by
  have hb1 : (1 : ℚ) < b := by exact_mod_cast hb
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / (y - x)) hb1
  have hp : (0 : ℚ) < (b : ℚ) ^ k := by positivity
  have hba : 0 < y - x := sub_pos.2 h
  have h1 : 1 < (y - x) * (b : ℚ) ^ k := by rwa [div_lt_iff₀' hba] at hk
  refine ⟨((⌊x * (b : ℚ) ^ k⌋ + 1 : ℤ) : ℚ) / (b : ℚ) ^ k, ⟨_, k, rfl⟩, ?_, ?_⟩
  · rw [lt_div_iff₀ hp]
    push_cast
    exact Int.lt_floor_add_one _
  · rw [div_lt_iff₀ hp]
    push_cast
    have := Int.floor_le (x * (b : ℚ) ^ k)
    linarith

/-- The fractions with denominator a power of a fixed `b ≥ 2` are a base of the rationals. -/
theorem isBase_baseFractions {b : ℕ} (hb : 2 ≤ b) : IsBase (baseFractions b) where
  dense := by
    intro x y hxy
    rcases lt_or_gt_of_ne hxy with h | h
    · obtain ⟨s, hs, h1, h2⟩ := exists_baseFraction_between hb h
      exact ⟨s, hs, sbet_iff_lt.2 (Or.inl ⟨h1, h2⟩)⟩
    · obtain ⟨s, hs, h1, h2⟩ := exists_baseFraction_between hb h
      exact ⟨s, hs, sbet_iff_lt.2 (Or.inr ⟨h1, h2⟩)⟩
  cover := by
    intro q
    refine ⟨((⌊q⌋ : ℤ) : ℚ), ⟨⌊q⌋, 0, by simp⟩, ((⌊q⌋ + 1 : ℤ) : ℚ), ⟨⌊q⌋ + 1, 0, by simp⟩,
      bet_iff_le.2 (Or.inl ⟨Int.floor_le q, ?_⟩)⟩
    push_cast
    exact (Int.lt_floor_add_one q).le

/-- The dyadic rationals are a base. -/
instance isBase_dyadics : IsBase (baseFractions 2) := isBase_baseFractions le_rfl

/-- `1/10` is not a dyadic rational. -/
theorem tenth_not_dyadic : (1 / 10 : ℚ) ∉ baseFractions 2 := by
  rintro ⟨m, k, h⟩
  have hp : (0 : ℚ) < (2 : ℚ) ^ k := by positivity
  have h1 : (2 : ℚ) ^ k = 10 * m := by
    push_cast at h
    field_simp at h
    linarith
  have h2 : (2 : ℤ) ^ k = 10 * m := by exact_mod_cast h1
  have h3 : (5 : ℤ) ∣ 2 ^ k := ⟨2 * m, by rw [h2]; ring⟩
  have h4 : (5 : ℤ) ∣ 2 := (Int.prime_iff_natAbs_prime.2 (by norm_num)).dvd_of_dvd_pow h3
  omega

/-- Over the decimals, for `x = 1/3`, every question that can be asked is settled by a finite
search. -/
theorem search_stops_third {R : OracleType decimals} (h : R.IsProto)
    (hx : R.rel h = ofPoint (1 / 3 : ℚ)) {P : ℕ → Ivl ℚ} (hP : ∀ n, P n ∈ R.Pro)
    (hlen : ∀ n, (P n).len < 1 / (n + 1)) (I : Ivl ℚ) (hI : I.In decimals) :
    ∃ n, (P n).StrictIn I ∨ ¬ (P n).Meets I :=
  OracleType.search_stops_of_not_mem h third_not_decimal hx hP hlen I hI

/-- Over the dyadics the same holds for `1/10`. -/
theorem search_stops_tenth {R : OracleType (baseFractions 2)} (h : R.IsProto)
    (hx : R.rel h = ofPoint (1 / 10 : ℚ)) {P : ℕ → Ivl ℚ} (hP : ∀ n, P n ∈ R.Pro)
    (hlen : ∀ n, (P n).len < 1 / (n + 1)) (I : Ivl ℚ) (hI : I.In (baseFractions 2)) :
    ∃ n, (P n).StrictIn I ∨ ¬ (P n).Meets I :=
  OracleType.search_stops_of_not_mem h tenth_not_dyadic hx hP hlen I hI

/-- A base that avoids a point never stalls there: over `F ∖ {c}`, for `x = c̄`, every question
that can be asked is settled by a finite search. -/
theorem search_stops_avoid [Archimedean F] (c : F) {R : OracleType ({c}ᶜ : Set F)}
    (h : R.IsProto) (hx : R.rel h = ofPoint c) {P : ℕ → Ivl F} (hP : ∀ n, P n ∈ R.Pro)
    (hlen : ∀ n, (P n).len < 1 / (n + 1)) (I : Ivl F) (hI : I.In ({c}ᶜ : Set F)) :
    ∃ n, (P n).StrictIn I ∨ ¬ (P n).Meets I :=
  OracleType.search_stops_of_not_mem h (fun hc => hc rfl) hx hP hlen I hI

end Oracles
