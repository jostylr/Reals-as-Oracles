import LinearStructures.StraightCompletion
import LinearStructures.Common

/-!
# Two examples of straight lines (Examples 2.2 and 2.3, Section 5.2)

The rational straight lines of `ℚⁿ` do not satisfy (L3) when `n ≥ 2`.  The axis together with a
parabola gives the same abstract line system wherever the two curves cross, and the gaps of the
axis and of the parabola are always different points of the completion.
-/

namespace LinearStructures

open Set Walls

/-! ### (L3) fails for rational straight lines -/

section L3

variable {ι : Type*} [Fintype ι]

/-- The points of `ℚⁿ` between `a` and `b`. -/
def ratSeg (a b : (univ : Set (ι → ℚ))) : Set (univ : Set (ι → ℚ)) :=
  {p | rat p.1 ∈ segment ℝ (rat a.1) (rat b.1)}

theorem ratSeg_sub {n : Set (univ : Set (ι → ℚ))} (hn : n ∈ ratLines ι)
    {p q : (univ : Set (ι → ℚ))} (hp : p ∈ n) (hq : q ∈ n) (hpq : p ≠ q) : ratSeg p q ⊆ n := by
  have hj := Carriers.isLineSystem.joins_between hn hp hq hpq
  have e := (joins_aff_iff hpq).1 hj
  exact fun s hs => between_subset (e.symm.subset hs)

variable [DecidableEq ι]

/-- A point of the rational plane `ℚⁿ` on a coordinate axis. -/
def axPt (i : ι) (t : ℚ) : (univ : Set (ι → ℚ)) := ⟨Pi.single i t, mem_univ _⟩

omit [Fintype ι] in
theorem mem_axSeg {i : ι} {p : (univ : Set (ι → ℚ))} (h : p ∈ ratSeg (axPt i 0) (axPt i 1)) :
    0 ≤ p.1 i ∧ p = axPt i (p.1 i) := by
  obtain ⟨x, y, hx, hy, hxy, e⟩ := h
  have h1 : ∀ k, (p.1 k : ℝ) = y * (Pi.single i (1 : ℚ) : ι → ℚ) k := fun k => by
    have := congrFun e k
    simp only [axPt, rat, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_zero, Pi.zero_apply,
      Rat.cast_zero, mul_zero, zero_add] at this
    exact this.symm
  constructor
  · have := h1 i
    rw [Pi.single_eq_same, Rat.cast_one, mul_one] at this
    exact_mod_cast this.symm ▸ hy
  · apply Subtype.ext
    funext k
    by_cases hk : k = i
    · subst hk; simp [axPt]
    · have := h1 k
      rw [Pi.single_eq_of_ne hk, Rat.cast_zero, mul_zero] at this
      simp only [axPt, Pi.single_eq_of_ne hk]
      exact_mod_cast this

/-- Example 2.2: for `n ≥ 2` the rational straight lines do not satisfy (L3). -/
theorem not_L3_straight {i j : ι} (hij : i ≠ j) : ¬ L3 (ratLines ι) := by
  intro h
  have h0 : ∀ k : ι, axPt k 0 = axPt i 0 := fun k => Subtype.ext (by simp [axPt])
  have hne : ∀ k : ι, axPt k 0 ≠ axPt k 1 := fun k e => by
    have := congrFun (congrArg Subtype.val e) k
    simp [axPt] at this
  have hJ : ∀ k : ι, Joins (ratLines ι) (ratSeg (axPt k 0) (axPt k 1)) (axPt k 0) (axPt k 1) :=
    fun k => (joins_aff_iff (hne k)).2 rfl
  -- a line in the union cannot meet both arms off the corner
  have key : ∀ n ∈ ratLines ι, n ⊆ ratSeg (axPt i 0) (axPt i 1) ∪ ratSeg (axPt j 0) (axPt j 1) →
      ∀ p ∈ n, p ∈ ratSeg (axPt i 0) (axPt i 1) → p ≠ axPt i 0 →
      ∀ q ∈ n, q ∈ ratSeg (axPt j 0) (axPt j 1) → q ≠ axPt j 0 → False := by
    intro n hn hs p hp hpl hp0 q hq hqm hq0
    obtain ⟨hp1, hp2⟩ := mem_axSeg hpl
    obtain ⟨hq1, hq2⟩ := mem_axSeg hqm
    have hp3 : 0 < p.1 i := lt_of_le_of_ne hp1 fun e => hp0 (by rw [hp2, ← e])
    have hq3 : 0 < q.1 j := lt_of_le_of_ne hq1 fun e => hq0 (by rw [hq2, ← e])
    have hpj : p.1 j = 0 := by rw [hp2]; simp [axPt, Pi.single_eq_of_ne hij.symm]
    have hqi : q.1 i = 0 := by rw [hq2]; simp [axPt, Pi.single_eq_of_ne hij]
    have hpq : p ≠ q := fun e => by rw [e, hqi] at hp3; exact lt_irrefl _ hp3
    let s : (univ : Set (ι → ℚ)) := ⟨fun k => (p.1 k + q.1 k) / 2, mem_univ _⟩
    have hs1 : s ∈ n := ratSeg_sub hn hp hq hpq ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
      funext k
      simp only [s, rat, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast; ring⟩
    have hsi : s.1 i ≠ 0 := by simp only [s, hqi, add_zero]; positivity
    have hsj : s.1 j ≠ 0 := by simp only [s, hpj, zero_add]; positivity
    rcases hs hs1 with h1 | h1
    · refine hsj ?_
      rw [(mem_axSeg h1).2]; simp [axPt, Pi.single_eq_of_ne hij.symm]
    · refine hsi ?_
      rw [(mem_axSeg h1).2]; simp [axPt, Pi.single_eq_of_ne hij]
  have hend : ∀ k : ι, IsEnd (ratLines ι) (ratSeg (axPt k 0) (axPt k 1)) (axPt k 0) := by
    intro k
    refine ⟨(hJ k).2.1, fun u hu v hv huv hm => ?_⟩
    have hj := Carriers.isLineSystem.joins_between (hJ k).1 hu hv huv
    have e := (joins_aff_iff huv).1 hj
    obtain ⟨x, y, hx, hy, hxy, e'⟩ := e.subset hm
    obtain ⟨hu1, hu2⟩ := mem_axSeg hu
    obtain ⟨hv1, hv2⟩ := mem_axSeg hv
    have h1 := congrFun e' k
    simp only [axPt, rat, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_zero, Pi.zero_apply,
      Rat.cast_zero] at h1
    have hu1' : (0 : ℝ) ≤ u.1 k := by exact_mod_cast hu1
    have hv1' : (0 : ℝ) ≤ v.1 k := by exact_mod_cast hv1
    have hzero : (u.1 k : ℝ) = 0 ∨ (v.1 k : ℝ) = 0 := by
      by_contra hc
      push Not at hc
      have hu3 := lt_of_le_of_ne hu1' hc.1.symm
      have hv3 := lt_of_le_of_ne hv1' hc.2.symm
      rcases hx.eq_or_lt with rfl | hx
      · rw [zero_add] at hxy; subst hxy; linarith
      · nlinarith [mul_pos hx hu3, mul_nonneg hy hv1']
    rcases hzero with h2 | h2
    · left; rw [hu2, show u.1 k = 0 by exact_mod_cast h2]
    · right; rw [hv2, show v.1 k = 0 by exact_mod_cast h2]
  have hU := h _ (hJ i).1 _ (hJ j).1 (axPt i 0) (by
    ext p
    constructor
    · rintro ⟨h1, h2⟩
      have : p.1 i = 0 := by rw [(mem_axSeg h2).2]; simp [axPt, Pi.single_eq_of_ne hij]
      rw [mem_singleton_iff, (mem_axSeg h1).2, this]
    · rintro rfl
      exact ⟨(hJ i).2.1, h0 j ▸ (hJ j).2.1⟩) (hend i) (h0 j ▸ hend j) (by
    rintro n hn hs ⟨⟨p, hp, hp'⟩, ⟨q, hq, hq'⟩⟩
    exact key n hn (hs.trans sdiff_subset) p hp hp' (hs hp).2 q hq hq' (h0 j ▸ (hs hq).2))
  exact key _ hU Subset.rfl _ (Or.inl (hJ i).2.2.1) (hJ i).2.2.1 (hne i).symm _
    (Or.inr (hJ j).2.2.1) (hJ j).2.2.1 (hne j).symm

end L3

/-! ### The axis and a parabola -/

/-- The axis (`false`) and the parabola `y = x² - k` (`true`), each ordered by `x`. -/
def curve (k : ℚ) (p : ℚ × Bool) : ℚ × ℚ := (p.1, if p.2 then p.1 ^ 2 - k else 0)

/-- The convex subsets with at least two points of the two curves, in parameters. -/
def curveLines : Set (Set (ℚ × Bool)) :=
  {l | ∃ (b : Bool) (J : Set ℚ), J.Nontrivial ∧ J.OrdConnected ∧ l = (fun q => (q, b)) '' J}

theorem curve_injective {k : ℚ} (hk : ¬ IsSquare k) : Function.Injective (curve k) := by
  have key : ∀ q : ℚ, q ^ 2 - k ≠ 0 := fun q h => hk ⟨q, by linarith [sq q]⟩
  rintro ⟨q, b⟩ ⟨q', b'⟩ h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  change q = q' at h1
  subst h1
  cases b <;> cases b' <;> simp [curve] at h2 ⊢
  · exact key q h2.symm
  · exact key q h2

theorem isLineSystem_curveLines : IsLineSystem curveLines where
  two := by
    rintro _ ⟨b, J, h2, _, rfl⟩; exact h2.image fun _ _ h => (Prod.ext_iff.1 h).1
  seg := by
    rintro _ ⟨b, J, h2, hJ, rfl⟩
    refine ⟨fun p q => p.1 ≤ q.1, ⟨fun _ _ => le_rfl, fun _ _ _ _ _ _ => le_trans, ?_,
      fun p _ q _ => le_total _ _⟩, fun m hm hm2 => ?_⟩
    · rintro _ ⟨u, _, rfl⟩ _ ⟨v, _, rfl⟩ h1 h2; exact Prod.ext (le_antisymm h1 h2) rfl
    constructor
    · rintro ⟨b', N, hN2, hN, rfl⟩
      obtain ⟨w, hw⟩ := hN2.nonempty
      obtain ⟨_, _, e⟩ := hm ⟨w, hw, rfl⟩
      obtain rfl : b = b' := (Prod.ext_iff.1 e).2
      rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ _ ⟨w, _, rfl⟩ h1 h2
      exact ⟨w, hN.out hu hv ⟨h1, h2⟩, rfl⟩
    · intro h
      have e : m = (fun q => (q, b)) '' {q ∈ J | (q, b) ∈ m} := by
        ext p
        constructor
        · intro hp
          obtain ⟨q, hq, rfl⟩ := hm hp
          exact ⟨q, ⟨hq, hp⟩, rfl⟩
        · rintro ⟨q, hq, rfl⟩; exact hq.2
      refine ⟨b, _, nontrivial_of_image _ _ (e ▸ hm2), ⟨?_⟩, e⟩
      intro u hu v hv w hw
      have hwJ := hJ.out hu.1 hv.1 hw
      exact ⟨hwJ, h _ hu.2 _ hv.2 _ ⟨w, hwJ, rfl⟩ hw.1 hw.2⟩

/-- Section 5.2.  The parabolas `y = x² - 2` and `y = x² - 3` with the axis are realizations of one
line system, by maps that agree on the axis, though they cross the axis at different places.  And a
gap of the axis is never the same point of the completion as a gap of the parabola. -/
theorem crossings_undetermined :
    Function.Injective (curve 2) ∧ Function.Injective (curve 3) ∧
    (∀ q, curve 2 (q, false) = curve 3 (q, false)) ∧
    ∀ l ∈ curveLines, ∀ m ∈ curveLines, l ⊆ {p | p.2 = false} → m ⊆ {p | p.2 = true} →
      ∀ x y, RelP (Ivl curveLines l) x → RelP (Ivl curveLines m) y → (∀ p, {p} ∉ x) →
        (∀ p, {p} ∉ y) → ∀ p, ¬ (Inc curveLines x p ∧ Inc curveLines y p) := by
  refine ⟨curve_injective (by decide +kernel), curve_injective (by decide +kernel), fun _ => rfl, ?_⟩
  intro l hl m _ hl' hm' x y hx hy hgx hgy p hp
  obtain ⟨t, ht, h1, h2, _⟩ := (isLineSystem_curveLines.same_point_iff hl hx hy hgx hgy).1 ⟨p, hp⟩
  obtain ⟨w, hw⟩ := (isLineSystem_curveLines.two t ht.1).nonempty
  have e1 := hl' (h1 hw)
  have e2 := hm' (h2 hw)
  exact Bool.false_ne_true (e1.symm.trans e2)

/-- Section 5.1: `(√2, √3)` is on no rational straight line of the plane, so completion along the
straight lines does not supply it. -/
theorem sqrt_two_three_not_on_line (ℓ : FullLine (Fin 2)) : (![√2, √3] : Fin 2 → ℝ) ∉ ℓ.1 := by
  intro h
  rw [ℓ.eq_range] at h
  obtain ⟨t, ht⟩ := h
  have e0 : (ℓ.q 0 : ℝ) + t * ℓ.d 0 = √2 := by simpa [FullLine.γ, rat] using congrFun ht 0
  have e1 : (ℓ.q 1 : ℝ) + t * ℓ.d 1 = √3 := by simpa [FullLine.γ, rat] using congrFun ht 1
  have s2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have s3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  set A := ℓ.d 0 with hA
  set C := ℓ.d 1 with hC
  set B := ℓ.d 0 * ℓ.q 1 - ℓ.q 0 * ℓ.d 1 with hB
  have hA0 : A ≠ 0 := by
    intro h0
    rw [h0, Rat.cast_zero, mul_zero, add_zero] at e0
    exact irrational_sqrt_two ⟨_, e0⟩
  have h1 : (A : ℝ) * √3 = B + C * √2 := by
    rw [← e0, ← e1, hB]; push_cast; ring
  have h2 : 3 * (A : ℝ) ^ 2 = B ^ 2 + 2 * C ^ 2 + 2 * B * C * √2 := by
    have := congrArg (fun z => z * z) h1
    linear_combination this - (A : ℝ) ^ 2 * s3 + (C : ℝ) ^ 2 * s2
  have hBC : B * C = 0 := by
    by_contra hne
    refine irrational_sqrt_two ⟨(3 * A ^ 2 - B ^ 2 - 2 * C ^ 2) / (2 * (B * C)), ?_⟩
    have hne' : (B : ℝ) * C ≠ 0 := by exact_mod_cast hne
    push_cast
    rw [div_eq_iff (mul_ne_zero two_ne_zero hne')]
    linear_combination h2
  have h3 : 3 * A ^ 2 = B ^ 2 + 2 * C ^ 2 := by
    have h4 : (B : ℝ) * C = 0 := by exact_mod_cast hBC
    have : 3 * (A : ℝ) ^ 2 = B ^ 2 + 2 * C ^ 2 := by linear_combination h2 + 2 * √2 * h4
    exact_mod_cast this
  rcases mul_eq_zero.1 hBC with h0 | h0
  · refine (by decide +kernel : ¬ IsSquare (6 : ℚ)) ⟨2 * C / A, ?_⟩
    rw [h0] at h3
    field_simp
    linear_combination 2 * h3
  · refine (by decide +kernel : ¬ IsSquare (3 : ℚ)) ⟨B / A, ?_⟩
    rw [h0] at h3
    field_simp
    linear_combination h3

end LinearStructures
