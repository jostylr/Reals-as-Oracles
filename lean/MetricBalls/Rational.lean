import MetricBalls.Maps
import DedekindRelations.Isomorphism

/-!
# Subsets of the line (`metric.tex`, the example after Corollary 9.1 and Section 10, "Relations")

* The example with `E = {0} ∪ {1 + 1/n}`: a net for the trace of a ball of the family is not
  enough in the Covering property.
* For `E = ℚ`, the balls of rational radius of a locating family are the intervals of a rational
  betweenness relation, and every relation arises this way from exactly one family.
* `Ē` is isometric to Mathlib's completion.
-/

namespace MetricBalls

open Set Filter Topology LocatingFamily

noncomputable section

/-! ### The example -/

/-- The locating family on `E ⊆ ℝ` of a real point in the closure of `E`. -/
def atPoint {E : Set ℝ} (u : ℝ) (hu : u ∈ closure E) : LocatingFamily E :=
  LocatingFamily.ofRadius (fun c => |c.1 - u|)
    (fun c c' => by rw [Subtype.dist_eq, Real.dist_eq]; exact abs_sub_le c.1 c'.1 u)
    (fun c c' => by
      rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm c'.1 u]; exact abs_sub_le c.1 u c'.1)
    (fun ε hε => by
      obtain ⟨c, hc, h⟩ := Metric.mem_closure_iff.1 hu ε hε
      exact ⟨⟨c, hc⟩, by rwa [Real.dist_eq, abs_sub_comm] at h⟩)

theorem mem_atPoint {E : Set ℝ} {u : ℝ} (hu : u ∈ closure E) {c : E} {r : ℝ} :
    (c, r) ∈ atPoint u hu ↔ |c.1 - u| ≤ r := by
  rw [mem_iff_rad, atPoint, rad_ofRadius]

/-- `E = {0} ∪ {1 + 1/n : n ≥ 1}`. -/
def exSet : Set ℝ := insert 0 (range fun n : ℕ => 1 + 1 / ((n : ℝ) + 1))

theorem one_mem_closure : (1 : ℝ) ∈ closure exSet := by
  refine mem_closure_of_tendsto (f := fun n : ℕ => 1 + 1 / ((n : ℝ) + 1)) (b := atTop) ?_
    (Eventually.of_forall fun n => Or.inr ⟨n, rfl⟩)
  simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1

/-- The example after Corollary 9.1.  The ball of center `0` and radius `1` is a ball of the family
of the point `1`; `{0}` is an `ε`-net for its trace; and for `ε < 1` the ball of center `0` and
radius `ε` is not a ball of the family. -/
theorem trace_net_example {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    let o : exSet := ⟨0, Or.inl rfl⟩
    (o, (1 : ℝ)) ∈ atPoint 1 one_mem_closure ∧ (∀ q : exSet, Ball.Has (o, (1 : ℝ)) q ↔ q = o) ∧
      IsNet {o} ε (o, (1 : ℝ)) ∧ (o, ε) ∉ atPoint 1 one_mem_closure := by
  intro o
  have h : ∀ q : exSet, Ball.Has (o, (1 : ℝ)) q ↔ q = o := by
    rintro ⟨q, rfl | ⟨n, rfl⟩⟩
    · simp [Ball.Has, o]
    · have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      constructor
      · intro hq
        have hq' : |(0 : ℝ) - (1 + 1 / ((n : ℝ) + 1))| ≤ 1 := hq
        rw [abs_of_neg (by linarith)] at hq'
        linarith
      · intro e
        have : 1 + 1 / ((n : ℝ) + 1) = 0 := congrArg Subtype.val e
        linarith
  refine ⟨(mem_atPoint _).2 (by simp [o]), h, fun q hq => ⟨o, by simp, ?_⟩, fun hn => ?_⟩
  · rw [(h q).1 hq, dist_self]; exact h0.le
  · have := (mem_atPoint _).1 hn
    simp only [o] at this
    norm_num at this
    linarith

/-! ### Relations -/

open DedekindRelations DedekindRelations.OrderedFieldBase

/-- The real point of a locating family of `ℚ`. -/
theorem exists_real (x : LocatingFamily ℚ) : ∃ u : ℝ, ∀ c, x.rad c = |(c : ℝ) - u| := by
  have hf : Isometry ((↑) : ℚ → ℝ) := Isometry.of_dist_eq fun p q => (Rat.dist_eq p q).symm
  obtain ⟨u, hu⟩ := (complete_iff_completeSpace.2 inferInstance : Complete ℝ) (extend hf.lipschitzWith x)
  refine ⟨u, fun c => ?_⟩
  rw [← dist_point_eq_rad, ← (isometry_extend hf).dist_eq, extend_point, dist_point_eq_rad,
    rad_eq_dist hu, dist_comm]
  rw [Real.dist_eq, abs_sub_comm]

/-- `a ∣ b` as a ball: center `(a+b)/2` and radius `|a-b|/2`. -/
def ballOf (a b : ℚ) : Ball ℚ := ((a + b) / 2, |(a : ℝ) - b| / 2)

theorem ballOf_mem {x : LocatingFamily ℚ} {u : ℝ} (hu : ∀ c, x.rad c = |(c : ℝ) - u|) (a b : ℚ) :
    ballOf a b ∈ x ↔ min (a : ℝ) b ≤ u ∧ u ≤ max (a : ℝ) b := by
  unfold ballOf
  rw [mem_iff_rad, hu]
  push_cast
  rcases le_total (a : ℝ) b with h | h
  · rw [min_eq_left h, max_eq_right h, abs_of_nonpos (by linarith : (a : ℝ) - b ≤ 0), abs_le]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  · rw [min_eq_right h, max_eq_left h, abs_of_nonneg (by linarith : (0 : ℝ) ≤ a - b), abs_le]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- A rational betweenness relation in terms of its real number. -/
theorem rel_iff_real (y : Relation ℚ) (a b : ℚ) :
    y.rel a b ↔ min (a : ℝ) b ≤ Relation.realIso y ∧ Relation.realIso y ≤ max (a : ℝ) b := by
  have hq : ∀ q : ℚ, Relation.realIso (Relation.ofPoint q) = (q : ℝ) := fun q => by
    have := (map_ratCast (Relation.realIso (F := ℚ)) q)
    rw [← this]; congr 1
    exact (map_ratCast (Relation.ofPointHom (F := ℚ)) q)
  have key : ∀ a b : ℚ, a ≤ b → (y.rel a b ↔ (a : ℝ) ≤ Relation.realIso y ∧ Relation.realIso y ≤ b) := by
    intro a b h
    rw [Relation.rel_iff_le_of_le h, ← hq a, ← hq b]
    exact and_congr (OrderIsoClass.map_le_map_iff Relation.realIso).symm
      (OrderIsoClass.map_le_map_iff Relation.realIso).symm
  rcases le_total a b with h | h
  · have h' : (a : ℝ) ≤ b := by exact_mod_cast h
    rw [min_eq_left h', max_eq_right h']; exact key a b h
  · have h' : (b : ℝ) ≤ a := by exact_mod_cast h
    rw [min_eq_right h', max_eq_left h', ← key b a h]
    exact ⟨fun h => y.isBetRel.symm h, fun h => y.isBetRel.symm h⟩

/-- Section 10, Relations: the balls of rational radius of a locating family of `ℚ` form a rational
betweenness relation. -/
theorem exists_relation (x : LocatingFamily ℚ) : ∃! y : Relation ℚ, ∀ a b, y.rel a b ↔ ballOf a b ∈ x := by
  obtain ⟨u, hu⟩ := exists_real x
  refine ⟨Relation.realIso.symm u, fun a b => ?_, fun y hy => ?_⟩
  · rw [rel_iff_real, ballOf_mem hu, OrderRingIso.apply_symm_apply]
  · apply Relation.ext
    funext a b
    apply propext
    rw [hy, ballOf_mem hu, rel_iff_real, OrderRingIso.apply_symm_apply]

/-- Section 10, Relations: every relation arises, from exactly one locating family. -/
theorem exists_locatingFamily (y : Relation ℚ) :
    ∃! x : LocatingFamily ℚ, ∀ a b, y.rel a b ↔ ballOf a b ∈ x := by
  set u := Relation.realIso y with hu
  let x : LocatingFamily ℚ := ofRadius (fun c => |(c : ℝ) - u|)
    (fun c c' => by rw [Rat.dist_eq]; exact abs_sub_le _ _ _)
    (fun c c' => by rw [Rat.dist_eq, abs_sub_comm (c' : ℝ) u]; exact abs_sub_le _ _ _)
    (fun ε hε => by
      obtain ⟨c, h1, h2⟩ := exists_rat_btwn (show u - ε < u by linarith)
      exact ⟨c, by rw [abs_lt]; constructor <;> linarith⟩)
  have hx : ∀ c, x.rad c = |(c : ℝ) - u| := fun c => rad_ofRadius _ _ _ _ c
  refine ⟨x, fun a b => by rw [rel_iff_real, ballOf_mem hx], fun x' hx' => ?_⟩
  obtain ⟨u', hu'⟩ := exists_real x'
  have : u' = u := by
    by_contra hne
    have key : ∀ s t : ℝ, s < t → ∃ a b : ℚ, a ≤ b ∧ (a : ℝ) ≤ s ∧ s ≤ b ∧ (b : ℝ) < t := by
      intro s t h
      obtain ⟨b, h1, h2⟩ := exists_rat_btwn h
      obtain ⟨a, h3⟩ := exists_rat_lt s
      exact ⟨a, b, by exact_mod_cast (h3.trans h1).le, h3.le, h1.le, h2⟩
    have eqv : ∀ a b : ℚ, a ≤ b → (((a : ℝ) ≤ u ∧ u ≤ b) ↔ ((a : ℝ) ≤ u' ∧ u' ≤ b)) := by
      intro a b h
      have h' : (a : ℝ) ≤ b := by exact_mod_cast h
      have := (rel_iff_real y a b).symm.trans ((hx' a b).trans (ballOf_mem hu' a b))
      rwa [min_eq_left h', max_eq_right h'] at this
    rcases lt_or_gt_of_ne hne with h | h
    · obtain ⟨a, b, h1, h2, h3, h4⟩ := key u' u h
      exact absurd ((eqv a b h1).2 ⟨h2, h3⟩).2 (not_le.2 h4)
    · obtain ⟨a, b, h1, h2, h3, h4⟩ := key u u' h
      exact absurd ((eqv a b h1).1 ⟨h2, h3⟩).2 (not_le.2 h4)
  exact ext_rad fun c => by rw [hu', hx, this]

/-! ### Mathlib's completion, and spaces with finitely covered balls -/

/-- Section 10, Cauchy sequences: `Ē` is isometric to Mathlib's completion over `E`. -/
theorem isometric_completion (E : Type*) [MetricSpace E] :
    ∃ j : LocatingFamily E ≃ᵢ UniformSpace.Completion E, ∀ p, j (point p) = p := by
  obtain ⟨j, ⟨h1, h2, h3⟩, -⟩ := completion_unique (complete_iff_completeSpace.2 inferInstance)
    (UniformSpace.Completion.coe_isometry (α := E)) UniformSpace.Completion.denseRange_coe
  exact ⟨⟨Equiv.ofBijective j ⟨h1.injective, h2⟩, h1⟩, h3⟩

/-- Rational points of `ℝⁿ` with the maximum distance have finitely covered balls; more generally
any subset of a proper metric space does. -/
theorem finitelyCovered_of_proper {M : Type*} [MetricSpace M] [ProperSpace M] (E : Set M) :
    FinitelyCoveredBalls E := by
  intro A ε hε
  have hK : TotallyBounded ((↑) '' {q : E | A.Has q} : Set M) :=
    ((isCompact_closedBall A.1.1 A.2).totallyBounded).subset (by
      rintro _ ⟨q, hq, rfl⟩
      rw [Metric.mem_closedBall, dist_comm]; exact hq)
  obtain ⟨t, ht, hfin, hc⟩ := Metric.finite_approx_of_totallyBounded hK ε hε
  refine ⟨(hfin.preimage Subtype.val_injective.injOn : ((↑) ⁻¹' t : Set E).Finite).toFinset,
    fun q hq => ?_⟩
  obtain ⟨y, hy, hyq⟩ := mem_iUnion₂.1 (hc ⟨q, hq, rfl⟩)
  obtain ⟨z, -, rfl⟩ := ht hy
  exact ⟨z, by simpa using hy, (dist_comm (z : M) q).trans_le (Metric.mem_ball.1 hyq).le⟩

/-- An infinite dimensional normed space does not have finitely covered balls. -/
theorem not_finitelyCovered {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (h : ¬ FiniteDimensional ℝ V) : ¬ FinitelyCoveredBalls V := by
  intro hc
  obtain ⟨R, f, -, hR, hf⟩ := exists_seq_norm_le_one_le_norm_sub (𝕜 := ℝ) h
  obtain ⟨t, ht⟩ := hc (0, R) (1 / 3) (by norm_num)
  have hq : ∀ n, ∃ z ∈ t, dist z (f n) ≤ 1 / 3 := fun n =>
    ht (f n) (show dist (0 : V) (f n) ≤ R by rw [dist_zero_left]; exact hR n)
  choose g hg hgd using hq
  obtain ⟨m, -, n, -, hmn, he⟩ :=
    infinite_univ.exists_ne_map_eq_of_mapsTo (f := g) (fun n _ => hg n) t.finite_toSet
  have h1 := hf hmn
  have h2 := dist_triangle_left (f m) (f n) (g m)
  have h3 := hgd m
  have h4 := hgd n
  rw [← he] at h4
  simp only [dist_eq_norm] at h2 h3 h4
  linarith

end

end MetricBalls
