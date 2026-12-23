import LinearStructures.WallAffine

/-!
# Rational points of rational polyhedra, and the topology of Theorem 7

Rational points are dense in every rational polyhedron.  This gives the description of the
boxes in Section 9 (for a trace of a rational polyhedron, bounded along every rational line and
bounded are the same) and is used for the holes.  The last part is Corollary 9.1.
-/

namespace LinearStructures.Walls

open Set Topology

variable {ι : Type*} [Fintype ι]

/-- A real point has rational approximations satisfying every rational homogeneous equation
that it satisfies. -/
theorem exists_rat_hom (v : ι → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : ι → ℚ, ‖rat w - v‖ < ε ∧ ∀ a : ι → ℚ, lin a v = 0 → ∑ i, a i * w i = 0 := by
  classical
  let V : Submodule ℚ ℝ := Submodule.span ℚ (range v)
  have : FiniteDimensional ℚ V := FiniteDimensional.span_of_finite ℚ (finite_range v)
  let e := Module.finBasis ℚ V
  let x : ι → V := fun i => ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩
  have hx : ∀ i, v i = ∑ j, (e.repr (x i) j : ℝ) * (e j : ℝ) := fun i => by
    have := congrArg (Subtype.val : V → ℝ) (e.sum_repr (x i))
    change (x i : ℝ) = _
    conv_lhs => rw [← this]
    rw [Submodule.coe_sum]
    simp [Rat.smul_def]
  let φ : (Fin (Module.finrank ℚ V) → ℝ) → ι → ℝ := fun y i => ∑ j, (e.repr (x i) j : ℝ) * y j
  have hφ : Continuous φ := by fun_prop
  have h0 : φ (fun j => (e j : ℝ)) = v := funext fun i => (hx i).symm
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 (hφ.continuousAt (x := fun j => (e j : ℝ))) ε hε
  obtain ⟨q, hq⟩ := exists_rat_near (fun j => (e j : ℝ)) hδ
  refine ⟨fun i => ∑ j, e.repr (x i) j * q j, ?_, fun a ha => ?_⟩
  · have := h (x := rat q) (by rw [dist_eq_norm]; exact hq)
    rw [h0, dist_eq_norm] at this
    convert this using 3
    ext i; simp [rat, φ]
  · have h1 : ∑ i, a i • x i = 0 := by
      apply Subtype.ext
      simpa [Rat.smul_def, lin] using ha
    have h2 : ∀ j, ∑ i, a i * e.repr (x i) j = 0 := fun j => by
      have := congrArg (fun y => e.repr y j) h1
      simpa using this
    calc ∑ i, a i * ∑ j, e.repr (x i) j * q j = ∑ j, (∑ i, a i * e.repr (x i) j) * q j := by
          simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
          exact Finset.sum_comm
      _ = 0 := by simp [h2]

/-- A real point has rational approximations satisfying every rational equation it satisfies. -/
theorem exists_rat_aff (u : ι → ℝ) {O : Set (ι → ℝ)} (hO : O ∈ 𝓝 u) :
    ∃ w : ι → ℚ, rat w ∈ O ∧ ∀ (a : ι → ℚ) (s : ℚ), lin a u = s → ∑ i, a i * w i = s := by
  let v : Option ι → ℝ := fun o => o.elim 1 u
  let φ : (Option ι → ℝ) → ι → ℝ := fun y i => y (some i) / y none
  have h0 : φ v = u := by ext i; simp [φ, v]
  have hφ : ContinuousAt φ v := by
    refine continuousAt_pi.2 fun i => ?_
    exact (continuous_apply (some i)).continuousAt.div (continuous_apply none).continuousAt
      (by simp [v])
  have h1 : ∀ᶠ y in 𝓝 v, φ y ∈ O ∧ y none ≠ 0 :=
    (Filter.Tendsto.eventually_mem hφ (by rw [h0]; exact hO)).and
      ((continuous_apply none).continuousAt.eventually_ne (by simp [v]))
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 h1
  obtain ⟨w, hw, hw'⟩ := exists_rat_hom v hδ
  obtain ⟨h2, h3⟩ := h (y := rat w) (by rw [dist_eq_norm]; exact hw)
  have h3' : w none ≠ 0 := fun e => h3 (by simp [rat, e])
  refine ⟨fun i => w (some i) / w none, ?_, fun a s ha => ?_⟩
  · convert h2 using 1
    ext i; simp [rat, φ]
  · have := hw' (fun o => o.elim (-s) a) (by
      rw [lin, Fintype.sum_option]
      simp only [Option.elim, v]
      rw [lin] at ha
      rw [ha]; push_cast; ring)
    rw [Fintype.sum_option] at this
    simp only [Option.elim] at this
    simp only [mul_div_assoc', ← Finset.sum_div]
    rw [div_eq_iff h3']
    linarith

/-- The real polyhedron of a finite list of rational inequalities `a · z ≤ s`. -/
def poly (P : List ((ι → ℚ) × ℚ)) : Set (ι → ℝ) := {z | ∀ c ∈ P, lin c.1 z ≤ c.2}

theorem isClosed_poly (P : List ((ι → ℚ) × ℚ)) : IsClosed (poly P) := by
  have : poly P = ⋂ c, ⋂ (_ : c ∈ P), {z | lin c.1 z ≤ c.2} := by ext; simp [poly]
  rw [this]
  exact isClosed_iInter fun c => isClosed_iInter fun _ =>
    isClosed_le (continuous_lin _) continuous_const

theorem convex_poly (P : List ((ι → ℚ) × ℚ)) : Convex ℝ (poly P) := by
  intro x hx y hy a b ha hb hab c hc
  rw [lin_add, lin_smul, lin_smul]
  calc _ ≤ a * c.2 + b * c.2 := add_le_add (mul_le_mul_of_nonneg_left (hx c hc) ha)
        (mul_le_mul_of_nonneg_left (hy c hc) hb)
    _ = c.2 := by rw [← add_mul, hab, one_mul]

/-- Rational points are dense in a rational polyhedron. -/
theorem poly_dense {P : List ((ι → ℚ) × ℚ)} {u : ι → ℝ} (hu : u ∈ poly P) {O : Set (ι → ℝ)}
    (hO : O ∈ 𝓝 u) : ∃ w : ι → ℚ, rat w ∈ O ∧ rat w ∈ poly P := by
  have : ∀ P : List ((ι → ℚ) × ℚ), u ∈ poly P →
      {z | ∀ c ∈ P, lin c.1 u < c.2 → lin c.1 z < c.2} ∈ 𝓝 u := by
    intro P
    induction P with
    | nil => intro _; simp
    | cons c P ih =>
      intro h
      have h1 := ih fun c hc => h c (by simp [hc])
      have h2 : {z | lin c.1 u < c.2 → lin c.1 z < c.2} ∈ 𝓝 u := by
        by_cases hc : lin c.1 u < c.2
        · filter_upwards [(isOpen_lt (continuous_lin c.1) continuous_const).mem_nhds hc]
            with z hz _ using hz
        · simp [hc]
      filter_upwards [h1, h2] with z h3 h4 c' hc'
      rcases List.mem_cons.1 hc' with rfl | hc'
      · exact h4
      · exact h3 c' hc'
  obtain ⟨w, ⟨h1, h2⟩, h3⟩ := exists_rat_aff u (Filter.inter_mem hO (this P hu))
  refine ⟨w, h1, fun c hc => ?_⟩
  rcases (hu c hc).lt_or_eq with h | h
  · exact (h2 c hc h).le
  · rw [lin_rat, h3 _ _ h]

variable {S : Set (ι → ℝ)}

/-- Every finite intersection of closed sides is the trace of a rational polyhedron. -/
theorem exists_poly {L : List (Cut S)} (hL : ∀ c ∈ L, c ∈ (affSpace S).W) :
    ∃ P : List ((ι → ℚ) × ℚ), (∀ c ∈ P, c.1 ≠ 0) ∧
      inter L = {p : S | p.1 ∈ poly P} := by
  induction L with
  | nil => exact ⟨[], by simp, by simp [poly]⟩
  | cons c L ih =>
    obtain ⟨P, h1, h2⟩ := ih fun c hc => hL c (by simp [hc])
    obtain ⟨a, ha, s, rfl⟩ := hL c (by simp)
    refine ⟨(a, s) :: P, ?_, ?_⟩
    · intro c hc
      rcases List.mem_cons.1 hc with rfl | hc
      · exact ha
      · exact h1 c hc
    · rw [inter_cons, h2]
      ext p
      simp [poly, hcut]

theorem box_poly {K : Set S} (hK : K ∈ (affSpace S).Box) :
    ∃ P : List ((ι → ℚ) × ℚ), K = {p : S | p.1 ∈ poly P} := by
  obtain ⟨_, _, L, hL, rfl⟩ := hK
  obtain ⟨P, _, h⟩ := exists_poly hL
  exact ⟨P, h⟩

/-- A trace of a rational polyhedron, if nonempty and bounded, is a box. -/
theorem poly_box {P : List ((ι → ℚ) × ℚ)} (hP : ∀ c ∈ P, c.1 ≠ 0)
    (hne : {p : S | p.1 ∈ poly P}.Nonempty) (hb : (affSpace S).Bdd {p : S | p.1 ∈ poly P}) :
    {p : S | p.1 ∈ poly P} ∈ (affSpace S).Box := by
  refine ⟨hne, hb, P.map fun c => hcut S c.1 c.2, ?_, ?_⟩
  · intro c hc
    obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hc
    exact hcut_mem (hP c' hc') _
  · ext p; simp [inter, poly, hcut]

/-- Bounded along rational lines, as in Section 8.1: on every rational carrier the part in `K`
lies between two points of `S` on the carrier. -/
def LineBdd (K : Set S) : Prop :=
  ∀ q d : ι → ℚ, d ≠ 0 → ∃ t₁ t₂ : ℝ, rat q + t₁ • rat d ∈ S ∧ rat q + t₂ • rat d ∈ S ∧
    ∀ p ∈ K, ∀ t : ℝ, p.1 = rat q + t • rat d → t₁ ≤ t ∧ t ≤ t₂

omit [Fintype ι] in
theorem rat_add_smul (q d : ι → ℚ) (t : ℚ) : rat q + (t : ℝ) • rat d = rat (q + t • d) := by
  ext i; simp [rat]

theorem norm_rat_pos {d : ι → ℚ} (hd : d ≠ 0) : 0 < ‖rat d‖ := by
  refine norm_pos_iff.2 fun e => hd (funext fun i => ?_)
  have := congrFun e i
  simpa [rat] using this

/-- Points far along a rational line are in `S`. -/
theorem Tails.far (hS : Tails S) (q : ι → ℚ) {d : ι → ℚ} (hd : d ≠ 0) :
    ∃ m : ℝ, ∀ t : ℚ, m < |(t : ℝ)| → rat q + (t : ℝ) • rat d ∈ S := by
  obtain ⟨R, hR⟩ := hS
  have h0 := norm_rat_pos hd
  refine ⟨(R + ‖rat q‖) / ‖rat d‖, fun t ht => ?_⟩
  rw [rat_add_smul]
  refine hR _ ?_
  rw [← rat_add_smul]
  rw [div_lt_iff₀ h0] at ht
  have := norm_sub_norm_le ((t : ℝ) • rat d) (-rat q)
  rw [norm_neg, norm_smul, Real.norm_eq_abs, sub_neg_eq_add, add_comm _ (rat q)] at this
  linarith

/-- An unbounded polyhedron has a nonzero recession direction. -/
theorem exists_recession {P : List ((ι → ℚ) × ℚ)} (h : ¬ Bornology.IsBounded (poly P)) :
    ∃ v : ι → ℝ, v ≠ 0 ∧ ∀ c ∈ P, lin c.1 v ≤ 0 := by
  have h1 : ∀ m : ℕ, ∃ z ∈ poly P, (m : ℝ) + 1 < ‖z‖ := by
    intro m
    by_contra hc
    push Not at hc
    exact h ((Metric.isBounded_closedBall (x := (0 : ι → ℝ)) (r := m + 1)).subset fun z hz => by
      simpa using hc z hz)
  choose z hz hzm using h1
  have hpos : ∀ m, 0 < ‖z m‖ := fun m => lt_trans (by positivity) (hzm m)
  have hs : ∀ m, (‖z m‖⁻¹ • z m) ∈ Metric.sphere (0 : ι → ℝ) 1 := fun m => by
    simp [norm_smul, (hpos m).ne']
  obtain ⟨v, hv, φ, hφ, hlim⟩ := (isCompact_sphere (0 : ι → ℝ) 1).tendsto_subseq hs
  refine ⟨v, fun e => by simp [e] at hv, fun c hc => ?_⟩
  have h2 : Filter.Tendsto (fun m => lin c.1 (‖z (φ m)‖⁻¹ • z (φ m))) Filter.atTop
      (𝓝 (lin c.1 v)) := ((continuous_lin c.1).tendsto v).comp hlim
  have h3 : Filter.Tendsto (fun m : ℕ => |(c.2 : ℝ)| * (1 / ((φ m : ℝ) + 1))) Filter.atTop
      (𝓝 (|(c.2 : ℝ)| * 0)) :=
    ((tendsto_one_div_add_atTop_nhds_zero_nat).comp hφ.tendsto_atTop).const_mul _
  rw [mul_zero] at h3
  refine le_of_tendsto_of_tendsto' h2 h3 fun m => ?_
  rw [lin_smul]
  have h4 := hz (φ m) c hc
  have h5 : ‖z (φ m)‖⁻¹ ≤ 1 / ((φ m : ℝ) + 1) := by
    rw [one_div]; exact inv_anti₀ (by positivity) (hzm _).le
  calc _ ≤ ‖z (φ m)‖⁻¹ * |(c.2 : ℝ)| :=
        mul_le_mul_of_nonneg_left (h4.trans (le_abs_self _)) (inv_nonneg.2 (norm_nonneg _))
    _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left h5 (abs_nonneg _)

/-- The recession direction can be taken rational. -/
theorem exists_rat_recession {P : List ((ι → ℚ) × ℚ)} (h : ¬ Bornology.IsBounded (poly P)) :
    ∃ d : ι → ℚ, d ≠ 0 ∧ ∀ c ∈ P, lin c.1 (rat d) ≤ 0 := by
  obtain ⟨v, hv, h1⟩ := exists_recession h
  have : ∀ P : List ((ι → ℚ) × ℚ), ∃ ε > 0, ∀ z : ι → ℝ, ‖z - v‖ < ε →
      ∀ c ∈ P, lin c.1 v < 0 → lin c.1 z < 0 := by
    intro P
    induction P with
    | nil => exact ⟨1, one_pos, by simp⟩
    | cons c P ih =>
      obtain ⟨ε, hε, h2⟩ := ih
      by_cases hc : lin c.1 v < 0
      · obtain ⟨δ, hδ, h3⟩ := Metric.isOpen_iff.1
          (isOpen_lt (continuous_lin c.1) continuous_const) v hc
        refine ⟨min ε δ, lt_min hε hδ, fun z hz c' hc' h4 => ?_⟩
        rcases List.mem_cons.1 hc' with rfl | hc'
        · exact h3 (mem_ball_iff_norm.2 (hz.trans_le (min_le_right _ _)))
        · exact h2 z (hz.trans_le (min_le_left _ _)) c' hc' h4
      · refine ⟨ε, hε, fun z hz c' hc' h4 => ?_⟩
        rcases List.mem_cons.1 hc' with rfl | hc'
        · exact (hc h4).elim
        · exact h2 z hz c' hc' h4
  obtain ⟨ε, hε, h2⟩ := this P
  obtain ⟨d, hd, hd'⟩ := exists_rat_hom v (lt_min hε (norm_pos_iff.2 hv))
  refine ⟨d, fun e => ?_, fun c hc => ?_⟩
  · have := hd.trans_le (min_le_right _ _)
    rw [e, show rat (0 : ι → ℚ) = 0 by ext; simp [rat], zero_sub, norm_neg] at this
    exact this.false
  · rcases (h1 c hc).lt_or_eq with h3 | h3
    · exact (h2 _ (hd.trans_le (min_le_left _ _)) c hc h3).le
    · rw [lin_rat, hd' _ h3]; simp

/-- Section 9: a nonempty trace of a rational polyhedron is bounded along every rational line
exactly when it is bounded.  So the boxes of the walled space are the nonempty bounded traces. -/
theorem Tails.lineBdd_iff (hS : Tails S) {P : List ((ι → ℚ) × ℚ)}
    (hne : {p : S | p.1 ∈ poly P}.Nonempty) :
    LineBdd {p : S | p.1 ∈ poly P} ↔ (affSpace S).Bdd {p : S | p.1 ∈ poly P} := by
  constructor
  · intro h
    refine Bornology.IsBounded.subset (t := poly P) ?_ (by rintro _ ⟨p, hp, rfl⟩; exact hp)
    by_contra hb
    obtain ⟨d, hd, h1⟩ := exists_rat_recession hb
    obtain ⟨p, hp⟩ := hne
    obtain ⟨q, _, hq⟩ := poly_dense hp Filter.univ_mem
    obtain ⟨m, hm⟩ := hS.far q hd
    obtain ⟨t₁, t₂, _, _, h2⟩ := h q d hd
    obtain ⟨n, hn⟩ := exists_nat_gt (max m t₂)
    have h3 : rat q + ((n : ℚ) : ℝ) • rat d ∈ S := hm n (by
      push_cast; rw [Nat.abs_cast]; exact (le_max_left _ _).trans_lt hn)
    have h4 := (h2 ⟨_, h3⟩ (fun c hc => by
      change lin c.1 (rat q + _) ≤ _
      rw [lin_add, lin_smul]
      have h5 := hq c hc
      have h6 := h1 c hc
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) n]) _ rfl).2
    push_cast at h4
    exact absurd ((le_max_right _ _).trans_lt hn) h4.not_gt
  · intro hb q d hd
    obtain ⟨R, hR⟩ := hb.exists_norm_le
    obtain ⟨m, hm⟩ := hS.far q hd
    have h0 := norm_rat_pos hd
    obtain ⟨n, hn⟩ := exists_nat_gt (max m ((R + ‖rat q‖) / ‖rat d‖))
    have hn1 := (le_max_left _ _).trans_lt hn
    have hn2 := (le_max_right _ _).trans_lt hn
    refine ⟨((-n : ℚ) : ℝ), ((n : ℚ) : ℝ), hm _ (by push_cast; rwa [abs_neg, Nat.abs_cast]),
      hm _ (by push_cast; rwa [Nat.abs_cast]), fun p hp t ht => ?_⟩
    have h1 := hR _ (mem_image_of_mem _ hp)
    rw [ht] at h1
    have h2 := norm_sub_norm_le (t • rat d) (-rat q)
    rw [norm_neg, norm_smul, Real.norm_eq_abs, sub_neg_eq_add, add_comm _ (rat q)] at h2
    rw [div_lt_iff₀ h0] at hn2
    have h3 : |t| < n := by
      by_contra hc
      push Not at hc
      nlinarith
    rw [abs_lt] at h3
    push_cast
    exact ⟨h3.1.le, h3.2.le⟩

/-! ### Topology and iteration (Corollary 9.1) -/

theorem Tails.mem_U_iff [Nontrivial ι] (hS : Tails S) {b : ι → ℚ} (hb : b ≠ 0) {t : ℚ}
    {u : closure S} : hS.equiv u ∈ U (affSpace S) (hcut S b t) ↔ lin b u.1 < t := by
  constructor
  · rintro ⟨D, h, hw⟩
    obtain ⟨a, ha, s, rfl⟩ := h.inner_mem
    exact hS.prec_strict ha hb h (F_side hw)
  · intro h
    obtain ⟨m, h1, h2⟩ := exists_rat_btwn h
    refine ⟨_, hS.prec_of hb (by exact_mod_cast h2), (F_onWall (hcut_mem hb m)).2 ?_⟩
    have h3 : u.1 ∈ closure (Subtype.val '' (univ : Set S)) := by simp [u.2]
    exact closure_near h3 ((isOpen_lt (continuous_lin b) continuous_const).mem_nhds h1)
      fun p _ hp => le_of_lt (show lin b p.1 < m from hp)

/-- Corollary 9.1: the bijection of Theorem 7 is a homeomorphism. -/
noncomputable def Tails.homeo [Nontrivial ι] (hS : Tails S) :
    closure S ≃ₜ Fam (affSpace S) := by
  classical
  refine hS.equiv.toHomeomorphOfContinuousOpen ?_ ?_
  · refine continuous_generateFrom_iff.2 ?_
    rintro _ ⟨_, ⟨b, hb, t, rfl⟩, rfl⟩
    have : hS.equiv ⁻¹' U (affSpace S) (hcut S b t) = {u | lin b u.1 < t} := by
      ext u; exact hS.mem_U_iff hb
    rw [this]
    exact isOpen_lt ((continuous_lin b).comp continuous_subtypeVal) continuous_const
  · intro O hO
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨O', hO', rfl⟩ := isOpen_induced_iff.1 hO
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hO' u.1 hu
    obtain ⟨l, r, hl⟩ := exists_rect_near u.1 hε
    refine Filter.mem_of_superset ((isOpen_basic (L := rect S l r) rect_mem).mem_nhds ?_) ?_
    · intro C hC
      obtain ⟨i, rfl | rfl⟩ := mem_rect.1 hC
      · rw [hS.mem_U_iff (single_ne i one_ne_zero), lin_single]
        push_cast; linarith [(hl i).2.2.1]
      · rw [hS.mem_U_iff (single_ne i (by norm_num)), lin_single]
        push_cast; linarith [(hl i).2.1]
    · intro y hy
      obtain ⟨v, rfl⟩ := hS.equiv.surjective y
      refine ⟨v, hb (mem_ball_iff_norm.2 ((pi_norm_lt_iff hε).2 fun i => ?_)), rfl⟩
      have h1 := hy _ (mem_rect.2 ⟨i, .inl rfl⟩)
      have h2 := hy _ (mem_rect.2 ⟨i, .inr rfl⟩)
      rw [hS.mem_U_iff (single_ne i one_ne_zero), lin_single] at h1
      rw [hS.mem_U_iff (single_ne i (by norm_num)), lin_single] at h2
      push_cast at h1 h2
      rw [Pi.sub_apply, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith [(hl i).1, (hl i).2.2.2]

/-- Corollary 9.1: the old points are dense and the families containing `K` form the closure of
its old points. -/
theorem Tails.dense_closure [Nontrivial ι] (hS : Tails S) :
    DenseRange hS.good.old ∧
      ∀ K ∈ (affSpace S).Box, closure (hS.good.old '' K) = hat (affSpace S) K :=
  ⟨hS.good.denseRange_old, fun _ hK => hS.good.closure_old hK⟩

theorem Tails.of_closure (hS : Tails S) : Tails (closure S) := by
  obtain ⟨R, hR⟩ := hS
  exact ⟨R, fun q hq => subset_closure (hR q hq)⟩

/-- Corollary 9.1: a second completion adds no points. -/
theorem Tails.iterate [Nontrivial ι] (hS : Tails S) :
    Function.Bijective hS.of_closure.good.old := by
  refine ⟨hS.of_closure.good.old_injective, fun x => ?_⟩
  obtain ⟨u, hu, h⟩ := hS.of_closure.eq_F x.2
  rw [closure_closure] at hu
  exact ⟨⟨u, hu⟩, Subtype.ext (h.trans (F_old ⟨u, hu⟩)).symm⟩

end LinearStructures.Walls
