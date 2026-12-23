import MedianConvex.Polytopes
import DedekindRelations.Dedekind

/-!
# The flat of a relation, and side assignments (Sections 10 and 11 of `median_convex.tex`)

* the last paragraph of Theorem 5: the polytopes of a relation inside a flat on which it lies form
  a relation of that flat (`IsRelation.restrict`);
* Theorem 6: the smallest flat (`flat_isLeast`) and its dimension (`finrank_flat`);
* the proposition on side assignments (`labels_iff`);
* the triangle after Proposition 7.1 (`triangle`).
-/

namespace MedianConvex

open Set Pointwise LinearStructures LinearStructures.Walls

/-! ### The induced relation -/

/-- Theorem 5, last paragraph, and Theorem 6: if some member of a relation lies in `H`, the members
that lie in `H` are a bracketing family, maximal among those with members in `H`.  For a flat `H`
of `ℚⁿ` this is a relation of `H`: every form on `H` is the restriction of a form, and a form that
is constant on `H` is missed by any member at one of two levels. -/
theorem ContainerSpace.IsRelation.restrict {P L V : Type*} [LinearOrder V] [DenselyOrdered V]
    {C : ContainerSpace P L V} {x : Set (Set P)} (hx : C.IsRelation x) {H : Set P}
    (hH : ∃ A ∈ x, A ⊆ H) :
    C.IsBracketing {A | A ∈ x ∧ A ⊆ H} ∧
      ∀ G, C.IsBracketing G → (∀ A ∈ G, A ⊆ H) → {A | A ∈ x ∧ A ⊆ H} ⊆ G → G ⊆ {A | A ∈ x ∧ A ⊆ H} := by
  obtain ⟨A₀, hA₀, hAH⟩ := hH
  have hb : C.IsBracketing {A | A ∈ x ∧ A ⊆ H} := by
    refine ⟨⟨A₀, hA₀, hAH⟩, fun A hA => hx.1.poly hA.1, hx.1.centered.mono fun A hA => hA.1, ?_⟩
    intro ℓ s t hst
    obtain ⟨G, hG, h⟩ := hx.1.narrow ℓ s t hst
    refine ⟨A₀ ∩ G, ⟨hx.inter hA₀ hG, inter_subset_left.trans hAH⟩, ?_⟩
    exact h.imp (fun h p hp => h p hp.2) fun h p hp => h p hp.2
  refine ⟨hb, fun G hG hGH hsub A hA => ⟨?_, hGH A hA⟩⟩
  rw [hx.eq_gen hb fun A hA => hA.1]
  exact ContainerSpace.subset_gen_of_centered hG.centered hG.poly hsub hA

variable {ι : Type*} [Fintype ι]

/-- `x` lies on a flat. -/
def LiesOn (x : Set (Set (ι → ℚ))) (L : AffineSubspace ℚ (ι → ℚ)) : Prop := ∃ A ∈ x, A ⊆ (L : Set (ι → ℚ))

theorem real_le {A : Set (ι → ℚ)} {a : ι → ℚ} {t : ℚ} (h : ∀ p ∈ A, dot a p ≤ t) {z : ι → ℝ}
    (hz : z ∈ real A) : lin a z ≤ t := by
  refine convexHull_min ?_ (convex_half a t) hz
  rintro _ ⟨p, hp, rfl⟩
  change lin a (rat p) ≤ t
  rw [lin_rat']; exact_mod_cast h p hp

theorem real_ge {A : Set (ι → ℚ)} {a : ι → ℚ} {t : ℚ} (h : ∀ p ∈ A, t ≤ dot a p) {z : ι → ℝ}
    (hz : z ∈ real A) : (t : ℝ) ≤ lin a z := by
  have := real_le (a := -a) (t := -t) (fun p hp => by rw [dot_neg]; exact neg_le_neg (h p hp)) hz
  rw [lin_neg_left] at this
  push_cast at this
  linarith

theorem lower_mem {u : ι → ℝ} {A : Set (ι → ℚ)} (hA : A ∈ polysAt u) {a : ι → ℚ} {s : ℚ}
    (h : lin a u ≤ s) : A ∩ {p | dot a p ≤ s} ∈ polysAt u := by
  have hx := isRelation_polysAt u
  have key : ∀ G ∈ polysAt u, (A ∩ {p | dot a p ≤ s} ∩ G).Nonempty := by
    intro G hG
    have hAG := hx.inter hA hG
    by_contra hne
    obtain ⟨l, r, hlr, hI⟩ := hAG.1.image_dot a
    obtain ⟨p, hp, hpl⟩ : l ∈ dot a '' (A ∩ G) := hI ▸ left_mem_Icc.2 hlr
    have h1 : s < l := by
      by_contra hc
      exact hne ⟨p, ⟨hp.1, by change dot a p ≤ s; rw [hpl]; exact not_lt.1 hc⟩, hp.2⟩
    have h2 := real_ge (a := a) (t := l) (fun q hq => by
      have : dot a q ∈ Icc l r := hI ▸ mem_image_of_mem _ hq
      exact this.1) hAG.2
    have h3 : (s : ℝ) < l := by exact_mod_cast h1
    linarith
  exact hx.mem_iff.2 ⟨hA.1.lower a s ((key A hA).mono inter_subset_left), key⟩

theorem level_mem {u : ι → ℝ} {A : Set (ι → ℚ)} (hA : A ∈ polysAt u) {a : ι → ℚ} {s : ℚ}
    (h : lin a u = s) : A ∩ {p | dot a p = s} ∈ polysAt u := by
  have h1 := lower_mem (lower_mem hA h.le) (a := -a) (s := -s) (by rw [lin_neg_left, h]; push_cast; rfl)
  convert h1 using 1
  ext p
  simp only [mem_inter_iff, mem_ofPred_eq, dot_neg, neg_le_neg_iff, and_assoc]
  exact and_congr_right fun _ => ⟨fun e => ⟨e.le, e.ge⟩, fun e => le_antisymm e.1 e.2⟩

/-- The rational affine equations satisfied by `u`: the pairs `(a, s)` with `a · u = s`. -/
def eqns (u : ι → ℝ) : ((ι → ℚ) × ℚ) →ₗ[ℚ] ℝ where
  toFun c := lin c.1 u - c.2
  map_add' c d := by simp [lin, add_mul, Finset.sum_add_distrib]; ring
  map_smul' r c := by
    simp only [lin, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      Rat.smul_def, mul_sub, Finset.mul_sum]
    push_cast
    simp [mul_assoc]

theorem mem_eqns {u : ι → ℝ} {c : (ι → ℚ) × ℚ} : c ∈ LinearMap.ker (eqns u) ↔ lin c.1 u = c.2 := by
  rw [LinearMap.mem_ker]; exact sub_eq_zero

/-- The flat `L(x_u)`: the rational points satisfying every rational affine equation that `u`
satisfies. -/
def flatOf (u : ι → ℝ) : AffineSubspace ℚ (ι → ℚ) where
  carrier := {w | ∀ c ∈ LinearMap.ker (eqns u), dot c.1 w = c.2}
  smul_vsub_vadd_mem' r p q w hp hq hw c hc := by
    simp only [vsub_eq_sub, vadd_eq_add]
    rw [dot_add, dot_smul, sub_eq_add_neg, dot_add, show -q = (-1 : ℚ) • q by simp, dot_smul,
      hp c hc, hq c hc, hw c hc]
    ring

theorem mem_flatOf {u : ι → ℝ} {w : ι → ℚ} :
    w ∈ flatOf u ↔ ∀ c ∈ LinearMap.ker (eqns u), dot c.1 w = c.2 := Iff.rfl

/-- `x_u` lies on `L(x_u)`. -/
theorem liesOn_flatOf (u : ι → ℝ) : LiesOn (polysAt u) (flatOf u) := by
  classical
  obtain ⟨S, hS⟩ := (IsNoetherian.noetherian (LinearMap.ker (eqns u)))
  have key : ∀ T : Finset ((ι → ℚ) × ℚ), (∀ c ∈ T, lin c.1 u = c.2) →
      ∃ A ∈ polysAt u, ∀ c ∈ T, ∀ p ∈ A, dot c.1 p = c.2 := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      obtain ⟨A, hA⟩ := (isRelation_polysAt u).1.nonempty
      exact ⟨A, hA, by simp⟩
    | insert c T _ ih =>
      intro h
      obtain ⟨A, hA, h1⟩ := ih fun c hc => h c (Finset.mem_insert_of_mem hc)
      refine ⟨_, level_mem hA (h c (Finset.mem_insert_self c T)), fun d hd p hp => ?_⟩
      rcases Finset.mem_insert.1 hd with rfl | hd
      · exact hp.2
      · exact h1 d hd p hp.1
  obtain ⟨A, hA, h⟩ := key S fun c hc => mem_eqns.1 (hS ▸ Submodule.subset_span hc)
  refine ⟨A, hA, fun p hp c hc => ?_⟩
  rw [← hS] at hc
  induction hc using Submodule.span_induction with
  | mem c hc => exact h c hc p hp
  | zero => simp [dot]
  | add c d _ _ h1 h2 =>
    simp only [Prod.fst_add, Prod.snd_add, ← h1, ← h2]
    simp [dot, add_mul, Finset.sum_add_distrib]
  | smul r c _ h1 =>
    simp only [Prod.smul_fst, Prod.smul_snd, ← h1]
    simp [dot, mul_assoc, Finset.mul_sum]

/-- Theorem 6: `L(x_u)` is the smallest flat on which `x_u` lies.  In particular the induced relation
lies on no smaller flat. -/
theorem flat_isLeast (u : ι → ℝ) : IsLeast {L | LiesOn (polysAt u) L} (flatOf u) := by
  classical
  refine ⟨liesOn_flatOf u, ?_⟩
  rintro L ⟨A, hA, hAL⟩ w hw
  obtain ⟨p₀, hp₀⟩ := hA.1.nonempty
  by_contra hwL
  have h1 : w - p₀ ∉ L.direction := fun h => hwL (by
    have := AffineSubspace.vadd_mem_of_mem_direction h (hAL hp₀)
    simpa using this)
  obtain ⟨f, hf, hf'⟩ := Submodule.exists_le_ker_of_notMem h1
  have hdot : ∀ p, dot (fun i => f (Pi.single i 1)) p = f p := fun p => by
    have h : p = ∑ i, p i • Pi.single (M := fun _ => ℚ) i 1 := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [h, map_sum]
    simp only [dot, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have h2 : ∀ p ∈ A, dot (fun i => f (Pi.single i 1)) p = f p₀ := fun p hp => by
    have : p - p₀ ∈ L.direction := AffineSubspace.vsub_mem_direction (hAL hp) (hAL hp₀)
    have := hf' this
    rw [hdot]
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at this
    exact this
  have h3 : lin (fun i => f (Pi.single i 1)) u = f p₀ :=
    le_antisymm (real_le (fun p hp => (h2 p hp).le) hA.2) (real_ge (fun p hp => (h2 p hp).ge) hA.2)
  have h4 := hw (fun i => f (Pi.single i 1), f p₀) (mem_eqns.2 h3)
  simp only [hdot] at h4
  exact hf (by rw [map_sub, h4, sub_self])

/-- The directions of `L(x_u)`. -/
theorem mem_direction {u : ι → ℝ} {d : ι → ℚ} :
    d ∈ (flatOf u).direction ↔ ∀ c ∈ LinearMap.ker (eqns u), dot c.1 d = 0 := by
  obtain ⟨A, hA, hAL⟩ := liesOn_flatOf u
  obtain ⟨p, hp⟩ := hA.1.nonempty
  have hp' := hAL hp
  constructor
  · intro h c hc
    have := AffineSubspace.vadd_mem_of_mem_direction h hp' c hc
    rw [vadd_eq_add, dot_add, hp' c hc] at this
    linarith
  · intro h
    have : d + p ∈ flatOf u := fun c hc => by rw [dot_add, h c hc, hp' c hc, zero_add]
    have := AffineSubspace.vsub_mem_direction this hp'
    simpa using this

/-- Theorem 6, the dimension: one less than the dimension over `ℚ` of the span of
`1, u₁, …, uₙ`. -/
theorem finrank_flat (u : ι → ℝ) : Module.finrank ℚ (flatOf u).direction + 1 =
    Module.finrank ℚ (Submodule.span ℚ (insert 1 (range u))) := by
  classical
  have hrange : LinearMap.range (eqns u) = Submodule.span ℚ (insert 1 (range u)) := by
    apply le_antisymm
    · rintro _ ⟨c, rfl⟩
      change lin c.1 u - c.2 ∈ _
      refine Submodule.sub_mem _ (Submodule.sum_mem _ fun i _ => ?_) ?_
      · have := Submodule.smul_mem _ (c.1 i)
          (Submodule.subset_span (R := ℚ) (mem_insert_of_mem (1 : ℝ) (mem_range_self (f := u) i)))
        rwa [Rat.smul_def] at this
      · have := Submodule.smul_mem _ c.2
          (Submodule.subset_span (R := ℚ) (mem_insert (1 : ℝ) (range u)))
        rwa [Rat.smul_def, mul_one] at this
    · refine Submodule.span_le.2 ?_
      rintro z (rfl | ⟨i, rfl⟩)
      · exact ⟨(0, -1), by simp [eqns, lin]⟩
      · exact ⟨(Pi.single i 1, 0), by change lin _ u - _ = _; simp [lin_single]⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker (eqns u)
  rw [hrange, Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_self] at h1
  -- the forms of the equations
  let g : LinearMap.ker (eqns u) →ₗ[ℚ] (ι → ℚ) :=
    (LinearMap.fst ℚ (ι → ℚ) ℚ).comp (LinearMap.ker (eqns u)).subtype
  have hg : Function.Injective g := by
    refine (injective_iff_map_eq_zero g).2 fun c hc => ?_
    have h2 : c.1.1 = 0 := hc
    have h3 := mem_eqns.1 c.2
    rw [h2] at h3
    have h4 : c.1.2 = 0 := by simpa [lin] using h3.symm
    exact Subtype.ext (Prod.ext h2 h4)
  let Φ : Submodule ℚ (Module.Dual ℚ (ι → ℚ)) :=
    LinearMap.range ((dotProductEquiv ℚ ι).toLinearMap.comp g)
  have h2 : Module.finrank ℚ Φ = Module.finrank ℚ (LinearMap.ker (eqns u)) :=
    LinearMap.finrank_range_of_inj ((dotProductEquiv ℚ ι).injective.comp hg)
  have h3 : Φ.dualCoannihilator = (flatOf u).direction := by
    ext d
    rw [Submodule.mem_dualCoannihilator, mem_direction]
    constructor
    · exact fun h c hc => h _ ⟨⟨c, hc⟩, rfl⟩
    · rintro h _ ⟨c, rfl⟩; exact h c.1 c.2
  have h4 := Subspace.finrank_add_finrank_dualCoannihilator_eq Φ
  rw [h2, h3, Module.finrank_fintype_fun_eq_card] at h4
  omega

/-- Theorem 6: the flat has dimension `0` exactly when the relation is rooted. -/
theorem finrank_eq_zero_iff (u : ι → ℝ) :
    Module.finrank ℚ (flatOf u).direction = 0 ↔ ∃ p : ι → ℚ, {p} ∈ polysAt u := by
  obtain ⟨A, hA, hAL⟩ := liesOn_flatOf u
  obtain ⟨p, hp⟩ := hA.1.nonempty
  rw [Submodule.finrank_eq_zero]
  constructor
  · intro h
    refine ⟨p, ?_⟩
    have : A = {p} := by
      refine Subset.antisymm (fun q hq => ?_) (singleton_subset_iff.2 hp)
      have h1 := AffineSubspace.vsub_mem_direction (hAL hq) (hAL hp)
      rw [h, Submodule.mem_bot] at h1
      exact sub_eq_zero.1 h1
    exact this ▸ hA
  · rintro ⟨q, hq⟩
    have h1 : LiesOn (polysAt u) (AffineSubspace.mk' q ⊥) :=
      ⟨_, hq, singleton_subset_iff.2 (AffineSubspace.self_mem_mk' q ⊥)⟩
    have h2 := AffineSubspace.direction_le ((flat_isLeast u).2 h1)
    rw [AffineSubspace.direction_mk'] at h2
    exact le_bot_iff.1 h2

/-- A relation is rooted at `p` exactly when its point is `p`. -/
theorem singleton_mem_iff {u : ι → ℝ} {p : ι → ℚ} : {p} ∈ polysAt u ↔ u = rat p := by
  have h : real ({p} : Set (ι → ℚ)) = {rat p} := by simp [real]
  constructor
  · rintro ⟨-, h1⟩; rw [h] at h1; exact h1
  · rintro rfl
    exact ⟨⟨{p}, by simp, by simp⟩, by rw [h]; rfl⟩

/-- Theorem 6: the flat has dimension `n` exactly when the point satisfies no rational affine
equation with a nonzero form, that is, the relation lies on no hyperplane. -/
theorem finrank_eq_card_iff (u : ι → ℝ) :
    Module.finrank ℚ (flatOf u).direction = Fintype.card ι ↔
      ∀ (a : ι → ℚ) (s : ℚ), a ≠ 0 → lin a u ≠ s := by
  have ht : Module.finrank ℚ (flatOf u).direction = Fintype.card ι ↔ (flatOf u).direction = ⊤ := by
    rw [← Module.finrank_fintype_fun_eq_card (R := ℚ)]
    exact ⟨Submodule.eq_top_of_finrank_eq, fun h => by rw [h, finrank_top]⟩
  rw [ht]
  constructor
  · intro h a s ha e
    have h1 : a ∈ (flatOf u).direction := h ▸ Submodule.mem_top
    have h2 := mem_direction.1 h1 (a, s) (mem_eqns.2 e)
    exact ha (by simpa [dot] using (dotProduct_self_eq_zero (v := a)).1 h2)
  · intro h
    refine Submodule.eq_top_iff'.2 fun d => mem_direction.2 fun c hc => ?_
    have : c.1 = 0 := by
      by_contra h0; exact h c.1 c.2 h0 (mem_eqns.1 hc)
    simp [this, dot]

/-- The case of a hyperplane: `x_u` lies on `{a = s}` exactly when `a · u = s`. -/
theorem liesOn_hyperplane {u : ι → ℝ} {a : ι → ℚ} {s : ℚ} :
    (∃ A ∈ polysAt u, ∀ p ∈ A, dot a p = s) ↔ lin a u = s := by
  constructor
  · rintro ⟨A, hA, h⟩
    exact le_antisymm (real_le (fun p hp => (h p hp).le) hA.2) (real_ge (fun p hp => (h p hp).ge) hA.2)
  · intro h
    obtain ⟨A, hA⟩ := (isRelation_polysAt u).1.nonempty
    exact ⟨_, level_mem hA h, fun p hp => hp.2⟩

/-- The examples in the plane: `(√2, b√2 + c)` with rational `b`, `c` lies on exactly one rational
line, `y = b x + c`. -/
theorem one_line (b c : ℚ) (a₁ a₂ s : ℚ) :
    (a₁ : ℝ) * √2 + a₂ * (b * √2 + c) = s ↔ a₁ = -a₂ * b ∧ s = a₂ * c := by
  constructor
  · intro h
    have h1 : ((a₁ + a₂ * b : ℚ) : ℝ) * √2 = ((s - a₂ * c : ℚ) : ℝ) := by push_cast; linarith
    have h2 : a₁ + a₂ * b = 0 := by
      by_contra h0
      exact (irrational_sqrt_two.ratCast_mul h0) ⟨_, h1.symm⟩
    rw [h2, Rat.cast_zero, zero_mul] at h1
    have h3 : s - a₂ * c = 0 := by exact_mod_cast h1.symm
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩; push_cast; ring

/-- `(√2, √3)` lies on no rational line. -/
theorem no_line {a₁ a₂ s : ℚ} (h : (a₁ : ℝ) * √2 + a₂ * √3 = s) : a₁ = 0 ∧ a₂ = 0 := by
  have h2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have h3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have i2 := irrational_sqrt_two
  have i3 : Irrational √3 := Nat.Prime.irrational_sqrt (p := 3) (by norm_num)
  by_cases h1 : a₁ = 0
  · refine ⟨h1, ?_⟩
    by_contra h0
    rw [h1, Rat.cast_zero, zero_mul, zero_add] at h
    exact (i3.ratCast_mul h0) ⟨s, h.symm⟩
  · exfalso
    by_cases hs : s = 0
    · subst hs
      have e : 2 * (a₁ : ℝ) ^ 2 = 3 * (a₂ : ℝ) ^ 2 := by
        have : (a₁ : ℝ) * √2 = -(a₂ * √3) := by push_cast at h; linarith
        have := congrArg (· ^ 2) this
        simp only [neg_sq, mul_pow, h2, h3] at this
        linarith
      have e' : 2 * a₁ ^ 2 = 3 * a₂ ^ 2 := by exact_mod_cast e
      have h6 : Irrational √6 := by
        rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, irrational_sqrt_natCast_iff]
        rintro ⟨r, hr⟩
        have : r < 3 := by nlinarith
        interval_cases r <;> omega
      have ha2 : a₂ ≠ 0 := by
        rintro rfl
        exact h1 (by simpa using e')
      refine h6 ⟨|2 * a₁ / a₂|, ?_⟩
      have h7 : (2 * a₁ / a₂) ^ 2 = 6 := by field_simp; linarith
      have h8 : (((2 * a₁ / a₂ : ℚ) : ℝ)) ^ 2 = 6 := by exact_mod_cast h7
      rw [Rat.cast_abs, ← h8, Real.sqrt_sq_eq_abs]
    · -- square `a₂ √3 = s - a₁ √2`
      have e : (a₂ : ℝ) * √3 = s - a₁ * √2 := by linarith
      have e2 := congrArg (· ^ 2) e
      simp only [mul_pow, h3, sub_sq, h2] at e2
      have h4 : ((2 * s * a₁ : ℚ) : ℝ) * √2 = ((s ^ 2 + 2 * a₁ ^ 2 - 3 * a₂ ^ 2 : ℚ) : ℝ) := by
        push_cast; linarith
      exact (i2.ratCast_mul (mul_ne_zero (mul_ne_zero two_ne_zero hs) h1)) ⟨_, h4.symm⟩

/-! ### Side assignments -/

/-- The labels of a point: `1` for `a > t`, `0` for `a = t`, `-1` for `a < t`. -/
noncomputable def labelOf (u : ι → ℝ) (a : {a : ι → ℚ // a ≠ 0}) (t : ℚ) : SignType :=
  SignType.sign (lin a.1 u - t)

theorem labelOf_injective [DecidableEq ι] : Function.Injective (labelOf (ι := ι)) := by
  intro u v h
  ext i
  have key : ∀ u v : ι → ℝ, labelOf u = labelOf v → u i ≤ v i := by
    intro u v h
    by_contra hc; push Not at hc
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn hc
    have h3 := congrFun (congrFun h ⟨Pi.single i 1, single_ne i one_ne_zero⟩) q
    simp only [labelOf, lin_single, Rat.cast_one, one_mul] at h3
    rw [sign_pos (by linarith), sign_neg (by linarith)] at h3
    exact absurd h3 (by decide)
  exact le_antisymm (key u v h) (key v u h.symm)

/-- The proposition on side assignments: labels of the rational hyperplanes come from a relation of
`ℚⁿ`, by Theorem 4 a point of `ℝⁿ`, exactly when the levels of each form are a cut and every
finite list of labels has a simultaneous rational solution.  The point is unique
(`labelOf_injective`).  The rule for rescaled equations is not needed as a hypothesis. -/
theorem labels_iff (lab : {a : ι → ℚ // a ≠ 0} → ℚ → SignType) :
    (∃ u, lab = labelOf u) ↔
      (∀ a, DedekindRelations.IsOrdCut {t | lab a t = 1} {t | lab a t = 0} {t | lab a t = -1}) ∧
      ∀ L : Finset ({a : ι → ℚ // a ≠ 0} × ℚ), ∃ w : ι → ℚ, ∀ c ∈ L,
        lab c.1 c.2 = SignType.sign (dot c.1.1 w - c.2) := by
  classical
  constructor
  · rintro ⟨u, rfl⟩
    have e1 : ∀ a t, labelOf u a t = 1 ↔ (t : ℝ) < lin a.1 u := fun a t => by
      rw [labelOf, sign_eq_one_iff, sub_pos]
    have e2 : ∀ a t, labelOf u a t = 0 ↔ lin a.1 u = t := fun a t => by
      rw [labelOf, sign_eq_zero_iff, sub_eq_zero]
    have e3 : ∀ a t, labelOf u a t = -1 ↔ lin a.1 u < t := fun a t => by
      rw [labelOf, sign_eq_neg_one_iff, sub_neg]
    refine ⟨fun a => ?_, fun L => ?_⟩
    · simp only [e1, e2, e3]
      refine ⟨⟨exists_rat_lt (lin a.1 u), exists_rat_gt (lin a.1 u)⟩, ⟨fun s hs t ht => ?_, fun s hs => ⟨fun t ht => ?_, fun t ht => ?_⟩⟩,
        ?_, fun s hs t ht => ?_, fun s hs => ?_, fun s hs => ?_⟩
      · exact_mod_cast (show (s : ℝ) < t from lt_trans hs ht)
      · exact_mod_cast (show (t : ℝ) < s from lt_of_lt_of_eq ht hs)
      · exact_mod_cast (show (s : ℝ) < t from lt_of_eq_of_lt (Eq.symm hs) ht)
      · refine eq_univ_of_forall fun t => ?_
        rcases lt_trichotomy (t : ℝ) (lin a.1 u) with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h.symm)
        · exact Or.inr h
      · exact_mod_cast (show (s : ℝ) = t from (Eq.symm hs).trans ht)
      · obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show (s : ℝ) < lin a.1 u from hs)
        exact ⟨q, h2, by exact_mod_cast h1⟩
      · obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show lin a.1 u < (s : ℝ) from hs)
        exact ⟨q, h1, by exact_mod_cast h2⟩
    · have hO : ∀ L : Finset ({a : ι → ℚ // a ≠ 0} × ℚ),
          {z | ∀ c ∈ L, lin c.1.1 u ≠ c.2 → labelOf u c.1 c.2 = SignType.sign (lin c.1.1 z - c.2)} ∈ nhds u := by
        intro L
        induction L using Finset.induction_on with
        | empty => simp
        | insert c L _ ih =>
          have h1 : {z | lin c.1.1 u ≠ c.2 → labelOf u c.1 c.2 = SignType.sign (lin c.1.1 z - c.2)} ∈ nhds u := by
            rcases lt_trichotomy (lin c.1.1 u) c.2 with h | h | h
            · filter_upwards [(isOpen_lt (continuous_lin c.1.1) (continuous_const (y := (c.2 : ℝ)))).mem_nhds h]
                with z hz _
              have hz : lin c.1.1 z < c.2 := hz
              rw [labelOf, sign_neg (by linarith), sign_neg (sub_neg.2 hz)]
            · exact Filter.univ_mem' fun z hz => absurd h hz
            · filter_upwards [(isOpen_lt (continuous_const (y := (c.2 : ℝ))) (continuous_lin c.1.1)).mem_nhds h]
                with z hz _
              have hz : (c.2 : ℝ) < lin c.1.1 z := hz
              rw [labelOf, sign_pos (by linarith), sign_pos (sub_pos.2 hz)]
          filter_upwards [ih, h1] with z h2 h3 d hd
          rcases Finset.mem_insert.1 hd with rfl | hd
          · exact h3
          · exact h2 d hd
      obtain ⟨w, h1, h2⟩ := exists_rat_aff u (hO L)
      refine ⟨w, fun c hc => ?_⟩
      have e : ((dot c.1.1 w - c.2 : ℚ) : ℝ) = lin c.1.1 (rat w) - c.2 := by rw [lin_rat']; push_cast; rfl
      have hs : SignType.sign (dot c.1.1 w - c.2) = SignType.sign (lin c.1.1 (rat w) - (c.2 : ℝ)) := by
        rw [← e]
        rcases lt_trichotomy (dot c.1.1 w - c.2) 0 with h | h | h
        · rw [sign_neg h, sign_neg (by exact_mod_cast h)]
        · rw [h]; simp
        · rw [sign_pos h, sign_pos (by exact_mod_cast h)]
      rw [hs]
      by_cases h : lin c.1.1 u = c.2
      · have := h2 c.1.1 c.2 h
        rw [labelOf, h, sub_self, lin_rat', show dot c.1.1 w = c.2 from this, sub_self]
      · exact h1 c hc h
  · rintro ⟨hcut, hfin⟩
    let e : ι → {a : ι → ℚ // a ≠ 0} := fun i => ⟨Pi.single i 1, single_ne i one_ne_zero⟩
    -- the lower levels of the coordinates
    let Lo : ι → Set ℝ := fun i => (fun t : ℚ => (t : ℝ)) '' {t | lab (e i) t = 1}
    have hbdd : ∀ i, BddAbove (Lo i) := fun i => by
      obtain ⟨c, hc⟩ := (hcut (e i)).nonempty.2
      exact ⟨c, by rintro _ ⟨t, ht, rfl⟩; exact Rat.cast_le.2 ((hcut (e i)).ordered.1 t ht c hc).le⟩
    have hne : ∀ i, (Lo i).Nonempty := fun i => (hcut (e i)).nonempty.1.image _
    let u : ι → ℝ := fun i => sSup (Lo i)
    have tri : ∀ a t, lab a t = 1 ∨ lab a t = 0 ∨ lab a t = -1 := fun a t => by
      cases lab a t <;> decide
    have hlow : ∀ i (q : ℚ), (q : ℝ) < u i → lab (e i) q = 1 := by
      intro i q hq
      obtain ⟨_, ⟨t, ht, rfl⟩, h⟩ := exists_lt_of_lt_csSup (hne i) hq
      have h' : q < t := Rat.cast_lt.1 h
      rcases tri (e i) q with h1 | h1 | h1
      · exact h1
      · exact absurd (((hcut (e i)).ordered.2 q h1).1 t ht) h'.not_gt
      · exact absurd ((hcut (e i)).ordered.1 t ht q h1) h'.not_gt
    have hupp : ∀ i (ε : ℝ), 0 < ε → ∃ q : ℚ, u i < q ∧ (q : ℝ) < u i + ε ∧ lab (e i) q = -1 := by
      intro i ε hε
      have hn : ∀ q : ℚ, u i < q → lab (e i) q ≠ 1 := fun q hq h =>
        hq.not_ge (le_csSup (hbdd i) ⟨q, h, rfl⟩)
      obtain ⟨q₁, h1, h2⟩ := exists_rat_btwn (show u i < u i + ε by linarith)
      obtain ⟨q₂, h3, h4⟩ := exists_rat_btwn h1
      rcases (tri (e i) q₁).resolve_left (hn q₁ h1) with h5 | h5
      · rcases (tri (e i) q₂).resolve_left (hn q₂ h3) with h6 | h6
        · have : q₁ = q₂ := (hcut (e i)).singular h5 h6
          rw [this] at h4; exact absurd h4 (lt_irrefl _)
        · exact ⟨q₂, h3, h4.trans h2, h6⟩
      · exact ⟨q₁, h1, h2, h5⟩
    -- each single label has solutions near `u`
    have near : ∀ a t, ∀ O ∈ nhds u, ∃ w : ι → ℚ, rat w ∈ O ∧ lab a t = SignType.sign (dot a.1 w - t) := by
      intro a t O hO
      obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 hO
      have hl : ∀ i, ∃ q : ℚ, u i - ε / 2 < q ∧ (q : ℝ) < u i := fun i => exists_rat_btwn (by linarith)
      choose l hl1 hl2 using hl
      choose r hr1 hr2 hr3 using fun i => hupp i (ε / 2) (by linarith)
      obtain ⟨w, hw⟩ := hfin (insert (a, t) (Finset.univ.image (fun i => (e i, l i)) ∪
        Finset.univ.image fun i => (e i, r i)))
      refine ⟨w, hb ?_, hw (a, t) (Finset.mem_insert_self _ _)⟩
      have hd : ∀ i, dot (e i).1 w = w i := fun i => by simp [e, dot, Pi.single_apply]
      rw [Metric.mem_ball, dist_eq_norm]
      refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (by positivity : (0:ℝ) ≤ ε / 2)).2 fun i => ?_)
        (by linarith)
      have w1 := hw (e i, l i) (Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
      have w2 := hw (e i, r i) (Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
      simp only [hd, hlow i _ (hl2 i), hr3 i] at w1 w2
      have w1' : (l i : ℝ) < w i := by exact_mod_cast sub_pos.1 (sign_eq_one_iff.1 w1.symm)
      have w2' : (w i : ℝ) < r i := by exact_mod_cast sub_neg.1 (sign_eq_neg_one_iff.1 w2.symm)
      rw [Real.norm_eq_abs, abs_le]
      change -(ε / 2) ≤ (w i : ℝ) - u i ∧ (w i : ℝ) - u i ≤ ε / 2
      constructor <;> linarith [hl1 i, hr2 i]
    have cl : ∀ a t (C : Set ℝ), IsClosed C →
        (∀ w : ι → ℚ, lab a t = SignType.sign (dot a.1 w - t) → ((dot a.1 w : ℚ) : ℝ) ∈ C) →
        lin a.1 u ∈ C := by
      intro a t C hC h
      by_contra hn
      obtain ⟨w, h1, h2⟩ := near a t _ ((hC.isOpen_compl.preimage (continuous_lin a.1)).mem_nhds hn)
      exact h1 (by change lin a.1 (rat w) ∈ C; rw [lin_rat']; exact h w h2)
    refine ⟨u, funext fun a => funext fun t => ?_⟩
    rcases tri a t with h | h | h
    · obtain ⟨s, hs, hts⟩ := (hcut a).isOpen.1 t h
      have hs' : lab a s = 1 := hs
      have := cl a s (Ici (s : ℝ)) isClosed_Ici fun w hw => by
        rw [hs'] at hw
        exact mem_Ici.2 ((Rat.cast_le (K := ℝ)).2 (sub_pos.1 (sign_eq_one_iff.1 hw.symm)).le)
      have h1 : (s : ℝ) ≤ lin a.1 u := this
      have h2 : (t : ℝ) < s := by exact_mod_cast hts
      rw [h, labelOf, sign_pos (by linarith)]
    · have := cl a t {(t : ℝ)} isClosed_singleton fun w hw => by
        rw [h] at hw
        exact congrArg (Rat.cast : ℚ → ℝ) (sub_eq_zero.1 (sign_eq_zero_iff.1 hw.symm))
      rw [h, labelOf, mem_singleton_iff.1 this, sub_self, sign_zero]
    · obtain ⟨s, hs, hts⟩ := (hcut a).isOpen.2 t h
      have hs' : lab a s = -1 := hs
      have := cl a s (Iic (s : ℝ)) isClosed_Iic fun w hw => by
        rw [hs'] at hw
        exact mem_Iic.2 ((Rat.cast_le (K := ℝ)).2 (sub_neg.1 (sign_eq_neg_one_iff.1 hw.symm)).le)
      have h1 : lin a.1 u ≤ (s : ℝ) := this
      have h2 : (s : ℝ) < t := by exact_mod_cast hts
      rw [h, labelOf, sign_neg (by linarith)]

/-! ### The triangle -/

/-- The three edges of a nondegenerate rational triangle meet in pairs, have no common point, and
under each form their images have exactly one common value, the median of the three values. -/
theorem triangle {p q r : ι → ℚ} (h : LinearIndependent ℚ ![q - p, r - p]) :
    ((segment ℚ p q ∩ segment ℚ q r).Nonempty ∧ (segment ℚ q r ∩ segment ℚ p r).Nonempty ∧
      (segment ℚ p q ∩ segment ℚ p r).Nonempty) ∧
    segment ℚ p q ∩ segment ℚ q r ∩ segment ℚ p r = ∅ ∧
    ∀ a : ι → ℚ, dot a '' segment ℚ p q ∩ dot a '' segment ℚ q r ∩ dot a '' segment ℚ p r =
        {max (min (dot a p) (dot a q)) (min (max (dot a p) (dot a q)) (dot a r))} := by
  refine ⟨⟨⟨q, right_mem_segment ℚ _ _, left_mem_segment ℚ _ _⟩,
    ⟨r, right_mem_segment ℚ _ _, right_mem_segment ℚ _ _⟩,
    ⟨p, left_mem_segment ℚ _ _, left_mem_segment ℚ _ _⟩⟩, ?_, fun a => ?_⟩
  · rw [eq_empty_iff_forall_notMem]
    rintro z ⟨⟨⟨s, s', _, _, h1, e1⟩, t, t', _, _, h2, e2⟩, w, w', _, _, h3, e3⟩
    rw [LinearIndependent.pair_iff] at h
    obtain rfl : s = 1 - s' := by linarith
    obtain rfl : t = 1 - t' := by linarith
    obtain rfl : w = 1 - w' := by linarith
    have k1 := h s' (-w') (by
      have := e1.trans e3.symm
      ext i
      have := congrFun this i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
      linarith)
    have k2 := h (1 - t' - s') t' (by
      have := e2.trans e1.symm
      ext i
      have := congrFun this i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
      linarith)
    linarith [k1.1, k2.1, k2.2]
  · have im : ∀ p q : ι → ℚ, dot a '' segment ℚ p q = uIcc (dot a p) (dot a q) := by
      intro p q
      have hl : IsLinearMap ℚ (dot a) := ⟨dot_add a, dot_smul a⟩
      rw [← segment_eq_uIcc]
      exact image_segment ℚ hl.mk'.toAffineMap p q
    rw [im, im, im]
    ext t
    simp only [mem_inter_iff, mem_uIcc, mem_singleton_iff]
    grind

end MedianConvex
