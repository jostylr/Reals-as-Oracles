import MedianConvex.Containers
import LinearStructures.HullAffine

/-!
# Rational polytopes (Sections 7 and 9 of `median-convex.tex`)

The facts (P1), (P2), (P3), (P4) for the polytopes of `ℚⁿ`, proved inside the rationals where
possible.  So the Generation Theorem and Hyperplane Separation of `Containers.lean` hold for `ℚⁿ`
itself (`ratSpace`).  Then Theorem 4: the relations are the points of `ℝⁿ`.
-/

namespace MedianConvex

open Set Pointwise LinearStructures LinearStructures.Walls

/-! ### Basic solutions -/

section Basic

variable {K : Type*} [Fintype K] {M : Type*} [AddCommGroup M] [Module ℚ M]

/-- The solutions `z ≥ 0` of a linear system. -/
def Feas (T : (K → ℚ) →ₗ[ℚ] M) (c : M) : Set (K → ℚ) := {z | (∀ k, 0 ≤ z k) ∧ T z = c}

omit [Fintype K] in
/-- From a solution one can move in a direction with a negative entry until a new entry is zero. -/
theorem push [Finite K] {T : (K → ℚ) →ₗ[ℚ] M} {c : M} {z d : K → ℚ} (hz : z ∈ Feas T c) (hd : T d = 0)
    (hneg : ∃ k, d k < 0) (hs : ∀ k, z k = 0 → d k = 0) :
    ∃ t : ℚ, 0 < t ∧ z + t • d ∈ Feas T c ∧ (∀ k, z k = 0 → (z + t • d) k = 0) ∧
      ∃ k, z k ≠ 0 ∧ (z + t • d) k = 0 := by
  classical
  have := Fintype.ofFinite K
  obtain ⟨k₀, hk₀⟩ := hneg
  obtain ⟨k, hk, hmin⟩ := (Finset.univ.filter fun k => d k < 0).exists_min_image
    (fun k => z k / -d k) ⟨k₀, by simp [hk₀]⟩
  have hdk : d k < 0 := (Finset.mem_filter.1 hk).2
  have hzk : z k ≠ 0 := fun e => hdk.ne (hs k e)
  have hzk' : 0 < z k := lt_of_le_of_ne (hz.1 k) (Ne.symm hzk)
  have hdk' : 0 < -d k := by linarith
  refine ⟨(z k / -d k : ℚ), div_pos hzk' hdk', ⟨fun j => ?_, by simp [hd, hz.2]⟩,
    fun j hj => by simp [hj, hs j hj], k, hzk, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases lt_or_ge (d j) 0 with h | h
    · have h1 := hmin j (by simp [h])
      have h2 : 0 < -d j := by linarith
      rw [le_div_iff₀ h2] at h1
      linarith
    · have := mul_nonneg (div_pos hzk' (show 0 < -d k by linarith)).le h
      linarith [hz.1 j]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have : z k / -d k * d k = -z k := by
      rw [div_mul_eq_mul_div, div_eq_iff hdk'.ne']; ring
    rw [this, add_neg_cancel]

/-- If no nonzero homogeneous solution is nonnegative, the solutions `z ≥ 0` are the convex hull of
finitely many of them. -/
theorem feas_eq_convexHull (T : (K → ℚ) →ₗ[ℚ] M) (c : M)
    (h : ∀ d, T d = 0 → (∀ k, 0 ≤ d k) → d = 0) :
    ∃ V : Finset (K → ℚ), Feas T c = convexHull ℚ (V : Set (K → ℚ)) := by
  classical
  let V : Set (K → ℚ) := {z | z ∈ Feas T c ∧ ∀ z' ∈ Feas T c, (∀ k, z k = 0 → z' k = 0) → z' = z}
  have hV : V.Finite := by
    refine Set.Finite.of_finite_image (f := fun z => {k | z k = 0}) (Set.toFinite _) ?_
    intro z hz z' hz' e
    have e' : {k | z k = 0} = {k | z' k = 0} := e
    exact hz'.2 z hz.1 fun k hk => by
      have : k ∈ {k | z k = 0} := e' ▸ hk
      exact this
  have hconv : Convex ℚ (Feas T c) := by
    intro x hx y hy a b ha hb hab
    refine ⟨fun k => add_nonneg (mul_nonneg ha (hx.1 k)) (mul_nonneg hb (hy.1 k)), ?_⟩
    rw [map_add, map_smul, map_smul, hx.2, hy.2, ← add_smul, hab, one_smul]
  refine ⟨hV.toFinset, Subset.antisymm ?_ (convexHull_min (by
    rw [Finite.coe_toFinset]; exact fun z hz => hz.1) hconv)⟩
  rw [Finite.coe_toFinset]
  have hneg : ∀ d, T d = 0 → d ≠ 0 → ∃ k, d k < 0 := fun d hd hd0 => by
    by_contra hc; push Not at hc; exact hd0 (h d hd hc)
  have key : ∀ n (z : K → ℚ), z ∈ Feas T c → (Finset.univ.filter fun k => z k ≠ 0).card ≤ n →
      z ∈ convexHull ℚ V := by
    intro n
    induction n with
    | zero =>
      intro z hz hn
      refine subset_convexHull ℚ V ⟨hz, fun z' hz' hs => ?_⟩
      have h0 : ∀ k, z k = 0 := fun k => by
        by_contra hk
        have : 0 < (Finset.univ.filter fun k => z k ≠ 0).card :=
          Finset.card_pos.2 ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ k, hk⟩⟩
        omega
      ext k; rw [h0, hs k (h0 k)]
    | succ n ih =>
      intro z hz hn
      by_cases hb : z ∈ V
      · exact subset_convexHull ℚ V hb
      have : ∃ z' ∈ Feas T c, (∀ k, z k = 0 → z' k = 0) ∧ z' ≠ z := by
        by_contra hc; push Not at hc
        exact hb ⟨hz, fun z' hz' hs => hc z' hz' hs⟩
      obtain ⟨z', hz', hs, hne⟩ := this
      have hd : T (z' - z) = 0 := by rw [map_sub, hz.2, hz'.2, sub_self]
      have hd0 : z' - z ≠ 0 := sub_ne_zero.2 hne
      have hsd : ∀ k, z k = 0 → (z' - z) k = 0 := fun k hk => by simp [hk, hs k hk]
      have hcard : ∀ w : K → ℚ, (∀ k, z k = 0 → w k = 0) → (∃ k, z k ≠ 0 ∧ w k = 0) →
          (Finset.univ.filter fun k => w k ≠ 0).card ≤ n := by
        rintro w h1 ⟨k, h2, h3⟩
        have : (Finset.univ.filter fun k => w k ≠ 0) ⊂ Finset.univ.filter fun k => z k ≠ 0 := by
          refine Finset.ssubset_iff_subset_ne.2 ⟨fun j hj => ?_, fun e => ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            exact fun e => hj (h1 j e)
          · have : k ∈ Finset.univ.filter fun k => w k ≠ 0 := e ▸ by simp [h2]
            simp [h3] at this
        have := Finset.card_lt_card this
        omega
      obtain ⟨t, ht, h1, h2, h3⟩ := push hz hd (hneg _ hd hd0) hsd
      obtain ⟨s, hs', h4, h5, h6⟩ := push (d := -(z' - z)) hz (by rw [map_neg, hd, neg_zero])
        (hneg _ (by rw [map_neg, hd, neg_zero]) (neg_ne_zero.2 hd0))
        (fun k hk => by rw [Pi.neg_apply, hsd k hk, neg_zero])
      have m1 := ih _ h1 (hcard _ h2 h3)
      have m2 := ih _ h4 (hcard _ h5 h6)
      have hst : 0 < s + t := by linarith
      have := (convex_convexHull ℚ V) m1 m2 (a := s / (s + t)) (b := t / (s + t))
        (by positivity) (by positivity) (by field_simp)
      convert this using 1
      ext k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply, Pi.sub_apply]
      field_simp
      ring
  exact fun z hz => key _ z hz le_rfl

end Basic

/-! ### Polytopes -/

variable {ι : Type*}

/-- A rational polytope: the convex hull in `ℚⁿ` of a finite nonempty set of points. -/
def IsPoly (A : Set (ι → ℚ)) : Prop :=
  ∃ s : Finset (ι → ℚ), s.Nonempty ∧ A = convexHull ℚ (s : Set (ι → ℚ))

theorem IsPoly.nonempty {A : Set (ι → ℚ)} (h : IsPoly A) : A.Nonempty := by
  obtain ⟨s, hs, rfl⟩ := h
  exact hs.to_set.convexHull

theorem IsPoly.convex {A : Set (ι → ℚ)} (h : IsPoly A) : Convex ℚ A := by
  obtain ⟨s, hs, rfl⟩ := h
  exact convex_convexHull ℚ _

/-- Membership in the hull of a finite set through nonnegative weights indexed by the set. -/
theorem mem_hull_iff {E : Type*} [AddCommGroup E] [Module ℚ E] (s : Finset E) (p : E) :
    p ∈ convexHull ℚ (s : Set E) ↔
      ∃ w : s → ℚ, (∀ a, 0 ≤ w a) ∧ ∑ a, w a = 1 ∧ ∑ a, w a • (a : E) = p := by
  constructor
  · intro h
    rw [Finset.mem_convexHull'] at h
    obtain ⟨w, h1, h2, h3⟩ := h
    refine ⟨fun a => w a, fun a => h1 a a.2, ?_, ?_⟩
    · rw [← h2]; exact Finset.sum_coe_sort s w
    · rw [← h3]; exact Finset.sum_coe_sort s fun a => w a • a
  · rintro ⟨w, h1, h2, rfl⟩
    exact (convex_convexHull ℚ _).sum_mem (fun a _ => h1 a) h2
      fun a _ => subset_convexHull ℚ _ a.2

/-- A linear image of a bounded solution set, if nonempty, is a polytope. -/
theorem isPoly_of_feas {K M : Type*} [Fintype K] [AddCommGroup M] [Module ℚ M]
    (T : (K → ℚ) →ₗ[ℚ] M) (c : M) (h : ∀ d, T d = 0 → (∀ k, 0 ≤ d k) → d = 0)
    (φ : (K → ℚ) →ₗ[ℚ] (ι → ℚ)) {A : Set (ι → ℚ)} (hA : A = φ '' Feas T c) (hne : A.Nonempty) :
    IsPoly A := by
  classical
  obtain ⟨V, hV⟩ := feas_eq_convexHull T c h
  refine ⟨V.image φ, ?_, ?_⟩
  · rw [hA, hV] at hne
    exact Finset.Nonempty.image (Finset.coe_nonempty.1 (convexHull_nonempty_iff.1
      (image_nonempty.1 hne))) φ
  · rw [hA, hV, Finset.coe_image, LinearMap.image_convexHull]

/-- (P1): the intersection of two polytopes is a polytope or is empty. -/
theorem IsPoly.inter {A B : Set (ι → ℚ)} (hA : IsPoly A) (hB : IsPoly B) (hne : (A ∩ B).Nonempty) :
    IsPoly (A ∩ B) := by
  obtain ⟨s, hs, rfl⟩ := hA
  obtain ⟨t, ht, rfl⟩ := hB
  let pr : ∀ k : s ⊕ t, ((s ⊕ t) → ℚ) →ₗ[ℚ] ℚ := fun k => LinearMap.proj k
  let σ : ((s ⊕ t) → ℚ) →ₗ[ℚ] ℚ := ∑ a : s, pr (Sum.inl a)
  let τ : ((s ⊕ t) → ℚ) →ₗ[ℚ] ℚ := ∑ b : t, pr (Sum.inr b)
  let φ : ((s ⊕ t) → ℚ) →ₗ[ℚ] (ι → ℚ) := ∑ a : s, (pr (Sum.inl a)).smulRight a.1
  let ψ : ((s ⊕ t) → ℚ) →ₗ[ℚ] (ι → ℚ) := ∑ b : t, (pr (Sum.inr b)).smulRight b.1
  have eσ : ∀ z, σ z = ∑ a : s, z (Sum.inl a) := fun z => by simp [σ, pr]
  have eτ : ∀ z, τ z = ∑ a : t, z (Sum.inr a) := fun z => by simp [τ, pr]
  have eφ : ∀ z, φ z = ∑ a : s, z (Sum.inl a) • a.1 := fun z => by simp [φ, pr]
  have eψ : ∀ z, ψ z = ∑ a : t, z (Sum.inr a) • a.1 := fun z => by simp [ψ, pr]
  refine isPoly_of_feas (σ.prod (τ.prod (φ - ψ))) (1, 1, 0) ?_ φ ?_ hne
  · intro d hd h0
    have h1 : σ d = 0 := congrArg Prod.fst hd
    have h2 : τ d = 0 := congrArg (fun x => x.2.1) hd
    rw [eσ, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => h0 _] at h1
    rw [eτ, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => h0 _] at h2
    ext (a | b)
    · exact h1 a (Finset.mem_univ a)
    · exact h2 b (Finset.mem_univ b)
  · ext p
    rw [mem_inter_iff, mem_hull_iff, mem_hull_iff]
    constructor
    · rintro ⟨⟨w, h1, h2, h3⟩, v, h4, h5, h6⟩
      refine ⟨Sum.elim w v, ⟨?_, ?_⟩, ?_⟩
      · rintro (a | b)
        · exact h1 a
        · exact h4 b
      · refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · change σ _ = 1; rw [eσ]; exact h2
        · change τ _ = 1; rw [eτ]; exact h5
        · change φ _ - ψ _ = 0; rw [eφ, eψ, sub_eq_zero]; exact h3.trans h6.symm
      · rw [eφ]; exact h3
    · rintro ⟨z, ⟨h0, hz⟩, rfl⟩
      have h1 : σ z = 1 := congrArg Prod.fst hz
      have h2 : τ z = 1 := congrArg (fun x => x.2.1) hz
      have h3 : φ z - ψ z = 0 := congrArg (fun x => x.2.2) hz
      refine ⟨⟨fun a => z (Sum.inl a), fun a => h0 _, by rw [← eσ, h1], by rw [eφ]⟩,
        fun b => z (Sum.inr b), fun b => h0 _, by rw [← eτ, h2], ?_⟩
      rw [sub_eq_zero.1 h3, eψ]

variable [Fintype ι]

/-- The value of a rational form at a rational point. -/
def dot (a p : ι → ℚ) : ℚ := ∑ i, a i * p i

theorem dot_add (a p q : ι → ℚ) : dot a (p + q) = dot a p + dot a q := by
  simp [dot, mul_add, Finset.sum_add_distrib]

theorem dot_smul (a : ι → ℚ) (c : ℚ) (p : ι → ℚ) : dot a (c • p) = c * dot a p := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem dot_neg (a p : ι → ℚ) : dot (-a) p = -dot a p := by simp [dot, Finset.sum_neg_distrib]

theorem dot_sum (a : ι → ℚ) {K : Type*} (s : Finset K) (w : K → ℚ) (v : K → ι → ℚ) :
    dot a (∑ k ∈ s, w k • v k) = ∑ k ∈ s, w k * dot a (v k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dot]
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, dot_add, dot_smul, ih]

theorem lin_rat' (a p : ι → ℚ) : lin a (rat p) = dot a p := lin_rat a p

/-- (P1): the part of a polytope in a closed side is a polytope or is empty. -/
theorem IsPoly.lower {A : Set (ι → ℚ)} (hA : IsPoly A) (a : ι → ℚ) (t : ℚ)
    (hne : (A ∩ {p | dot a p ≤ t}).Nonempty) : IsPoly (A ∩ {p | dot a p ≤ t}) := by
  obtain ⟨s, hs, rfl⟩ := hA
  let pr : ∀ k : Option s, (Option s → ℚ) →ₗ[ℚ] ℚ := fun k => LinearMap.proj k
  let σ : (Option s → ℚ) →ₗ[ℚ] ℚ := ∑ b : s, pr (some b)
  let τ : (Option s → ℚ) →ₗ[ℚ] ℚ := pr none + ∑ b : s, (dot a b.1) • pr (some b)
  let φ : (Option s → ℚ) →ₗ[ℚ] (ι → ℚ) := ∑ b : s, (pr (some b)).smulRight b.1
  have eσ : ∀ z, σ z = ∑ b : s, z (some b) := fun z => by simp [σ, pr]
  have eφ : ∀ z, φ z = ∑ b : s, z (some b) • b.1 := fun z => by simp [φ, pr]
  have eτ : ∀ z, τ z = z none + dot a (φ z) := fun z => by
    rw [eφ, dot_sum]; simp [τ, pr, mul_comm]
  refine isPoly_of_feas (σ.prod τ) (1, t) ?_ φ ?_ hne
  · intro d hd h0
    have h1 : σ d = 0 := congrArg Prod.fst hd
    have h2 : τ d = 0 := congrArg Prod.snd hd
    rw [eσ, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => h0 _] at h1
    have h3 : φ d = 0 := by
      rw [eφ]; exact Finset.sum_eq_zero fun b hb => by rw [h1 b hb, zero_smul]
    rw [eτ, h3] at h2
    ext (_ | b)
    · simpa [dot] using h2
    · exact h1 b (Finset.mem_univ b)
  · ext p
    rw [mem_inter_iff, mem_hull_iff]
    constructor
    · rintro ⟨⟨w, h1, h2, h3⟩, h4⟩
      have h4' : dot a p ≤ t := h4
      have h5 : φ (fun k => k.elim (t - dot a p) w) = p := by rw [eφ]; exact h3
      refine ⟨fun k => k.elim (t - dot a p) w, ⟨?_, ?_⟩, h5⟩
      · rintro (_ | b)
        · exact sub_nonneg.2 h4'
        · exact h1 b
      · refine Prod.ext ?_ ?_
        · change σ _ = 1; rw [eσ]; exact h2
        · change τ _ = t; rw [eτ, h5]; simp
    · rintro ⟨z, ⟨h0, hz⟩, rfl⟩
      have h1 : σ z = 1 := congrArg Prod.fst hz
      have h2 : τ z = t := congrArg Prod.snd hz
      refine ⟨⟨fun b => z (some b), fun b => h0 _, by rw [← eσ, h1], by rw [eφ]⟩, ?_⟩
      change dot a (φ z) ≤ t
      rw [eτ] at h2
      linarith [h0 none]

theorem IsPoly.upper {A : Set (ι → ℚ)} (hA : IsPoly A) (a : ι → ℚ) (t : ℚ)
    (hne : (A ∩ {p | t ≤ dot a p}).Nonempty) : IsPoly (A ∩ {p | t ≤ dot a p}) := by
  have e : {p | t ≤ dot a p} = {p | dot (-a) p ≤ -t} := by ext p; simp [dot_neg]
  rw [e] at hne ⊢
  exact hA.lower _ _ hne

/-- (P2). -/
theorem IsPoly.oneSide {A : Set (ι → ℚ)} (hA : IsPoly A) (a : ι → ℚ) (t : ℚ)
    (h : ∀ p ∈ A, dot a p ≠ t) : (∀ p ∈ A, dot a p < t) ∨ ∀ p ∈ A, t < dot a p := by
  by_contra hc
  push Not at hc
  obtain ⟨⟨p, hp, h1⟩, q, hq, h2⟩ := hc
  have h1' := lt_of_le_of_ne h1 (h p hp).symm
  have h2' := lt_of_le_of_ne h2 (h q hq)
  have hd : 0 < dot a p - dot a q := by linarith
  refine h _ (hA.convex hp hq (a := (t - dot a q) / (dot a p - dot a q))
    (b := (dot a p - t) / (dot a p - dot a q)) (div_nonneg (by linarith) hd.le)
    (div_nonneg (by linarith) hd.le) (by field_simp; ring)) ?_
  rw [dot_add, dot_smul, dot_smul]
  field_simp
  ring

/-! ### The real polytope -/

/-- The polytope `A_ℝ` spanned in `ℝⁿ`. -/
def real (A : Set (ι → ℚ)) : Set (ι → ℝ) := convexHull ℝ (rat '' A)

omit [Fintype ι] in
theorem real_mono {A B : Set (ι → ℚ)} (h : A ⊆ B) : real A ⊆ real B :=
  convexHull_mono (image_mono h)

omit [Fintype ι] in
theorem real_convexHull (s : Set (ι → ℚ)) : real (convexHull ℚ s) = convexHull ℝ (rat '' s) := by
  refine Subset.antisymm (convexHull_min ?_ (convex_convexHull ℝ _))
    (convexHull_mono (image_mono (subset_convexHull ℚ s)))
  have hc : Convex ℚ {q : ι → ℚ | rat q ∈ convexHull ℝ (rat '' s)} :=
    convex_iff_segment_subset.2 fun x hx y hy z hz =>
      (convex_convexHull ℝ _).segment_subset hx hy (rat_segment hz)
  rintro _ ⟨q, hq, rfl⟩
  exact convexHull_min (t := {q : ι → ℚ | rat q ∈ convexHull ℝ (rat '' s)})
    (fun q hq => subset_convexHull ℝ _ (mem_image_of_mem rat hq)) hc hq

omit [Fintype ι] in
theorem IsPoly.isCompact_real {A : Set (ι → ℚ)} (h : IsPoly A) : IsCompact (real A) := by
  obtain ⟨s, _, rfl⟩ := h
  rw [real_convexHull]
  exact (s.finite_toSet.image _).isCompact_convexHull (𝕜 := ℝ)

/-- Finitely many polytopes whose real polytopes have a common point have a common rational
point. -/
theorem exists_common {S : Finset (Set (ι → ℚ))} (hS : ∀ A ∈ S, IsPoly A) {u : ι → ℝ}
    (hu : ∀ A ∈ S, u ∈ real A) : (⋂₀ (↑S : Set (Set (ι → ℚ)))).Nonempty := by
  choose! f _ hf using hS
  obtain ⟨w, hw⟩ := exists_rat_common (fun A : S => f A.1) (u := u) fun A => by
    have := hu A.1 A.2
    rwa [hf A.1 A.2, real_convexHull] at this
  exact ⟨w, fun A hA => by rw [hf A hA]; exact hw ⟨A, hA⟩⟩

omit [Fintype ι] in
theorem rat_sub (p q : ι → ℚ) : rat (p - q) = rat p - rat q := by ext i; simp [rat]

/-- (P3): disjoint polytopes are strictly separated by a rational form. -/
theorem IsPoly.separate {A B : Set (ι → ℚ)} (hA : IsPoly A) (hB : IsPoly B) (h : A ∩ B = ∅) :
    ∃ a : ι → ℚ, a ≠ 0 ∧ ∃ s t : ℚ, s < t ∧ (∀ p ∈ A, dot a p ≤ s) ∧ ∀ p ∈ B, t ≤ dot a p := by
  classical
  have hA' := hA; have hB' := hB
  obtain ⟨s, hs, rfl⟩ := hA
  obtain ⟨t, ht, rfl⟩ := hB
  let D : Set (ι → ℝ) := rat '' (t : Set (ι → ℚ)) - rat '' (s : Set (ι → ℚ))
  have hD : D.Finite := (t.finite_toSet.image _).sub (s.finite_toSet.image _)
  have h0 : (0 : ι → ℝ) ∉ closure (convexHull ℝ D) := by
    rw [(hD.isCompact_convexHull (𝕜 := ℝ)).isClosed.closure_eq, convexHull_sub]
    rintro ⟨u, hu, v, hv, e⟩
    obtain rfl : u = v := sub_eq_zero.1 e
    obtain ⟨w, hw⟩ := exists_common (S := {convexHull ℚ (s : Set (ι → ℚ)), convexHull ℚ (t : Set (ι → ℚ))})
      (u := u) (by simp [hA', hB']) (by
        simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
          real_convexHull]
        exact ⟨hv, hu⟩)
    have : w ∈ convexHull ℚ (s : Set (ι → ℚ)) ∩ convexHull ℚ (t : Set (ι → ℚ)) :=
      ⟨hw _ (by simp), hw _ (by simp)⟩
    rw [h] at this; exact this
  obtain ⟨p₀, hp₀⟩ := hs
  obtain ⟨q₀, hq₀⟩ := ht
  obtain ⟨a, ha, c, d, hcd, h1, h2⟩ := exists_rat_separation hD.isBounded
    ⟨_, sub_mem_sub (mem_image_of_mem _ hq₀) (mem_image_of_mem _ hp₀)⟩ h0
  have h1' : (0 : ℚ) < c := by
    have : lin a (0 : ι → ℝ) = 0 := by simp [lin]
    rw [this] at h1; exact_mod_cast h1
  have key : ∀ p ∈ s, ∀ q ∈ t, dot a p + d < dot a q := fun p hp q hq => by
    have := h2 _ (sub_mem_sub (mem_image_of_mem rat hq) (mem_image_of_mem rat hp))
    rw [lin_sub, lin_rat', lin_rat'] at this
    have h3 : d < dot a q - dot a p := by exact_mod_cast this
    linarith
  obtain ⟨p₁, hp₁, hmax⟩ := s.exists_max_image (dot a) ⟨p₀, hp₀⟩
  obtain ⟨q₁, hq₁, hmin⟩ := t.exists_min_image (dot a) ⟨q₀, hq₀⟩
  have c1 : ∀ r, Convex ℚ {p | dot a p ≤ r} := fun r x hx y hy α β hα hβ hαβ => by
    change dot a _ ≤ r
    rw [dot_add, dot_smul, dot_smul]
    have e1 := mul_le_mul_of_nonneg_left (show dot a x ≤ r from hx) hα
    have e2 := mul_le_mul_of_nonneg_left (show dot a y ≤ r from hy) hβ
    have e3 : α * r + β * r = r := by rw [← add_mul, hαβ, one_mul]
    linarith
  have c2 : ∀ r, Convex ℚ {p | r ≤ dot a p} := fun r x hx y hy α β hα hβ hαβ => by
    change r ≤ dot a _
    rw [dot_add, dot_smul, dot_smul]
    have e1 := mul_le_mul_of_nonneg_left (show r ≤ dot a x from hx) hα
    have e2 := mul_le_mul_of_nonneg_left (show r ≤ dot a y from hy) hβ
    have e3 : α * r + β * r = r := by rw [← add_mul, hαβ, one_mul]
    linarith
  refine ⟨a, ha, dot a p₁, dot a q₁, by linarith [key _ hp₁ _ hq₁], ?_, ?_⟩
  · exact fun p hp => convexHull_min (fun p hp => hmax p hp) (c1 _) hp
  · exact fun p hp => convexHull_min (fun p hp => hmin p hp) (c2 _) hp

/-- The rational polytopes of `ℚⁿ` with the nonzero rational forms satisfy (P1), (P2), (P3). -/
def ratSpace (ι : Type*) [Fintype ι] : ContainerSpace (ι → ℚ) {a : ι → ℚ // a ≠ 0} ℚ where
  poly := {A | IsPoly A}
  poly_nonempty _ h := h.nonempty
  form a p := dot a.1 p
  inter_mem _ hA _ hB h := IsPoly.inter hA hB h
  lower_mem _ hA a t h := IsPoly.lower hA a.1 t h
  upper_mem _ hA a t h := IsPoly.upper hA a.1 t h
  side _ hA a t h := IsPoly.oneSide hA a.1 t h
  separate _ hA _ hB h := by
    obtain ⟨a, ha, s, t, h1, h2, h3⟩ := IsPoly.separate hA hB h
    exact ⟨⟨a, ha⟩, s, t, h1, h2, h3⟩

@[simp] theorem mem_poly {A : Set (ι → ℚ)} : A ∈ (ratSpace ι).poly ↔ IsPoly A := Iff.rfl

@[simp] theorem form_eq (a : {a : ι → ℚ // a ≠ 0}) (p : ι → ℚ) : (ratSpace ι).form a p = dot a.1 p :=
  rfl

/-- (P4), Helly's theorem: if every `n + 1` members of a finite family of polytopes have a common
point, all of them do. -/
theorem helly (S : Finset (Set (ι → ℚ))) (hS : ∀ A ∈ S, IsPoly A)
    (h : ∀ T ⊆ S, T.card ≤ Fintype.card ι + 1 → (⋂₀ (↑T : Set (Set (ι → ℚ)))).Nonempty) :
    (⋂₀ (↑S : Set (Set (ι → ℚ)))).Nonempty := by
  have := Convex.helly_theorem' (𝕜 := ℚ) (F := fun A : Set (ι → ℚ) => A) (s := S)
    (fun A hA => (hS A hA).convex) (fun T hT hc => by
      rw [Module.finrank_fintype_fun_eq_card] at hc
      simpa [sInter_eq_biInter] using h T hT hc)
  simpa [sInter_eq_biInter] using this

/-- (P5): the image of a polytope under a form is an inclusive interval. -/
theorem IsPoly.image_dot {A : Set (ι → ℚ)} (hA : IsPoly A) (a : ι → ℚ) :
    ∃ l h : ℚ, l ≤ h ∧ dot a '' A = Icc l h := by
  have hc := hA
  obtain ⟨s, hs, rfl⟩ := hA
  obtain ⟨p, hp, hmin⟩ := s.exists_min_image (dot a) hs
  obtain ⟨q, hq, hmax⟩ := s.exists_max_image (dot a) hs
  refine ⟨dot a p, dot a q, hmin q hq, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [mem_hull_iff] at hz
    obtain ⟨w, h1, h2, rfl⟩ := hz
    rw [dot_sum]
    constructor
    · calc dot a p = ∑ b : s, w b * dot a p := by rw [← Finset.sum_mul, h2, one_mul]
        _ ≤ _ := Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hmin b b.2) (h1 b)
    · calc _ ≤ ∑ b : s, w b * dot a q :=
          Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hmax b b.2) (h1 b)
        _ = dot a q := by rw [← Finset.sum_mul, h2, one_mul]
  · intro t ht
    by_contra hn
    have hp' := subset_convexHull ℚ (s : Set (ι → ℚ)) hp
    have hq' := subset_convexHull ℚ (s : Set (ι → ℚ)) hq
    rcases hc.oneSide a t fun z hz e => hn ⟨z, hz, e⟩ with h | h
    · exact (h q hq').not_ge ht.2
    · exact (h p hp').not_ge ht.1

/-! ### Theorem 4 -/

/-- The family `x_u`: the polytopes whose real polytope contains `u`. -/
def polysAt (u : ι → ℝ) : Set (Set (ι → ℚ)) := {A | IsPoly A ∧ u ∈ real A}

/-- A rational box is a polytope. -/
theorem isPoly_box {l r : ι → ℚ} (h : l ≤ r) : IsPoly (Icc l r) := by
  classical
  refine ⟨Fintype.piFinset fun i => {l i, r i}, ⟨l, by simp⟩, ?_⟩
  rw [Fintype.coe_piFinset, convexHull_pi, ← pi_univ_Icc]
  refine pi_congr rfl fun i _ => ?_
  rw [Finset.coe_pair, convexHull_pair, segment_eq_Icc (h i)]

theorem real_box {l r : ι → ℚ} (h : l ≤ r) : real (Icc l r) = Icc (rat l) (rat r) := by
  classical
  have e : Icc l r = convexHull ℚ (univ.pi fun i => ({l i, r i} : Set ℚ)) := by
    rw [convexHull_pi, ← pi_univ_Icc]
    refine pi_congr rfl fun i _ => ?_
    rw [convexHull_pair, segment_eq_Icc (h i)]
  have e2 : rat '' (univ.pi fun i => ({l i, r i} : Set ℚ)) =
      univ.pi fun i => ({(l i : ℝ), (r i : ℝ)} : Set ℝ) := by
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩ i _
      rcases hp i trivial with h | h
      · left; simp [rat, h]
      · right; simp only [rat]; rw [mem_singleton_iff.1 h]; rfl
    · intro hz
      have : ∀ i, ∃ q : ℚ, q ∈ ({l i, r i} : Set ℚ) ∧ (q : ℝ) = z i := fun i => by
        rcases hz i trivial with h | h
        · exact ⟨l i, by simp, h.symm⟩
        · exact ⟨r i, by simp, (mem_singleton_iff.1 h).symm⟩
      choose q hq hq' using this
      exact ⟨q, fun i _ => hq i, funext hq'⟩
  rw [e, real_convexHull, e2, convexHull_pi, ← pi_univ_Icc]
  refine pi_congr rfl fun i _ => ?_
  rw [convexHull_pair, segment_eq_Icc (by exact_mod_cast h i)]
  rfl

/-- The boxes of `x_u`: products of `u i`-intervals. -/
def boxesAt (u : ι → ℝ) : Set (Set (ι → ℚ)) :=
  {A | ∃ l r : ι → ℚ, A = Icc l r ∧ ∀ i, (l i : ℝ) ≤ u i ∧ u i ≤ r i}

theorem boxesAt_subset (u : ι → ℝ) : boxesAt u ⊆ polysAt u := by
  rintro _ ⟨l, r, rfl, h⟩
  have hlr : l ≤ r := fun i => by exact_mod_cast (h i).1.trans (h i).2
  exact ⟨isPoly_box hlr, by rw [real_box hlr]; exact ⟨fun i => (h i).1, fun i => (h i).2⟩⟩

/-- A box is in `x_u` exactly when each side is a `u i`-interval. -/
theorem box_mem_iff {u : ι → ℝ} {l r : ι → ℚ} (h : l ≤ r) :
    Icc l r ∈ polysAt u ↔ ∀ i, (l i : ℝ) ≤ u i ∧ u i ≤ r i := by
  constructor
  · rintro ⟨-, h1⟩ i
    rw [real_box h] at h1
    exact ⟨h1.1 i, h1.2 i⟩
  · exact fun h1 => boxesAt_subset u ⟨l, r, rfl, h1⟩

/-- Small boxes around `u`: on some box of `x_u` a condition true near `u` holds. -/
theorem exists_box (u : ι → ℝ) {O : Set (ι → ℝ)} (hO : O ∈ nhds u) :
    ∃ A ∈ boxesAt u, ∀ p ∈ A, rat p ∈ O := by
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 hO
  have h1 : ∀ i, ∃ q : ℚ, u i - ε / 2 < q ∧ q < u i := fun i => exists_rat_btwn (by linarith)
  have h2 : ∀ i, ∃ q : ℚ, u i < q ∧ q < u i + ε / 2 := fun i => exists_rat_btwn (by linarith)
  choose l hl hl' using h1
  choose r hr hr' using h2
  refine ⟨Icc l r, ⟨l, r, rfl, fun i => ⟨(hl' i).le, (hr i).le⟩⟩, fun p hp => hb ?_⟩
  rw [Metric.mem_ball, dist_eq_norm]
  refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (by positivity : (0:ℝ) ≤ ε / 2)).2 fun i => ?_)
    (by linarith)
  have e1 : (l i : ℝ) ≤ p i := by exact_mod_cast hp.1 i
  have e2 : (p i : ℝ) ≤ r i := by exact_mod_cast hp.2 i
  rw [Real.norm_eq_abs, abs_le]
  change -(ε / 2) ≤ (p i : ℝ) - u i ∧ (p i : ℝ) - u i ≤ ε / 2
  constructor <;> linarith [hl i, hr' i]

theorem bracketing_of_boxes {u : ι → ℝ} {F : Set (Set (ι → ℚ))} (h1 : boxesAt u ⊆ F)
    (h2 : F ⊆ polysAt u) : (ratSpace ι).IsBracketing F where
  nonempty := by
    obtain ⟨A, hA, _⟩ := exists_box u Filter.univ_mem
    exact ⟨A, h1 hA⟩
  poly A hA := (h2 hA).1
  centered S _ hS := exists_common (u := u) (fun A hA => (h2 (hS hA)).1) fun A hA => (h2 (hS hA)).2
  narrow a s t hst := by
    have key : ∀ r : ℚ, lin a.1 u ≠ r → ∃ G ∈ F, (ratSpace ι).Misses G a r := by
      intro r hr
      obtain ⟨A, hA, h⟩ := exists_box u ((isOpen_ne_fun (continuous_lin a.1) continuous_const).mem_nhds hr)
      refine ⟨A, h1 hA, fun p hp e => h p hp ?_⟩
      change dot a.1 p = r at e
      rw [lin_rat', e]
    by_cases h : lin a.1 u = s
    · obtain ⟨G, hG, h'⟩ := key t (by rw [h]; exact_mod_cast hst)
      exact ⟨G, hG, Or.inr h'⟩
    · obtain ⟨G, hG, h'⟩ := key s h
      exact ⟨G, hG, Or.inl h'⟩

/-- Theorem 4: `x_u` is a relation. -/
theorem isRelation_polysAt (u : ι → ℝ) : (ratSpace ι).IsRelation (polysAt u) := by
  refine ⟨bracketing_of_boxes (boxesAt_subset u) Subset.rfl, fun G hG h A hA => ⟨hG.poly hA, ?_⟩⟩
  by_contra hu
  have hAp : IsPoly A := hG.poly hA
  obtain ⟨a, _, s, t, hst, h1, h2⟩ := exists_rat_separation (A := rat '' A)
    (hAp.isCompact_real.isBounded.subset (subset_convexHull ℝ _)) (hAp.nonempty.image _) (u := u)
    (by change u ∉ closure (real A); rwa [hAp.isCompact_real.isClosed.closure_eq])
  obtain ⟨B, hB, h3⟩ := exists_box u ((isOpen_lt (continuous_lin a) continuous_const).mem_nhds h1)
  classical
  obtain ⟨p, hp⟩ := hG.centered {A, B} (by simp) (by
    rw [Finset.coe_pair]; exact insert_subset hA (singleton_subset_iff.2 (h (boxesAt_subset u hB))))
  have h4 : lin a (rat p) < s := h3 p (hp B (by simp))
  have h5 := h2 _ (mem_image_of_mem rat (hp A (by simp)))
  have : (s : ℝ) < t := by exact_mod_cast hst
  linarith

/-- Theorem 4: the boxes of `x_u` generate it. -/
theorem polysAt_eq_gen (u : ι → ℝ) : polysAt u = (ratSpace ι).gen (boxesAt u) :=
  (isRelation_polysAt u).eq_gen (bracketing_of_boxes Subset.rfl (boxesAt_subset u)) (boxesAt_subset u)

theorem polysAt_injective : Function.Injective (polysAt (ι := ι)) := by
  intro u v h
  by_contra hne
  obtain ⟨U, V, hU, hV, hu, hv, hd⟩ := t2_separation hne
  obtain ⟨A, hA, h1⟩ := exists_box u (hU.mem_nhds hu)
  obtain ⟨B, hB, h2⟩ := exists_box v (hV.mem_nhds hv)
  classical
  obtain ⟨p, hp⟩ := (isRelation_polysAt v).1.centered {A, B} (by simp) (by
    rw [Finset.coe_pair]
    exact insert_subset (h ▸ boxesAt_subset u hA) (singleton_subset_iff.2 (boxesAt_subset v hB)))
  exact Set.disjoint_left.1 hd (h1 p (hp A (by simp))) (h2 p (hp B (by simp)))

/-- Theorem 4: every relation of `ℚⁿ` is `x_u` for exactly one `u`. -/
theorem isRelation_iff (x : Set (Set (ι → ℚ))) :
    (ratSpace ι).IsRelation x ↔ ∃! u : ι → ℝ, x = polysAt u := by
  constructor
  · intro hx
    have hne : x.Nonempty := hx.1.nonempty
    have : (⋂₀ (real '' x)).Nonempty := by
      have := (hne.image real).to_subtype
      refine IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed ?_ ?_ ?_ ?_
      · rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
        exact ⟨_, ⟨_, hx.inter hA hB, rfl⟩, real_mono inter_subset_left, real_mono inter_subset_right⟩
      · rintro _ ⟨A, hA, rfl⟩
        exact ((IsPoly.nonempty (hx.1.poly hA)).image _).convexHull
      · rintro _ ⟨A, hA, rfl⟩; exact IsPoly.isCompact_real (hx.1.poly hA)
      · rintro _ ⟨A, hA, rfl⟩; exact (IsPoly.isCompact_real (hx.1.poly hA)).isClosed
    obtain ⟨u, hu⟩ := this
    have h1 : x ⊆ polysAt u := fun A hA => ⟨hx.1.poly hA, hu _ ⟨A, hA, rfl⟩⟩
    have h2 : x = polysAt u := h1.antisymm (hx.2 _ (isRelation_polysAt u).1 h1)
    exact ⟨u, h2, fun v hv => polysAt_injective (hv.symm.trans h2)⟩
  · rintro ⟨u, rfl, _⟩; exact isRelation_polysAt u

/-- Corollary 8.1: a relation contains exactly one family of the form "all boxes at `u`", namely
the set of its boxes. -/
theorem boxesAt_eq (u : ι → ℝ) :
    boxesAt u = {A | A ∈ polysAt u ∧ ∃ l r : ι → ℚ, l ≤ r ∧ A = Icc l r} := by
  ext A
  constructor
  · rintro ⟨l, r, rfl, h⟩
    exact ⟨boxesAt_subset u ⟨l, r, rfl, h⟩, l, r,
      fun i => by exact_mod_cast (h i).1.trans (h i).2, rfl⟩
  · rintro ⟨h, l, r, hlr, rfl⟩
    exact ⟨l, r, rfl, (box_mem_iff hlr).1 h⟩

end MedianConvex
