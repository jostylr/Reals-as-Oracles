import LinearStructures.Counts

/-!
# Lengths, determinants and the symmetric tensor (Sections 6.4 and 6.5 of `spacetime.tex`)

The length of a path for a sum of readings, the shape of its infinitesimal form, the limit of the
determinants of signed counts, and the Cauchy-Binet identity for the volume of `∑ wᵢ dλᵢ ⊗ dλᵢ`.
-/

namespace LinearStructures.Counts

open Set MeasureTheory intervalIntegral Finset Topology Filter

/-! ### Determinants of counts -/

/-- **Proposition 6.7.**  The readings of old points `p j` and of an old base point are given by
their coordinates `P t j` and `Q t`.  If the difference quotients tend to the velocities `v j` and
the mesh is `o(t)`, the scaled determinant of the signed counts tends to the determinant of the
velocities. -/
theorem det_counts {ι T : Type*} [Fintype ι] [DecidableEq ι] {l : Filter T} {τ h : T → ℝ}
    (hτ : ∀ᶠ t in l, 0 < τ t) (hh : ∀ᶠ t in l, 0 < h t) (hτh : Tendsto (fun t => h t / τ t) l (𝓝 0))
    {Q : T → ι → ℝ} {P : T → ι → ι → ℝ} {v : ι → ι → ℝ}
    (hP : ∀ i j, Tendsto (fun t => (P t j i - Q t i) / τ t) l (𝓝 (v j i))) :
    Tendsto (fun t => (Matrix.of fun i j => h t * (count (h t) (Q t i) (P t j i) : ℝ)).det /
      τ t ^ Fintype.card ι) l (𝓝 (Matrix.of fun i j => v j i).det) := by
  have h1 : ∀ i j, Tendsto (fun t => (τ t)⁻¹ * (h t * (count (h t) (Q t i) (P t j i) : ℝ))) l
      (𝓝 (v j i)) := by
    intro i j
    have h2 : Tendsto (fun t => (τ t)⁻¹ * (h t * (count (h t) (Q t i) (P t j i) : ℝ))
        - (P t j i - Q t i) / τ t) l (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hτh
      filter_upwards [hτ, hh] with t a b
      rw [div_eq_inv_mul, ← mul_sub, norm_mul, norm_inv, Real.norm_of_nonneg a.le, div_eq_inv_mul]
      gcongr
      exact abs_count_sub_le b _ _
    simpa using h2.add (hP i j)
  have h3 : Tendsto (fun t => (Matrix.of fun i j =>
      (τ t)⁻¹ * (h t * (count (h t) (Q t i) (P t j i) : ℝ)))) l (𝓝 (Matrix.of fun i j => v j i)) :=
    tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => h1 i j
  have h4 := ((continuous_id.matrix_det).tendsto _).comp h3
  refine h4.congr fun t => ?_
  have : (Matrix.of fun i j => (τ t)⁻¹ * (h t * (count (h t) (Q t i) (P t j i) : ℝ))) =
      (τ t)⁻¹ • Matrix.of fun i j => h t * (count (h t) (Q t i) (P t j i) : ℝ) := rfl
  simp only [Function.comp, id]
  rw [this, Matrix.det_smul, inv_pow, div_eq_inv_mul]

/-- Parallel velocities give zero. -/
theorem det_parallel {n : ℕ} (v : Fin n → Fin n → ℝ) {j k : Fin n} (hjk : j ≠ k) {c : ℝ}
    (h : v j = c • v k) : (Matrix.of fun i j => v j i).det = 0 := by
  rw [← Matrix.det_transpose]
  refine Matrix.det_eq_zero_of_not_linearIndependent_rows fun hl => ?_
  have h1 := (linearIndependent_iff'.1 hl) {j, k} (fun i => if i = j then 1 else -c) (by
    rw [Finset.sum_pair hjk]
    ext i
    have := congrFun h i
    simp only [Pi.smul_apply, smul_eq_mul] at this
    simp [Matrix.transpose, hjk.symm, this]) j (by simp)
  simp at h1

/-! ### Cauchy-Binet -/

/-- Functions with distinct values are increasing selections followed by permutations. -/
theorem sum_injective {n k : ℕ} (F : (Fin n → Fin k) → ℝ)
    (h0 : ∀ f, ¬ Function.Injective f → F f = 0) :
    ∑ f, F f = ∑ I : Fin n ↪o Fin k, ∑ σ : Equiv.Perm (Fin n), F (I ∘ σ) := by
  classical
  rw [← Fintype.sum_prod_type']
  symm
  refine Finset.sum_of_injOn (fun x : (Fin n ↪o Fin k) × Equiv.Perm (Fin n) => ⇑x.1 ∘ ⇑x.2) ?_
    (by simp) ?_ (fun _ _ => rfl)
  · rintro ⟨I, σ⟩ - ⟨J, τ⟩ - e
    simp only at e
    have hr : range I = range J := by
      rw [← σ.surjective.range_comp I, ← τ.surjective.range_comp J, e]
    have hIJ : I = J := OrderEmbedding.range_inj_of_wellFoundedLT.1 hr
    subst hIJ
    exact Prod.ext rfl (Equiv.ext fun i => I.injective (congrFun e i))
  · intro f _ hf
    refine h0 f fun hinj => hf ?_
    have hs : StrictMono (f ∘ Tuple.sort f) :=
      (Tuple.monotone_sort f).strictMono_of_injective (hinj.comp (Tuple.sort f).injective)
    refine ⟨(OrderEmbedding.ofStrictMono _ hs, (Tuple.sort f)⁻¹), by simp, ?_⟩
    ext i; simp

/-- The **Cauchy-Binet** identity. -/
theorem cauchy_binet {n k : ℕ} (A : Matrix (Fin n) (Fin k) ℝ) (B : Matrix (Fin k) (Fin n) ℝ) :
    (A * B).det = ∑ I : Fin n ↪o Fin k, (A.submatrix id I).det * (B.submatrix I id).det := by
  have h1 : (A * B).det = ∑ f : Fin n → Fin k, (∏ i, A i (f i)) * (B.submatrix f id).det := by
    have e : (A * B) = fun i => ∑ j, A i j • B j := by
      ext i m; simp [Matrix.mul_apply]
    have := (Matrix.detRowAlternating (n := Fin n) (R := ℝ)).toMultilinearMap.map_sum
      (fun i j => A i j • B j)
    calc (A * B).det = Matrix.detRowAlternating (fun i => ∑ j, A i j • B j) := by rw [← e]; rfl
      _ = _ := this
      _ = _ := Finset.sum_congr rfl fun f _ => by
        rw [MultilinearMap.map_smul_univ]; rfl
  rw [h1, sum_injective]
  · refine Finset.sum_congr rfl fun I _ => ?_
    rw [← Matrix.det_transpose (A.submatrix id I), Matrix.det_apply', Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have : B.submatrix (I ∘ σ) id = (B.submatrix I id).submatrix σ id := rfl
    rw [this, Matrix.det_permute]
    simp only [Matrix.transpose_apply, Matrix.submatrix_apply, id, Function.comp]
    ring
  · intro f hf
    obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.1 hf
    rw [Matrix.det_zero_of_row_eq hne (by ext m; simp [hij]), mul_zero]

/-- The volume density of `∑ wᵢ dλᵢ ⊗ dλᵢ` as a root of a sum of squares of minors.  `W` has the
rows `√wᵢ ∂λᵢ/∂z`. -/
theorem density_eq {n k : ℕ} (W : Matrix (Fin k) (Fin n) ℝ) :
    √(W.transpose * W).det = √(∑ I : Fin n ↪o Fin k, (W.submatrix I id).det ^ 2) := by
  rw [cauchy_binet]
  congr 1
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [← Matrix.det_transpose (W.transpose.submatrix id I), sq]; rfl

/-- The tensor in coordinates is `Wᵀ W`. -/
theorem tensor_eq {n k : ℕ} {w : Fin k → ℝ} (hw : ∀ i, 0 ≤ w i) (D : Matrix (Fin k) (Fin n) ℝ)
    (a b : Fin n) :
    ((Matrix.of fun i c => √(w i) * D i c).transpose * Matrix.of fun i c => √(w i) * D i c) a b =
      ∑ i, w i * (D i a * D i b) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  calc _ = (√(w i) * √(w i)) * (D i a * D i b) := by ring
    _ = _ := by rw [Real.mul_self_sqrt (hw i)]

/-! ### Length for a sum of readings -/

variable {a b : ℝ}

/-- The length of a path for `d = ∑ wᵢ |λᵢ(p) - λᵢ(q)|` is the integral of `∑ wᵢ |dλᵢ(γ')|`.  The
family may be infinite if the weighted rates have a summable bound; for a finite family of
piecewise `C¹` readings such a bound always exists. -/
theorem length_formula {ι : Type*} [Countable ι] (hab : a ≤ b) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    {u v : ι → ℝ → ℝ} (hv : ∀ i, IntervalIntegrable (v i) volume a b)
    (hu : ∀ i, ∀ p ∈ Icc a b, ∀ q ∈ Icc a b, p ≤ q → u i q - u i p = ∫ x in p..q, v i x)
    {c : ι → ℝ} (hc : Summable c) (hvc : ∀ i, ∀ x ∈ Icc a b, w i * |v i x| ≤ c i) :
    IsLUB {s | ∃ m t, Part a b m t ∧
        s = ∑ j ∈ range m, ∑' i, w i * |u i (t (j + 1)) - u i (t j)|}
      (∫ x in a..b, ∑' i, w i * |v i x|) := by
  have hint : ∀ i, IntervalIntegrable (fun x => w i * |v i x|) volume a b :=
    fun i => (hv i).abs.const_mul _
  have hle : ∀ i, (∫ x in a..b, w i * |v i x|) ≤ c i * (b - a) := fun i => by
    have := integral_mono_on hab (hint i) intervalIntegrable_const (hvc i)
    simpa [mul_comm] using this
  have hpos : ∀ i, 0 ≤ ∫ x in a..b, w i * |v i x| := fun i =>
    integral_nonneg hab fun _ _ => mul_nonneg (hw i) (abs_nonneg _)
  have hsum : Summable fun i => ∫ x in a..b, w i * |v i x| :=
    Summable.of_nonneg_of_le hpos hle (hc.mul_right _)
  have hswap : ∑' i, (∫ x in a..b, w i * |v i x|) = ∫ x in a..b, ∑' i, w i * |v i x| := by
    simp only [integral_of_le hab]
    refine integral_tsum_of_summable_integral_norm (fun i => (hint i).1) ?_
    refine hsum.congr fun i => ?_
    rw [integral_of_le hab]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [Real.norm_of_nonneg (mul_nonneg (hw i) (abs_nonneg (v i x)))]
  have hinc : ∀ {m t}, Part a b m t → ∀ i, ∑ j ∈ range m, w i * |u i (t (j + 1)) - u i (t j)| =
      w i * ∑ j ∈ range m, |∫ x in (t j)..(t (j + 1)), v i x| := fun {m t} hp i => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hu i _ (hp.mem (Finset.mem_range.1 hj).le) _ (hp.mem (Finset.mem_range.1 hj))
      (hp.mono j.le_succ)]
  have hup : ∀ {m t}, Part a b m t → ∀ i, ∑ j ∈ range m, w i * |u i (t (j + 1)) - u i (t j)| ≤
      ∫ x in a..b, w i * |v i x| := fun {m t} hp i => by
    rw [hinc hp, intervalIntegral.integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (hw i)
    rw [← hp.sum_integral (hv i).abs]
    exact Finset.sum_le_sum fun j _ => abs_integral_le_integral_abs (hp.mono j.le_succ)
  have hterm : ∀ {m t}, Part a b m t → ∀ j ∈ range m,
      Summable fun i => w i * |u i (t (j + 1)) - u i (t j)| := fun {m t} hp j hj =>
    Summable.of_nonneg_of_le (fun i => mul_nonneg (hw i) (abs_nonneg _)) (fun i =>
      (Finset.single_le_sum (f := fun j => w i * |u i (t (j + 1)) - u i (t j)|)
        (fun j _ => mul_nonneg (hw i) (abs_nonneg _)) hj).trans (hup hp i)) hsum
  constructor
  · rintro s ⟨m, t, hp, rfl⟩
    rw [← Summable.tsum_finsetSum (hterm hp), ← hswap]
    exact Summable.tsum_le_tsum (hup hp) (summable_sum (hterm hp)) hsum
  · intro C hC
    rw [← hswap]
    refine hsum.tsum_le_of_sum_le fun F => ?_
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set W := ∑ i ∈ F, w i with hW
    have hW0 : 0 ≤ W := Finset.sum_nonneg fun i _ => hw i
    choose δ hδ H using fun i => abs_increments hab (hv i) (show 0 < ε / (W + 1) by positivity)
    obtain ⟨d, hd, hdδ⟩ : ∃ d > 0, ∀ i ∈ F, d ≤ δ i := by
      rcases F.eq_empty_or_nonempty with rfl | hF
      · exact ⟨1, one_pos, by simp⟩
      · exact ⟨F.inf' hF δ, (Finset.lt_inf'_iff hF).2 fun i _ => hδ i, fun i hi =>
          Finset.inf'_le _ hi⟩
    obtain ⟨m, t, hp, hm⟩ : ∃ m t, Part a b m t ∧ ∀ j < m, t (j + 1) - t j < d := by
      obtain ⟨m, hm⟩ := exists_nat_gt ((b - a) / d)
      have hm0 : 0 < (m : ℝ) := (div_nonneg (sub_nonneg.2 hab) hd.le).trans_lt hm
      refine ⟨m, fun j => a + j * ((b - a) / m), ⟨?_, by simp, by field_simp; ring⟩, fun j _ => ?_⟩
      · intro i j hij
        have : 0 ≤ (b - a) / m := div_nonneg (sub_nonneg.2 hab) hm0.le
        simp only; gcongr
      · rw [div_lt_iff₀ hd] at hm
        rw [show a + ((j + 1 : ℕ) : ℝ) * ((b - a) / m) - (a + j * ((b - a) / m)) = (b - a) / m by
          push_cast; ring, div_lt_iff₀ hm0]
        linarith
    have h1 : ∑ i ∈ F, (∫ x in a..b, w i * |v i x|) ≤
        ∑ i ∈ F, ((∑ j ∈ range m, w i * |u i (t (j + 1)) - u i (t j)|) + w i * (ε / (W + 1))) := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [hinc hp, intervalIntegral.integral_const_mul, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (hw i)
      linarith [(H i m t hp fun j hj => (hm j hj).trans_le (hdδ i hi)).2]
    refine h1.trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← hW]
    have h2 : W * (ε / (W + 1)) ≤ ε := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith
    have h3 : ∑ i ∈ F, ∑ j ∈ range m, w i * |u i (t (j + 1)) - u i (t j)| ≤ C := by
      refine le_trans ?_ (hC ⟨m, t, hp, rfl⟩)
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun j hj => (hterm hp j hj).sum_le_tsum F
        fun i _ => mul_nonneg (hw i) (abs_nonneg _)
    linarith

/-! ### The infinitesimal form -/

section Norm

variable {V ι : Type*} [AddCommGroup V] [Module ℝ V] [Fintype ι]

/-- The infinitesimal form `∑ wᵢ |dλᵢ(v)|`. -/
def form (w : ι → ℝ) (L : ι → V →ₗ[ℝ] ℝ) (v : V) : ℝ := ∑ i, w i * |L i v|

variable {w : ι → ℝ} {L : ι → V →ₗ[ℝ] ℝ}

/-- It is always a seminorm. -/
theorem form_seminorm (hw : ∀ i, 0 < w i) (u v : V) (c : ℝ) :
    0 ≤ form w L v ∧ form w L (c • v) = |c| * form w L v ∧
      form w L (u + v) ≤ form w L u + form w L v := by
  refine ⟨Finset.sum_nonneg fun i _ => mul_nonneg (hw i).le (abs_nonneg _), ?_, ?_⟩
  · simp only [form, map_smul, smul_eq_mul, abs_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  · simp only [form, map_add, ← Finset.sum_add_distrib, ← mul_add]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (abs_add_le _ _) (hw i).le

theorem form_eq_zero (hw : ∀ i, 0 < w i) (v : V) : form w L v = 0 ↔ ∀ i, L i v = 0 := by
  rw [form, Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (hw i).le (abs_nonneg _)]
  simp [(hw _).ne']

/-- It is a norm precisely when the differentials span the cotangent space. -/
theorem form_norm_iff [FiniteDimensional ℝ V] (hw : ∀ i, 0 < w i) :
    (∀ v, form w L v = 0 → v = 0) ↔ Submodule.span ℝ (range L) = ⊤ := by
  simp only [form_eq_zero hw]
  constructor
  · intro h
    by_contra hne
    obtain ⟨φ, hφ, h1⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 hne)
      inferInstance
    obtain ⟨v, rfl⟩ := (Module.evalEquiv ℝ V).surjective φ
    refine hφ ?_
    have : v = 0 := h v fun i => by
      have : (Module.evalEquiv ℝ V v) (L i) ∈ (Submodule.span ℝ (range L)).map
        (Module.evalEquiv ℝ V v) := Submodule.mem_map_of_mem (Submodule.subset_span ⟨i, rfl⟩)
      rw [h1] at this
      simpa using this
    rw [this, map_zero]
  · intro h v hv
    refine (Module.forall_dual_apply_eq_zero_iff ℝ v).1 fun φ => ?_
    have : φ ∈ Submodule.span ℝ (range L) := h ▸ Submodule.mem_top
    induction this using Submodule.span_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hv i
    | zero => rfl
    | add x y _ _ hx hy => rw [LinearMap.add_apply, hx, hy, add_zero]
    | smul c x _ hx => rw [LinearMap.smul_apply, hx, smul_zero]

/-- Its unit ball is a polyhedron: the solution set of the linear inequalities `∑ ±wᵢ Lᵢ v ≤ 1`. -/
theorem ball_polyhedral (hw : ∀ i, 0 < w i) (v : V) :
    form w L v ≤ 1 ↔ ∀ s : ι → SignType, ∑ i, w i * ((s i : ℝ) * L i v) ≤ 1 := by
  constructor
  · intro h s
    refine (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw i).le).trans h
    rcases s i with _ | _ | _
    · simp
    · simpa using neg_le_abs (L i v)
    · simpa using le_abs_self (L i v)
  · intro h
    have := h fun i => SignType.sign (L i v)
    simpa only [form, sign_mul_self] using this

/-- In dimension at least two it does not come from an inner product, or any quadratic form. -/
theorem form_not_quadratic [FiniteDimensional ℝ V] (h2 : 2 ≤ Module.finrank ℝ V)
    (hw : ∀ i, 0 < w i) (hn : ∀ v, form w L v = 0 → v = 0) :
    ¬ ∃ g : V →ₗ[ℝ] V →ₗ[ℝ] ℝ, ∀ v, form w L v ^ 2 = g v v := by
  classical
  rintro ⟨g, hg⟩
  obtain ⟨i, z, hz⟩ : ∃ i z, L i z ≠ 0 := by
    have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
    obtain ⟨z, hz⟩ := exists_ne (0 : V)
    by_contra h
    push Not at h
    exact hz (hn z ((form_eq_zero hw z).2 fun i => h i z))
  obtain ⟨u, hu, hu0⟩ : ∃ u, L i u = 0 ∧ u ≠ 0 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (L i)
    have h3 : Module.finrank ℝ (LinearMap.range (L i)) ≤ 1 := by
      simpa using Submodule.finrank_le (LinearMap.range (L i))
    have : Nontrivial (LinearMap.ker (L i)) := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
    obtain ⟨u, hu⟩ := exists_ne (0 : LinearMap.ker (L i))
    exact ⟨u, u.2, fun h => hu (Subtype.ext h)⟩
  set N := form w L u
  have hN : 0 < N := lt_of_le_of_ne (form_seminorm hw u u 1).1 fun h => hu0 (hn u h.symm)
  set k := w i * |L i z|
  have hk : 0 < k := mul_pos (hw i) (abs_pos.2 hz)
  have kink : ∀ s > 0, 2 * N + 2 * (s * k) ≤ form w L (u + s • z) + form w L (u - s • z) := by
    intro s hs
    have : 2 * N + 2 * (s * k) = ∑ j, (2 * (w j * |L j u|) + if j = i then 2 * (s * k) else 0) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp [N, form]
    rw [this, form, form, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← mul_add, map_add, map_sub, map_smul, smul_eq_mul]
    split_ifs with hj
    · subst hj
      rw [hu, zero_add, zero_sub, abs_neg, abs_mul, abs_of_pos hs, abs_zero]
      simp only [k]; linarith
    · have := abs_add_le (L j u + s * L j z) (L j u - s * L j z)
      rw [show L j u + s * L j z + (L j u - s * L j z) = 2 * L j u by ring, abs_mul, abs_two] at this
      nlinarith [hw j]
  have quad : ∀ s, form w L (u + s • z) ^ 2 + form w L (u - s • z) ^ 2 =
      2 * N ^ 2 + 2 * s ^ 2 * g z z := by
    intro s
    rw [hg, hg, hg]
    simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul]
    ring
  have hgz : 0 ≤ g z z := by rw [← hg]; positivity
  have key : ∀ s > 0, 2 * N * k ≤ s * g z z := by
    intro s hs
    have h1 := kink s hs
    have h3 := quad s
    have h4 : (2 * N + 2 * (s * k)) ^ 2 ≤ 2 * (2 * N ^ 2 + 2 * s ^ 2 * g z z) := by
      rw [← h3]
      have : 0 ≤ 2 * N + 2 * (s * k) := by positivity
      nlinarith [sq_nonneg (form w L (u + s • z) - form w L (u - s • z)), mul_self_le_mul_self this h1]
    have h5 : s * (2 * N * k) ≤ s * (s * g z z) := by nlinarith [sq_nonneg (s * k)]
    exact le_of_mul_le_mul_left h5 hs
  have hp : 0 < N * k := mul_pos hN hk
  have h6 := key (N * k / (g z z + 1)) (by positivity)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h6
  nlinarith [mul_nonneg hp.le hgz]

end Norm

/-- For the two coordinate rulers of the plane the sum rule and the quadratic rule give the
diagonal step different lengths. -/
theorem rules_differ : |(1 : ℝ)| + |(1 : ℝ)| ≠ √(1 ^ 2 + 1 ^ 2) := by
  intro h
  have h1 := congrArg (· ^ 2) h
  simp only [abs_one] at h1
  rw [Real.sq_sqrt (by norm_num)] at h1
  norm_num at h1

end LinearStructures.Counts
