import Mathlib

/-!
# Curvature tests on old points (Section 7 of `spacetime.tex`)

Conditions on the distances of finitely many old points pass to the completion.  In the flat case
this gives a complete result: if the old points have approximate midpoints, any four of them can
be placed in a Euclidean space, and segments extend, the completion is `ℝⁿ` with its Euclidean
distance.  The sum metric of two families of parallel walls fails the four-point test at every
scale.  The average over all directions of the count of parallel lines is the Euclidean distance.
-/

namespace LinearStructures.FlatMetric

open Set Topology Filter
open scoped InnerProductSpace

universe u

variable {X : Type u} [MetricSpace X]

/-- Any two old points have old points that are nearly midpoints. -/
def Midpoints (A : Set X) : Prop :=
  ∀ p ∈ A, ∀ q ∈ A, ∀ ε > 0, ∃ m ∈ A, dist p m ≤ dist p q / 2 + ε ∧ dist m q ≤ dist p q / 2 + ε

/-- Any four old points can be placed in a Euclidean space with the same distances. -/
def FourFlat (A : Set X) : Prop :=
  ∀ v : Fin 4 → X, (∀ i, v i ∈ A) → ∃ k, ∃ w : Fin 4 → EuclideanSpace ℝ (Fin k),
    ∀ i j, dist (w i) (w j) = dist (v i) (v j)

/-- Segments between old points can nearly be extended by a fixed amount. -/
def Extends (A : Set X) : Prop :=
  ∃ ρ > 0, ∀ p ∈ A, ∀ q ∈ A, p ≠ q → ∀ ε > 0, ∃ r ∈ A, ρ ≤ dist q r ∧ dist q r ≤ 2 * ρ ∧
    dist p q + dist q r ≤ dist p r + ε

/-! ### Passing to the completion -/

/-- A closed condition on the distances of finitely many points passes from the old points of an
open set to all of its points. -/
theorem closed_condition_on {ι : Type*} {A U : Set X} (hA : Dense A) (hU : IsOpen U)
    {P : Set (ι → ι → ℝ)} (hP : IsClosed P)
    (h : ∀ v : ι → X, (∀ i, v i ∈ A ∩ U) → (fun i j => dist (v i) (v j)) ∈ P)
    (v : ι → X) (hv : ∀ i, v i ∈ U) : (fun i j => dist (v i) (v j)) ∈ P := by
  have hc : IsClosed {v : ι → X | (fun i j => dist (v i) (v j)) ∈ P} :=
    hP.preimage (by fun_prop)
  have h1 := hc.closure_subset_iff.2
    (fun v hv => h v fun i => hv i trivial : (univ.pi fun _ : ι => A ∩ U) ⊆ _)
  refine h1 ?_
  rw [closure_pi_set]
  intro i _
  rw [inter_comm]
  exact hA.open_subset_closure_inter hU (hv i)

/-- The same for the whole space. -/
theorem closed_condition {ι : Type*} {A : Set X} (hA : Dense A) {P : Set (ι → ι → ℝ)}
    (hP : IsClosed P) (h : ∀ v : ι → X, (∀ i, v i ∈ A) → (fun i j => dist (v i) (v j)) ∈ P)
    (v : ι → X) : (fun i j => dist (v i) (v j)) ∈ P :=
  closed_condition_on hA isOpen_univ hP (fun v hv => h v fun i => (hv i).1) v fun _ => trivial

section Proper

variable [ProperSpace X] {A : Set X}

theorem Midpoints.exists_mid (hA : Dense A) (h : Midpoints A) (x y : X) :
    ∃ m, dist x m = dist x y / 2 ∧ dist m y = dist x y / 2 := by
  let f : X → ℝ := fun m => max (dist x m) (dist m y)
  have hf : Continuous f := by fun_prop
  obtain ⟨m, _, hm⟩ := (isCompact_closedBall x (dist x y / 2 + 1)).exists_isMinOn
    ⟨x, Metric.mem_closedBall_self (by positivity)⟩ hf.continuousOn
  have key : ∀ ε > 0, ε < 1 → f m ≤ dist x y / 2 + ε := by
    intro ε hε hε1
    obtain ⟨p, hp, hxp⟩ := Metric.dense_iff.1 hA x (ε / 4) (by positivity) |>.imp fun _ h => h.symm
    obtain ⟨q, hq, hyq⟩ := Metric.dense_iff.1 hA y (ε / 4) (by positivity) |>.imp fun _ h => h.symm
    obtain ⟨n, _, h1, h2⟩ := h p hp q hq (ε / 4) (by positivity)
    rw [Metric.mem_ball] at hxp hyq
    have h3 := dist_triangle4 p x y q
    have h4 := dist_triangle x p n
    have h5 := dist_triangle n q y
    rw [dist_comm x p] at h4
    rw [dist_comm y q] at h3
    have hle : f n ≤ dist x y / 2 + ε := max_le (by linarith) (by linarith)
    refine (hm ?_).trans hle
    rw [Metric.mem_closedBall, dist_comm]
    exact (le_max_left _ _).trans (hle.trans (by linarith))
  have hle : f m ≤ dist x y / 2 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    exact (key (min ε (1 / 2)) (by positivity) ((min_le_right _ _).trans_lt (by norm_num))).trans
      (by gcongr; exact min_le_left _ _)
  have h1 := (le_max_left _ _).trans hle
  have h2 := (le_max_right _ _).trans hle
  have h3 := dist_triangle x m y
  exact ⟨m, by linarith, by linarith⟩

/-- Extending segments between old points of an open set extends all segments between its
points. -/
theorem exists_ext_on (hA : Dense A) {U : Set X} (hU : IsOpen U) {ρ : ℝ} (hρ : 0 < ρ)
    (h : ∀ p ∈ A ∩ U, ∀ q ∈ A ∩ U, p ≠ q → ∀ ε > 0, ∃ r ∈ A, ρ ≤ dist q r ∧ dist q r ≤ 2 * ρ ∧
      dist p q + dist q r ≤ dist p r + ε) {x y : X} (hx : x ∈ U) (hy : y ∈ U) (hxy : x ≠ y) :
    ∃ r, ρ / 2 ≤ dist y r ∧ dist x r = dist x y + dist y r := by
  let K := Metric.closedBall y (3 * ρ) ∩ {r | ρ / 2 ≤ dist y r}
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_le (by fun_prop) (by fun_prop))
  let f : X → ℝ := fun r => dist x r - dist y r
  have key : ∀ ε > 0, ε < min ρ (dist x y) → ∃ r ∈ K, dist x y - ε ≤ f r := by
    intro ε hε hε1
    have hερ := hε1.trans_le (min_le_left _ _)
    have hεd := hε1.trans_le (min_le_right _ _)
    obtain ⟨p, ⟨hxp, hpU⟩, hpA⟩ := hA.inter_open_nonempty _ (Metric.isOpen_ball.inter hU)
      ⟨x, Metric.mem_ball_self (by positivity : 0 < ε / 8), hx⟩
    obtain ⟨q, ⟨hyq, hqU⟩, hqA⟩ := hA.inter_open_nonempty _ (Metric.isOpen_ball.inter hU)
      ⟨y, Metric.mem_ball_self (by positivity : 0 < ε / 8), hy⟩
    rw [Metric.mem_ball] at hxp hyq
    have h3 := dist_triangle4 x p q y
    rw [dist_comm x p] at h3
    obtain ⟨r, _, h4, h5, h6⟩ := h p ⟨hpA, hpU⟩ q ⟨hqA, hqU⟩ (fun e => by
      subst e; rw [dist_self] at h3; linarith) (ε / 8) (by positivity)
    have h7 := dist_triangle y q r
    have h8 := dist_triangle q y r
    have h9 := dist_triangle p x r
    rw [dist_comm y q] at h7
    refine ⟨r, ⟨?_, ?_⟩, ?_⟩
    · rw [Metric.mem_closedBall, dist_comm]; linarith
    · change ρ / 2 ≤ dist y r; linarith
    · change _ ≤ dist x r - dist y r; linarith
  have hpos : 0 < min ρ (dist x y) := lt_min hρ (dist_pos.2 hxy)
  obtain ⟨r₀, hr₀, _⟩ := key _ (half_pos hpos) (half_lt_self hpos)
  obtain ⟨r, hr, hmax⟩ := hK.exists_isMaxOn ⟨r₀, hr₀⟩ (f := f) (by fun_prop)
  refine ⟨r, hr.2, le_antisymm (dist_triangle _ _ _) ?_⟩
  suffices dist x y ≤ f r by change _ ≤ dist x r - dist y r at this; linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h0 : 0 < min ε (min ρ (dist x y) / 2) := lt_min hε (half_pos hpos)
  obtain ⟨r', hr', h1⟩ := key _ h0 ((min_le_right _ _).trans_lt (half_lt_self hpos))
  have h2 : f r' ≤ f r := hmax hr'
  have h3 := min_le_left ε (min ρ (dist x y) / 2)
  linarith

theorem Extends.exists_ext (hA : Dense A) (h : Extends A) :
    ∃ ρ > 0, ∀ x y : X, x ≠ y → ∃ r, ρ ≤ dist y r ∧ dist x r = dist x y + dist y r := by
  obtain ⟨ρ, hρ, h⟩ := h
  exact ⟨ρ / 2, half_pos hρ, fun x y hxy => exists_ext_on hA isOpen_univ hρ
    (fun p hp q hq => h p hp.1 q hq.1) trivial trivial hxy⟩

end Proper

/-! ### The midpoint identity -/

/-- For `m` close to a midpoint of `x, y`, the median of a triangle has nearly the Euclidean
length. -/
def Median (x y m z : X) : Prop :=
  |2 * dist z m ^ 2 - dist z x ^ 2 - dist z y ^ 2 + dist x y ^ 2 / 2| ≤
    2 * √(dist m x ^ 2 / 2 + dist m y ^ 2 / 2 - dist x y ^ 2 / 4) *
      (2 * dist z m + √(dist m x ^ 2 / 2 + dist m y ^ 2 / 2 - dist x y ^ 2 / 4))

theorem apollonius {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x y z : E) :
    dist z x ^ 2 + dist z y ^ 2 = 2 * dist z (midpoint ℝ x y) ^ 2 + dist x y ^ 2 / 2 := by
  have h1 := parallelogram_law_with_norm ℝ (z - x) (z - y)
  have h2 : z - x + (z - y) = (2 : ℝ) • (z - midpoint ℝ x y) := by
    rw [midpoint_eq_smul_add, smul_sub, smul_smul]; norm_num [two_smul]; abel
  have h3 : z - x - (z - y) = y - x := by abel
  rw [h2, h3, norm_smul, Real.norm_ofNat] at h1
  rw [dist_eq_norm z x, dist_eq_norm z y, dist_eq_norm z, dist_comm x y, dist_eq_norm y x]
  nlinarith

theorem median_euclidean {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y m z : E) : Median x y m z := by
  set n := midpoint ℝ x y
  have h1 := apollonius x y z
  have h2 := apollonius x y m
  have h3 : dist m n ^ 2 = dist m x ^ 2 / 2 + dist m y ^ 2 / 2 - dist x y ^ 2 / 4 := by linarith
  rw [Median, ← h3, Real.sqrt_sq dist_nonneg]
  have h4 : 2 * dist z m ^ 2 - dist z x ^ 2 - dist z y ^ 2 + dist x y ^ 2 / 2 =
      2 * (dist z m - dist z n) * (dist z m + dist z n) := by linear_combination -h1
  have h5 : |dist z m - dist z n| ≤ dist m n := by
    rw [dist_comm z m, dist_comm z n]; exact abs_dist_sub_le _ _ _
  have h6 : dist z n ≤ dist z m + dist m n := dist_triangle _ _ _
  rw [h4, abs_mul, abs_mul, abs_two, abs_of_nonneg (by positivity : 0 ≤ dist z m + dist z n)]
  have h7 := abs_nonneg (dist z m - dist z n)
  have h8 : 0 ≤ dist m n := dist_nonneg
  calc 2 * |dist z m - dist z n| * (dist z m + dist z n)
      ≤ 2 * dist m n * (dist z m + dist z n) := by gcongr
    _ ≤ 2 * dist m n * (2 * dist z m + dist m n) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem FourFlat.median {A : Set X} (hA : Dense A) (h : FourFlat A) (x y m z : X) :
    Median x y m z := by
  let P : Set (Fin 4 → Fin 4 → ℝ) := {d |
    |2 * d 3 2 ^ 2 - d 3 0 ^ 2 - d 3 1 ^ 2 + d 0 1 ^ 2 / 2| ≤
    2 * √(d 2 0 ^ 2 / 2 + d 2 1 ^ 2 / 2 - d 0 1 ^ 2 / 4) *
      (2 * d 3 2 + √(d 2 0 ^ 2 / 2 + d 2 1 ^ 2 / 2 - d 0 1 ^ 2 / 4))}
  have hP : IsClosed P := isClosed_le (by fun_prop) (by fun_prop)
  exact closed_condition hA hP (fun v hv => by
    obtain ⟨k, w, hw⟩ := h v hv
    have := median_euclidean (w 0) (w 1) (w 2) (w 3)
    simp only [Median, hw] at this
    exact this) ![x, y, m, z]

/-! ### Embedding in a Hilbert space -/

/-- A choice of midpoints that satisfies the Euclidean formula for medians. -/
structure Mid (X : Type*) [MetricSpace X] where
  mid : X → X → X
  left : ∀ x y, dist x (mid x y) = dist x y / 2
  right : ∀ x y, dist (mid x y) y = dist x y / 2
  med : ∀ x y z, 2 * dist z (mid x y) ^ 2 = dist z x ^ 2 + dist z y ^ 2 - dist x y ^ 2 / 2

theorem exists_midStruct [ProperSpace X] {A : Set X} (hA : Dense A) (h1 : Midpoints A)
    (h2 : FourFlat A) : Nonempty (Mid X) := by
  choose m hm hm' using h1.exists_mid hA
  refine ⟨⟨m, hm, hm', fun x y z => ?_⟩⟩
  have h := h2.median hA x y (m x y) z
  rw [Median, dist_comm (m x y) x, hm, hm',
    show (dist x y / 2) ^ 2 / 2 + (dist x y / 2) ^ 2 / 2 - dist x y ^ 2 / 4 = 0 by ring,
    Real.sqrt_zero] at h
  simp only [mul_zero, zero_mul, abs_nonpos_iff] at h
  linarith

namespace Mid

variable (μ : Mid X) (o : X)

/-- The inner product of the vectors from `o`, by the law of cosines. -/
noncomputable def G (o x y : X) : ℝ := (dist o x ^ 2 + dist o y ^ 2 - dist x y ^ 2) / 2

theorem G_comm (x y : X) : G o x y = G o y x := by rw [G, G, dist_comm x y]; ring
theorem G_base (y : X) : G o o y = 0 := by simp [G]
theorem G_dist (x y : X) : G o x x - G o x y - (G o y x - G o y y) = dist x y ^ 2 := by
  simp only [G, dist_self, dist_comm y x]; ring

theorem G_mid (x y z : X) : G o (μ.mid x y) z = (G o x z + G o y z) / 2 := by
  have h1 := μ.med x y z
  have h2 := μ.med x y o
  simp only [G, dist_comm _ z]
  linarith

/-- The functions `2ⁿ (G b - G b')` form a group. -/
def W : AddSubgroup (X → ℝ) where
  carrier := {φ | ∃ n : ℕ, ∃ b b' : X, ∀ z, φ z = 2 ^ n * (G o b z - G o b' z)}
  zero_mem' := ⟨0, o, o, fun z => by simp⟩
  neg_mem' := by
    rintro φ ⟨n, b, b', h⟩
    exact ⟨n, b', b, fun z => by rw [Pi.neg_apply, h]; ring⟩
  add_mem' := by
    have up : ∀ (φ : X → ℝ) (n k : ℕ) (b b' : X), (∀ z, φ z = 2 ^ n * (G o b z - G o b' z)) →
        ∃ a a' : X, ∀ z, φ z = 2 ^ (n + k) * (G o a z - G o a' z) := by
      intro φ n k
      induction k with
      | zero => exact fun b b' h => ⟨b, b', h⟩
      | succ k ih =>
        intro b b' h
        obtain ⟨a, a', h'⟩ := ih b b' h
        refine ⟨μ.mid a o, μ.mid a' o, fun z => ?_⟩
        rw [h', G_mid, G_mid, G_base, ← add_assoc, pow_succ]; ring
    rintro φ ψ ⟨n, b, b', h⟩ ⟨m, a, a', h'⟩
    obtain ⟨c, c', h1⟩ := up φ n m b b' h
    obtain ⟨d, d', h2⟩ := up ψ m n a a' h'
    refine ⟨n + m + 1, μ.mid c d, μ.mid c' d', fun z => ?_⟩
    rw [Pi.add_apply, h1, h2, G_mid, G_mid, add_comm m n, pow_succ]; ring

include μ

theorem int_nonneg (s : Finset X) (k : X → ℤ) :
    0 ≤ ∑ x ∈ s, ∑ y ∈ s, (k x : ℝ) * k y * G o x y := by
  have hmem : (∑ x ∈ s, k x • G o x) ∈ μ.W o :=
    AddSubgroup.sum_mem _ fun x _ => AddSubgroup.zsmul_mem _
      (show ∃ n : ℕ, ∃ b b' : X, ∀ z, G o x z = 2 ^ n * (G o b z - G o b' z) from
        ⟨0, x, o, fun z => by simp [G_base]⟩) _
  obtain ⟨n, b, b', h⟩ := hmem
  have h' : ∀ z, ∑ x ∈ s, (k x : ℝ) * G o x z = 2 ^ n * (G o b z - G o b' z) := fun z => by
    rw [← h z]; simp
  have h1 : ∑ x ∈ s, ∑ y ∈ s, (k x : ℝ) * k y * G o x y = 2 ^ n * 2 ^ n * dist b b' ^ 2 := by
    calc _ = ∑ y ∈ s, (k y : ℝ) * ∑ x ∈ s, (k x : ℝ) * G o x y := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => by ring
      _ = 2 ^ n * (∑ y ∈ s, (k y : ℝ) * G o y b - ∑ y ∈ s, (k y : ℝ) * G o y b') := by
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [h', G_comm o b y, G_comm o b' y]; ring
      _ = _ := by
          rw [h', h', ← G_dist o b b']; rw [G_comm o b' b]; ring
  rw [h1]; positivity

theorem real_nonneg (s : Finset X) (c : X → ℝ) :
    0 ≤ ∑ x ∈ s, ∑ y ∈ s, c x * c y * G o x y := by
  have ht : ∀ r : ℝ, Tendsto (fun N : ℕ => (⌊(N : ℝ) * r⌋ : ℝ) / N) atTop (𝓝 r) := fun r => by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ tendsto_one_div_atTop_nhds_zero_nat
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN : (0 : ℝ) < N := by exact_mod_cast hN
    have h1 := Int.floor_le ((N : ℝ) * r)
    have h2 := Int.lt_floor_add_one ((N : ℝ) * r)
    rw [Real.dist_eq, show (⌊(N : ℝ) * r⌋ : ℝ) / N - r = (⌊(N : ℝ) * r⌋ - N * r) / N by field_simp,
      abs_div, abs_of_pos hN]
    gcongr
    rw [abs_le]; constructor <;> linarith
  have h1 : Tendsto (fun N : ℕ => ∑ x ∈ s, ∑ y ∈ s,
      ((⌊(N : ℝ) * c x⌋ : ℝ) / N) * ((⌊(N : ℝ) * c y⌋ : ℝ) / N) * G o x y) atTop
      (𝓝 (∑ x ∈ s, ∑ y ∈ s, c x * c y * G o x y)) :=
    tendsto_finsetSum _ fun x _ => tendsto_finsetSum _ fun y _ =>
      ((ht (c x)).mul (ht (c y))).mul_const _
  refine ge_of_tendsto' h1 fun N => ?_
  have h2 := μ.int_nonneg o s fun x => ⌊(N : ℝ) * c x⌋
  have : ∑ x ∈ s, ∑ y ∈ s, ((⌊(N : ℝ) * c x⌋ : ℝ) / N) * ((⌊(N : ℝ) * c y⌋ : ℝ) / N) * G o x y =
      (∑ x ∈ s, ∑ y ∈ s, (⌊(N : ℝ) * c x⌋ : ℝ) * ⌊(N : ℝ) * c y⌋ * G o x y) / (N * N) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [this]; positivity

/-- The kernel `G` as a matrix of operators on `ℝ`. -/
noncomputable def ker (o : X) : Matrix X X (ℝ →L[ℝ] ℝ) :=
  .of fun x y => G o x y • ContinuousLinearMap.id ℝ ℝ

theorem ker_pos : (ker o : Matrix X X (ℝ →L[ℝ] ℝ)).PosSemidef := by
  refine RKHS.posSemidef_iff_re_sum_kernel'.2 ⟨?_, fun v => ?_⟩
  · ext x y : 1
    simp [ker, Matrix.conjTranspose_apply, G_comm o y x, ContinuousLinearMap.star_eq_adjoint]
  · have := μ.real_nonneg o v.support v
    simp only [Finsupp.sum, ker, Matrix.of_apply, RCLike.re_to_real]
    convert this using 4 with x _ y _
    simp [G_comm o y x]; ring

/-- Midpoints that satisfy the Euclidean formula embed the space in a Hilbert space. -/
theorem exists_embedding : ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
    (_ : CompleteSpace H) (φ : X → H), Isometry φ ∧ φ o = 0 := by
  have : Fact (ker o : Matrix X X (ℝ →L[ℝ] ℝ)).PosSemidef := ⟨μ.ker_pos o⟩
  let φ : X → RKHS.OfKernel (ker o) := fun x => RKHS.kerFun (RKHS.OfKernel (ker o)) x 1
  have hin : ∀ x y, ⟪φ x, φ y⟫_ℝ = G o x y := fun x y => by
    simp only [φ, RKHS.kerFun_inner, RKHS.kerFun_apply, RKHS.OfKernel.kernel_ofKernel]
    simp [ker]
  have hd : ∀ x y, dist (φ x) (φ y) = dist x y := fun x y => by
    refine (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
    rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
      inner_sub_right, hin, hin, hin, hin, G_dist]
  refine ⟨_, inferInstance, inferInstance, inferInstance, φ, Isometry.of_dist_eq hd, ?_⟩
  rw [← norm_eq_zero, ← sq_eq_zero_iff, ← real_inner_self_eq_norm_sq, hin, G_base]

end Mid

/-! ### The flat case -/

section Flat

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {C : Set H}

/-- A convex set in which segments extend by a fixed amount contains whole rays. -/
theorem ray_mem (hconv : Convex ℝ C) {ρ : ℝ} (hρ : 0 < ρ)
    (hext : ∀ p ∈ C, ∀ q ∈ C, p ≠ q → ∃ r ∈ C, ρ ≤ dist q r ∧ dist p r = dist p q + dist q r)
    {p q : H} (hp : p ∈ C) (hq : q ∈ C) {t : ℝ} (ht : 0 ≤ t) : p + t • (q - p) ∈ C := by
  rcases eq_or_ne p q with rfl | hne
  · simpa using hp
  have hd : 0 < dist p q := dist_pos.2 hne
  -- some point of `C` lies beyond any prescribed parameter
  have key : ∀ n : ℕ, ∃ s : ℝ, 1 + n * (ρ / dist p q) ≤ s ∧ p + s • (q - p) ∈ C := by
    intro n
    induction n with
    | zero => exact ⟨1, by simp, by simpa using hq⟩
    | succ n ih =>
      obtain ⟨s, hs, hsC⟩ := ih
      have hs1 : 1 ≤ s := le_trans (by simp; positivity) hs
      have hs0 : 0 < s := one_pos.trans_le hs1
      have hps : dist p (p + s • (q - p)) = s * dist p q := by
        rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
          abs_of_pos hs0, dist_comm p q, dist_eq_norm q p]
      have hne' : p ≠ p + s • (q - p) := dist_pos.1 (by rw [hps]; positivity)
      obtain ⟨r, hr, h1, h2⟩ := hext p hp _ hsC hne'
      -- `r` is on the ray
      have hb : Wbtw ℝ p (p + s • (q - p)) r := dist_add_dist_eq_iff.1 h2.symm
      obtain ⟨u, ⟨hu0, hu1⟩, hu⟩ := hb
      have hu0' : 0 < u := by
        rcases hu0.lt_or_eq with h | h
        · exact h
        · rw [← h, AffineMap.lineMap_apply_zero] at hu; exact absurd hu hne'
      have hr' : r = p + (s / u) • (q - p) := by
        rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm, add_right_inj] at hu
        rw [div_eq_inv_mul, mul_smul, ← hu, smul_smul, inv_mul_cancel₀ hu0'.ne', one_smul]; abel
      refine ⟨s / u, ?_, hr' ▸ hr⟩
      have hpr : dist p r = s / u * dist p q := by
        rw [hr', dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by positivity), dist_comm p q, dist_eq_norm q p]
      rw [hpr, hps] at h2
      have h3 : s + ρ / dist p q ≤ s / u := by
        rw [← mul_le_mul_iff_left₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']; linarith
      push_cast; linarith
  obtain ⟨n, hn⟩ := exists_nat_ge (t / (ρ / dist p q))
  obtain ⟨s, hs, hsC⟩ := key n
  have hts : t ≤ s := by
    rw [div_le_iff₀ (by positivity)] at hn; linarith
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  have := hconv.add_smul_sub_mem hp hsC (t := t / s) ⟨by positivity, by rw [div_le_one hs0]; exact hts⟩
  rwa [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ hs0.ne'] at this

theorem convex_of_midpoint (hcl : IsClosed C)
    (h : ∀ p ∈ C, ∀ q ∈ C, midpoint ℝ p q ∈ C) : Convex ℝ C := by
  rw [convex_iff_segment_subset]
  intro p hp q hq
  -- the parameters whose point lies in `C` form a closed set closed under midpoints
  let T : Set ℝ := {t | AffineMap.lineMap p q t ∈ C}
  have hT : IsClosed T := hcl.preimage AffineMap.lineMap_continuous
  have hdy : ∀ n k : ℕ, k ≤ 2 ^ n → (k : ℝ) / 2 ^ n ∈ T := by
    intro n
    induction n with
    | zero =>
      intro k hk
      obtain rfl | rfl : k = 0 ∨ k = 1 := by simp at hk; omega
      · simpa [T] using hp
      · simpa [T] using hq
    | succ n ih =>
      intro k hk
      have h1 := ih (k / 2) (by rw [pow_succ] at hk; omega)
      have h2 := ih (k - k / 2) (by rw [pow_succ] at hk; omega)
      have h3 := h _ h1 _ h2
      rw [← AffineMap.map_midpoint] at h3
      change AffineMap.lineMap p q ((k : ℝ) / 2 ^ (n + 1)) ∈ C
      convert h3 using 2
      have : (k : ℝ) = ((k / 2 : ℕ) : ℝ) + ((k - k / 2 : ℕ) : ℝ) := by norm_cast; omega
      rw [midpoint_eq_smul_add, smul_eq_mul, pow_succ]
      nth_rewrite 1 [this]
      norm_num; ring
  rw [segment_eq_image_lineMap]
  rintro _ ⟨t, ht, rfl⟩
  have h1 : Tendsto (fun n : ℕ => (⌊t * 2 ^ n⌋₊ : ℝ) / 2 ^ n) atTop (𝓝 t) :=
    (tendsto_nat_floor_mul_div_atTop ht.1).comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  refine hT.mem_of_tendsto h1 (.of_forall fun n => hdy n _ ?_)
  refine Nat.floor_le_of_le ?_
  push_cast
  exact mul_le_of_le_one_left (by positivity) ht.2

/-- A closed set through the origin that is closed under midpoints and in which segments extend is
a linear subspace. -/
theorem exists_submodule (hcl : IsClosed C) (h0 : (0 : H) ∈ C)
    (hmid : ∀ p ∈ C, ∀ q ∈ C, midpoint ℝ p q ∈ C) {ρ : ℝ} (hρ : 0 < ρ)
    (hext : ∀ p ∈ C, ∀ q ∈ C, p ≠ q → ∃ r ∈ C, ρ ≤ dist q r ∧ dist p r = dist p q + dist q r) :
    ∃ W : Submodule ℝ H, (W : Set H) = C := by
  have hconv := convex_of_midpoint hcl hmid
  have hpos : ∀ x ∈ C, ∀ t : ℝ, 0 ≤ t → t • x ∈ C := fun x hx t ht => by
    simpa using ray_mem hconv hρ hext h0 hx ht
  have hneg : ∀ x ∈ C, -x ∈ C := fun x hx => by
    have := ray_mem hconv hρ hext hx h0 (zero_le_two)
    convert this using 1
    rw [zero_sub, smul_neg, two_smul]; abel
  refine ⟨⟨⟨⟨C, fun {x y} hx hy => ?_⟩, h0⟩, fun t x hx => ?_⟩, rfl⟩
  · have := hpos _ (hmid x hx y hy) 2 zero_le_two
    rwa [midpoint_eq_smul_add, smul_smul, mul_invOf_self, one_smul] at this
  · rcases le_total 0 t with ht | ht
    · exact hpos x hx t ht
    · have := hneg _ (hpos x hx (-t) (by linarith))
      simpa using this

end Flat

/-- **Theorem (flat case).**  Let `A` be dense in a metric space whose closed balls are compact.
If points of `A` have approximate midpoints in `A`, any four of them can be placed in a
Euclidean space, and segments between them extend, then the space is `ℝⁿ`. -/
theorem flat_space [ProperSpace X] [Nonempty X] {A : Set X} (hA : Dense A) (h1 : Midpoints A)
    (h2 : FourFlat A) (h3 : Extends A) :
    ∃ n, Nonempty (X ≃ᵢ EuclideanSpace ℝ (Fin n)) := by
  obtain ⟨μ⟩ := exists_midStruct hA h1 h2
  obtain ⟨H, _, _, _, φ, hφ, h0⟩ := μ.exists_embedding (Classical.arbitrary X)
  obtain ⟨ρ, hρ, hext⟩ := h3.exists_ext hA
  obtain ⟨W, hW⟩ := exists_submodule (C := range φ) hφ.isClosedEmbedding.isClosed_range
    ⟨_, h0⟩ (by
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
      refine ⟨μ.mid x y, eq_midpoint_of_dist_eq_half ?_ ?_⟩
      · rw [hφ.dist_eq, hφ.dist_eq, μ.left]
      · rw [hφ.dist_eq, hφ.dist_eq, μ.right]) hρ (by
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hne
      obtain ⟨r, h4, h5⟩ := hext x y fun e => hne (e ▸ rfl)
      exact ⟨_, ⟨r, rfl⟩, by rwa [hφ.dist_eq], by simp only [hφ.dist_eq, h5]⟩)
  have hmem : ∀ x, φ x ∈ W := fun x => hW.symm.subset ⟨x, rfl⟩
  let e : X ≃ᵢ W := IsometryEquiv.mk' (fun x => ⟨φ x, hmem x⟩)
    (fun w => (hW.subset w.2).choose) (fun w => Subtype.ext (hW.subset w.2).choose_spec)
    (Isometry.of_dist_eq fun x y => hφ.dist_eq x y)
  have : LocallyCompactSpace W := e.symm.toHomeomorph.isClosedEmbedding.locallyCompactSpace
  have : FiniteDimensional ℝ W := .of_locallyCompactSpace ℝ
  exact ⟨_, ⟨e.trans (stdOrthonormalBasis ℝ W).repr.toIsometryEquiv⟩⟩

/-- The conditions are necessary: a dense set of points of `ℝⁿ` satisfies them. -/
theorem flat_space_converse {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))} (hA : Dense A) :
    Midpoints A ∧ FourFlat A ∧ Extends A := by
  refine ⟨fun p _ q _ ε hε => ?_, fun v _ => ⟨n, v, fun _ _ => rfl⟩,
    1, one_pos, fun p _ q _ hne ε hε => ?_⟩
  · obtain ⟨m, hm, hmA⟩ := Metric.dense_iff.1 hA (midpoint ℝ p q) ε hε
    rw [Metric.mem_ball] at hm
    have h1 := dist_triangle p (midpoint ℝ p q) m
    rw [dist_comm (midpoint ℝ p q) m, dist_left_midpoint, Real.norm_ofNat] at h1
    have h2 := dist_triangle m (midpoint ℝ p q) q
    rw [dist_midpoint_right, Real.norm_ofNat] at h2
    exact ⟨m, hmA, by linarith, by linarith⟩
  · have hd : 0 < dist p q := dist_pos.2 hne
    let r₀ := q + (3 / 2 / dist p q) • (q - p)
    have h1 : dist q r₀ = 3 / 2 := by
      simp only [r₀]
      rw [dist_self_add_right, norm_smul, ← dist_eq_norm, dist_comm q p, Real.norm_eq_abs,
        abs_of_pos (by positivity), div_mul_cancel₀ _ hd.ne']
    have h2 : dist p r₀ = dist p q + 3 / 2 := by
      have : r₀ = p + (1 + 3 / 2 / dist p q) • (q - p) := by
        simp only [r₀, add_smul, one_smul]; abel
      rw [this, dist_self_add_right, norm_smul, ← dist_eq_norm, dist_comm q p, Real.norm_eq_abs,
        abs_of_pos (by positivity), add_mul, div_mul_cancel₀ _ hd.ne', one_mul]
    obtain ⟨r, hr, hrA⟩ := Metric.dense_iff.1 hA r₀ (min (ε / 2) (1 / 2)) (by positivity)
    rw [Metric.mem_ball, lt_min_iff] at hr
    have h3 := dist_triangle q r₀ r
    have h4 := dist_triangle q r r₀
    have h5 := dist_triangle p r r₀
    rw [dist_comm r₀ r] at h3
    exact ⟨r, hrA, by linarith, by linarith, by linarith⟩

/-! ### Two families of parallel walls, and all of them -/

/-- With the sum distance on the plane, small squares have both diagonals too long for four
points of a Euclidean space, at every scale. -/
theorem sum_distance_square {s : ℝ} {k : ℕ} (w : Fin 4 → EuclideanSpace ℝ (Fin k))
    (h01 : dist (w 0) (w 1) = s) (h12 : dist (w 1) (w 2) = s) (h23 : dist (w 2) (w 3) = s)
    (h30 : dist (w 3) (w 0) = s) (h02 : dist (w 0) (w 2) = 2 * s) :
    dist (w 1) (w 3) = 0 := by
  have h1 := apollonius (w 0) (w 2) (w 1)
  have h2 := apollonius (w 0) (w 2) (w 3)
  rw [dist_comm (w 1) (w 0), h01, h12, h02] at h1
  rw [h30, dist_comm (w 3) (w 2), h23, h02] at h2
  have h3 : dist (w 1) (midpoint ℝ (w 0) (w 2)) = 0 := by
    rw [← sq_eq_zero_iff]; linarith
  have h4 : dist (w 3) (midpoint ℝ (w 0) (w 2)) = 0 := by
    rw [← sq_eq_zero_iff]; linarith
  rw [dist_eq_zero] at h3 h4 ⊢
  rw [h3, h4]

/-- Averaging the count of parallel lines over all directions gives the Euclidean distance: for a
vector `(x, y)` the widths `|x cos θ + y sin θ|` integrate to twice its length. -/
theorem crofton (x y : ℝ) :
    ∫ θ in (0 : ℝ)..Real.pi, |x * Real.cos θ + y * Real.sin θ| = 2 * √(x ^ 2 + y ^ 2) := by
  set z : ℂ := ⟨x, y⟩
  have hz : ‖z‖ = √(x ^ 2 + y ^ 2) := by rw [Complex.norm_eq_sqrt_sq_add_sq]
  have hx : x = ‖z‖ * Real.cos z.arg := (Complex.norm_mul_cos_arg z).symm
  have hy : y = ‖z‖ * Real.sin z.arg := (Complex.norm_mul_sin_arg z).symm
  have h1 : ∀ θ, |x * Real.cos θ + y * Real.sin θ| = ‖z‖ * |Real.cos (θ - z.arg)| := fun θ => by
    rw [show ‖z‖ * |Real.cos (θ - z.arg)| = |‖z‖ * Real.cos (θ - z.arg)| by
      rw [abs_mul, abs_norm], Real.cos_sub]
    congr 1
    nth_rewrite 1 [hx, hy]; ring
  have hper : Function.Periodic (fun θ => |Real.cos θ|) Real.pi := fun θ => by
    simp [Real.cos_add_pi]
  simp_rw [h1]
  rw [intervalIntegral.integral_const_mul, ← hz,
    intervalIntegral.integral_comp_sub_right (fun θ => |Real.cos θ|), zero_sub,
    show Real.pi - z.arg = -z.arg + Real.pi by ring,
    hper.intervalIntegral_add_eq (-z.arg) (-(Real.pi / 2)),
    show -(Real.pi / 2) + Real.pi = Real.pi / 2 by ring]
  have h2 : ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), |Real.cos θ| =
      ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), Real.cos θ := by
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [uIcc_of_le (by linarith [Real.pi_pos])] at hθ
    exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc hθ)
  rw [h2, integral_cos, Real.sin_neg, Real.sin_pi_div_two]
  ring

end LinearStructures.FlatMetric
