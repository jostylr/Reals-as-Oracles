import LinearStructures.LocalCones
import LinearStructures.WallOmega
import LinearStructures.Circle

/-!
# Examples for Sections 2 and 3 of `spacetime.tex`

Flat space-time over any proper normed group satisfies (C1) to (C4).  With a circle as space
this is the cylinder of Example 2.1.  `NullInfinity` is Example 2.2, `Fork` is Example 3.1,
and `no_wall_on_circle` shows that a circle with its arcs has no walls.
-/

namespace LinearStructures.Guarded

open Set Topology Filter
open Walls (Cut Witness OnWall inter)

/-! ### Flat space-time and the cylinder -/

section Flat

variable (E : Type*) [NormedAddCommGroup E] [ProperSpace E]

/-- Space-time with the light cones of the norm on `E`. -/
def flat : Causal (ℝ × E) where
  le p q := ‖q.2 - p.2‖ ≤ q.1 - p.1
  ll p q := ‖q.2 - p.2‖ < q.1 - p.1
  refl p := by simp
  antisymm p q h h' := by
    have h1 := norm_nonneg (q.2 - p.2)
    have h2 := norm_nonneg (p.2 - q.2)
    have h3 : q.1 = p.1 := by linarith
    rw [h3, sub_self] at h
    exact Prod.ext h3.symm (sub_eq_zero.1 (norm_le_zero_iff.1 h)).symm
  trans p q r h h' := by
    have := norm_add_le (q.2 - p.2) (r.2 - q.2)
    rw [show q.2 - p.2 + (r.2 - q.2) = r.2 - p.2 by abel] at this
    linarith
  le_of_ll _ _ := le_of_lt
  irrefl p := by simp
  le_ll p q r h h' := by
    have := norm_add_le (q.2 - p.2) (r.2 - q.2)
    rw [show q.2 - p.2 + (r.2 - q.2) = r.2 - p.2 by abel] at this
    linarith
  ll_le p q r h h' := by
    have := norm_add_le (q.2 - p.2) (r.2 - q.2)
    rw [show q.2 - p.2 + (r.2 - q.2) = r.2 - p.2 by abel] at this
    linarith
  open_future p := isOpen_lt (by fun_prop) (by fun_prop)
  open_past p := isOpen_lt (by fun_prop) (by fun_prop)
  near_future p := by
    refine Metric.mem_closure_iff.2 fun ε hε => ⟨(p.1 + ε / 2, p.2), by simp; linarith, ?_⟩
    simp [Prod.dist_eq, abs_of_pos hε]; exact hε
  near_past p := by
    refine Metric.mem_closure_iff.2 fun ε hε => ⟨(p.1 - ε / 2, p.2), by simp; linarith, ?_⟩
    simp [Prod.dist_eq, abs_of_pos hε]; exact hε
  closed := isClosed_le (by fun_prop) (by fun_prop)
  compact a b _ := by
    refine ((isCompact_Icc (a := a.1) (b := b.1)).prod
      (isCompact_closedBall a.2 (b.1 - a.1))).of_isClosed_subset ?_ ?_
    · have h1 : IsClosed {z : ℝ × E | ‖z.2 - a.2‖ ≤ z.1 - a.1} :=
        isClosed_le (by fun_prop) (by fun_prop)
      have h2 : IsClosed {z : ℝ × E | ‖b.2 - z.2‖ ≤ b.1 - z.1} :=
        isClosed_le (by fun_prop) (by fun_prop)
      exact h1.inter h2
    · rintro z ⟨h1, h2⟩
      have h3 := norm_nonneg (z.2 - a.2)
      have h4 := norm_nonneg (b.2 - z.2)
      exact ⟨⟨by linarith, by linarith⟩, by
        rw [Metric.mem_closedBall, dist_eq_norm]; linarith⟩
  small u N hN := by
    obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1 hN
    refine ⟨(u.1 - ε / 4, u.2), (u.1 + ε / 4, u.2), by simp; linarith, by simp; linarith, ?_⟩
    rintro z ⟨h1, h2⟩
    simp only at h1 h2
    have h3 := norm_nonneg (z.2 - u.2)
    have h4 := norm_nonneg (u.2 - z.2)
    refine h ?_
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, dist_eq_norm, abs_lt]
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩

/-- Theorem 1 for flat space-time: any dense set of events gives back all of it. -/
theorem flat_completion {S : Set (ℝ × E)} (hS : Dense S) :
    Nonempty (ℝ × E ≃ₜ Fam ((flat E).sp S)) :=
  let ⟨Φ, _⟩ := (flat E).completion hS; ⟨Φ⟩

end Flat

section Cylinder

local instance : Fact ((0 : ℝ) < 2) := ⟨two_pos⟩

/-- The flat cylinder over a circle of circumference 2. -/
noncomputable abbrev cyl := flat (AddCircle (2 : ℝ))

theorem norm_le_one (x : AddCircle (2 : ℝ)) : ‖x‖ ≤ 1 := by
  have := AddCircle.norm_le_half_period (2 : ℝ) (x := x) two_ne_zero
  simpa using this

/-- The antipode is the only point at distance 1. -/
theorem norm_eq_one {x : AddCircle (2 : ℝ)} (h : ‖x‖ = 1) : x = ((1 : ℝ) : AddCircle (2 : ℝ)) := by
  obtain ⟨y, hy, rfl⟩ : ∃ y ∈ Ico (-1 : ℝ) (-1 + 2), (y : AddCircle (2 : ℝ)) = x := by
    have := AddCircle.coe_image_Ico_eq (2 : ℝ) (-1)
    have hx : x ∈ ((↑) : ℝ → AddCircle (2 : ℝ)) '' Ico (-1) (-1 + 2) := by rw [this]; trivial
    exact hx
  have h1 : |y| ≤ |(2 : ℝ)| / 2 := by
    rw [abs_two, div_self two_ne_zero, abs_le]; exact ⟨hy.1, by linarith [hy.2]⟩
  rw [(AddCircle.norm_coe_eq_abs_iff (2 : ℝ) two_ne_zero).2 h1] at h
  rcases (abs_eq zero_le_one).1 h with rfl | rfl
  · rfl
  · have := AddCircle.coe_add_period (2 : ℝ) (-1)
    rw [← this]; norm_num

/-- Example 2.1: every event but `(1, 1)` is in the strict future of `(0, 0)` or the strict past
of `(2, 0)`. -/
theorem cylinder_cover (z : ℝ × AddCircle (2 : ℝ)) :
    ¬ cyl.ll (0, 0) z ∧ ¬ cyl.ll z (2, 0) ↔ z = (1, ((1 : ℝ) : AddCircle (2 : ℝ))) := by
  have h1 : cyl.ll (0, 0) z ↔ ‖z.2‖ < z.1 := by simp [cyl, flat]
  have h2 : cyl.ll z (2, 0) ↔ ‖z.2‖ < 2 - z.1 := by simp [cyl, flat]
  rw [h1, h2]
  have h3 := norm_le_one z.2
  constructor
  · rintro ⟨h4, h5⟩
    exact Prod.ext (by simp only; linarith) (norm_eq_one (by linarith))
  · rintro rfl
    have : ‖((1 : ℝ) : AddCircle (2 : ℝ))‖ = 1 := by
      rw [(AddCircle.norm_coe_eq_abs_iff (2 : ℝ) two_ne_zero).2 (by norm_num)]; norm_num
    simp only [this]; norm_num

/-- Example 2.1: with the event deleted, the two closed sides have no event in common, yet the
family of the deleted event has members in both.  So this pair cannot be used as a guard. -/
theorem cylinder_guard {S : Set (ℝ × AddCircle (2 : ℝ))} (hS : Dense S)
    (h1 : (1, ((1 : ℝ) : AddCircle (2 : ℝ))) ∉ S) (h0 : ((0, 0) : ℝ × AddCircle (2 : ℝ)) ∈ S)
    (h2 : ((2, 0) : ℝ × AddCircle (2 : ℝ)) ∈ S) :
    (cyl.cut S (.futc (0, 0))).side ∩ (cyl.cut S (.pastc (2, 0))).side = ∅ ∧
    Witness (cyl.F S (1, ((1 : ℝ) : AddCircle (2 : ℝ)))) (cyl.cut S (.futc (0, 0))).side ∧
    Witness (cyl.F S (1, ((1 : ℝ) : AddCircle (2 : ℝ)))) (cyl.cut S (.pastc (2, 0))).side := by
  obtain ⟨h3, h4⟩ := (cylinder_cover _).2 rfl
  refine ⟨?_, ?_⟩
  · rw [eq_empty_iff_forall_notMem]
    rintro z ⟨h5, h6⟩
    exact h1 ((cylinder_cover z.1).1 ⟨h5, h6⟩ ▸ z.2)
  · have key : ∀ l : Causal.Lab (ℝ × AddCircle (2 : ℝ)), l.pt ∈ S →
        (1, ((1 : ℝ) : AddCircle (2 : ℝ))) ∈ cyl.cl l →
        Witness (cyl.F S (1, ((1 : ℝ) : AddCircle (2 : ℝ)))) (cyl.cut S l).side := by
      intro l hl hu
      obtain ⟨a, ha, a', _, b', _, b, hb, h5, h6, h7, h8, _⟩ :=
        Causal.small_S hS (𝒞 := cyl) (u := (1, ((1 : ℝ) : AddCircle (2 : ℝ)))) univ_mem
      have hau := cyl.ll_trans h5 h6
      have hub := cyl.ll_trans h7 h8
      rw [← Causal.closure_side hS] at hu
      have h9 := Causal.mem_closure_inter hu (A := cyl.dia S a b)
        ((cyl.open_future a).inter (cyl.open_past b)) ⟨hau, hub⟩
        fun z hz => ⟨cyl.le_of_ll _ _ hz.1, cyl.le_of_ll _ _ hz.2⟩
      rw [inter_comm] at h9
      exact ⟨_, ⟨Space.box_side (Causal.dia_mem_F hS ha hb hau hub).1 ⟨l, hl, rfl⟩
        (closure_nonempty_iff.1 ⟨_, h9⟩).of_image, h9⟩, inter_subset_right⟩
    exact ⟨key _ h0 h3, key _ h2 h4⟩

end Cylinder

/-! ### One dimension of space: bounded on lines is enough -/

/-- A closed side in null coordinates `x = t + z₁`, `y = t - z₁`: the four cones at `(p, q)`. -/
inductive Side : Set (ℚ × ℚ) → Prop
  | fut (p q : ℚ) : Side {z | p ≤ z.1 ∧ q ≤ z.2}
  | past (p q : ℚ) : Side {z | z.1 ≤ p ∧ z.2 ≤ q}
  | futc (p q : ℚ) : Side {z | ¬ (p < z.1 ∧ q < z.2)}
  | pastc (p q : ℚ) : Side {z | ¬ (z.1 < p ∧ z.2 < q)}

/-- Far out in the first coordinate a closed side contains the whole ray of a lightlike line. -/
theorem Side.ray {A : Set (ℚ × ℚ)} (h : Side A) : ∃ m : ℚ, ∀ z ∈ A, m < |z.1| →
    ∀ x, |z.1| ≤ |x| → 0 < x * z.1 → (x, z.2) ∈ A := by
  have key : ∀ p : ℚ, ∀ z x : ℚ, |p| < |z| → |z| ≤ |x| → 0 < x * z →
      (p ≤ z → p ≤ x) ∧ (z ≤ p → x ≤ p) ∧ (p < x → p < z) ∧ (x < p → z < p) := by
    intro p z x h1 h2 h3
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos h3 with ⟨hx, hz⟩ | ⟨hx, hz⟩
    · rw [abs_of_pos hz] at h1 h2; rw [abs_of_pos hx] at h2
      have := abs_lt.1 h1
      refine ⟨fun _ => ?_, fun h => ?_, fun _ => ?_, fun h => ?_⟩ <;> linarith
    · rw [abs_of_neg hz] at h1 h2; rw [abs_of_neg hx] at h2
      have := abs_lt.1 h1
      refine ⟨fun h => ?_, fun _ => ?_, fun h => ?_, fun _ => ?_⟩ <;> linarith
  cases h with
  | fut p q =>
    exact ⟨|p|, fun z hz h1 x h2 h3 => ⟨(key p _ _ h1 h2 h3).1 hz.1, hz.2⟩⟩
  | past p q =>
    exact ⟨|p|, fun z hz h1 x h2 h3 => ⟨(key p _ _ h1 h2 h3).2.1 hz.1, hz.2⟩⟩
  | futc p q =>
    exact ⟨|p|, fun z hz h1 x h2 h3 h => hz ⟨(key p _ _ h1 h2 h3).2.2.1 h.1, h.2⟩⟩
  | pastc p q =>
    exact ⟨|p|, fun z hz h1 x h2 h3 h => hz ⟨(key p _ _ h1 h2 h3).2.2.2 h.1, h.2⟩⟩

theorem Side.swap {A : Set (ℚ × ℚ)} (h : Side A) : Side (Prod.swap ⁻¹' A) := by
  cases h with
  | fut p q => convert Side.fut q p using 1; ext z; exact and_comm
  | past p q => convert Side.past q p using 1; ext z; exact and_comm
  | futc p q => convert Side.futc q p using 1; ext z; exact not_congr and_comm
  | pastc p q => convert Side.pastc q p using 1; ext z; exact not_congr and_comm

/-- Finitely many closed sides that contain no far part of a lightlike ray are contained in a
diamond.  Rays with finitely many events deleted are allowed for by asking only for `x` beyond any
given bound. -/
theorem bounded_of_lines {𝒜 : List (Set (ℚ × ℚ))} (hA : ∀ A ∈ 𝒜, Side A)
    (h1 : ∀ z, (∀ A ∈ 𝒜, z ∈ A) → ∃ N, ∀ x, N < |x| → ∃ A ∈ 𝒜, (x, z.2) ∉ A)
    (h2 : ∀ z, (∀ A ∈ 𝒜, z ∈ A) → ∃ N, ∀ y, N < |y| → ∃ A ∈ 𝒜, (z.1, y) ∉ A) :
    ∃ m, ∀ z, (∀ A ∈ 𝒜, z ∈ A) → |z.1| ≤ m ∧ |z.2| ≤ m := by
  have key : ∀ 𝒜 : List (Set (ℚ × ℚ)), (∀ A ∈ 𝒜, Side A) →
      (∀ z, (∀ A ∈ 𝒜, z ∈ A) → ∃ N, ∀ x, N < |x| → ∃ A ∈ 𝒜, (x, z.2) ∉ A) →
      ∃ m, ∀ z, (∀ A ∈ 𝒜, z ∈ A) → |z.1| ≤ m := by
    intro 𝒜 hA h1
    obtain ⟨m, hm0, hm⟩ : ∃ m : ℚ, 0 ≤ m ∧ ∀ A ∈ 𝒜, ∀ z ∈ A, m < |z.1| →
        ∀ x, |z.1| ≤ |x| → 0 < x * z.1 → (x, z.2) ∈ A := by
      clear h1
      induction 𝒜 with
      | nil => exact ⟨0, le_rfl, by simp⟩
      | cons A 𝒜 ih =>
        obtain ⟨m, hm0, hm⟩ := ih fun B hB => hA B (by simp [hB])
        obtain ⟨m', hm'⟩ := (hA A (by simp)).ray
        refine ⟨max m m', hm0.trans (le_max_left _ _), fun B hB z hz h => ?_⟩
        rcases List.mem_cons.1 hB with rfl | hB
        · exact hm' z hz ((le_max_right _ _).trans_lt h)
        · exact hm B hB z hz ((le_max_left _ _).trans_lt h)
    refine ⟨m, fun z hz => ?_⟩
    by_contra h
    push Not at h
    obtain ⟨N, hN⟩ := h1 z hz
    have hz0 : 0 < |z.1| := hm0.trans_lt h
    let c : ℚ := 1 + |N| / |z.1|
    have hc : 1 ≤ c := by simp only [c]; linarith [div_nonneg (abs_nonneg N) hz0.le]
    have e : |c * z.1| = |z.1| + |N| := by
      rw [abs_mul, abs_of_nonneg (by linarith)]; simp only [c]; field_simp
    have hc2 : 1 ≤ c + 1 := by linarith
    have e2 : |(c + 1) * z.1| = |z.1| + |N| + |z.1| := by
      rw [abs_mul, abs_of_nonneg (by linarith), add_mul, one_mul]
      rw [abs_mul, abs_of_nonneg (by linarith)] at e; rw [e]
    obtain ⟨A, hA', h3⟩ := hN ((c + 1) * z.1) (by rw [e2]; linarith [le_abs_self N])
    refine h3 (hm A hA' z (hz A hA') h _ (by rw [e2]; linarith [abs_nonneg N]) ?_)
    have : 0 < z.1 * z.1 := mul_self_pos.2 (abs_pos.1 hz0)
    nlinarith
  obtain ⟨m, hm⟩ := key 𝒜 hA h1
  obtain ⟨m', hm'⟩ := key (𝒜.map (Prod.swap ⁻¹' ·)) (by
    intro A hA'
    obtain ⟨B, hB, rfl⟩ := List.mem_map.1 hA'
    exact (hA B hB).swap) (by
    intro z hz
    obtain ⟨N, hN⟩ := h2 z.swap fun A hA' => hz _ (List.mem_map_of_mem hA')
    refine ⟨N, fun x hx => ?_⟩
    obtain ⟨A, hA', h⟩ := hN x hx
    exact ⟨_, List.mem_map_of_mem hA', h⟩)
  refine ⟨max m m', fun z hz => ⟨(hm z hz).trans (le_max_left _ _), ?_⟩⟩
  refine (hm' z.swap ?_).trans (le_max_right _ _)
  intro A hA'
  obtain ⟨B, hB, rfl⟩ := List.mem_map.1 hA'
  exact hz B hB

/-! ### Two dimensions of space: a set bounded on every line but in no diamond -/

namespace NullInfinity

/-- The quadratic form and the two relations of flat space-time with coordinates `(t, z₁, z₂)`. -/
def LL (p q : ℝ × ℝ × ℝ) : Prop :=
  0 < q.1 - p.1 ∧ (q.2.1 - p.2.1) ^ 2 + (q.2.2 - p.2.2) ^ 2 < (q.1 - p.1) ^ 2
def LE (p q : ℝ × ℝ × ℝ) : Prop :=
  0 ≤ q.1 - p.1 ∧ (q.2.1 - p.2.1) ^ 2 + (q.2.2 - p.2.2) ^ 2 ≤ (q.1 - p.1) ^ 2

/-- The set `K` of Example 2.2. -/
def K : Set (ℝ × ℝ × ℝ) := {z | LE z (0, 0, 1) ∧ LE z (0, 0, -1) ∧ ¬ LL z (0, 0, 3) ∧
  ¬ LL z (0, 0, -3) ∧ ¬ LL z (0, 1, 0)}

/-- The points of the example, which run off to the past along a lightlike direction. -/
noncomputable def pt (n : ℕ) : ℝ × ℝ × ℝ :=
  (-2 * (n + 1) - 1 / (2 * (n + 1)), -2 * (n + 1) + 1 / (2 * (n + 1)), 0)

theorem pt_mem (n : ℕ) : pt n ∈ K := by
  have hn : (1 : ℝ) ≤ n + 1 := by have := n.cast_nonneg (α := ℝ); linarith
  set m : ℝ := n + 1
  set r : ℝ := 1 / (2 * m) with hr
  have hm : (0 : ℝ) < m := by linarith
  have hr0 : 0 < r := by positivity
  have hmr : m * r = 1 / 2 := by rw [hr]; field_simp
  have hr1 : r ≤ 1 / 2 := by nlinarith
  have e : pt n = (-2 * m - r, -2 * m + r, 0) := rfl
  rw [e]
  refine ⟨⟨by simp only; linarith, ?_⟩, ⟨by simp only; linarith, ?_⟩, fun h => ?_, fun h => ?_,
    fun h => ?_⟩
  · simp only; nlinarith
  · simp only; nlinarith
  · have := h.2; simp only at this; nlinarith
  · have := h.2; simp only at this; nlinarith
  · have := h.2; simp only at this; nlinarith

/-- `K` is in no diamond. -/
theorem not_bounded (a : ℝ × ℝ × ℝ) : ∃ z ∈ K, ¬ LE a z := by
  obtain ⟨n, hn⟩ := exists_nat_gt (-a.1)
  refine ⟨pt n, pt_mem n, fun h => ?_⟩
  have h1 := h.1
  have : (0 : ℝ) < 1 / (2 * (n + 1)) := by positivity
  simp only [pt] at h1
  have := n.cast_nonneg (α := ℝ)
  linarith

theorem ev_quadratic {A B C : ℝ} (h : 0 < A ∨ A = 0 ∧ 0 < B) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ s > N, 0 < A * s ^ 2 + B * s + C := by
  rcases h with hA | ⟨rfl, hB⟩
  · refine ⟨(|B| + |C|) / A + 1, by positivity, fun s hs => ?_⟩
    have h1 : 1 < s := by
      have : 0 ≤ (|B| + |C|) / A := by positivity
      linarith
    have h2 : |B| + |C| < A * s := by
      have : (|B| + |C|) / A < s := by linarith
      rw [div_lt_iff₀ hA] at this; linarith
    have h3 : (|B| + |C|) * s < A * s * s := mul_lt_mul_of_pos_right h2 (by linarith)
    have h4 := neg_abs_le B
    have h5 := neg_abs_le C
    have h6 := abs_nonneg C
    nlinarith
  · refine ⟨|C| / B, by positivity, fun s hs => ?_⟩
    rw [gt_iff_lt, div_lt_iff₀ hB] at hs
    have := neg_abs_le C
    linarith

/-- If a vertex `r` is on the right side of the direction `k`, the past ray enters its past. -/
theorem enters {z k r : ℝ × ℝ × ℝ} (hk0 : 0 < k.1)
    (h : 0 < k.1 ^ 2 - k.2.1 ^ 2 - k.2.2 ^ 2 ∨ k.1 ^ 2 - k.2.1 ^ 2 - k.2.2 ^ 2 = 0 ∧
      0 < (r.1 - z.1) * k.1 - (r.2.1 - z.2.1) * k.2.1 - (r.2.2 - z.2.2) * k.2.2) :
    ∃ N : ℝ, ∀ s > N, LL (z.1 - s * k.1, z.2.1 - s * k.2.1, z.2.2 - s * k.2.2) r := by
  obtain ⟨N, hN0, hN⟩ := ev_quadratic
    (B := 2 * ((r.1 - z.1) * k.1 - (r.2.1 - z.2.1) * k.2.1 - (r.2.2 - z.2.2) * k.2.2))
    (C := (r.1 - z.1) ^ 2 - (r.2.1 - z.2.1) ^ 2 - (r.2.2 - z.2.2) ^ 2)
    (h.imp_right fun h => ⟨h.1, by linarith [h.2]⟩)
  refine ⟨max N ((z.1 - r.1) / k.1), fun s hs => ⟨?_, ?_⟩⟩
  · have := (le_max_right _ _).trans_lt hs
    rw [div_lt_iff₀ hk0] at this
    simp only; linarith
  · have := hN s ((le_max_left _ _).trans_lt hs)
    simp only; nlinarith

/-- Example 2.2: every timelike or lightlike line meets `K` in a bounded set. -/
theorem bounded_on_lines {z k : ℝ × ℝ × ℝ} (hz : z ∈ K) (hk0 : 0 < k.1)
    (hk : k.2.1 ^ 2 + k.2.2 ^ 2 ≤ k.1 ^ 2) : ∃ N : ℝ, ∀ s, N < |s| →
      (z.1 + s * k.1, z.2.1 + s * k.2.1, z.2.2 + s * k.2.2) ∉ K := by
  -- toward the past some vertex is reached
  have hpast : ∃ N : ℝ, ∀ s > N, (z.1 - s * k.1, z.2.1 - s * k.2.1, z.2.2 - s * k.2.2) ∉ K := by
    suffices ∃ r, (r = ((0 : ℝ), (0 : ℝ), (3 : ℝ)) ∨ r = (0, 0, -3) ∨ r = (0, 1, 0)) ∧
        (0 < k.1 ^ 2 - k.2.1 ^ 2 - k.2.2 ^ 2 ∨ k.1 ^ 2 - k.2.1 ^ 2 - k.2.2 ^ 2 = 0 ∧
      0 < (r.1 - z.1) * k.1 - (r.2.1 - z.2.1) * k.2.1 - (r.2.2 - z.2.2) * k.2.2) by
      obtain ⟨r, hr, h⟩ := this
      obtain ⟨N, hN⟩ := enters hk0 h
      refine ⟨N, fun s hs hK => ?_⟩
      have := hN s hs
      rcases hr with rfl | rfl | rfl
      · exact hK.2.2.1 this
      · exact hK.2.2.2.1 this
      · exact hK.2.2.2.2 this
    obtain ⟨t, x, y⟩ := z
    obtain ⟨k0, k1, k2⟩ := k
    obtain ⟨⟨h1, h2⟩, ⟨_, h3⟩, _⟩ := hz
    simp only at h1 h2 h3 hk0 hk ⊢
    rcases hk.lt_or_eq with hlt | heq
    · exact ⟨_, Or.inl rfl, Or.inl (by linarith)⟩
    have hq : k0 ^ 2 - k1 ^ 2 - k2 ^ 2 = 0 := by linarith
    -- the product of two causal vectors
    have cs : ∀ w0 w1 w2 : ℝ, 0 ≤ w0 → w1 ^ 2 + w2 ^ 2 ≤ w0 ^ 2 →
        0 ≤ w0 * k0 - w1 * k1 - w2 * k2 := by
      intro w0 w1 w2 h h'
      have h4 : (w1 * k1 + w2 * k2) ^ 2 ≤ (w0 * k0) ^ 2 := by
        have : (w1 ^ 2 + w2 ^ 2) * (k1 ^ 2 + k2 ^ 2) ≤ w0 ^ 2 * k0 ^ 2 := by
          rw [heq]; exact mul_le_mul_of_nonneg_right h' (sq_nonneg _)
        nlinarith [sq_nonneg (w1 * k2 - w2 * k1)]
      have := abs_le_of_sq_le_sq h4 (mul_nonneg h hk0.le)
      linarith [(abs_le.1 this).2]
    have h4 := cs (0 - t) (0 - x) (1 - y) h1 h2
    have h5 := cs (0 - t) (0 - x) (-1 - y) h1 h3
    rcases lt_trichotomy k2 0 with h6 | h6 | h6
    · exact ⟨_, Or.inl rfl, Or.inr ⟨hq, by simp only; nlinarith⟩⟩
    · subst h6
      have h7 : (k0 - k1) * (k0 + k1) = 0 := by nlinarith
      rcases mul_eq_zero.1 h7 with h8 | h8
      · obtain rfl : k0 = k1 := by linarith
        rcases h4.lt_or_eq with h9 | h9
        · exact ⟨_, Or.inl rfl, Or.inr ⟨hq, by simp only; nlinarith⟩⟩
        · exfalso
          have h10 : t = x := by
            have : (x - t) * k0 = 0 := by nlinarith
            rcases mul_eq_zero.1 this with h | h
            · linarith
            · exact (hk0.ne' h).elim
          subst h10
          nlinarith [sq_nonneg (1 - y), sq_nonneg (-1 - y)]
      · refine ⟨_, Or.inr (Or.inr rfl), Or.inr ⟨hq, ?_⟩⟩
        obtain rfl : k1 = -k0 := by linarith
        simp only; nlinarith
    · exact ⟨_, Or.inr (Or.inl rfl), Or.inr ⟨hq, by simp only; nlinarith⟩⟩
  obtain ⟨N, hN⟩ := hpast
  refine ⟨max N (-z.1 / k.1), fun s hs hK => ?_⟩
  rcases le_or_gt 0 s with h | h
  · rw [abs_of_nonneg h] at hs
    have h1 := (le_max_right _ _).trans_lt hs
    rw [div_lt_iff₀ hk0] at h1
    have := hK.1.1
    simp only at this
    linarith
  · rw [abs_of_neg h] at hs
    refine hN (-s) ((le_max_left _ _).trans_lt hs) ?_
    simpa using hK

end NullInfinity

/-! ### The line that forks -/

/-- Theorem 5 for walls whose guards are all containments. -/
theorem good_ofWalls {S : Type*} {𝒯 : Walls.Space S} (h : Walls.Good 𝒯) :
    Good (Space.ofWalls 𝒯) where
  interp D C hDC := by
    obtain ⟨E, h1, h2⟩ := h.interp D C (Space.prec_ofWalls.1 hDC)
    exact ⟨E, Space.prec_ofWalls.2 h1, Space.prec_ofWalls.2 h2⟩
  inBox := h.inBox
  shrinks p C hC hp := by
    obtain ⟨D, h1, h2⟩ := h.shrinks p C hC hp
    exact ⟨D, Space.prec_ofWalls.2 h1, h2⟩
  bound J hJ K hK := by
    obtain ⟨L, hL, h1⟩ := h.bound J hJ K hK
    refine ⟨L, hL, fun C hC => ?_⟩
    obtain ⟨D, h2, h3⟩ := h1 C hC
    exact ⟨D, Space.prec_ofWalls.2 h2, h3⟩
  sep p q hne := by
    obtain ⟨D, C, h1, h2⟩ := h.sep p q hne
    exact ⟨D, C, Space.prec_ofWalls.2 h1, h2⟩

namespace Fork

open Walls (lineSpace lowCut upCut)

/-- Two rational lines that share the points below 0. -/
def S : Type := {z : ℚ × Bool // z.1 < 0 → z.2 = false}

/-- The two lines. -/
def e (b : Bool) (q : ℚ) : S := ⟨(q, if q < 0 then false else b), fun h => by simp_all⟩

theorem e_eq {b b' : Bool} {p q : ℚ} (h : e b p = e b' q) : p = q :=
  congrArg (fun z : S => z.1.1) h

theorem e_neg {b b' : Bool} {p : ℚ} (h : p < 0) : e b p = e b' p := by
  refine Subtype.ext (Prod.ext rfl ?_)
  simp only [e, h, ite_true]

theorem line_good : Good (Space.ofWalls (lineSpace ℚ)) := good_ofWalls Walls.line_good

/-- The two patches. -/
def P : Patches.{0, 0, 0} S Bool where
  T _ := ℚ
  e := e
  inj _ _ _ := e_eq
  cover := by
    rintro ⟨⟨q, b⟩, h⟩
    refine ⟨b, q, Subtype.ext (Prod.ext rfl ?_)⟩
    by_cases hq : q < 0
    · have : b = false := h hq
      simp [e, hq, this]
    · simp [e, hq]
  sp _ := Space.ofWalls (lineSpace ℚ)
  good _ := line_good

/-- Old points between `a` and `c` form a neighborhood trace. -/
theorem nhd_of_lt {a q c : ℚ} (h1 : a < q) (h2 : q < c) :
    ∃ N ∈ 𝓝 (line_good.old q), ∀ p, line_good.old p ∈ N → a < p ∧ p < c := by
  refine ⟨U _ (upCut a) ∩ U _ (lowCut c), ((isOpen_U ?_).inter (isOpen_U ?_)).mem_nhds
    ⟨(line_good.old_mem_U ?_).2 (not_le.2 h1), (line_good.old_mem_U ?_).2 (not_le.2 h2)⟩,
    fun p hp => ⟨not_le.1 ((line_good.old_mem_U ?_).1 hp.1),
      not_le.1 ((line_good.old_mem_U ?_).1 hp.2)⟩⟩
  all_goals first | exact Walls.up_mem _ | exact Walls.low_mem _

/-- Every neighborhood of an old point contains the old points of an interval about it. -/
theorem lt_of_nhd {q : ℚ} {N : Set (Fam (Space.ofWalls (lineSpace ℚ)))}
    (hN : N ∈ 𝓝 (line_good.old q)) :
    ∃ a c, a < q ∧ q < c ∧ ∀ p, a < p → p < c → line_good.old p ∈ N := by
  obtain ⟨O, hON, hO, hq⟩ := mem_nhds_iff.1 hN
  obtain ⟨L, h1, h2⟩ := exists_basic hO hq
  suffices ∃ a c, a < q ∧ q < c ∧ ∀ p, a < p → p < c →
      ∀ C ∈ L, line_good.old p ∈ U (Space.ofWalls (lineSpace ℚ)) C by
    obtain ⟨a, c, h3, h4, h5⟩ := this
    exact ⟨a, c, h3, h4, fun p hp hp' => hON (h2 _ (h5 p hp hp'))⟩
  clear h2
  induction L with
  | nil => exact ⟨q - 1, q + 1, by linarith, by linarith, by simp⟩
  | cons C L ih =>
    obtain ⟨a, c, h3, h4, h5⟩ := ih fun C hC => h1 C (by simp [hC])
    have hC := h1 C (by simp)
    have hCW : C ∈ (Space.ofWalls (lineSpace ℚ)).W := by
      obtain ⟨D, h, _⟩ := hC; exact h.outer_mem
    rw [line_good.old_mem_U hCW] at hC
    obtain ⟨r, rfl | rfl⟩ := hCW
    · have hr : q < r := not_le.1 hC
      refine ⟨a, min c r, h3, lt_min h4 hr, fun p hp hp' C hC => ?_⟩
      rcases List.mem_cons.1 hC with rfl | hC
      · exact (line_good.old_mem_U (Walls.low_mem r)).2 (not_le.2 (hp'.trans_le (min_le_right _ _)))
      · exact h5 p hp (hp'.trans_le (min_le_left _ _)) C hC
    · have hr : r < q := not_le.1 hC
      refine ⟨max a r, c, max_lt h3 hr, h4, fun p hp hp' C hC => ?_⟩
      rcases List.mem_cons.1 hC with rfl | hC
      · exact (line_good.old_mem_U (Walls.up_mem r)).2 (not_le.2 ((le_max_right _ _).trans_lt hp))
      · exact h5 p ((le_max_left _ _).trans_lt hp) hp' C hC

/-- Example 3.1: the two lines agree. -/
theorem agree : P.Agree := by
  constructor
  · intro b b' (p : ℚ) (q : ℚ) h
    obtain rfl : p = q := e_eq h
    by_cases hb : b = b'
    · subst hb
      obtain ⟨A, hA, h1⟩ := Patches.exists_region (P := P) (x := (P.good b).old p) rfl
      exact ⟨A, hA, h1, h1⟩
    have hp : p < 0 := by
      by_contra hp
      have h1 : (if p < 0 then false else b) = if p < 0 then false else b' :=
        congrArg (fun z : S => z.1.2) h
      rw [ite_eq_right hp, ite_eq_right hp] at h1
      exact hb h1
    have hbox : Icc (p - 1) (p / 2) ∈ (Space.ofWalls (lineSpace ℚ)).Box :=
      (Walls.line_box_iff (K := Icc (p - 1) (p / 2))).2 ⟨p - 1, p / 2, by linarith, rfl⟩
    have hsame : e b' '' Icc (p - 1) (p / 2) = e b '' Icc (p - 1) (p / 2) :=
      image_congr fun r hr => e_neg (by linarith [hr.2])
    have htr : ∀ c, e c '' Icc (p - 1) (p / 2) ∈ P.tr c ((P.good c).old p) := by
      intro c
      obtain ⟨N, hN, h1⟩ := nhd_of_lt (a := p - 1) (q := p) (c := p / 2) (by linarith) (by linarith)
      exact Patches.mem_tr.2 ⟨N, hN, fun r hr => ⟨r, ⟨(h1 r hr).1.le, (h1 r hr).2.le⟩, rfl⟩⟩
    exact ⟨e b '' Icc (p - 1) (p / 2), ⟨⟨_, hbox, le_rfl⟩, _, hbox, hsame.ge⟩, htr b,
      hsame ▸ htr b'⟩
  · intro b b' A _ D C hDC
    refine ⟨[(D, C)], fun g hg => ?_, fun p p' q q' h h' _ _ hs =>
      ⟨(D, C), List.mem_singleton.2 rfl, ?_⟩⟩
    · rw [List.mem_singleton.1 hg]; exact hDC
    obtain rfl : p = q := e_eq h
    obtain rfl : p' = q' := e_eq h'
    exact hs

/-- Example 3.1: the two origins are different old points. -/
theorem origins_ne : P.old (e false 0) ≠ P.old (e true 0) := fun h => by
  have := congrArg (fun z : S => z.1.2) (agree.old_injective h)
  simp [e] at this

/-- Example 3.1: the glued space is not Hausdorff. -/
theorem not_t2 : ¬ T2Space P.Glued := by
  intro h
  have hne : P.ι false ((P.good false).old (0 : ℚ)) ≠ P.ι true ((P.good true).old (0 : ℚ)) := by
    intro h2
    exact origins_ne ((agree.old_eq false (0 : ℚ)).trans (h2.trans (agree.old_eq true (0 : ℚ)).symm))
  obtain ⟨N, hN, M, hM, h1⟩ := agree.t2_iff.1 h _ _ _ _ hne
  obtain ⟨a, c, ha, hc, h2⟩ := lt_of_nhd hN
  obtain ⟨a', c', ha', hc', h3⟩ := lt_of_nhd hM
  have h4 : max a a' / 2 < 0 := by have := max_lt ha ha'; linarith
  have h5 : max a a' < max a a' / 2 := by have := max_lt ha ha'; linarith
  exact h1 _ _ (h2 _ ((le_max_left _ _).trans_lt h5) (h4.trans hc))
    (h3 _ ((le_max_right _ _).trans_lt h5) (h4.trans hc')) (e_neg h4)

end Fork

/-! ### No walls on a circle -/

open LinearStructures LinearStructures.Walls in
/-- With its proper arcs as lines, a convex part of the rational circle that has two points is the
whole circle. -/
theorem circle_convex {A : Set (Circ ℚ)} (hA : ConvexIn (arcs (univ : Set ℚ)) A) {p q : Circ ℚ}
    (hp : p ∈ A) (hq : q ∈ A) (hne : p ≠ q) : A = univ := by
  have key : ∀ a b : ℚ, a < b → b < a + 1 → cpt a ∈ A → cpt b ∈ A → cpt '' Icc a b ⊆ A := by
    intro a b hab hb ha' hb'
    obtain ⟨c, h1, h2⟩ := exists_between (show b - 1 < a by linarith)
    have hJ : Icc a b ⊆ Ioo c (c + 1) := fun x hx => ⟨h2.trans_le hx.1, by linarith [hx.2]⟩
    have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
    have hb'' : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
    have := hA (cpt '' Icc a b) ⟨c, trivial, _, hJ, Icc_nontriv hab, ordConnected_Icc, rfl⟩
      _ ⟨a, ha, rfl⟩ _ ⟨b, hb'', rfl⟩ ha' hb'
    rwa [arc_between (mem_univ c) hJ ordConnected_Icc ha hb'' hab] at this
  obtain ⟨a, rfl⟩ := cpt_surj p
  obtain ⟨b, hb, rfl⟩ := exists_param a hne.symm
  have h1 := key a b hb.1 hb.2 hp hq
  have h2 := key b (a + 1) hb.2 (by linarith [hb.1]) hq (by
    have := cpt_add a 1; simp only [Int.cast_one] at this; rwa [this])
  refine eq_univ_of_forall fun r => ?_
  by_cases hr : r = cpt a
  · exact hr ▸ hp
  obtain ⟨x, hx, rfl⟩ := exists_param a hr
  rcases le_total x b with h | h
  · exact h1 ⟨x, ⟨hx.1.le, h⟩, rfl⟩
  · exact h2 ⟨x, ⟨h, hx.2.le⟩, rfl⟩

open LinearStructures LinearStructures.Walls in
/-- So the rational circle has no wall with both strict sides nonempty. -/
theorem no_wall_on_circle {c : Cut (Circ ℚ)} (hc : ConvexWall (arcs (univ : Set ℚ)) c)
    (h1 : c.sideᶜ.Nonempty) (h2 : c.oppᶜ.Nonempty) : False := by
  have hsub : ∀ A : Set (Circ ℚ), ConvexIn (arcs (univ : Set ℚ)) A → Aᶜ.Nonempty →
      A.Subsingleton := fun A hA ⟨r, hr⟩ p hp q hq => by
    by_contra hne
    exact hr (circle_convex hA hp hq hne ▸ mem_univ r)
  have hs := hsub _ hc.side h1
  have ho := hsub _ hc.opp h2
  have inj : ∀ x y : ℚ, x ∈ Ioo (0 : ℚ) 1 → y ∈ Ioo (0 : ℚ) 1 → cpt x = cpt y → x = y :=
    fun x y hx hy e => cpt_injOn (0 : ℚ) (by simpa using hx) (by simpa using hy) e
  have a := c.cover (cpt (1 / 4))
  have b := c.cover (cpt (1 / 2))
  have d := c.cover (cpt (3 / 4))
  have n1 : cpt (1 / 4 : ℚ) ≠ cpt (1 / 2) := fun h => by
    have := inj _ _ (by norm_num) (by norm_num) h; norm_num at this
  have n2 : cpt (1 / 4 : ℚ) ≠ cpt (3 / 4) := fun h => by
    have := inj _ _ (by norm_num) (by norm_num) h; norm_num at this
  have n3 : cpt (1 / 2 : ℚ) ≠ cpt (3 / 4) := fun h => by
    have := inj _ _ (by norm_num) (by norm_num) h; norm_num at this
  rcases a with a | a <;> rcases b with b | b <;> rcases d with d | d <;>
    first
    | exact n1 (hs a b) | exact n2 (hs a d) | exact n3 (hs b d)
    | exact n1 (ho a b) | exact n2 (ho a d) | exact n3 (ho b d)

end LinearStructures.Guarded
