import MetricBalls.Basic

/-!
# The completion (Sections 5 to 9 of `metric.tex`)

The distance between locating families, the completion as a metric space, completeness without
sequences and its comparison with Cauchy completeness, extension of Lipschitz maps, uniqueness
of the completion, the contraction mapping theorem, covering, and oracles.
-/

namespace MetricBalls

open Set Ball Filter Topology

variable {E : Type*} [MetricSpace E]

namespace LocatingFamily

/-- Lemma 5.1: every gap is at most every span. -/
theorem gap_le_span {x y : LocatingFamily E} {A A' B B' : Ball E} (hA : A ∈ x) (hA' : A' ∈ x)
    (hB : B ∈ y) (hB' : B' ∈ y) : gap A B ≤ span A' B' := by
  have h1 := x.meeting A hA A' hA'
  have h2 := y.meeting B' hB' B hB
  unfold Meets at h1 h2
  unfold gap span
  have t1 := dist_triangle A.1 A'.1 B.1
  have t2 := dist_triangle A'.1 B'.1 B.1
  linarith

/-- The set of spans of an `x`-ball and a `y`-ball. -/
def spans (x y : LocatingFamily E) : Set ℝ := {s | ∃ A ∈ x, ∃ B ∈ y, s = span A B}

/-- The distance `d̄(x, y)`: the infimum of the spans. -/
noncomputable def cd (x y : LocatingFamily E) : ℝ := sInf (spans x y)

theorem spans_nonempty (x y : LocatingFamily E) : (spans x y).Nonempty := by
  obtain ⟨A, hA⟩ := x.nonempty
  obtain ⟨B, hB⟩ := y.nonempty
  exact ⟨_, A, hA, B, hB, rfl⟩

theorem span_nonneg {x y : LocatingFamily E} {A B : Ball E} (hA : A ∈ x) (hB : B ∈ y) :
    0 ≤ span A B := by
  have := x.nonneg A hA
  have := y.nonneg B hB
  have := dist_nonneg (x := A.1) (y := B.1)
  unfold span; linarith

theorem spans_bddBelow (x y : LocatingFamily E) : BddBelow (spans x y) :=
  ⟨0, by rintro _ ⟨A, hA, B, hB, rfl⟩; exact span_nonneg hA hB⟩

theorem cd_le_span {x y : LocatingFamily E} {A B : Ball E} (hA : A ∈ x) (hB : B ∈ y) :
    cd x y ≤ span A B := csInf_le (spans_bddBelow x y) ⟨A, hA, B, hB, rfl⟩

theorem le_cd {x y : LocatingFamily E} {l : ℝ} (h : ∀ A ∈ x, ∀ B ∈ y, l ≤ span A B) :
    l ≤ cd x y :=
  le_csInf (spans_nonempty x y) (by rintro _ ⟨A, hA, B, hB, rfl⟩; exact h A hA B hB)

/-- Lemma 5.1: `gap ≤ d̄(x, y)`. -/
theorem gap_le_cd {x y : LocatingFamily E} {A B : Ball E} (hA : A ∈ x) (hB : B ∈ y) :
    gap A B ≤ cd x y := le_cd fun _ hA' _ hB' => gap_le_span hA hA' hB hB'

theorem cd_nonneg (x y : LocatingFamily E) : 0 ≤ cd x y :=
  le_cd fun _ hA _ hB => span_nonneg hA hB

theorem exists_span_lt (x y : LocatingFamily E) {ε : ℝ} (hε : 0 < ε) :
    ∃ A ∈ x, ∃ B ∈ y, span A B < cd x y + ε := by
  obtain ⟨_, ⟨A, hA, B, hB, rfl⟩, hlt⟩ :=
    exists_lt_of_csInf_lt (spans_nonempty x y) (lt_add_of_pos_right (cd x y) hε)
  exact ⟨A, hA, B, hB, hlt⟩

/-- Lemma 5.1: `d̄(x, y)` is also the supremum of the gaps. -/
theorem isLUB_gap (x y : LocatingFamily E) :
    IsLUB {g | ∃ A ∈ x, ∃ B ∈ y, g = gap A B} (cd x y) := by
  constructor
  · rintro _ ⟨A, hA, B, hB, rfl⟩
    exact gap_le_cd hA hB
  · intro u hu
    apply le_of_forall_pos_lt_add
    intro ε hε
    obtain ⟨A, hA, hAr⟩ := x.fine (ε / 4) (by linarith)
    obtain ⟨B, hB, hBr⟩ := y.fine (ε / 4) (by linarith)
    have h1 := cd_le_span hA hB
    have h2 := hu ⟨A, hA, B, hB, rfl⟩
    unfold span at h1
    unfold gap at h2
    linarith

theorem cd_self (x : LocatingFamily E) : cd x x = 0 := by
  apply le_antisymm _ (cd_nonneg x x)
  apply le_of_forall_pos_lt_add
  intro ε hε
  obtain ⟨A, hA, hAr⟩ := x.fine (ε / 2) (by linarith)
  have := cd_le_span hA hA
  unfold span at this
  simp only [dist_self] at this
  linarith

theorem cd_comm (x y : LocatingFamily E) : cd x y = cd y x := by
  apply le_antisymm
  · exact le_cd fun B hB A hA => by rw [span_comm]; exact cd_le_span hA hB
  · exact le_cd fun A hA B hB => by rw [span_comm]; exact cd_le_span hB hA

theorem cd_triangle (x y z : LocatingFamily E) : cd x z ≤ cd x y + cd y z := by
  have key : ∀ A ∈ x, ∀ B ∈ y, ∀ B' ∈ y, ∀ C ∈ z, cd x z ≤ span A B + span B' C := by
    intro A hA B hB B' hB' C hC
    have h := cd_le_span hA hC
    have hm := y.meeting B hB B' hB'
    have t1 := dist_triangle A.1 B.1 C.1
    have t2 := dist_triangle B.1 B'.1 C.1
    have := y.nonneg B hB
    have := y.nonneg B' hB'
    unfold span at *
    unfold Meets at hm
    linarith
  have h1 : ∀ B' ∈ y, ∀ C ∈ z, cd x z - span B' C ≤ cd x y := by
    intro B' hB' C hC
    apply le_cd
    intro A hA B hB
    have := key A hA B hB B' hB' C hC
    linarith
  have h2 : cd x z - cd x y ≤ cd y z := by
    apply le_cd
    intro B' hB' C hC
    have := h1 B' hB' C hC
    linarith
  linarith

theorem eq_of_cd_eq_zero {x y : LocatingFamily E} (h : cd x y = 0) : x = y := by
  rw [eq_iff_meets]
  intro A hA B hB
  have := gap_le_cd hA hB
  unfold gap at this
  unfold Meets
  linarith

/-- Theorem 2: the locating families form a metric space. -/
noncomputable instance : MetricSpace (LocatingFamily E) where
  dist := cd
  dist_self := cd_self
  dist_comm := cd_comm
  dist_triangle := cd_triangle
  eq_of_dist_eq_zero := eq_of_cd_eq_zero

theorem dist_def (x y : LocatingFamily E) : dist x y = cd x y := rfl

theorem dist_le_span {x y : LocatingFamily E} {A B : Ball E} (hA : A ∈ x) (hB : B ∈ y) :
    dist x y ≤ span A B := cd_le_span hA hB

theorem gap_le_dist {x y : LocatingFamily E} {A B : Ball E} (hA : A ∈ x) (hB : B ∈ y) :
    gap A B ≤ dist x y := gap_le_cd hA hB

theorem point_zero_mem (p : E) : (p, (0 : ℝ)) ∈ point p := by simp [Has]

/-- Theorem 2: `p ↦ p̂` preserves distance. -/
theorem dist_point (p q : E) : dist (point p) (point q) = dist p q := by
  apply le_antisymm
  · have := dist_le_span (point_zero_mem p) (point_zero_mem q)
    simpa [span] using this
  · have := gap_le_dist (point_zero_mem p) (point_zero_mem q)
    simpa [gap] using this

theorem isometry_point : Isometry (point : E → LocatingFamily E) :=
  Isometry.of_dist_eq dist_point

theorem exists_dist_point_lt (x : LocatingFamily E) {ε : ℝ} (hε : 0 < ε) :
    ∃ p, dist x (point p) < ε := by
  obtain ⟨A, hA, hAr⟩ := x.fine ε hε
  refine ⟨A.1, lt_of_le_of_lt ?_ hAr⟩
  have := dist_le_span hA (point_zero_mem A.1)
  simpa [span] using this

/-- Theorem 2: the image of `E` is dense. -/
theorem denseRange_point : DenseRange (point : E → LocatingFamily E) :=
  Metric.denseRange_iff.2 fun x _ hε => x.exists_dist_point_lt hε

/-- Theorem 3: `d̄(x, ĉ) = ρ_x(c)`. -/
theorem dist_point_eq_rad (x : LocatingFamily E) (c : E) : dist x (point c) = x.rad c := by
  apply le_antisymm
  · have := dist_le_span (x.rad_mem c) (point_zero_mem c)
    simpa [span] using this
  · by_contra hlt
    push Not at hlt
    have hnot : (c, dist x (point c)) ∉ x := fun h => absurd (mem_iff_rad.1 h) (not_le.2 hlt)
    obtain ⟨B, hB, hsep⟩ := exists_separated hnot
    have := gap_le_dist hB (point_zero_mem c)
    unfold Separated at hsep
    unfold gap at this
    simp only [sub_zero] at this hsep
    rw [dist_comm] at this
    linarith

/-- Theorem 3: `c[r]` is an `x`-ball iff `d̄(ĉ, x) ≤ r`. -/
theorem mem_iff_dist {x : LocatingFamily E} {c : E} {r : ℝ} :
    (c, r) ∈ x ↔ dist (point c) x ≤ r := by
  rw [mem_iff_rad, dist_comm, dist_point_eq_rad]

/-- After Theorem 3: `d̄(x, y)` is the infimum of `ρ_x(c) + ρ_y(c)`. -/
theorem isGLB_rad_add (x y : LocatingFamily E) :
    IsGLB (range fun c => x.rad c + y.rad c) (dist x y) := by
  constructor
  · rintro _ ⟨c, rfl⟩
    have := dist_triangle x (point c) y
    rw [dist_point_eq_rad, dist_comm (point c) y, dist_point_eq_rad] at this
    exact this
  · intro l hl
    apply le_of_forall_pos_lt_add
    intro ε hε
    obtain ⟨c, hc⟩ := x.exists_rad_lt (ε := ε / 2) (by linarith)
    have h1 := hl ⟨c, rfl⟩
    have h2 := dist_triangle y x (point c)
    rw [dist_point_eq_rad, dist_point_eq_rad, dist_comm y x] at h2
    simp only at h1
    linarith

/-- After Theorem 3: `d̄(x, y)` is the supremum of `|ρ_x(c) - ρ_y(c)|`. -/
theorem isLUB_abs_rad_sub (x y : LocatingFamily E) :
    IsLUB (range fun c => |x.rad c - y.rad c|) (dist x y) := by
  constructor
  · rintro _ ⟨c, rfl⟩
    have := abs_dist_sub_le x y (point c)
    rwa [dist_point_eq_rad, dist_point_eq_rad] at this
  · intro u hu
    apply le_of_forall_pos_lt_add
    intro ε hε
    obtain ⟨c, hc⟩ := x.exists_rad_lt (ε := ε / 2) (by linarith)
    have h1 := hu ⟨c, rfl⟩
    have h2 := dist_triangle x (point c) y
    rw [dist_point_eq_rad, dist_comm (point c) y, dist_point_eq_rad] at h2
    have h3 := neg_abs_le (x.rad c - y.rad c)
    simp only at h1
    linarith

end LocatingFamily

open LocatingFamily

/-! ### Completeness (Section 6) -/

/-- A metric space is complete, in the sense of the paper, if every locating family is
rooted. -/
def Complete (M : Type*) [MetricSpace M] : Prop := ∀ x : LocatingFamily M, x.Rooted

/-- Proposition 6.1: complete iff every fine family has a common point. -/
theorem complete_iff_fine {M : Type*} [MetricSpace M] :
    Complete M ↔ ∀ F : FineFamily M, ∃ p, ∀ A ∈ F.balls, A.Has p := by
  constructor
  · intro h F
    obtain ⟨p, hp⟩ := h F.gen
    exact ⟨p, FineFamily.gen_eq_point_iff.1 (rootedAt_iff_eq.1 hp)⟩
  · intro h x
    obtain ⟨p, hp⟩ := h x.toFine
    exact ⟨p, rootedAt_iff_forall.2 hp⟩

/-- Proposition 6.1: the common point of a fine family is unique. -/
theorem FineFamily.common_unique (F : FineFamily E) {p q : E} (hp : ∀ A ∈ F.balls, A.Has p)
    (hq : ∀ A ∈ F.balls, A.Has q) : p = q := by
  have h1 := FineFamily.gen_eq_point_iff.2 hp
  have h2 := FineFamily.gen_eq_point_iff.2 hq
  exact point_injective (h1.symm.trans h2)

/-- Theorem 4 (Completeness): the space of locating families is complete. -/
theorem complete_locatingFamily (E : Type*) [MetricSpace E] : Complete (LocatingFamily E) := by
  intro X
  -- a small `X`-ball centered at a rooted family, of radius below `4 s`
  have small : ∀ s > 0, ∃ c : E, ∃ t, 0 ≤ t ∧ t < 2 * s ∧ ((point c, t) : Ball _) ∈ X := by
    intro s hs
    obtain ⟨⟨x, t⟩, hxt, ht⟩ := X.fine s hs
    obtain ⟨c, hc⟩ := x.exists_dist_point_lt hs
    refine ⟨c, t + s, ?_, ?_, ?_⟩
    · have := X.nonneg _ hxt; simp only at this; linarith
    · simp only at ht; linarith
    · apply X.consistency _ _ hxt
      unfold Encloses
      simp only
      rw [dist_comm]
      linarith
  let F : FineFamily E :=
    { balls := {A | ((point A.1, A.2) : Ball _) ∈ X}
      nonneg := fun A hA => X.nonneg _ hA
      meeting := fun A hA B hB => by
        have := X.meeting _ hA _ hB
        unfold Meets at *
        simpa [dist_point] using this
      fine := fun ε hε => by
        obtain ⟨c, t, _, ht, hct⟩ := small (ε / 2) (by linarith)
        exact ⟨(c, t), hct, by simp only; linarith⟩ }
  refine ⟨F.gen, ?_⟩
  apply X.closed
  intro r' hr'
  obtain ⟨c, t, ht0, ht, hct⟩ := small (r' / 4) (by linarith)
  have hz : (c, t) ∈ F.gen := F.subset_gen hct
  have hd := mem_iff_dist.1 hz
  apply X.consistency _ _ hct
  unfold Encloses
  simp only
  rw [dist_comm]
  linarith

/-- Theorem 5 (a): in a complete space every Cauchy sequence converges. -/
theorem Complete.cauchySeq_tendsto {M : Type*} [MetricSpace M] (hM : Complete M) {u : ℕ → M}
    (hu : CauchySeq u) : ∃ z, Tendsto u atTop (𝓝 z) := by
  let F : FineFamily M :=
    { balls := {A | ∃ n, A.1 = u n ∧ ∀ m ≥ n, dist (u n) (u m) ≤ A.2}
      nonneg := by
        rintro A ⟨n, _, h⟩
        simpa using h n le_rfl
      meeting := by
        have key : ∀ A B : Ball M, ∀ n m, n ≤ m → A.1 = u n → (∀ k ≥ n, dist (u n) (u k) ≤ A.2) →
            B.1 = u m → (∀ k ≥ m, dist (u m) (u k) ≤ B.2) → A.Meets B := by
          intro A B n m hnm hA hAr hB hBr
          unfold Meets
          rw [hA, hB]
          have h1 := hAr m hnm
          have h2 := hBr m le_rfl
          simp only [dist_self] at h2
          linarith
        rintro A ⟨n, hA, hAr⟩ B ⟨m, hB, hBr⟩
        rcases le_total n m with h | h
        · exact key A B n m h hA hAr hB hBr
        · exact (key B A m n h hB hBr hA hAr).symm
      fine := fun ε hε => by
        obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hu (ε / 2) (by linarith)
        refine ⟨(u N, ε / 2), ⟨N, rfl, fun m hm => ?_⟩, by simp only; linarith⟩
        rw [dist_comm]
        exact (hN m hm).le }
  obtain ⟨z, hz⟩ := complete_iff_fine.1 hM F
  refine ⟨z, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hu (ε / 4) (by linarith)
  refine ⟨N, fun n hn => ?_⟩
  have hmem : ((u n, ε / 2) : Ball M) ∈ F.balls := by
    refine ⟨n, rfl, fun m hm => ?_⟩
    have h1 := hN n hn
    have h2 := hN m (hn.trans hm)
    have := dist_triangle (u n) (u N) (u m)
    rw [dist_comm (u N) (u m)] at this
    simp only
    linarith
  have := hz _ hmem
  unfold Has at this
  simp only at this
  linarith

/-- Theorem 5 (b): if every Cauchy sequence converges, the space is complete. -/
theorem complete_of_cauchySeq_tendsto {M : Type*} [MetricSpace M]
    (h : ∀ u : ℕ → M, CauchySeq u → ∃ z, Tendsto u atTop (𝓝 z)) : Complete M := by
  intro x
  have hch : ∀ n : ℕ, ∃ A ∈ x, A.2 < 1 / ((n : ℝ) + 1) := fun n => x.fine _ (by positivity)
  choose A hA hAr using hch
  have hr0 : Tendsto (fun n => (A n).2) atTop (𝓝 0) :=
    squeeze_zero (fun n => x.nonneg _ (hA n)) (fun n => (hAr n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hdist : ∀ n m, dist (A n).1 (A m).1 ≤ (A n).2 + (A m).2 :=
    fun n m => x.meeting _ (hA n) _ (hA m)
  have hcauchy : CauchySeq fun n => (A n).1 := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := (hr0.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 2 by linarith))).exists_forall_of_atTop
    refine ⟨N, fun n hn => ?_⟩
    have := hdist n N
    have := hN n hn
    have := hN N le_rfl
    linarith
  obtain ⟨z, hz⟩ := h _ hcauchy
  have hnz : ∀ n, dist (A n).1 z ≤ (A n).2 := by
    intro n
    have hlim : Tendsto (fun m => dist (A n).1 (A m).1) atTop (𝓝 (dist (A n).1 z)) :=
      (tendsto_const_nhds.dist hz)
    have hlim2 : Tendsto (fun m => (A n).2 + (A m).2) atTop (𝓝 ((A n).2 + 0)) :=
      tendsto_const_nhds.add hr0
    have := le_of_tendsto_of_tendsto' hlim hlim2 (hdist n)
    simpa using this
  refine ⟨z, rootedAt_iff_forall.2 fun B hB => ?_⟩
  unfold Has
  have hlim : Tendsto (fun n => B.2 + (A n).2 + (A n).2) atTop (𝓝 (B.2 + 0 + 0)) :=
    (tendsto_const_nhds.add hr0).add hr0
  have hle : ∀ n, dist B.1 z ≤ B.2 + (A n).2 + (A n).2 := by
    intro n
    have h1 := x.meeting B hB _ (hA n)
    have h2 := hnz n
    have := dist_triangle B.1 (A n).1 z
    unfold Meets at h1
    linarith
  have := ge_of_tendsto' hlim hle
  simpa using this

/-- Theorem 5: completeness in the sense of the paper agrees with Mathlib's `CompleteSpace`. -/
theorem complete_iff_completeSpace {M : Type*} [MetricSpace M] : Complete M ↔ CompleteSpace M :=
  ⟨fun h => Metric.complete_of_cauchySeq_tendsto fun _ hu => h.cauchySeq_tendsto hu,
    fun _ => complete_of_cauchySeq_tendsto fun _ hu => cauchySeq_tendsto_of_complete hu⟩

instance : CompleteSpace (LocatingFamily E) :=
  complete_iff_completeSpace.1 (complete_locatingFamily E)

end MetricBalls
