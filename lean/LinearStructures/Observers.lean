import LinearStructures.Grids
import LinearStructures.Rulers
import LinearStructures.ConeExamples

/-!
# Clocks and rulers: examples (Sections 4 and 5 of `spacetime.tex`)

An observer at rest in flat space-time gives a chain of future cones, and the level of an event
is the time at which light has to leave the observer to reach it.  Two observers on a line
locate the events between them and no others.  In the plane the times of three observers are
coordinates near an event exactly when it is seen from three different directions, and all such
clocks together give the usual differentiable structure.  The file ends with rulers on one line
that disagree.
-/

namespace LinearStructures.Guarded

open Set Topology Filter
open Walls (Cut Witness)

/-! ### The chain of an observer at rest -/

section Observer

variable {E : Type*} [NormedAddCommGroup E] [ProperSpace E] {S : Set (ℝ × E)}

/-- The events not in the strict future of the observer at `a` at time `t`, for the times `t` at
which the observer's event is old. -/
def observer (_ : Dense S) (a : E) (ha : Dense {t : ℝ | (t, a) ∈ S}) : Chain ((flat E).sp S) where
  D := {t | (t, a) ∈ S}
  dense := ha
  C t := (flat E).cut S (.futc (t, a))
  guard s hs t ht h := (Causal.G.ff' (𝒞 := flat E) (show (flat E).ll (s, a) (t, a) by
    simpa [flat] using h)).prec hs ht

variable (hS : Dense S) (a : E) (ha : Dense {t : ℝ | (t, a) ∈ S})

theorem observer_spans : (observer hS a ha).Spans := by
  rintro K ⟨-, ⟨p, _, q, _, _, h⟩, -⟩
  obtain ⟨s, hs, h1⟩ := ha.exists_lt (p.1 - ‖p.2 - a‖)
  obtain ⟨t, ht, h2⟩ := ha.exists_gt q.1
  refine ⟨s, hs, t, ht, fun z hz => ?_, fun z hz => ?_⟩
  · intro h3
    have h3 : ‖z.1.2 - a‖ < z.1.1 - t := h3
    have h4 : ‖q.2 - z.1.2‖ ≤ q.1 - z.1.1 := (h z hz).2
    have := norm_nonneg (z.1.2 - a); have := norm_nonneg (q.2 - z.1.2)
    linarith
  · refine (flat E).trans _ p _ ?_ (h z hz).1
    change ‖p.2 - a‖ ≤ p.1 - s
    linarith

/-- The level of the event `(τ, z)` is `τ - ‖z - a‖`, the time at which light leaves the observer
at `a` to reach it. -/
theorem observer_level (u : ℝ × E) :
    (observer hS a ha).level ⟨(flat E).F S u, Causal.F_loc hS u⟩ = u.1 - ‖u.2 - a‖ := by
  have h := observer_spans hS a ha
  apply le_antisymm
  · refine le_of_forall_gt_imp_ge_of_dense fun t ht => ?_
    obtain ⟨s, hs, h1, h2⟩ := (observer hS a ha).exists_label ht
    refine (h.level_le hs (U_subset_V ((Causal.F_mem_U hS (l := .futc (s, a)) hs).2 ?_))).trans h2.le
    change ¬ (‖u.2 - a‖ ≤ u.1 - s)
    linarith
  · refine le_of_forall_lt_imp_le_of_dense fun t ht => ?_
    obtain ⟨s, hs, h1, h2⟩ := (observer hS a ha).exists_label ht
    refine h1.le.trans (h.le_level hs ?_)
    have h3 : u ∈ (flat E).op (.fut (s, a)) := by
      rw [Causal.op_fut]
      change ‖u.2 - a‖ < u.1 - s
      linarith
    exact U_subset_V ((Causal.F_mem_U hS (l := .fut (s, a)) hs).2 h3)

end Observer

/-! ### Two observers on a line -/

/-- Between the observers at `-1` and `1` the two times determine the event. -/
theorem two_observers {τ τ' z z' : ℝ} (hz : |z| ≤ 1) (hz' : |z'| ≤ 1)
    (h1 : τ - |z - -1| = τ' - |z' - -1|) (h2 : τ - |z - 1| = τ' - |z' - 1|) : τ = τ' ∧ z = z' := by
  rw [abs_le] at hz hz'
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at h1
  rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at h2
  constructor <;> linarith

/-- Beyond the observer at `1` the second time always exceeds the first by 2. -/
theorem two_observers_outside {τ z : ℝ} (hz : 1 ≤ z) :
    τ - |z - 1| = τ - |z - -1| + 2 := by
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; ring

end LinearStructures.Guarded

namespace LinearStructures.Rulers

open Set Topology Filter
open scoped RealInnerProductSpace

/-! ### Three observers in the plane -/

/-- The plane of space. -/
abbrev Pl := EuclideanSpace ℝ (Fin 2)

/-- Three different unit vectors do not lie on a line. -/
theorem unit_vectors {u : Fin 3 → Pl} (hu : ∀ i, ‖u i‖ = 1) (hne : Function.Injective u) {v : Pl}
    {τ : ℝ} (h : ∀ i, τ = ⟪u i, v⟫) : v = 0 ∧ τ = 0 := by
  have key : v = 0 := by
    by_contra hv
    have hq : ∀ i, u i 0 ^ 2 + u i 1 ^ 2 = 1 := fun i => by
      have := EuclideanSpace.real_norm_sq_eq (u i)
      rw [hu, Fin.sum_univ_two] at this; linarith
    have hl : ∀ i, u i 0 * v 0 + u i 1 * v 1 = τ := fun i => by
      rw [h i, PiLp.inner_apply, Fin.sum_univ_two]; simp; ring
    have hv' : 0 < v 0 ^ 2 + v 1 ^ 2 := by
      have := EuclideanSpace.real_norm_sq_eq v
      rw [Fin.sum_univ_two] at this
      rw [← this]; exact pow_pos (norm_pos_iff.2 hv) 2
    -- the position along the line satisfies a quadratic equation, so takes two values
    let c : Fin 3 → ℝ := fun i => u i 1 * v 0 - u i 0 * v 1
    have hc : ∀ i, c i ^ 2 = v 0 ^ 2 + v 1 ^ 2 - τ ^ 2 := fun i => by
      rw [← hl i]; linear_combination (v 0 ^ 2 + v 1 ^ 2) * hq i
    have hinj : ∀ i j, c i = c j → i = j := fun i j hij => hne (by
      have h0 := (hl i).trans (hl j).symm
      have hij : u i 1 * v 0 - u i 0 * v 1 = u j 1 * v 0 - u j 0 * v 1 := hij
      have e0 : (u i 0 - u j 0) * (v 0 ^ 2 + v 1 ^ 2) = 0 := by
        linear_combination v 0 * h0 - v 1 * hij
      have e1 : (u i 1 - u j 1) * (v 0 ^ 2 + v 1 ^ 2) = 0 := by
        linear_combination v 1 * h0 + v 0 * hij
      ext k; fin_cases k
      · exact sub_eq_zero.1 ((mul_eq_zero.1 e0).resolve_right hv'.ne')
      · exact sub_eq_zero.1 ((mul_eq_zero.1 e1).resolve_right hv'.ne'))
    have h01 := sq_eq_sq_iff_eq_or_eq_neg.1 ((hc 0).trans (hc 1).symm)
    have h02 := sq_eq_sq_iff_eq_or_eq_neg.1 ((hc 0).trans (hc 2).symm)
    rcases h01 with h01 | h01
    · exact absurd (hinj _ _ h01) (by decide)
    rcases h02 with h02 | h02
    · exact absurd (hinj _ _ h02) (by decide)
    exact absurd (hinj 1 2 (by linarith)) (by decide)
  exact ⟨key, by rw [h 0, key, inner_zero_right]⟩

/-- The time at which light leaves the observer at `a` to reach an event. -/
noncomputable def clock (a : Pl) (u : ℝ × Pl) : ℝ := u.1 - ‖u.2 - a‖

/-- The direction in which light from `a` passes `z`. -/
noncomputable def dir (a z : Pl) : Pl := ‖z - a‖⁻¹ • (z - a)

theorem norm_dir {a z : Pl} (h : z ≠ a) : ‖dir a z‖ = 1 := by
  rw [dir, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (sub_ne_zero.2 h))]

/-- The derivative of a clock reading. -/
noncomputable def dclock (a z : Pl) : ℝ × Pl →L[ℝ] ℝ :=
  .fst ℝ ℝ Pl - (innerSL ℝ (dir a z)).comp (.snd ℝ ℝ Pl)

theorem dclock_apply (a z : Pl) (w : ℝ × Pl) : dclock a z w = w.1 - ⟪dir a z, w.2⟫ := rfl

theorem contDiffAt_clock {a : Pl} {u : ℝ × Pl} (h : u.2 ≠ a) : ContDiffAt ℝ 1 (clock a) u :=
  contDiffAt_fst.sub ((contDiffAt_snd.sub contDiffAt_const).norm ℝ (sub_ne_zero.2 h))

theorem hasFDerivAt_clock {a : Pl} {u : ℝ × Pl} (h : u.2 ≠ a) :
    HasFDerivAt (clock a) (dclock a u.2) u := by
  have h1 : HasFDerivAt (fun z : Pl => ‖z - a‖) (innerSL ℝ (dir a u.2)) u.2 := by
    have hn : ‖u.2 - a‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 h)
    have h2 := ((hasFDerivAt_id u.2).sub_const a).norm_sq.sqrt (by
      simpa using pow_ne_zero 2 hn)
    simp only [Real.sqrt_sq (norm_nonneg _), id] at h2
    refine h2.congr_fderiv ?_
    ext v
    simp [dir]
    field_simp
  exact hasFDerivAt_fst.sub (h1.comp u hasFDerivAt_snd)

/-- Three clocks have independent derivatives at an event exactly when it sees them in three
different directions. -/
theorem dclock_injective_iff {a : Fin 3 → Pl} {z : Pl} (hz : ∀ i, z ≠ a i) :
    Function.Injective (ContinuousLinearMap.pi fun i => dclock (a i) z) ↔
      Function.Injective fun i => dir (a i) z := by
  constructor
  · intro h i j hij
    by_contra hne
    -- two equal rows leave a nonzero kernel
    have hr : Module.finrank ℝ (ℝ × Pl) = 3 := by simp
    let L := (ContinuousLinearMap.pi fun i => dclock (a i) z).toLinearMap
    have hs : Function.Surjective L :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 h
    obtain ⟨w, hw⟩ := hs (Pi.single i 1)
    have h1 : dclock (a i) z w = 1 := (congrFun hw i).trans (by simp)
    have h2 : dclock (a j) z w = 0 := (congrFun hw j).trans (by simp [Ne.symm hne])
    have hij : dir (a i) z = dir (a j) z := hij
    rw [dclock_apply, hij, ← dclock_apply, h2] at h1
    exact zero_ne_one h1
  · intro h
    refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    have := unit_vectors (fun i => norm_dir (hz i)) h (v := w.2) (τ := w.1) fun i => by
      have h1 : dclock (a i) z w = 0 := congrFun hw i
      rw [dclock_apply] at h1; linarith
    exact Prod.ext this.2 this.1

theorem clocks_deriv {a : Fin 3 → Pl} {w : ℝ × Pl} (h : ∀ i, w.2 ≠ a i)
    (hd : Function.Injective fun i => dir (a i) w.2) :
    ∃ L : (ℝ × Pl) ≃L[ℝ] (Fin 3 → ℝ),
      HasFDerivAt (fun w i => clock (a i) w) (L : (ℝ × Pl) →L[ℝ] (Fin 3 → ℝ)) w := by
  have h1 := (dclock_injective_iff h).2 hd
  have hr : Module.finrank ℝ (ℝ × Pl) = Module.finrank ℝ (Fin 3 → ℝ) := by simp
  let L := LinearEquiv.ofInjectiveOfFinrankEq
    (ContinuousLinearMap.pi fun i => dclock (a i) w.2).toLinearMap h1 hr
  have hL : (L.toContinuousLinearEquiv : (ℝ × Pl) →L[ℝ] (Fin 3 → ℝ)) =
      ContinuousLinearMap.pi fun i => dclock (a i) w.2 := ContinuousLinearMap.ext fun _ => rfl
  exact ⟨L.toContinuousLinearEquiv, hL ▸ hasFDerivAt_pi.2 fun i => hasFDerivAt_clock (h i)⟩

/-- Observers at rest at the places in `Q`, each with a clock that is read off the observer's own
path. -/
noncomputable def clocks (Q : Set Pl) : Ruled (ℝ × Pl) Q where
  dom a := {u | u.2 ≠ a}
  f a := clock a
  isOpen a := isOpen_ne_fun continuous_snd continuous_const
  cont a := by unfold clock; fun_prop

theorem continuousOn_dir (a : Pl) : ContinuousOn (dir a) {z | z ≠ a} := by
  have h1 : Continuous fun z : Pl => z - a := continuous_id.sub continuous_const
  have h2 : ContinuousOn (fun z : Pl => ‖z - a‖⁻¹) {z | z ≠ a} :=
    h1.norm.continuousOn.inv₀ fun z hz => norm_ne_zero_iff.2 (sub_ne_zero.2 hz)
  exact h2.smul h1.continuousOn

theorem isOpen_injective : IsOpen {v : Fin 3 → Pl | Function.Injective v} := by
  have : {v : Fin 3 → Pl | Function.Injective v} = ⋂ i, ⋂ j, {v | i = j ∨ v i ≠ v j} := by
    ext v
    simp only [mem_iInter, mem_ofPred_eq, Function.Injective]
    exact forall₂_congr fun i j => ⟨fun h => or_iff_not_imp_right.2 fun h' => h (not_not.1 h'),
      fun h e => h.resolve_right (not_not.2 e)⟩
  rw [this]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
  by_cases h : i = j
  · simp [h]
  · simpa [h] using isOpen_ne_fun (continuous_apply i) (continuous_apply j)

/-- The events that three observers see in three different directions form an open set. -/
theorem isOpen_seen (a : Fin 3 → Pl) : IsOpen {w : ℝ × Pl | (∀ i, w.2 ≠ a i) ∧
    Function.Injective fun i => dir (a i) w.2} := by
  have hU1 : IsOpen {w : ℝ × Pl | ∀ i, w.2 ≠ a i} := by
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => (clocks univ).isOpen ⟨a i, trivial⟩
  have : ContinuousOn (fun w : ℝ × Pl => fun i => dir (a i) w.2) {w | ∀ i, w.2 ≠ a i} := by
    exact continuousOn_pi.2 fun i => (continuousOn_dir (a i)).comp continuousOn_snd fun w hw => hw i
  exact this.isOpen_inter_preimage hU1 isOpen_injective

/-- Near an event that is seen from three different directions, three clocks form a smooth
grid. -/
theorem clocks_grid {A : Set (ℝ × Pl)} (hA : Dense A) {Q : Set Pl} {a : Fin 3 → Pl}
    (haQ : ∀ i, a i ∈ Q) {u : ℝ × Pl} (hu : ∀ i, u.2 ≠ a i) (hd : Function.Injective fun i => dir (a i) u.2) :
    ∃ e : OpenPartialHomeomorph (ℝ × Pl) (Fin 3 → ℝ), (clocks Q).SmoothGrid A e ∧ u ∈ e.source ∧
      ∀ w i, e w i = clock (a i) w := by
  let g : ℝ × Pl → Fin 3 → ℝ := fun w i => clock (a i) w
  let U : Set (ℝ × Pl) :=
    {w | (∀ i, w.2 ≠ a i) ∧ Function.Injective fun i => dir (a i) w.2}
  have hU : IsOpen U := isOpen_seen a
  have hder : ∀ w ∈ U, ∃ L : (ℝ × Pl) ≃L[ℝ] (Fin 3 → ℝ),
      HasFDerivAt g (L : (ℝ × Pl) →L[ℝ] (Fin 3 → ℝ)) w := fun w hw =>
    clocks_deriv hw.1 hw.2
  have hC : ∀ w ∈ U, ContDiffAt ℝ 1 g w := fun w hw =>
    contDiffAt_pi.2 fun i => contDiffAt_clock (hw.1 i)
  have huU : u ∈ U := ⟨hu, hd⟩
  obtain ⟨L, hL⟩ := hder u huU
  let e₀ := (hC u huU).toOpenPartialHomeomorph g hL one_ne_zero
  let e := e₀.restrOpen U hU
  have he : ∀ w, e w = g w := fun w => rfl
  have hes : e.source ⊆ U := fun w hw => hw.2
  refine ⟨e, ⟨fun i => ⟨⟨a i, haQ i⟩, fun w hw => (hes hw).1 i, fun w _ => rfl⟩, fun b => ?_⟩,
    ⟨(hC u huU).mem_toOpenPartialHomeomorph_source hL one_ne_zero, huU⟩, fun w i => rfl⟩
  refine (passes_iff hA e (e.open_source.inter ((clocks Q).isOpen b)) inter_subset_left
    (((clocks Q).cont b).mono inter_subset_right)).2 ?_
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨L', hL'⟩ := hder w (hes hw.1)
  have h1 : ContDiffAt ℝ 1 e.symm (e w) :=
    e.contDiffAt_symm (e.map_source hw.1) (f₀' := L') (by rw [e.left_inv hw.1]; exact hL')
      (by rw [e.left_inv hw.1]; exact hC w (hes hw.1))
  have h2 : ContDiffAt ℝ 1 (clock b) (e.symm (e w)) := by
    rw [e.left_inv hw.1]; exact contDiffAt_clock hw.2
  exact (h2.comp _ h1).contDiffWithinAt

/-- Every event is seen from three different directions by some observers. -/
theorem exists_three (z : Pl) : ∃ a : Fin 3 → Pl, (∀ i, z ≠ a i) ∧
    Function.Injective fun i => dir (a i) z := by
  let v : Fin 3 → Pl := ![!₂[1, 0], !₂[-1, 0], !₂[0, 1]]
  have hv : ∀ i, ‖v i‖ = 1 := by
    intro i; rw [EuclideanSpace.norm_eq]; fin_cases i <;> simp [v]
  have hd : ∀ i, dir (z - v i) z = v i := fun i => by simp [dir, hv]
  refine ⟨fun i => z - v i, fun i h => ?_, fun i j h => ?_⟩
  · have : v i = 0 := by simpa using h.symm
    have h1 := hv i; rw [this, norm_zero] at h1; exact zero_ne_one h1
  · have h : dir (z - v i) z = dir (z - v j) z := h
    rw [hd, hd] at h
    have h0 := congrArg (fun p : Pl => p 0) h
    have h1 := congrArg (fun p : Pl => p 1) h
    fin_cases i <;> fin_cases j <;> simp [v] at h0 h1 ⊢ <;> norm_num at h0

/-- The three observers can be chosen in any dense set of places. -/
theorem exists_three_mem {Q : Set Pl} (hQ : Dense Q) (z : Pl) : ∃ a : Fin 3 → Pl,
    (∀ i, a i ∈ Q) ∧ (∀ i, z ≠ a i) ∧ Function.Injective fun i => dir (a i) z := by
  obtain ⟨b, h1, h2⟩ := exists_three z
  have hc : ContinuousOn (fun a : Fin 3 → Pl => fun i => dir (a i) z) {a | ∀ i, z ≠ a i} := by
    have h3 : ∀ a, dir a z = -dir z a := fun a => by
      rw [dir, dir, norm_sub_rev, ← smul_neg, neg_sub]
    simp_rw [h3]
    exact continuousOn_pi.2 fun i =>
      ((continuousOn_dir z).comp (continuous_apply i).continuousOn fun a ha => (ha i).symm).neg
  have hO : IsOpen {a : Fin 3 → Pl | ∀ i, z ≠ a i} := by
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_ne_fun continuous_const (continuous_apply i)
  have hd : Dense (univ.pi fun _ : Fin 3 => Q) := dense_pi _ fun _ _ => hQ
  obtain ⟨a, ⟨h4, h5⟩, h6⟩ := hd.inter_open_nonempty _
    (hc.isOpen_inter_preimage hO isOpen_injective) ⟨b, h1, h2⟩
  exact ⟨a, fun i => h6 i trivial, h4, h5⟩

/-- The clocks of observers at rest, at any dense set of places, satisfy the hypothesis of
`ruled_manifold`. -/
theorem clocks_manifold {A : Set (ℝ × Pl)} (hA : Dense A) {Q : Set Pl} (hQ : Dense Q)
    (u : ℝ × Pl) :
    ∃ e : OpenPartialHomeomorph (ℝ × Pl) (Fin 3 → ℝ), (clocks Q).SmoothGrid A e ∧ u ∈ e.source := by
  obtain ⟨a, h0, h1, h2⟩ := exists_three_mem hQ u.2
  obtain ⟨e, h3, h4, _⟩ := clocks_grid hA h0 h1 h2
  exact ⟨e, h3, h4⟩

/-! ### Rulers on one line that disagree -/

theorem passes_line {A : Set ℝ} (hA : Dense A) {e f : ℝ → ℝ} (he : Continuous e)
    (hf : Continuous f) {x : ℝ} (h : Passes A e f x) {ε : ℝ} (hε : 0 < ε) :
    ∃ m δ : ℝ, 0 < δ ∧ ∀ p q, |p - x| < δ → |q - x| < δ →
      |f p - f q - m * (e p - e q)| ≤ ε * |e p - e q| := by
  obtain ⟨N, hN, L, h1⟩ := h.all hA isOpen_univ he.continuousOn hf.continuousOn trivial ε hε
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.1 hN
  refine ⟨L 1, δ, hδ, fun p q hp hq => ?_⟩
  have := h1 p (hb (by simpa [Real.dist_eq] using hp)) q (hb (by simpa [Real.dist_eq] using hq))
  have h2 : L (e p - e q) = L 1 * (e p - e q) := by
    have := L.map_smul (e p - e q) 1
    simp only [smul_eq_mul, mul_one] at this; rw [this]; ring
  simpa [h2, Real.norm_eq_abs] using this

/-- The cube passes against the ordinary ruler. -/
theorem cube_passes {A : Set ℝ} (hA : Dense A) (x : ℝ) :
    Passes A (fun x : ℝ => x) (fun x => x ^ 3) x := by
  have hc : Continuous fun x : ℝ => x ^ 3 := by fun_prop
  have hd : ContDiff ℝ 1 fun x : ℝ => x ^ 3 := by fun_prop
  exact (passes_iff hA (OpenPartialHomeomorph.refl ℝ) isOpen_univ (subset_univ _)
    hc.continuousOn).2 hd.contDiffOn x trivial

theorem cube_estimate {m δ : ℝ} (hδ : 0 < δ)
    (h : ∀ t, |t| < δ → |t - m * t ^ 3| ≤ |t| ^ 3) : False := by
  set M := |m| + 1 with hMd
  have hm := abs_nonneg m
  have hM : 0 < M := by linarith
  set t := min (δ / 2) (1 / (2 * M)) with htd
  have ht : 0 < t := lt_min (half_pos hδ) (by positivity)
  have ht1 : t ≤ 1 / (2 * M) := min_le_right _ _
  have ht2 : t < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have h5 : M * t ≤ 1 / 2 := by
    calc M * t ≤ M * (1 / (2 * M)) := mul_le_mul_of_nonneg_left ht1 hM.le
      _ = 1 / 2 := by field_simp
  have ht3 : t ≤ 1 / 2 := by
    have : 0 ≤ |m| * t := mul_nonneg hm ht.le
    have h6 : M * t = |m| * t + t := by rw [hMd]; ring
    linarith
  have h2 := h t (by rwa [abs_of_pos ht])
  have h3 := abs_add_le (t - m * t ^ 3) (m * t ^ 3)
  rw [sub_add_cancel, abs_mul, abs_of_pos ht, abs_of_pos (pow_pos ht 3)] at h3
  rw [abs_of_pos ht] at h2
  have h4 : t ≤ (M * t) * (t * t) := by
    have : (M * t) * (t * t) = |m| * t ^ 3 + t ^ 3 := by rw [hMd]; ring
    linarith
  have h6 : (M * t) * (t * t) ≤ 1 / 2 * (t * (1 / 2)) := by gcongr
  linarith

/-- The ordinary ruler does not pass against the cube at 0. -/
theorem not_passes_cube {A : Set ℝ} (hA : Dense A) :
    ¬ Passes A (fun x : ℝ => x ^ 3) (fun x => x) 0 := by
  intro h
  have hc : Continuous fun x : ℝ => x ^ 3 := by fun_prop
  obtain ⟨m, δ, hδ, h1⟩ := passes_line hA hc continuous_id h one_pos
  refine cube_estimate (m := m) hδ fun t ht => ?_
  have h2 := h1 t 0 (by rwa [sub_zero]) (by rwa [sub_zero, abs_zero])
  rwa [zero_pow three_ne_zero, id, id, sub_zero, sub_zero, one_mul, abs_pow] at h2

/-- A ruler that changes its unit at 0. -/
noncomputable def kink (x : ℝ) : ℝ := (3 * x + |x|) / 2

theorem kink_pos {x : ℝ} (h : 0 ≤ x) : kink x = 2 * x := by rw [kink, abs_of_nonneg h]; ring
theorem kink_neg {x : ℝ} (h : x ≤ 0) : kink x = x := by rw [kink, abs_of_nonpos h]; ring

/-- Neither of the two rulers passes against the other at 0. -/
theorem not_passes_kink {A : Set ℝ} (hA : Dense A) :
    ¬ Passes A (fun x : ℝ => x) kink 0 ∧ ¬ Passes A kink (fun x => x) 0 := by
  have hk : Continuous kink := by unfold kink; fun_prop
  constructor <;> intro h
  · obtain ⟨m, δ, hδ, h1⟩ := passes_line hA (by fun_prop) hk h (ε := 1 / 4) (by norm_num)
    have hd := half_pos hδ
    have h2 := h1 (δ / 2) 0 (by rw [sub_zero, abs_of_pos hd]; linarith) (by simpa using hδ)
    have h3 := h1 (-(δ / 2)) 0 (by rw [sub_zero, abs_neg, abs_of_pos hd]; linarith)
      (by simpa using hδ)
    rw [kink_pos hd.le, kink_pos le_rfl, sub_zero, abs_of_pos hd] at h2
    rw [kink_neg (by linarith), kink_pos le_rfl, sub_zero, abs_neg, abs_of_pos hd] at h3
    rw [abs_le] at h2 h3
    nlinarith
  · obtain ⟨m, δ, hδ, h1⟩ := passes_line hA hk (by fun_prop) h (ε := 1 / 8) (by norm_num)
    have hd := half_pos hδ
    have h2 := h1 (δ / 2) 0 (by rw [sub_zero, abs_of_pos hd]; linarith) (by simpa using hδ)
    have h3 := h1 (-(δ / 2)) 0 (by rw [sub_zero, abs_neg, abs_of_pos hd]; linarith)
      (by simpa using hδ)
    rw [kink_pos hd.le, kink_pos le_rfl, mul_zero, sub_zero, sub_zero, abs_of_pos (a := 2 * (δ / 2))
      (by linarith)] at h2
    rw [kink_neg (by linarith), kink_pos le_rfl, mul_zero, sub_zero, abs_neg, abs_of_pos hd] at h3
    rw [abs_le] at h2 h3
    nlinarith

end LinearStructures.Rulers
