import LinearStructures.WallCompact

/-!
# Affine walls (Section 9, Theorem 7)

`S` is a set of points of `ι → ℝ` containing all rational points outside a bounded set, with
`ι` having at least two elements.  The walls are the traces of the rational affine hyperplanes,
the boxes the nonempty bounded traces of rational polyhedra.  The locating families are exactly
the families `F u` of boxes accumulating at `u`, one for each `u` in the closure of `S`.
-/

namespace LinearStructures.Walls

open Set Topology

variable {ι : Type*} [Fintype ι]

/-- A rational linear form. -/
def lin (a : ι → ℚ) (z : ι → ℝ) : ℝ := ∑ i, (a i : ℝ) * z i

/-- A rational point as a real point. -/
def rat (q : ι → ℚ) : ι → ℝ := fun i => (q i : ℝ)

theorem lin_rat (a q : ι → ℚ) : lin a (rat q) = ((∑ i, a i * q i : ℚ) : ℝ) := by
  simp [lin, rat]

theorem lin_add (a : ι → ℚ) (z w : ι → ℝ) : lin a (z + w) = lin a z + lin a w := by
  simp [lin, mul_add, Finset.sum_add_distrib]

theorem lin_smul (a : ι → ℚ) (c : ℝ) (z : ι → ℝ) : lin a (c • z) = c * lin a z := by
  simp only [lin, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem lin_neg_left (a : ι → ℚ) (z : ι → ℝ) : lin (-a) z = -lin a z := by
  simp [lin, Finset.sum_neg_distrib]

theorem lin_sub (a : ι → ℚ) (z w : ι → ℝ) : lin a (z - w) = lin a z - lin a w := by
  simp [lin, mul_sub, Finset.sum_sub_distrib]

theorem continuous_lin (a : ι → ℚ) : Continuous (lin a) := by unfold lin; fun_prop

/-- The sum of the absolute values of the coefficients. -/
def wsum (a : ι → ℚ) : ℝ := ∑ i, |(a i : ℝ)|

theorem wsum_nonneg (a : ι → ℚ) : 0 ≤ wsum a := Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem abs_lin_le (a : ι → ℚ) (z : ι → ℝ) : |lin a z| ≤ wsum a * ‖z‖ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [wsum, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (norm_le_pi_norm z i) (abs_nonneg _)

/-- Rational points are dense. -/
theorem exists_rat_near (z : ι → ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ q : ι → ℚ, ‖rat q - z‖ < ε := by
  choose q hq using fun i => exists_rat_btwn (show z i < z i + ε by linarith)
  refine ⟨q, (pi_norm_lt_iff hε).2 fun i => ?_⟩
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_lt]
  have := hq i
  simp only [rat]
  constructor <;> linarith [this.1, this.2]

variable (S : Set (ι → ℝ))

/-- The trace on `S` of the wall `a · z = s`, with the side `a · z ≤ s` first. -/
def hcut (a : ι → ℚ) (s : ℚ) : Cut S :=
  ⟨{p | lin a p.1 ≤ s}, {p | (s : ℝ) ≤ lin a p.1}, fun p => le_total (lin a p.1) s⟩

theorem hcut_flip (a : ι → ℚ) (s : ℚ) : (hcut S a s).flip = hcut S (-a) (-s) := by
  refine Cut.ext' ?_ ?_ <;> ext p <;>
    simp [hcut, Cut.flip, lin_neg_left]

/-- The rational affine walls on `S`. -/
def affSpace : Space S where
  W := {c | ∃ a : ι → ℚ, a ≠ 0 ∧ ∃ s, c = hcut S a s}
  flip := by
    rintro _ ⟨a, ha, s, rfl⟩
    exact ⟨-a, neg_ne_zero.2 ha, -s, hcut_flip S a s⟩
  Bdd := fun K => Bornology.IsBounded (Subtype.val '' K)
  mono := fun _ _ h hb => hb.subset (image_mono h)

/-- `S` contains every rational point outside a bounded set. -/
def Tails : Prop := ∃ R : ℝ, ∀ q : ι → ℚ, R < ‖rat q‖ → rat q ∈ S

variable {S}

theorem hcut_mem {a : ι → ℚ} (ha : a ≠ 0) (s : ℚ) : hcut S a s ∈ (affSpace S).W :=
  ⟨a, ha, s, rfl⟩

/-- Every rational hyperplane has rational points arbitrarily far away.  This uses that the
dimension is at least two. -/
theorem exists_far_level [DecidableEq ι] [Nontrivial ι] {a : ι → ℚ} (ha : a ≠ 0) (c : ℚ) (R : ℝ) :
    ∃ q : ι → ℚ, ∑ i, a i * q i = c ∧ R < ‖rat q‖ := by
  obtain ⟨k, hk⟩ : ∃ k, a k ≠ 0 := by
    by_contra h; push Not at h; exact ha (funext h)
  obtain ⟨j, hj⟩ := exists_ne k
  obtain ⟨m, hm⟩ := exists_nat_gt (R / |(a k : ℝ)|)
  have hk' : 0 < |(a k : ℝ)| := abs_pos.2 (by exact_mod_cast hk)
  refine ⟨Pi.single k (c / a k - m * a j) + Pi.single j (m * a k), ?_, ?_⟩
  · simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib,
      Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    field_simp
    ring
  · refine lt_of_lt_of_le ?_ (norm_le_pi_norm _ j)
    rw [div_lt_iff₀ hk'] at hm
    have e : rat (Pi.single k (c / a k - m * a j) + Pi.single j (m * a k)) j = m * a k := by
      simp [rat, hj]
    rw [e, Real.norm_eq_abs, abs_mul, Nat.abs_cast]
    exact hm

theorem Tails.level [Nontrivial ι] (hS : Tails S) {a : ι → ℚ} (ha : a ≠ 0) (c : ℚ) :
    ∃ p : S, lin a p.1 = c := by
  classical
  obtain ⟨R, hR⟩ := hS
  obtain ⟨q, h1, h2⟩ := exists_far_level ha c R
  exact ⟨⟨_, hR q h2⟩, by rw [lin_rat, h1]⟩

theorem lin_self_pos {a : ι → ℚ} (ha : a ≠ 0) : 0 < lin a (rat a) := by
  obtain ⟨k, hk⟩ : ∃ k, a k ≠ 0 := by
    by_contra h; push Not at h; exact ha (funext h)
  refine Finset.sum_pos' (fun i _ => mul_self_nonneg _) ⟨k, Finset.mem_univ _, ?_⟩
  have : (a k : ℝ) ≠ 0 := by exact_mod_cast hk
  exact mul_self_pos.2 this

/-- A direction leaving one half-space cannot enter the other. -/
theorem Tails.direction (hS : Tails S) {a b : ι → ℚ} {s t : ℚ}
    (h : ∀ p : S, lin a p.1 ≤ s → lin b p.1 < t) {v : ι → ℝ} (hv : lin a v < 0) :
    lin b v ≤ 0 := by
  by_contra hb
  push Not at hb
  obtain ⟨R, hR⟩ := hS
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 fun e => by simp [e, lin] at hv
  obtain ⟨m, hm⟩ := exists_nat_gt (max ((R + 1) / ‖v‖)
    (max ((wsum a - s) / (-lin a v)) ((t + wsum b) / lin b v)))
  have h1 := (le_max_left _ _).trans_lt hm
  have h2 := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hm
  have h3 := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hm
  rw [div_lt_iff₀ hv0] at h1
  rw [div_lt_iff₀ (by linarith)] at h2
  rw [div_lt_iff₀ hb] at h3
  obtain ⟨q, hq⟩ := exists_rat_near ((m : ℝ) • v) one_pos
  have hd : ∀ c : ι → ℚ, |lin c (rat q) - m * lin c v| ≤ wsum c := fun c => by
    rw [← lin_smul, ← lin_sub]
    exact (abs_lin_le _ _).trans (mul_le_of_le_one_right (wsum_nonneg c) hq.le)
  have hfar : R < ‖rat q‖ := by
    have := norm_sub_norm_le ((m : ℝ) • v) (rat q)
    rw [norm_sub_rev, norm_smul, Real.norm_natCast] at this
    linarith
  have ha' := abs_le.1 (hd a)
  have hb' := abs_le.1 (hd b)
  have := h ⟨_, hR q hfar⟩ (by simp only; nlinarith [ha'.2])
  simp only at this
  nlinarith [hb'.1]

/-- The two half-spaces of a guard have parallel boundaries with positive offset. -/
theorem Tails.prec_real [Nontrivial ι] (hS : Tails S) {a b : ι → ℚ} (ha : a ≠ 0) (hb : b ≠ 0)
    {s t : ℚ} (h : ∀ p : S, lin a p.1 ≤ s → lin b p.1 < t) :
    ∃ r : ℝ, 0 < r ∧ (∀ z, lin b z = r * lin a z) ∧ r * s < t := by
  have hpos := lin_self_pos ha
  let w : ι → ℝ := (-(lin a (rat a))⁻¹) • rat a
  have hw : lin a w = -1 := by rw [lin_smul]; field_simp
  have hneg : ∀ v, lin a v = 0 → lin b v ≤ 0 := by
    intro v hv
    have : ∀ ε > 0, lin b v + ε * lin b w ≤ 0 := fun ε hε => by
      rw [← lin_smul, ← lin_add]
      exact hS.direction h (by rw [lin_add, lin_smul, hw, hv]; linarith)
    have hw' := hS.direction h (v := w) (by rw [hw]; norm_num)
    by_contra hc
    push Not at hc
    have h1 := this (lin b v / (2 * (1 - lin b w))) (by
      have : 0 < 1 - lin b w := by linarith
      positivity)
    have h2 : 0 < 1 - lin b w := by linarith
    have h3 : lin b v / (2 * (1 - lin b w)) * (2 * (1 - lin b w)) = lin b v := by field_simp
    nlinarith
  have hker : ∀ v, lin a v = 0 → lin b v = 0 := fun v hv => by
    refine le_antisymm (hneg v hv) ?_
    have := hneg ((-1 : ℝ) • v) (by rw [lin_smul, hv]; simp)
    rw [lin_smul] at this
    linarith
  have hlin : ∀ z, lin b z = -lin b w * lin a z := fun z => by
    have := hker (z + lin a z • w) (by rw [lin_add, lin_smul, hw]; ring)
    rw [lin_add, lin_smul] at this
    linarith
  have hr : 0 < -lin b w := by
    have h1 := hS.direction h (v := w) (by rw [hw]; norm_num)
    refine lt_of_le_of_ne (by linarith) fun e => ?_
    have := lin_self_pos hb
    rw [hlin, ← e] at this
    simp at this
  refine ⟨_, hr, hlin, ?_⟩
  obtain ⟨p, hp⟩ := hS.level ha s
  have := h p hp.le
  rwa [hlin, hp] at this

theorem Tails.prec_strict [Nontrivial ι] (hS : Tails S) {a b : ι → ℚ} (ha : a ≠ 0) (hb : b ≠ 0)
    {s t : ℚ} (h : Prec (affSpace S).W (hcut S a s) (hcut S b t)) {u : ι → ℝ}
    (hu : lin a u ≤ s) : lin b u < t := by
  obtain ⟨r, hr, h1, h2⟩ := hS.prec_real ha hb fun p hp => not_le.1 (h.gap p hp)
  rw [h1]
  exact (mul_le_mul_of_nonneg_left hu hr.le).trans_lt h2

theorem Tails.prec_of [Nontrivial ι] (hS : Tails S) {a : ι → ℚ} (ha : a ≠ 0) {s t : ℚ}
    (h : s < t) : Prec (affSpace S).W (hcut S a s) (hcut S a t) := by
  refine ⟨hcut_mem ha s, hcut_mem ha t, fun e => ?_, fun p hp hq => ?_⟩
  · obtain ⟨p, hp⟩ := hS.level ha t
    have : p ∈ (hcut S a t).side := hp.le
    rw [← e] at this
    have h1 : lin a p.1 ≤ s := this
    rw [hp] at h1
    exact h.not_ge (by exact_mod_cast h1)
  · have h1 : lin a p.1 ≤ s := hp
    have h2 : (t : ℝ) ≤ lin a p.1 := hq
    exact h.not_ge (by exact_mod_cast h2.trans h1)

/-! ### Rational rectangles -/

/-- The sides `l i ≤ z i ≤ r i`. -/
noncomputable def rect [DecidableEq ι] (S : Set (ι → ℝ)) (l r : ι → ℚ) : List (Cut S) :=
  (Finset.univ : Finset ι).toList.flatMap fun i =>
    [hcut S (Pi.single i 1) (r i), hcut S (Pi.single i (-1)) (-l i)]

theorem lin_single [DecidableEq ι] (i : ι) (c : ℚ) (z : ι → ℝ) :
    lin (Pi.single i c) z = c * z i := by
  simp only [lin, Pi.single_apply]
  rw [Finset.sum_eq_single i] <;> simp +contextual

theorem mem_rect [DecidableEq ι] {l r : ι → ℚ} {c : Cut S} : c ∈ rect S l r ↔
    ∃ i, c = hcut S (Pi.single i 1) (r i) ∨ c = hcut S (Pi.single i (-1)) (-l i) := by
  simp [rect]

omit [Fintype ι] in
theorem single_ne [DecidableEq ι] (i : ι) {c : ℚ} (hc : c ≠ 0) : (Pi.single i c : ι → ℚ) ≠ 0 :=
  Pi.single_ne_zero_iff.2 hc

theorem rect_mem [DecidableEq ι] {l r : ι → ℚ} : ∀ c ∈ rect S l r, c ∈ (affSpace S).W := by
  intro c hc
  obtain ⟨i, rfl | rfl⟩ := mem_rect.1 hc
  · exact hcut_mem (single_ne i one_ne_zero) _
  · exact hcut_mem (single_ne i (by norm_num)) _

theorem inter_rect [DecidableEq ι] {l r : ι → ℚ} {p : S} :
    p ∈ inter (rect S l r) ↔ ∀ i, (l i : ℝ) ≤ p.1 i ∧ p.1 i ≤ r i := by
  constructor
  · intro h i
    have h1 : lin _ p.1 ≤ _ := h _ (mem_rect.2 ⟨i, .inl rfl⟩)
    have h2 : lin _ p.1 ≤ _ := h _ (mem_rect.2 ⟨i, .inr rfl⟩)
    rw [lin_single] at h1 h2
    push_cast at h1 h2
    constructor <;> linarith
  · intro h c hc
    obtain ⟨i, rfl | rfl⟩ := mem_rect.1 hc
    · change lin _ p.1 ≤ _
      rw [lin_single]; push_cast; linarith [(h i).2]
    · change lin _ p.1 ≤ _
      rw [lin_single]; push_cast; linarith [(h i).1]

theorem rect_bdd [DecidableEq ι] (l r : ι → ℚ) : (affSpace S).Bdd (inter (rect S l r)) := by
  refine (Metric.isBounded_Icc (rat l) (rat r)).subset ?_
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨fun i => (inter_rect.1 hp i).1, fun i => (inter_rect.1 hp i).2⟩

theorem rect_box [DecidableEq ι] {l r : ι → ℚ} (h : (inter (rect S l r)).Nonempty) :
    inter (rect S l r) ∈ (affSpace S).Box := ⟨h, rect_bdd l r, _, rect_mem, rfl⟩

/-- A bounded set lies in a rational rectangle with room. -/
theorem exists_rect [DecidableEq ι] {A : Set (ι → ℝ)} (hA : Bornology.IsBounded A) :
    ∃ m : ℕ, 0 < m ∧ ∀ z ∈ A, ∀ i, -(m : ℝ) ≤ z i ∧ z i ≤ m := by
  obtain ⟨R, hR⟩ := hA.exists_norm_le
  obtain ⟨m, hm⟩ := exists_nat_gt (max R 0)
  refine ⟨m, by exact_mod_cast (le_max_right _ _).trans_lt hm, fun z hz i => ?_⟩
  have h1 := (norm_le_pi_norm z i).trans (hR z hz)
  rw [Real.norm_eq_abs, abs_le] at h1
  have := (le_max_left R 0).trans_lt hm
  constructor <;> linarith [h1.1, h1.2]

/-- Affine walls satisfy the hypotheses of Section 8.4. -/
theorem Tails.good [Nontrivial ι] (hS : Tails S) : Good (affSpace S) where
  interp := by
    rintro _ _ hp
    obtain ⟨⟨a, ha, s, rfl⟩, ⟨b, hb, t, rfl⟩, -, h⟩ := id hp
    obtain ⟨r, hr, h1, h2⟩ := hS.prec_real ha hb fun p hp => not_le.1 (h p hp)
    obtain ⟨m, hm1, hm2⟩ := exists_rat_btwn (show (s : ℝ) < t / r by rwa [lt_div_iff₀ hr, mul_comm])
    refine ⟨hcut S a m, hS.prec_of ha (by exact_mod_cast hm1), hcut_mem ha m, hcut_mem hb t, ?_, ?_⟩
    · intro e
      obtain ⟨p, hp⟩ := hS.level hb t
      have : p ∈ (hcut S b t).side := hp.le
      rw [← e] at this
      have h3 : lin a p.1 ≤ m := this
      rw [h1] at hp
      rw [lt_div_iff₀ hr] at hm2
      nlinarith
    · intro p hp hq
      have h3 : lin a p.1 ≤ m := hp
      have h4 : (t : ℝ) ≤ lin b p.1 := hq
      rw [h1] at h4
      rw [lt_div_iff₀ hr] at hm2
      nlinarith
  inBox := by
    classical
    intro p
    obtain ⟨m, _, hm⟩ := exists_rect (Bornology.isBounded_singleton (x := p.1))
    have hp : p ∈ inter (rect S (fun _ => -(m : ℚ)) fun _ => (m : ℚ)) :=
      inter_rect.2 fun i => by simpa using hm _ rfl i
    exact ⟨_, rect_box ⟨p, hp⟩, hp⟩
  shrinks := by
    rintro p _ ⟨a, ha, s, rfl⟩ hp
    obtain ⟨m, h1, h2⟩ := exists_rat_btwn (not_le.1 hp : lin a p.1 < s)
    exact ⟨hcut S a m, hS.prec_of ha (by exact_mod_cast h2), h1.le⟩
  bound := by
    classical
    intro J hJ K hK
    obtain ⟨m, _, hm⟩ := exists_rect (hJ.2.1.union hK.2.1)
    have hin : ∀ p ∈ J ∪ K, ∀ i, -(m : ℝ) ≤ p.1 i ∧ p.1 i ≤ m := fun p hp i =>
      hm p.1 (hp.imp (mem_image_of_mem _) (mem_image_of_mem _)) i
    refine ⟨rect S (fun _ => -(m : ℚ) - 1) fun _ => (m : ℚ) + 1, rect_box ?_, ?_⟩
    · obtain ⟨p, hp⟩ := hJ.1
      refine ⟨p, inter_rect.2 fun i => ?_⟩
      have := hin p (.inl hp) i
      push_cast
      constructor <;> linarith [this.1, this.2]
    · intro C hC
      obtain ⟨i, rfl | rfl⟩ := mem_rect.1 hC
      · have h1 : ∀ p ∈ J ∪ K, p ∈ (hcut S (Pi.single i 1) (m : ℚ)).side := fun p hp => by
          change lin _ p.1 ≤ _
          rw [lin_single]; push_cast; linarith [(hin p hp i).2]
        exact ⟨_, hS.prec_of (single_ne i one_ne_zero) (by linarith),
          fun p hp => h1 p (.inl hp), fun p hp => h1 p (.inr hp)⟩
      · have h1 : ∀ p ∈ J ∪ K, p ∈ (hcut S (Pi.single i (-1)) (m : ℚ)).side := fun p hp => by
          change lin _ p.1 ≤ _
          rw [lin_single]; push_cast; linarith [(hin p hp i).1]
        exact ⟨_, hS.prec_of (single_ne i (by norm_num)) (by linarith),
          fun p hp => h1 p (.inl hp), fun p hp => h1 p (.inr hp)⟩
  sep := by
    classical
    intro p q hne
    obtain ⟨i, hi⟩ : ∃ i, p.1 i ≠ q.1 i := by
      by_contra h; push Not at h; exact hne (Subtype.ext (funext h))
    rcases lt_or_gt_of_ne hi with h | h
    · obtain ⟨m, h1, h2⟩ := exists_rat_btwn h
      obtain ⟨m', h3, h4⟩ := exists_rat_btwn h2
      refine ⟨hcut S (Pi.single i 1) m, hcut S (Pi.single i 1) m',
        hS.prec_of (single_ne i one_ne_zero) (by exact_mod_cast h3), ?_, ?_⟩
      · change lin _ p.1 ≤ _; rw [lin_single]; push_cast; linarith
      · change _ ≤ lin _ q.1; rw [lin_single]; push_cast; linarith
    · obtain ⟨m, h1, h2⟩ := exists_rat_btwn h
      obtain ⟨m', h3, h4⟩ := exists_rat_btwn h2
      refine ⟨hcut S (Pi.single i (-1)) (-m'), hcut S (Pi.single i (-1)) (-m),
        hS.prec_of (single_ne i (by norm_num)) (by
          have : m < m' := by exact_mod_cast h3
          linarith), ?_, ?_⟩
      · change lin _ p.1 ≤ _; rw [lin_single]; push_cast; linarith
      · change _ ≤ lin _ q.1; rw [lin_single]; push_cast; linarith

/-! ### The families `F u` -/

/-- The boxes accumulating at `u`. -/
def F (S : Set (ι → ℝ)) (u : ι → ℝ) : Set (Set S) :=
  {K | K ∈ (affSpace S).Box ∧ u ∈ closure (Subtype.val '' K)}

omit [Fintype ι] in
/-- `u` lies in the closure of `K` when `K` contains the part of `S` near `u` cut out by `K'`. -/
theorem closure_near {K K' : Set S} {u : ι → ℝ} (hK : u ∈ closure (Subtype.val '' K))
    {O : Set (ι → ℝ)} (hO : O ∈ 𝓝 u) (h : ∀ p ∈ K, p.1 ∈ O → p ∈ K') :
    u ∈ closure (Subtype.val '' K') := by
  rw [mem_closure_iff_nhds] at hK ⊢
  intro t ht
  obtain ⟨_, ⟨h1, h2⟩, p, hp, rfl⟩ := hK _ (Filter.inter_mem ht hO)
  exact ⟨_, h1, p, h p hp h2, rfl⟩

theorem closure_side_le {a : ι → ℚ} {s : ℚ} {A : Set S} (h : ∀ p ∈ A, lin a p.1 ≤ s) {u : ι → ℝ}
    (hu : u ∈ closure (Subtype.val '' A)) : lin a u ≤ s := by
  have : closure (Subtype.val '' A) ⊆ {z | lin a z ≤ s} :=
    closure_minimal (by rintro _ ⟨p, hp, rfl⟩; exact h p hp)
      (isClosed_le (continuous_lin a) continuous_const)
  exact this hu

theorem closure_side_ge {a : ι → ℚ} {s : ℚ} {A : Set S} (h : ∀ p ∈ A, (s : ℝ) ≤ lin a p.1)
    {u : ι → ℝ} (hu : u ∈ closure (Subtype.val '' A)) : (s : ℝ) ≤ lin a u := by
  have : closure (Subtype.val '' A) ⊆ {z | (s : ℝ) ≤ lin a z} :=
    closure_minimal (by rintro _ ⟨p, hp, rfl⟩; exact h p hp)
      (isClosed_le continuous_const (continuous_lin a))
  exact this hu

omit [Fintype ι] in
/-- A rational rectangle around `u`, inside a prescribed neighborhood. -/
theorem exists_rect_near [DecidableEq ι] (u : ι → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ l r : ι → ℚ, (∀ i, u i - ε < l i ∧ (l i : ℝ) < u i ∧ u i < r i ∧ r i < u i + ε) := by
  choose l hl using fun i => exists_rat_btwn (show u i - ε < u i by linarith)
  choose r hr using fun i => exists_rat_btwn (show u i < u i + ε by linarith)
  exact ⟨l, r, fun i => ⟨(hl i).1, (hl i).2, (hr i).1, (hr i).2⟩⟩

theorem rect_nhds [DecidableEq ι] {u : ι → ℝ} {l r : ι → ℚ}
    (h : ∀ i, (l i : ℝ) < u i ∧ u i < r i) :
    {z : ι → ℝ | ∀ i, (l i : ℝ) < z i ∧ z i < r i} ∈ 𝓝 u := by
  have : IsOpen {z : ι → ℝ | ∀ i, (l i : ℝ) < z i ∧ z i < r i} := by
    have e : {z : ι → ℝ | ∀ i, (l i : ℝ) < z i ∧ z i < r i} =
        ⋂ i, {z : ι → ℝ | (l i : ℝ) < z i} ∩ {z : ι → ℝ | z i < (r i : ℝ)} := by
      ext z; simp
    rw [e]
    exact isOpen_iInter_of_finite fun i =>
      (isOpen_lt continuous_const (continuous_apply i)).inter
        (isOpen_lt (continuous_apply i) continuous_const)
  exact this.mem_nhds h

/-- The simplex argument: when `u` is on the wall `a · z = s` but away from `H`, on the side
`a · z ≤ s`, at most `n` guards exclude `H` and keep a neighborhood of `u`. -/
theorem Tails.simplex [Nontrivial ι] (hS : Tails S) {a : ι → ℚ} (ha : a ≠ 0) {s : ℚ}
    {u : ι → ℝ} (hu : lin a u = s) {ε : ℝ} (hε : 0 < ε) :
    ∃ G : List (Cut S × Cut S), G ≠ [] ∧ G.length = Fintype.card ι ∧
      (∀ g ∈ G, Prec (affSpace S).W g.1 g.2) ∧
      (∃ O ∈ 𝓝 u, ∀ p : S, p.1 ∈ O → p ∈ inter (G.map Prod.fst)) ∧
      ∀ p : S, lin a p.1 ≤ s → p ∈ inter (G.map Prod.snd) → ‖p.1 - u‖ < ε := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, a k ≠ 0 := by
    by_contra h; push Not at h; exact ha (funext h)
  have hk' : 0 < |(a k : ℝ)| := by positivity
  -- the last form: the sum of the other coordinates minus `a`
  let c : ι → ℚ := (fun i => if i = k then 0 else 1) - a
  have hck : c k = -a k := by simp [c]
  have hc : c ≠ 0 := fun e => hk (by have := congrFun e k; rw [hck] at this; simpa using this)
  have hcl : ∀ z, lin c z = ∑ i ∈ Finset.univ.erase k, z i - lin a z := by
    intro z
    simp only [lin, c, Pi.sub_apply, Rat.cast_sub, sub_mul, Finset.sum_sub_distrib]
    congr 1
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k)]
    simp only [ite_true, Rat.cast_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp [(Finset.mem_erase.1 hi).1]
  -- the size
  let A : ℝ := wsum a
  let N : ℝ := Fintype.card ι
  have hA : 0 ≤ A := wsum_nonneg a
  have hN : 0 ≤ N := Nat.cast_nonneg _
  obtain ⟨δ, hδ, hδ1, hδ2⟩ : ∃ δ : ℝ, 0 < δ ∧ (N + 1) * δ < ε ∧
      (1 + A) * ((N + 1) * δ) < ε * |(a k : ℝ)| := by
    refine ⟨min (ε / (2 * (N + 1))) (ε * |(a k : ℝ)| / (2 * ((1 + A) * (N + 1)))),
      by positivity, ?_, ?_⟩
    · calc _ ≤ (N + 1) * (ε / (2 * (N + 1))) := by gcongr; exact min_le_left _ _
        _ = ε / 2 := by field_simp
        _ < ε := by linarith
    · calc _ ≤ (1 + A) * ((N + 1) * (ε * |(a k : ℝ)| / (2 * ((1 + A) * (N + 1))))) := by
            gcongr; exact min_le_right _ _
        _ = ε * |(a k : ℝ)| / 2 := by field_simp
        _ < _ := by linarith [mul_pos hε hk']
  -- levels
  choose l hl1 hl2 using fun i => exists_rat_btwn (show u i - δ < u i by linarith)
  choose l' hl'1 hl'2 using fun i => exists_rat_btwn (hl2 i)
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show lin c u < lin c u + δ by linarith)
  obtain ⟨b', hb'1, hb'2⟩ := exists_rat_btwn hb1
  let g : ι → Cut S × Cut S := fun i =>
    (hcut S (Pi.single i (-1)) (-l' i), hcut S (Pi.single i (-1)) (-l i))
  let g0 : Cut S × Cut S := (hcut S c b', hcut S c b)
  let G : List (Cut S × Cut S) := g0 :: (Finset.univ.erase k).toList.map g
  have hG : ∀ h ∈ G, h = g0 ∨ ∃ i, i ≠ k ∧ h = g i := by
    intro h hh
    rcases List.mem_cons.1 hh with rfl | hh
    · exact Or.inl rfl
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hh
      exact Or.inr ⟨i, by simpa using hi, rfl⟩
  have hgi : ∀ i, i ≠ k → g i ∈ G := fun i hi =>
    List.mem_cons_of_mem _ (List.mem_map_of_mem (by simpa using hi))
  refine ⟨G, by simp [G], ?_, ?_, ?_, ?_⟩
  · have : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨k⟩
    simp [G, Finset.card_erase_of_mem]
    omega
  · intro h hh
    rcases hG h hh with rfl | ⟨i, _, rfl⟩
    · exact hS.prec_of hc (by exact_mod_cast hb'2)
    · exact hS.prec_of (single_ne i (by norm_num)) (neg_lt_neg (by exact_mod_cast hl'1 i))
  · refine ⟨{z | lin c z < b'} ∩ {z | ∀ i, (l' i : ℝ) < z i}, ?_, ?_⟩
    · refine Filter.inter_mem
        ((isOpen_lt (continuous_lin c) continuous_const).mem_nhds hb'1) ?_
      have : IsOpen {z : ι → ℝ | ∀ i, (l' i : ℝ) < z i} := by
        simp only [ofPred_forall]
        exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
      exact this.mem_nhds hl'2
    · rintro p ⟨h1, h2⟩ C hC
      obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hC
      rcases hG h hh with rfl | ⟨i, _, rfl⟩
      · exact le_of_lt (show lin c p.1 < b' from h1)
      · change lin _ p.1 ≤ _
        rw [lin_single]; push_cast; linarith [h2 i]
  · intro p hp hpG
    have hc1 : lin c p.1 ≤ b := hpG _ (List.mem_map_of_mem (f := Prod.snd) (List.mem_cons_self))
    have hi1 : ∀ i, i ≠ k → (l i : ℝ) ≤ p.1 i := fun i hi => by
      have : lin _ p.1 ≤ _ := hpG _ (List.mem_map_of_mem (f := Prod.snd) (hgi i hi))
      rw [lin_single] at this; push_cast at this; linarith
    let e : ι → ℝ := fun i => p.1 i - u i + δ
    have he0 : ∀ i ∈ Finset.univ.erase k, 0 ≤ e i := fun i hi => by
      have := hi1 i (Finset.mem_erase.1 hi).1
      simp only [e]; linarith [hl1 i]
    have hsum : ∑ i ∈ Finset.univ.erase k, e i + (s - lin a p.1) ≤ (N + 1) * δ := by
      have h1 : ∑ i ∈ Finset.univ.erase k, e i = ∑ i ∈ Finset.univ.erase k, p.1 i -
          ∑ i ∈ Finset.univ.erase k, u i + (Finset.univ.erase k).card * δ := by
        simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      have h2 : ((Finset.univ.erase k).card : ℝ) ≤ N := by
        exact Nat.cast_le.2 (Finset.card_le_univ _)
      rw [hcl] at hc1 hb2
      have h3 := mul_le_mul_of_nonneg_right h2 hδ.le
      rw [h1]; linarith
    have hei : ∀ i, i ≠ k → |p.1 i - u i| ≤ (N + 1) * δ := fun i hi => by
      have h1 := Finset.single_le_sum he0 (Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩)
      have h0 := he0 i (Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩)
      simp only [e] at h1 h0
      rw [abs_le]
      constructor <;> nlinarith [mul_nonneg hN hδ.le]
    have hs : |lin a p.1 - s| ≤ (N + 1) * δ := by
      have := Finset.sum_nonneg he0
      rw [abs_le]; constructor <;> linarith [mul_nonneg (by linarith : (0:ℝ) ≤ N + 1) hδ.le]
    have hkk : |p.1 k - u k| < ε := by
      have h1 : (a k : ℝ) * (p.1 k - u k) = (lin a p.1 - s) -
          ∑ i ∈ Finset.univ.erase k, (a i : ℝ) * (p.1 i - u i) := by
        rw [← hu, ← lin_sub, lin, ← Finset.sum_erase_add _ _ (Finset.mem_univ k)]
        simp
      have h2 : |∑ i ∈ Finset.univ.erase k, (a i : ℝ) * (p.1 i - u i)| ≤ A * ((N + 1) * δ) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc _ ≤ ∑ i ∈ Finset.univ.erase k, |(a i : ℝ)| * ((N + 1) * δ) :=
              Finset.sum_le_sum fun i hi => by
                rw [abs_mul]
                exact mul_le_mul_of_nonneg_left (hei i (Finset.mem_erase.1 hi).1) (abs_nonneg _)
          _ = (∑ i ∈ Finset.univ.erase k, |(a i : ℝ)|) * ((N + 1) * δ) := by rw [Finset.sum_mul]
          _ ≤ _ := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
                fun _ _ _ => abs_nonneg _
      have h3 : |(a k : ℝ)| * |p.1 k - u k| < |(a k : ℝ)| * ε := by
        rw [← abs_mul, h1]
        calc _ ≤ _ := abs_sub _ _
          _ ≤ (N + 1) * δ + A * ((N + 1) * δ) := add_le_add hs h2
          _ < _ := by linarith
      exact lt_of_mul_lt_mul_left h3 hk'.le
    refine (pi_norm_lt_iff hε).2 fun i => ?_
    by_cases hi : i = k
    · subst hi; exact hkk
    · exact (hei i hi).trans_lt hδ1

/-- Refinement with at most `m` guards. -/
def RefinesWith (𝒮 : Space S) (m : ℕ) (x : Set (Set S)) : Prop :=
  ∀ K ∈ x, ∀ c ∈ 𝒮.W, (K ∩ c.side).Nonempty → K ∩ c.side ∈ x ∨
    ∃ G : List (Cut S × Cut S), G ≠ [] ∧ G.length ≤ m ∧ (∀ g ∈ G, Prec 𝒮.W g.1 g.2) ∧
      K ∩ inter (G.map Prod.fst) ∈ x ∧ K ∩ c.side ∩ inter (G.map Prod.snd) = ∅

theorem F_keep {u : ι → ℝ} {K : Set S} (hK : K ∈ F S u) {L : List (Cut S)}
    (hL : ∀ c ∈ L, c ∈ (affSpace S).W) {O : Set (ι → ℝ)} (hO : O ∈ 𝓝 u)
    (h : ∀ p : S, p.1 ∈ O → p ∈ inter L) : K ∩ inter L ∈ F S u := by
  have := closure_near (K' := K ∩ inter L) hK.2 hO fun p hp hpO => ⟨hp, h p hpO⟩
  exact ⟨Space.box_inter hK.1 hL (image_nonempty.1 (closure_nonempty_iff.1 ⟨u, this⟩)), this⟩

/-- Theorem 7: at most `n` guards are needed in Refinement. -/
theorem Tails.F_refines [Nontrivial ι] (hS : Tails S) (u : ι → ℝ) :
    RefinesWith (affSpace S) (Fintype.card ι) (F S u) := by
  rintro K hK _ ⟨a, ha, s, rfl⟩ hne
  by_cases hH : u ∈ closure (Subtype.val '' (K ∩ (hcut S a s).side))
  · exact Or.inl ⟨Space.box_side hK.1 (hcut_mem ha s) hne, hH⟩
  right
  rcases lt_trichotomy (lin a u) s with h | h | h
  · exact (hH (closure_near hK.2 ((isOpen_lt (continuous_lin a) continuous_const).mem_nhds h)
      fun p hp hpO => ⟨hp, le_of_lt (show lin a p.1 < s from hpO)⟩)).elim
  · obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl u hH
    obtain ⟨G, h1, h2, h3, ⟨O, hO, h4⟩, h5⟩ := hS.simplex ha h hε
    refine ⟨G, h1, h2.le, h3, F_keep hK ?_ hO h4, ?_⟩
    · intro c hc
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hc
      exact (h3 g hg).inner_mem
    · rw [eq_empty_iff_forall_notMem]
      rintro p ⟨hp, hpG⟩
      refine hb (mem_ball_iff_norm.2 (h5 p hp.2 hpG)) (subset_closure ⟨p, hp, rfl⟩)
  · obtain ⟨m, h1, h2⟩ := exists_rat_btwn h
    obtain ⟨m', h3, h4⟩ := exists_rat_btwn h2
    have hna : -a ≠ 0 := neg_ne_zero.2 ha
    refine ⟨[(hcut S (-a) (-m'), hcut S (-a) (-m))], by simp,
      by simpa using Nat.succ_le_of_lt (Fintype.card_pos (α := ι)), ?_, ?_, ?_⟩
    · simpa using hS.prec_of hna (neg_lt_neg (by exact_mod_cast h3))
    · have hO : {z | (m' : ℝ) < lin a z} ∈ 𝓝 u :=
        (isOpen_lt continuous_const (continuous_lin a)).mem_nhds h4
      refine F_keep hK (by simpa using hcut_mem hna _) hO fun p hp => ?_
      have hp : (m' : ℝ) < lin a p.1 := hp
      have : p ∈ (hcut S (-a) (-m')).side := by
        change lin (-a) p.1 ≤ ((-m' : ℚ) : ℝ)
        rw [lin_neg_left]; push_cast; linarith
      simpa using this
    · rw [eq_empty_iff_forall_notMem]
      rintro p ⟨⟨_, hp⟩, hpG⟩
      have h5 : lin a p.1 ≤ s := hp
      have h6 : lin (-a) p.1 ≤ ((-m : ℚ) : ℝ) := hpG (hcut S (-a) (-m)) (by simp)
      rw [lin_neg_left] at h6; push_cast at h6
      linarith

theorem F_exists {u : ι → ℝ} (hu : u ∈ closure S) {ε : ℝ} (hε : 0 < ε) :
    ∃ K ∈ F S u, ∀ p ∈ K, ∀ i, |p.1 i - u i| < ε := by
  classical
  obtain ⟨l, r, h⟩ := exists_rect_near u hε
  have h1 : u ∈ closure (Subtype.val '' (univ : Set S)) := by simpa using hu
  have h2 := closure_near (K' := inter (rect S l r)) h1 (rect_nhds fun i => ⟨(h i).2.1, (h i).2.2.1⟩)
    fun p _ hp => inter_rect.2 fun i => ⟨(hp i).1.le, (hp i).2.le⟩
  refine ⟨_, ⟨rect_box (image_nonempty.1 (closure_nonempty_iff.1 ⟨u, h2⟩)), h2⟩, fun p hp i => ?_⟩
  have := inter_rect.1 hp i
  rw [abs_lt]; constructor <;> linarith [(h i).1, (h i).2.2.2, this.1, this.2]

theorem F_side {u : ι → ℝ} {a : ι → ℚ} {s : ℚ} (h : Witness (F S u) (hcut S a s).side) :
    lin a u ≤ s := by
  obtain ⟨J, hJ, hs⟩ := h
  exact closure_side_le (fun p hp => hs hp) hJ.2

theorem F_opp {u : ι → ℝ} {a : ι → ℚ} {s : ℚ} (h : Witness (F S u) (hcut S a s).opp) :
    (s : ℝ) ≤ lin a u := by
  obtain ⟨J, hJ, hs⟩ := h
  exact closure_side_ge (fun p hp => hs hp) hJ.2

/-- Theorem 7: `F u` is a locating family. -/
theorem Tails.F_loc [Nontrivial ι] (hS : Tails S) {u : ι → ℝ} (hu : u ∈ closure S) :
    (affSpace S).Loc (F S u) where
  boxes := fun _ h => h.1
  existence := let ⟨K, hK, _⟩ := F_exists hu one_pos; ⟨K, hK⟩
  consistency := fun _ hJ _ hL h => ⟨hL, closure_mono (image_mono h) hJ.2⟩
  singular := by
    rintro g ⟨h1, -⟩ ⟨-, h2⟩
    obtain ⟨⟨a, ha, s, e1⟩, ⟨b, hb, t, e2⟩, -, -⟩ := g.prec
    have hp := g.prec
    rw [e1] at h1 hp
    rw [e2] at h2 hp
    exact (hS.prec_strict ha hb hp (F_side h1)).not_ge (F_opp h2)
  refinement := fun K hK c hc hne => (hS.F_refines u K hK c hc hne).imp_right
    fun ⟨G, h1, _, h3, h4, h5⟩ => Space.reject_iff.2 ⟨G, h1, h3, h4, h5⟩

/-- Theorem 7: a wall carries `F u` exactly when `u` is in the closures of both closed sides. -/
theorem F_onWall {u : ι → ℝ} {c : Cut S} (hc : c ∈ (affSpace S).W) :
    Witness (F S u) c.side ↔ u ∈ closure (Subtype.val '' c.side) := by
  constructor
  · rintro ⟨J, hJ, h⟩
    exact closure_mono (image_mono h) hJ.2
  · intro h
    classical
    obtain ⟨l, r, hl⟩ := exists_rect_near u one_pos
    have h2 := closure_near (K' := inter (rect S l r) ∩ c.side) h
      (rect_nhds fun i => ⟨(hl i).2.1, (hl i).2.2.1⟩)
      fun p hp hp' => ⟨inter_rect.2 fun i => ⟨(hp' i).1.le, (hp' i).2.le⟩, hp⟩
    have hne := image_nonempty.1 (closure_nonempty_iff.1 ⟨u, h2⟩)
    exact ⟨_, ⟨Space.box_side (rect_box (hne.mono inter_subset_left)) hc hne, h2⟩,
      inter_subset_right⟩

/-- Different points give different families. -/
theorem F_injective {u v : ι → ℝ} (hu : u ∈ closure S) (h : F S u = F S v) : u = v := by
  by_contra hne
  have hpos : 0 < ‖u - v‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  obtain ⟨K, hK, h1⟩ := F_exists hu (half_pos hpos)
  have h2 : v ∈ closure (Subtype.val '' K) := by rw [h] at hK; exact hK.2
  obtain ⟨_, ⟨p, hp, rfl⟩, hd⟩ := Metric.mem_closure_iff.1 h2 _ (half_pos hpos)
  have h3 : ‖p.1 - u‖ < ‖u - v‖ / 2 := (pi_norm_lt_iff (half_pos hpos)).2 fun i => h1 p hp i
  rw [dist_eq_norm] at hd
  have := norm_sub_le_norm_sub_add_norm_sub u p.1 v
  rw [norm_sub_rev u p.1, norm_sub_rev p.1 v] at this
  linarith

/-- Theorem 7, converse: every locating family is `F u` for some `u` in the closure of `S`. -/
theorem Tails.eq_F [Nontrivial ι] (hS : Tails S) {x : Set (Set S)} (hx : (affSpace S).Loc x) :
    ∃ u ∈ closure S, x = F S u := by
  classical
  obtain ⟨M, hM⟩ := hx.existence
  obtain ⟨m, _, hm⟩ := exists_rect (hx.boxes hM).2.1
  have hm' : ∀ p ∈ M, ∀ i, -(m : ℝ) ≤ p.1 i ∧ p.1 i ≤ m := fun p hp => hm _ (mem_image_of_mem _ hp)
  let Lo : ι → Set ℝ := fun i => {t | ∃ s : ℚ, t = s ∧ Witness x (hcut S (Pi.single i (-1)) (-s)).side}
  have hside : ∀ {i : ι} {s : ℚ} {p : S}, p ∈ (hcut S (Pi.single i (-1)) (-s)).side ↔ (s : ℝ) ≤ p.1 i := by
    intro i s p
    change lin _ p.1 ≤ _ ↔ _
    rw [lin_single]; push_cast; constructor <;> intro h <;> linarith
  have hopp : ∀ {i : ι} {s : ℚ} {p : S}, p ∈ (hcut S (Pi.single i (-1)) (-s)).opp ↔ p.1 i ≤ (s : ℝ) := by
    intro i s p
    change _ ≤ lin _ p.1 ↔ _
    rw [lin_single]; push_cast; constructor <;> intro h <;> linarith
  have hprec : ∀ (i : ι) {s t : ℚ}, s < t → Prec (affSpace S).W (hcut S (Pi.single i (-1)) (-t))
      (hcut S (Pi.single i (-1)) (-s)) := fun i s t h =>
    hS.prec_of (single_ne i (by norm_num)) (neg_lt_neg h)
  have hne : ∀ i, (Lo i).Nonempty := fun i =>
    ⟨((-(m : ℚ) : ℚ) : ℝ), _, rfl, M, hM, fun p hp => hside.2 (by push_cast; exact (hm' p hp i).1)⟩
  have hbd : ∀ i, BddAbove (Lo i) := by
    intro i
    refine ⟨m, ?_⟩
    rintro _ ⟨s, rfl, hw⟩
    by_contra hlt
    push Not at hlt
    have hlt' : (m : ℚ) < s := by exact_mod_cast hlt
    exact hx.not_both (hprec i hlt') hw ⟨M, hM, fun p hp => hopp.2 (by
      push_cast; exact (hm' p hp i).2)⟩
  let u : ι → ℝ := fun i => sSup (Lo i)
  have hup : ∀ i (t : ℚ), u i < t → ¬ Witness x (hcut S (Pi.single i (-1)) (-t)).side :=
    fun i t ht hw => (le_csSup (hbd i) ⟨t, rfl, hw⟩).not_gt ht
  have hlo : ∀ i (t : ℚ), (t : ℝ) < u i → ¬ Witness x (hcut S (Pi.single i (-1)) (-t)).opp := by
    intro i t ht hw
    obtain ⟨_, ⟨s, rfl, hs⟩, hts⟩ := exists_lt_of_lt_csSup (hne i) ht
    exact hx.not_both (hprec i (by exact_mod_cast hts)) hs hw
  have hflip : ∀ i (t : ℚ), (hcut S (Pi.single i 1) t).opp = (hcut S (Pi.single i (-1)) (-t)).side := by
    intro i t; ext p; rw [hside]
    change _ ≤ lin _ p.1 ↔ _
    rw [lin_single]; push_cast; rw [one_mul]
  -- every member accumulates at `u`
  have hacc : ∀ K ∈ x, u ∈ closure (Subtype.val '' K) := by
    intro K hK
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨l, r, hl⟩ := exists_rect_near u hε
    have : K ∩ inter (rect S l r) ∈ x := by
      refine hx.cuts hK rect_mem fun c hc => ?_
      obtain ⟨i, rfl | rfl⟩ := mem_rect.1 hc
      · rw [hflip]; exact hup i _ (hl i).2.2.1
      · exact hlo i _ (hl i).2.1
    obtain ⟨p, hp, hp'⟩ := (hx.boxes this).1
    refine ⟨_, ⟨p, hp, rfl⟩, ?_⟩
    rw [dist_comm, dist_eq_norm]
    refine (pi_norm_lt_iff hε).2 fun i => ?_
    have h1 := inter_rect.1 hp' i
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [(hl i).1, (hl i).2.2.2, h1.1, h1.2]
  have hsub : x ⊆ F S u := fun K hK => ⟨hx.boxes hK, hacc K hK⟩
  refine ⟨u, closure_mono (by rintro _ ⟨p, _, rfl⟩; exact p.2) (hacc M hM),
    hsub.antisymm fun J hJ => ?_⟩
  obtain ⟨L, hL, h1, h2⟩ := hS.good.directed J hJ.1 M (hx.boxes hM)
  rcases hx.finite_decision (hx.mono hM hL h2) hJ.1 h1 with h | ⟨G, _, hG, h3, h4⟩
  · exact h
  exfalso
  have hin : ∀ g ∈ G, ∃ O ∈ 𝓝 u, ∀ p : S, p.1 ∈ O → p ∈ g.2.side := by
    intro g hg
    obtain ⟨⟨a, ha, s, e1⟩, ⟨b, hb, t, e2⟩, -, -⟩ := hG g hg
    have hp := hG g hg
    rw [e1, e2] at hp
    have : lin a u ≤ s := closure_side_le (fun p hp => by
      have := hp.2 _ (List.mem_map_of_mem hg)
      rw [e1] at this; exact this) (hsub h3).2
    refine ⟨_, (isOpen_lt (continuous_lin b) continuous_const).mem_nhds
      (hS.prec_strict ha hb hp this), fun p hp => ?_⟩
    rw [e2]; exact le_of_lt (show lin b p.1 < t from hp)
  have hall : ∀ G' : List (Cut S × Cut S), (∀ g ∈ G', g ∈ G) →
      ∃ O ∈ 𝓝 u, ∀ p : S, p.1 ∈ O → p ∈ inter (G'.map Prod.snd) := by
    intro G'
    induction G' with
    | nil => exact fun _ => ⟨univ, Filter.univ_mem, fun p _ => by simp⟩
    | cons g G' ih =>
      intro h
      obtain ⟨O, hO, h5⟩ := ih fun g' hg' => h g' (by simp [hg'])
      obtain ⟨O', hO', h6⟩ := hin g (h g (by simp))
      exact ⟨O ∩ O', Filter.inter_mem hO hO', fun p hp => by
        rw [List.map_cons, inter_cons]; exact ⟨h6 p hp.2, h5 p hp.1⟩⟩
  obtain ⟨O, hO, h5⟩ := hall G fun _ h => h
  obtain ⟨_, hpO, p, hp, rfl⟩ := mem_closure_iff_nhds.1 hJ.2 O hO
  have : p ∈ J ∩ inter (G.map Prod.snd) := ⟨hp, h5 p hpO⟩
  rw [h4] at this
  exact this

/-- Theorem 7: old points give their ordinary families of containing boxes. -/
theorem F_old (p : S) : F S p.1 = pointFam (affSpace S) p := by
  ext K
  refine and_congr_right fun hK => ⟨fun h => ?_, fun h => subset_closure ⟨p, h, rfl⟩⟩
  obtain ⟨_, _, L, hL, rfl⟩ := hK
  intro c hc
  obtain ⟨a, _, s, rfl⟩ := hL c hc
  exact closure_side_le (fun q (hq : q ∈ inter L) => hq _ hc) h

/-- Theorem 7: the points of the closure of `S` correspond to the locating families. -/
noncomputable def Tails.equiv [Nontrivial ι] (hS : Tails S) :
    closure S ≃ Fam (affSpace S) :=
  Equiv.ofBijective (fun u => ⟨F S u.1, hS.F_loc u.2⟩)
    ⟨fun u v h => Subtype.ext (F_injective u.2 (Subtype.ext_iff.1 h)), fun x => by
      obtain ⟨u, hu, h⟩ := hS.eq_F x.2
      exact ⟨⟨u, hu⟩, Subtype.ext h.symm⟩⟩

end LinearStructures.Walls
