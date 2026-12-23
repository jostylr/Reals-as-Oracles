import LinearStructures.WallDensity

/-!
# Holes and the number of guards (Section 9)

Proposition 9.2 (when one guard suffices), Corollary 9.3 (finitely many punctures), Theorem 8
(round holes) and Proposition 9.4 (the bound of `n` guards is sharp).
-/

namespace LinearStructures.Walls

open Set Topology

section Generic

variable {S : Type*} {𝒮 : Space S} {x : Set (Set S)}

/-- Proposition 8.4 in the one-guard version. -/
theorem OneGuard.decision (h1 : OneGuard 𝒮 x) (hx : 𝒮.Loc x) {J K : Set S} (hK : K ∈ x)
    (hJ : J ∈ 𝒮.Box) (hJK : J ⊆ K) (hJx : J ∉ x) :
    ∃ D C, Prec 𝒮.W D C ∧ K ∩ D.side ∈ x ∧ J ∩ C.side = ∅ := by
  obtain ⟨hne, _, L, hL, rfl⟩ := hJ
  suffices ∀ M : List (Cut S), (∀ c ∈ M, c ∈ 𝒮.W) → ∀ K' ∈ x, K' ⊆ K → inter L ⊆ K' →
      K' ∩ inter M = inter L → ∃ D C, Prec 𝒮.W D C ∧ K ∩ D.side ∈ x ∧ inter L ∩ C.side = ∅ from
    this L hL K hK le_rfl hJK (inter_eq_right.2 hJK)
  intro M
  induction M with
  | nil => intro _ K' hK' _ _ h; exact (hJx (by rw [← h]; simpa using hK')).elim
  | cons a M ih =>
    intro hM K' hK' hsub hLK h
    have hLa : inter L ⊆ K' ∩ a.side := fun p hp => by
      rw [← h] at hp; exact ⟨hp.1, by simpa using hp.2 a (by simp)⟩
    by_cases ha : K' ∩ a.side ∈ x
    · refine ih (fun c hc => hM c (by simp [hc])) _ ha (inter_subset_left.trans hsub) hLa ?_
      rw [← h, inter_cons, inter_assoc]
    · obtain ⟨D, C, hp, h2, h3⟩ := h1 K' hK' a (hM a (by simp)) (hne.mono hLa) ha
      have hs : K' ∩ D.side ⊆ K ∩ D.side := inter_subset_inter_left _ hsub
      exact ⟨D, C, hp, hx.mono h2 (Space.box_side (hx.boxes hK) hp.inner_mem
        ((𝒮.geometry.inhabited _ (hx.boxes h2)).mono hs)) hs,
        subset_empty_iff.1 (h3 ▸ inter_subset_inter_left _ hLa)⟩

end Generic

variable {ι : Type*} [Fintype ι] {S : Set (ι → ℝ)}

theorem convex_le (b : ι → ℚ) (t : ℝ) : Convex ℝ {z | t ≤ lin b z} := by
  intro x hx y hy a c ha hc hac
  have hx : t ≤ lin b x := hx
  have hy : t ≤ lin b y := hy
  change t ≤ _
  rw [lin_add, lin_smul, lin_smul]
  calc t = a * t + c * t := by rw [← add_mul, hac, one_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hc)

/-- Strict separation of a point from a bounded set, by a rational form. -/
theorem exists_rat_separation {A : Set (ι → ℝ)} (hA : Bornology.IsBounded A) (hne : A.Nonempty)
    {u : ι → ℝ} (hu : u ∉ closure (convexHull ℝ A)) :
    ∃ a : ι → ℚ, a ≠ 0 ∧ ∃ s t : ℚ, s < t ∧ lin a u < s ∧ ∀ z ∈ A, (t : ℝ) < lin a z := by
  classical
  obtain ⟨f, c, h1, h2⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ A).closure
    isClosed_closure hu
  obtain ⟨R, hR⟩ := hA.exists_norm_le
  let R' : ℝ := max (max R ‖u‖) 1
  have hR' : 0 < R' := lt_of_lt_of_le one_pos (le_max_right _ _)
  let N : ℝ := Fintype.card ι + 1
  have hN : 0 < N := by positivity
  let γ : ℝ := c - f u
  have hγ : 0 < γ := by simp only [γ]; linarith
  let fc : ι → ℝ := fun i => f (Pi.single i 1)
  have hf : ∀ z, f z = ∑ i, fc i * z i := fun z => by
    conv_lhs => rw [pi_eq_sum_univ' z]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  obtain ⟨a, ha⟩ := exists_rat_near fc (show 0 < γ / (3 * (N * R')) by positivity)
  have herr : ∀ z, ‖z‖ ≤ R' → |lin a z - f z| < γ / 3 := by
    intro z hz
    rw [hf, lin, ← Finset.sum_sub_distrib]
    calc _ ≤ ∑ i, |(a i : ℝ) * z i - fc i * z i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : ι, γ / (3 * (N * R')) * R' := Finset.sum_le_sum fun i _ => by
          rw [← sub_mul, abs_mul]
          refine mul_le_mul ?_ ((norm_le_pi_norm z i).trans hz) (abs_nonneg _) (by positivity)
          exact (norm_le_pi_norm (rat a - fc) i).trans ha.le
      _ = Fintype.card ι * (γ / (3 * N)) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]; field_simp
      _ < N * (γ / (3 * N)) := by
          refine mul_lt_mul_of_pos_right ?_ (by positivity)
          simp [N]
      _ = γ / 3 := by field_simp
  have hu' := abs_lt.1 (herr u ((le_max_right _ _).trans (le_max_left _ _)))
  have hz' : ∀ z ∈ A, c - γ / 3 < lin a z := fun z hz => by
    have h3 := abs_lt.1 (herr z ((hR z hz).trans ((le_max_left _ _).trans (le_max_left _ _))))
    have h4 := h2 z (subset_closure (subset_convexHull ℝ A hz))
    linarith
  have hlt : lin a u < c - γ / 3 := by simp only [γ] at hu' ⊢; linarith
  obtain ⟨t, ht1, ht2⟩ := exists_rat_btwn hlt
  obtain ⟨s, hs1, hs2⟩ := exists_rat_btwn ht1
  refine ⟨a, fun e => ?_, s, t, by exact_mod_cast hs2, hs1, fun z hz => ht2.trans (hz' z hz)⟩
  obtain ⟨z, hz⟩ := hne
  have := hlt.trans (hz' z hz)
  simp [e, lin] at this

/-- Proposition 9.2: one guard suffices at `u` exactly when a box whose closed convex hull
contains `u` accumulates at `u`. -/
theorem Tails.oneGuard_iff [Nontrivial ι] (hS : Tails S) {u : ι → ℝ} (hu : u ∈ closure S) :
    OneGuard (affSpace S) (F S u) ↔ ∀ H ∈ (affSpace S).Box,
      u ∈ closure (convexHull ℝ (Subtype.val '' H)) → u ∈ closure (Subtype.val '' H) := by
  constructor
  · intro h H hH hc
    by_contra hn
    have hx := hS.F_loc hu
    obtain ⟨M, hM⟩ := hx.existence
    obtain ⟨L, hL, h1, h2⟩ := hS.good.directed H hH M (hx.boxes hM)
    obtain ⟨D, C, hp, h3, h4⟩ := h.decision hx (hx.mono hM hL h2) hH h1 fun h => hn h.2
    obtain ⟨⟨a, ha, s, rfl⟩, ⟨b, hb, t, rfl⟩, -, -⟩ := id hp
    have h5 := hS.prec_strict ha hb hp (closure_side_le (A := L ∩ (hcut S a s).side) (fun p hp => hp.2) h3.2)
    have h6 : closure (convexHull ℝ (Subtype.val '' H)) ⊆ {z | (t : ℝ) ≤ lin b z} := by
      refine closure_minimal (convexHull_min ?_ (convex_le b t))
        (isClosed_le continuous_const (continuous_lin b))
      rintro _ ⟨p, hp, rfl⟩
      by_contra hlt
      have : p ∈ H ∩ (hcut S b t).side := ⟨hp, (not_le.1 (show ¬ (t : ℝ) ≤ lin b p.1 from hlt)).le⟩
      rw [h4] at this
      exact this
    exact h5.not_ge (h6 hc)
  · intro h K hK c hc hne hn
    have hH := Space.box_side hK.1 hc hne
    have hu' : u ∉ closure (convexHull ℝ (Subtype.val '' (K ∩ c.side))) :=
      fun h' => hn ⟨hH, h _ hH h'⟩
    obtain ⟨a, ha, s, t, hst, h1, h2⟩ := exists_rat_separation hH.2.1 (hne.image _) hu'
    refine ⟨hcut S a s, hcut S a t, hS.prec_of ha hst, ?_, ?_⟩
    · have := F_keep (L := [hcut S a s]) hK (by simpa using hcut_mem ha s)
        ((isOpen_lt (continuous_lin a) continuous_const).mem_nhds h1)
        fun p (hp : lin a p.1 < s) => by simpa using (show p ∈ (hcut S a s).side from hp.le)
      simpa using this
    · rw [eq_empty_iff_forall_notMem]
      rintro p ⟨hp, hp'⟩
      exact (h2 _ (mem_image_of_mem _ hp)).not_ge hp'

/-- The closed convex hull of a box lies in every polyhedron whose trace it is. -/
theorem hull_sub_poly {P : List ((ι → ℚ) × ℚ)} :
    closure (convexHull ℝ (Subtype.val '' {p : S | p.1 ∈ poly P})) ⊆ poly P :=
  closure_minimal (convexHull_min (by rintro _ ⟨p, hp, rfl⟩; exact hp) (convex_poly P))
    (isClosed_poly P)

/-! ### Finitely many punctures -/

/-- The rational points outside `E`. -/
def ratMinus (E : Set (ι → ℝ)) : Set (ι → ℝ) := {z | z ∉ E ∧ ∃ q, z = rat q}

theorem tails_ratMinus {E : Set (ι → ℝ)} (hE : Bornology.IsBounded E) : Tails (ratMinus E) := by
  obtain ⟨R, hR⟩ := hE.exists_norm_le
  exact ⟨R, fun q hq => ⟨fun h => (hR _ h).not_gt hq, q, rfl⟩⟩

omit [Fintype ι] in
theorem rat_injective : Function.Injective (rat : (ι → ℚ) → ι → ℝ) := fun q q' h =>
  funext fun i => by have := congrFun h i; simpa [rat] using this

/-- Near a point of a polyhedron with another rational point, there are rational points of the
polyhedron avoiding a finite set. -/
theorem poly_avoid {P : List ((ι → ℚ) × ℚ)} {E : Set (ι → ℝ)} (hE : E.Finite) {u : ι → ℝ}
    (hu : u ∈ poly P) {h : ι → ℚ} (hh : rat h ∈ poly P) (hne : u ≠ rat h) {O : Set (ι → ℝ)}
    (hO : O ∈ 𝓝 u) : ∃ w, rat w ∈ O ∧ rat w ∈ poly P ∧ rat w ∉ E := by
  obtain ⟨O', hO'O, hO', huO'⟩ := mem_nhds_iff.1 hO
  obtain ⟨w, ⟨hw1, hw2⟩, hwP⟩ := poly_dense hu
    (Filter.inter_mem (hO'.mem_nhds huO') (isOpen_ne.mem_nhds hne))
  have hwh : w ≠ h := fun e => hw2 (by rw [e])
  let g : ℚ → ι → ℚ := fun t => w + t • (h - w)
  have hg : ∀ t : ℚ, rat (g t) = rat w + (t : ℝ) • rat (h - w) := fun t => (rat_add_smul _ _ _).symm
  have hcont : Continuous fun t : ℝ => rat w + t • rat (h - w) := by fun_prop
  have h1 : (fun t : ℝ => rat w + t • rat (h - w)) ⁻¹' O' ∈ 𝓝 (0 : ℝ) :=
    (hO'.preimage hcont).mem_nhds (by simpa using hw1)
  obtain ⟨δ, hδ, h2⟩ := Metric.mem_nhds_iff.1 h1
  have hinj : Function.Injective fun t : ℚ => rat (g t) := by
    intro t t' e
    have e' := rat_injective e
    have : (t - t') • (h - w) = 0 := by
      have := congrArg (· - w) e'
      simp only [g, add_sub_cancel_left] at this
      rw [sub_smul, this, sub_self]
    rcases smul_eq_zero.1 this with h | h
    · linarith
    · exact (hwh (sub_eq_zero.1 h).symm).elim
  have hinf : (Ioo (0 : ℚ) (min 1 (Classical.choose (exists_rat_btwn hδ)))).Infinite := by
    refine Ioo_infinite (lt_min one_pos ?_)
    exact_mod_cast (Classical.choose_spec (exists_rat_btwn hδ)).1
  obtain ⟨t, ht, htE⟩ := (hinf.sdiff (hE.preimage hinj.injOn)).nonempty
  have ht1 : (t : ℝ) < 1 := by exact_mod_cast ht.2.trans_le (min_le_left _ _)
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht.1
  have ht2 : (t : ℝ) < δ := lt_trans (by exact_mod_cast ht.2.trans_le (min_le_right _ _))
    (Classical.choose_spec (exists_rat_btwn hδ)).2
  refine ⟨g t, hO'O ?_, ?_, htE⟩
  · rw [hg]
    have h3 : (t : ℝ) ∈ Metric.ball 0 δ := by
      rw [mem_ball_zero_iff, Real.norm_of_nonneg ht0.le]; exact ht2
    exact h2 h3
  · rw [hg]
    have := convex_poly P hwP hh (sub_nonneg.2 ht1.le) ht0.le (by ring)
    convert this using 1
    ext i; simp [rat]; ring

/-- Corollary 9.3: deleting finitely many points from the rational points gives all real points,
even with one guard. -/
theorem punctured [Nontrivial ι] {E : Set (ι → ℝ)} (hE : E.Finite) :
    closure (ratMinus E) = univ ∧ ∀ u, OneGuard (affSpace (ratMinus E)) (F (ratMinus E) u) := by
  classical
  have hcl : closure (ratMinus E) = univ := by
    refine eq_univ_of_forall fun u => mem_closure_iff_nhds.2 fun O hO => ?_
    obtain ⟨h, hh⟩ : ∃ h : ι → ℚ, u ≠ rat h := by
      by_contra hc
      push Not at hc
      have := rat_injective ((hc 0).symm.trans (hc 1))
      exact zero_ne_one this
    obtain ⟨w, h1, _, h3⟩ := poly_avoid (P := []) hE (by simp [poly]) (by simp [poly]) hh hO
    exact ⟨_, h1, h3, w, rfl⟩
  refine ⟨hcl, fun u => ?_⟩
  have hS := tails_ratMinus hE.isBounded
  refine (hS.oneGuard_iff (hcl ▸ mem_univ u)).2 fun H hH hc => ?_
  obtain ⟨P, rfl⟩ := box_poly hH
  have huP := hull_sub_poly hc
  obtain ⟨⟨_, hp1, h, rfl⟩, hp⟩ := hH.1
  by_cases e : u = rat h
  · exact subset_closure ⟨⟨_, hp1, h, rfl⟩, hp, e.symm⟩
  refine mem_closure_iff_nhds.2 fun O hO => ?_
  obtain ⟨w, h1, h2, h3⟩ := poly_avoid hE huP hp e hO
  exact ⟨_, h1, ⟨_, h3, w, rfl⟩, h2, rfl⟩

/-! ### Round holes -/

/-- The squared Euclidean distance. -/
def sq (o z : ι → ℝ) : ℝ := ∑ i, (z i - o i) ^ 2

theorem continuous_sq (o : ι → ℝ) : Continuous (sq o) := by unfold sq; fun_prop

theorem sq_nonneg' (o z : ι → ℝ) : 0 ≤ sq o z := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem norm_sq_le (o z : ι → ℝ) : ‖z - o‖ ^ 2 ≤ sq o z := by
  have h : ‖z - o‖ ≤ Real.sqrt (sq o z) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    rw [Real.norm_eq_abs]
    refine Real.abs_le_sqrt ?_
    exact Finset.single_le_sum (f := fun i => (z i - o i) ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)
  calc _ ≤ Real.sqrt (sq o z) ^ 2 := by gcongr
    _ = _ := Real.sq_sqrt (sq_nonneg' o z)

/-- The closed ball of radius `r` about `o`. -/
def cball (o : ι → ℝ) (r : ℝ) : Set (ι → ℝ) := {z | sq o z ≤ r ^ 2}

theorem notMem_cball {o z : ι → ℝ} {r : ℝ} : z ∉ cball o r ↔ r ^ 2 < sq o z :=
  not_le (a := sq o z)

theorem cball_bounded (o : ι → ℝ) {r : ℝ} (hr : 0 < r) : Bornology.IsBounded (cball o r) := by
  refine (Metric.isBounded_closedBall (x := o) (r := r)).subset fun z hz => ?_
  rw [mem_closedBall_iff_norm]
  exact abs_le_of_sq_le_sq' ((norm_sq_le o z).trans hz) hr.le |>.2

/-- The expansion of the square along a segment. -/
theorem sq_segment (o u z : ι → ℝ) (t : ℝ) :
    sq o (u + t • (z - u)) = sq o u + 2 * t * ∑ i, (u i - o i) * (z i - u i) + t ^ 2 * sq u z := by
  simp only [sq, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem closure_exterior [Nonempty ι] (o : ι → ℝ) {r : ℝ} (hr : 0 < r) :
    closure (ratMinus (cball o r)) = {u | r ^ 2 ≤ sq o u} := by
  have hopen : IsOpen {z | r ^ 2 < sq o z} := isOpen_lt continuous_const (continuous_sq o)
  have hdense : ∀ u, r ^ 2 < sq o u → u ∈ closure (ratMinus (cball o r)) := by
    intro u hu
    refine mem_closure_iff_nhds.2 fun O hO => ?_
    obtain ⟨w, ⟨h1, h2⟩, _⟩ := exists_rat_aff u (Filter.inter_mem hO (hopen.mem_nhds hu))
    exact ⟨_, h1, notMem_cball.2 h2, w, rfl⟩
  apply Subset.antisymm
  · refine closure_minimal ?_ (isClosed_le continuous_const (continuous_sq o))
    rintro z ⟨h, -⟩
    exact (notMem_cball.1 h).le
  · intro u hu
    rw [← closure_closure]
    refine mem_closure_iff_seq_limit.2 ⟨fun n : ℕ => u + (1 / ((n : ℝ) + 1)) • (u - o), fun n => ?_, ?_⟩
    · refine hdense _ ?_
      have hu : r ^ 2 ≤ sq o u := hu
      have e : sq o (u + (1 / ((n : ℝ) + 1)) • (u - o)) = (1 + 1 / ((n : ℝ) + 1)) ^ 2 * sq o u := by
        simp only [sq, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [e]
      have h1 : 0 < 1 / ((n : ℝ) + 1) := by positivity
      have h2 : 0 < sq o u := lt_of_lt_of_le (by positivity) hu
      nlinarith [mul_pos h1 h2, mul_pos (mul_pos h1 h1) h2]
    · have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const (u - o)
      have h2 := h1.const_add u
      simpa using h2

/-- Theorem 8: removing the rational points of a closed ball of radius `r > 0` about any real
center gives exactly the points at distance at least `r`, even with one guard.  Rational rim
points are allowed. -/
theorem round_hole [Nontrivial ι] (o : ι → ℝ) {r : ℝ} (hr : 0 < r) {u : ι → ℝ}
    (hu : r ^ 2 ≤ sq o u) :
    OneGuard (affSpace (ratMinus (cball o r))) (F (ratMinus (cball o r)) u) := by
  have hS := tails_ratMinus (cball_bounded o hr)
  have hopen : IsOpen {z | r ^ 2 < sq o z} := isOpen_lt continuous_const (continuous_sq o)
  refine (hS.oneGuard_iff (by rw [closure_exterior o hr]; exact hu)).2 fun H hH hc => ?_
  obtain ⟨P, rfl⟩ := box_poly hH
  have huP := hull_sub_poly hc
  -- a point of the polyhedron in the open exterior is approached by the box
  have key : ∀ y ∈ poly P, r ^ 2 < sq o y → ∀ O ∈ 𝓝 y,
      ∃ p : ratMinus (cball o r), p.1 ∈ poly P ∧ p.1 ∈ O := by
    intro y hy hy' O hO
    obtain ⟨w, ⟨h1, h2⟩, h3⟩ := poly_dense hy (Filter.inter_mem hO (hopen.mem_nhds hy'))
    exact ⟨⟨_, notMem_cball.2 h2, w, rfl⟩, h3, h1⟩
  rcases hu.lt_or_eq with hlt | heq
  · refine mem_closure_iff_nhds.2 fun O hO => ?_
    obtain ⟨p, h1, h2⟩ := key u huP hlt O hO
    exact ⟨_, h2, p, h1, rfl⟩
  by_contra hn
  obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl u hn
  have hfar : ∀ p : ratMinus (cball o r), p.1 ∈ poly P → ρ ≤ ‖p.1 - u‖ := by
    intro p hp
    by_contra hlt
    exact hb (mem_ball_iff_norm.2 (not_le.1 hlt)) (subset_closure ⟨p, hp, rfl⟩)
  obtain ⟨R, hR⟩ := hH.2.1.exists_norm_le
  let M : ℝ := max (R + ‖u‖) ρ
  have hM : 0 < M := hρ.trans_le (le_max_right _ _)
  let t : ℝ := ρ / (2 * M)
  have ht : 0 < t := by positivity
  have ht1 : t ≤ 1 := by
    simp only [t]
    rw [div_le_one (by positivity)]
    linarith [le_max_right (R + ‖u‖) ρ]
  have hbound : ∀ p : ratMinus (cball o r), p.1 ∈ poly P →
      ∑ i, (u i - o i) * (p.1 i - u i) ≤ -(t * ρ ^ 2 / 2) := by
    intro p hp
    have h1 : ‖p.1 - u‖ ≤ M := (norm_sub_le _ _).trans
      ((add_le_add_left (hR _ ⟨p, hp, rfl⟩) _).trans (le_max_left _ _))
    have hyP : u + t • (p.1 - u) ∈ poly P := (convex_poly P).add_smul_sub_mem huP hp ⟨ht.le, ht1⟩
    have hy : sq o (u + t • (p.1 - u)) ≤ r ^ 2 := by
      by_contra hlt
      have hnear : Metric.ball u ρ ∈ 𝓝 (u + t • (p.1 - u)) := by
        refine Metric.isOpen_ball.mem_nhds (mem_ball_iff_norm.2 ?_)
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
        calc t * ‖p.1 - u‖ ≤ t * M := mul_le_mul_of_nonneg_left h1 ht.le
          _ = ρ / 2 := by simp only [t]; field_simp
          _ < ρ := by linarith
      obtain ⟨p', h2, h3⟩ := key _ hyP (not_le.1 hlt) _ hnear
      exact (hfar p' h2).not_gt (mem_ball_iff_norm.1 h3)
    rw [sq_segment, ← heq] at hy
    have h2 : ρ ^ 2 ≤ sq u p.1 := le_trans (by
      have := hfar p hp; gcongr) (norm_sq_le u p.1)
    have h3 : 2 * t * ∑ i, (u i - o i) * (p.1 i - u i) + t ^ 2 * ρ ^ 2 ≤ 0 := by
      nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg t)]
    have h4 : t * (2 * ∑ i, (u i - o i) * (p.1 i - u i) + t * ρ ^ 2) ≤ 0 := by nlinarith
    have h5 := nonpos_of_mul_nonpos_right h4 ht
    linarith
  let φ : (ι → ℝ) → ℝ := fun z => ∑ i, (u i - o i) * (z i - u i)
  have hφ : Continuous φ := by fun_prop
  have hconv : Convex ℝ {z | φ z ≤ -(t * ρ ^ 2 / 2)} := by
    intro x hx y hy a b ha hb hab
    have hx : φ x ≤ _ := hx
    have hy : φ y ≤ _ := hy
    change φ _ ≤ _
    have e : φ (a • x + b • y) = a * φ x + b * φ y := by
      simp only [φ, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination ((u i - o i) * u i) * hab
    rw [e]
    calc _ ≤ a * -(t * ρ ^ 2 / 2) + b * -(t * ρ ^ 2 / 2) :=
          add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      _ = _ := by rw [← add_mul, hab, one_mul]
  have h1 : u ∈ {z | φ z ≤ -(t * ρ ^ 2 / 2)} :=
    closure_minimal (convexHull_min (by rintro _ ⟨p, hp, rfl⟩; exact hbound p hp) hconv)
      (isClosed_le hφ continuous_const) hc
  have h2 : φ u ≤ -(t * ρ ^ 2 / 2) := h1
  have h3 : φ u = 0 := by simp [φ]
  have : 0 < t * ρ ^ 2 / 2 := by positivity
  linarith

/-! ### The bound is sharp -/

/-- The closed unit cube. -/
def cube : Set (ι → ℝ) := {z | ∀ i, |z i| ≤ 1}

theorem cube_bounded : Bornology.IsBounded (cube : Set (ι → ℝ)) := by
  refine (Metric.isBounded_closedBall (x := (0 : ι → ℝ)) (r := 1)).subset fun z hz => ?_
  rw [mem_closedBall_zero_iff]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).2 hz

/-- Fewer than `n` rational forms are all nonpositive in some nonzero direction with last
coordinate zero. -/
theorem exists_direction [DecidableEq ι] [Nontrivial ι] (k : ι) (B : List (ι → ℚ))
    (hB : B.length < Fintype.card ι) :
    ∃ v : ι → ℚ, v ≠ 0 ∧ v k = 0 ∧ ∀ b ∈ B, ∑ i, b i * v i ≤ 0 := by
  let J := {i // i ≠ k}
  have hJ : Fintype.card J = Fintype.card ι - 1 := by simp [J, Fintype.card_subtype_compl]
  have hn : 1 < Fintype.card ι := Fintype.one_lt_card
  let ext : (J → ℚ) →ₗ[ℚ] ι → ℚ :=
    { toFun := fun w i => if h : i ≠ k then w ⟨i, h⟩ else 0
      map_add' := fun w w' => by ext i; by_cases h : i = k <;> simp [h]
      map_smul' := fun c w => by ext i; by_cases h : i = k <;> simp [h] }
  have hext : Function.Injective ext := fun w w' h => by
    ext ⟨i, hi⟩
    have := congrFun h i
    simpa [ext, hi] using this
  have hk : ∀ w, ext w k = 0 := fun w => by simp [ext]
  let φ : (J → ℚ) →ₗ[ℚ] Fin B.length → ℚ :=
    { toFun := fun w j => ∑ i, B[j] i * ext w i
      map_add' := fun w w' => by
        ext j; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c w => by
        ext j; simp only [map_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
        exact Finset.sum_congr rfl fun i _ => by ring }
  have hφ : ∀ w, (∀ j, φ w j ≤ 0) → ∀ b ∈ B, ∑ i, b i * ext w i ≤ 0 := by
    intro w hw b hb
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
    exact hw ⟨j, hj⟩
  by_cases hinj : Function.Injective φ
  · have h1 := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
      hJ] at h1
    have h2 : Module.finrank ℚ (J → ℚ) = Module.finrank ℚ (Fin B.length → ℚ) := by
      rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
        Fintype.card_fin, hJ]; omega
    obtain ⟨w, hw⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h2).1 hinj
      fun _ => -1
    refine ⟨ext w, fun e => ?_, hk w, hφ w fun j => by rw [hw]; norm_num⟩
    have hw0 : w = 0 := hext (by rw [e, map_zero])
    have := congrFun hw ⟨0, by omega⟩
    rw [hw0, map_zero] at this
    norm_num at this
  · obtain ⟨w, hw, hw0⟩ : ∃ w, φ w = 0 ∧ w ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hinj ((injective_iff_map_eq_zero φ).2 hc)
    exact ⟨ext w, fun e => hw0 (hext (by rw [e, map_zero])), hk w, hφ w fun j => by rw [hw]; simp⟩

/-- Proposition 9.4: the bound of `n` guards is sharp, for the rational points outside the cube
and the family at the center of a face. -/
theorem sharp_bound [Nontrivial ι] :
    ∃ u ∈ closure (ratMinus (cube : Set (ι → ℝ))), ∀ m < Fintype.card ι,
      ¬ RefinesWith (affSpace (ratMinus cube)) m (F (ratMinus cube) u) := by
  classical
  obtain ⟨k, j, hkj⟩ := exists_pair_ne ι
  let S : Set (ι → ℝ) := ratMinus cube
  have hS : Tails S := tails_ratMinus cube_bounded
  let u : ι → ℚ := Pi.single k 1
  have huk : u k = 1 := by simp [u]
  have hui : ∀ i, i ≠ k → u i = 0 := fun i hi => by simp [u, hi]
  let l : ι → ℚ := fun i => if i = k then 1 else -2
  let r : ι → ℚ := fun _ => 2
  -- the box accumulates at `u` from above
  have hK : inter (rect S l r) ∈ F S (rat u) := by
    have : rat u ∈ closure (Subtype.val '' inter (rect S l r)) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨t, ht0, ht⟩ := exists_rat_btwn (lt_min hε one_pos)
      have ht1 := ht.trans_le (min_le_right _ _)
      have ht0' : (0 : ℚ) < t := by exact_mod_cast ht0
      have ht1' : t < 1 := by exact_mod_cast ht1
      let q : ι → ℚ := Pi.single k (1 + t)
      have hqk : q k = 1 + t := by simp [q]
      have hqi : ∀ i, i ≠ k → q i = 0 := fun i hi => by simp [q, hi]
      refine ⟨rat q, ⟨⟨rat q, fun h => ?_, q, rfl⟩, inter_rect.2 fun i => ?_, rfl⟩, ?_⟩
      · have := h k
        rw [rat, hqk, abs_le] at this
        push_cast at this
        linarith [this.2]
      · simp only [rat]
        by_cases hi : i = k
        · subst hi
          rw [hqk]; simp only [l, r, ite_true]
          constructor <;> exact_mod_cast (by linarith)
        · rw [hqi i hi]; simp only [l, r, hi, ite_false]; constructor <;> norm_num
      · rw [dist_comm, dist_eq_norm]
        refine (pi_norm_lt_iff hε).2 fun i => ?_
        rw [Pi.sub_apply]
        simp only [rat]
        by_cases hi : i = k
        · subst hi; rw [hqk, huk]; push_cast
          rw [add_sub_cancel_left, Real.norm_of_nonneg ht0.le]
          exact ht.trans_le (min_le_left _ _)
        · rw [hqi i hi, hui i hi]; simpa using hε
    exact ⟨rect_box (image_nonempty.1 (closure_nonempty_iff.1 ⟨_, this⟩)), this⟩
  have huS : rat u ∈ closure S :=
    closure_mono (by rintro _ ⟨p, _, rfl⟩; exact p.2) hK.2
  refine ⟨rat u, huS, fun m hm hR => ?_⟩
  have hk1 : (Pi.single k 1 : ι → ℚ) ≠ 0 := single_ne k one_ne_zero
  -- surviving points of the face
  have hface : ∀ v : ι → ℚ, v ≠ 0 → v k = 0 → ∃ c : ℚ, 0 < c ∧ ∃ p : S,
      p.1 = rat (u + c • v) ∧ p ∈ inter (rect S l r) ∩ (hcut S (Pi.single k 1) 1).side := by
    intro v hv hvk
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i => |v i|)
      ⟨k, Finset.mem_univ k⟩
    have hpos : 0 < |v i₀| := by
      obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
        by_contra h; push Not at h; exact hv (funext h)
      exact (abs_pos.2 hi).trans_le (hi₀ i (Finset.mem_univ i))
    have hi₀k : i₀ ≠ k := fun e => by rw [e, hvk] at hpos; simp at hpos
    refine ⟨3 / 2 / |v i₀|, by positivity, ⟨rat (u + (3 / 2 / |v i₀|) • v), fun h => ?_, _, rfl⟩,
      rfl, inter_rect.2 fun i => ?_, ?_⟩
    · have := h i₀
      simp only [rat, Pi.add_apply, Pi.smul_apply, hui i₀ hi₀k, zero_add, smul_eq_mul] at this
      have h1 : |3 / 2 / |v i₀| * v i₀| ≤ 1 := by exact_mod_cast this
      rw [abs_mul, abs_of_pos (by positivity : 0 < 3 / 2 / |v i₀|)] at h1
      rw [div_mul_cancel₀ _ hpos.ne'] at h1
      norm_num at h1
    · simp only [rat, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hi : i = k
      · subst hi; rw [huk, hvk]; simp only [l, r, ite_true]; constructor <;> norm_num
      · rw [hui i hi, zero_add]
        have h1 : |3 / 2 / |v i₀| * v i| ≤ 3 / 2 := by
          rw [abs_mul, abs_of_pos (by positivity : 0 < 3 / 2 / |v i₀|), div_mul_eq_mul_div,
            div_le_iff₀ hpos]
          exact mul_le_mul_of_nonneg_left (hi₀ i (Finset.mem_univ i)) (by norm_num)
        rw [abs_le] at h1
        simp only [l, r, hi, ite_false]
        exact ⟨Rat.cast_le.2 (by linarith [h1.1]), Rat.cast_le.2 (by linarith [h1.2])⟩
    · change lin _ (rat _) ≤ _
      rw [lin_single]
      simp [rat, huk, hvk]
  have hne : (inter (rect S l r) ∩ (hcut S (Pi.single k 1) 1).side).Nonempty := by
    obtain ⟨_, _, p, _, hp⟩ := hface (Pi.single j 1) (single_ne j one_ne_zero) (by simp [hkj])
    exact ⟨p, hp⟩
  rcases hR _ hK _ (hcut_mem hk1 1) hne with h | ⟨G, _, hlen, hG, h1, h2⟩
  · -- the piece stays away from `u`
    obtain ⟨_, ⟨p, hp, rfl⟩, hd⟩ := Metric.mem_closure_iff.1 h.2 1 one_pos
    rw [dist_comm, dist_eq_norm] at hd
    obtain ⟨hp1, hp2⟩ := hp
    have h3 : lin _ p.1 ≤ _ := hp2
    rw [lin_single] at h3
    push_cast at h3
    refine p.2.1 fun i => ?_
    by_cases hi : i = k
    · subst hi
      have h4 := (inter_rect.1 hp1 i).1
      simp only [l, ite_true] at h4
      push_cast at h4
      rw [abs_le]; constructor <;> linarith
    · have h4 := (norm_le_pi_norm (p.1 - rat u) i).trans_lt hd
      rw [Pi.sub_apply, rat, hui i hi, Real.norm_eq_abs] at h4
      simpa using h4.le
  · -- fewer than `n` guards leave a common direction
    have hb : ∀ g, ∃ (b : ι → ℚ) (t : ℚ), g ∈ G → g.2 = hcut S b t ∧ lin b (rat u) < t := by
      intro g
      by_cases hg : g ∈ G
      · obtain ⟨⟨a, ha, s, e1⟩, ⟨b, hb, t, e2⟩, -, -⟩ := hG g hg
        have hp := hG g hg
        rw [e1, e2] at hp
        refine ⟨b, t, fun _ => ⟨e2, hS.prec_strict ha hb hp (closure_side_le (fun p hp => ?_) h1.2)⟩⟩
        have := hp.2 _ (List.mem_map_of_mem hg)
        rw [e1] at this; exact this
      · exact ⟨0, 0, fun h => (hg h).elim⟩
    choose b t hbt using hb
    obtain ⟨v, hv, hvk, h3⟩ := exists_direction k (G.map b) (by simpa using hlen.trans_lt hm)
    obtain ⟨c, hc, p, hpe, hp⟩ := hface v hv hvk
    have : p ∈ inter (rect S l r) ∩ (hcut S (Pi.single k 1) 1).side ∩ inter (G.map Prod.snd) := by
      refine ⟨hp, fun C hC => ?_⟩
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hC
      obtain ⟨e, h4⟩ := hbt g hg
      rw [e]
      change lin _ p.1 ≤ _
      have h5 : ((∑ i, b g i * v i : ℚ) : ℝ) ≤ 0 := by
        exact_mod_cast h3 _ (List.mem_map_of_mem hg)
      rw [← lin_rat] at h5
      have hc' : (0 : ℝ) < c := by exact_mod_cast hc
      rw [hpe, ← rat_add_smul, lin_add, lin_smul]
      nlinarith
    rw [h2] at this
    exact this

end LinearStructures.Walls
