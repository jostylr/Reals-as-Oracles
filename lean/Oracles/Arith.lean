import Oracles.Proto

/-!
# Interval arithmetic, interval soundness, and arithmetic of proto-oracles
(Proposition 4.2, Lemma 7.1 and the rounding of Section 10 of `oracles_short.tex`)
-/

namespace Oracles

open Classical DedekindRelations OrderedFieldBase
open DedekindRelations.Relation (ofPoint)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

namespace Ivl

/-- `I + J`. -/
def add (I J : Ivl F) : Ivl F := ⟨I.lo + J.lo, I.hi + J.hi, add_le_add I.le J.le⟩

/-- `-I`. -/
def neg (I : Ivl F) : Ivl F := ⟨-I.hi, -I.lo, neg_le_neg I.le⟩

/-- `I · J`: the hull of the four products of ends. -/
def mul (I J : Ivl F) : Ivl F :=
  ⟨mulLo I.lo I.hi J.lo J.hi, mulHi I.lo I.hi J.lo J.hi, mulLo_le_mulHi _ _ _ _⟩

/-- `1 / I`, meaningful when `0 ∉ I`. -/
def inv (I : Ivl F) : Ivl F := Ivl.of I.lo⁻¹ I.hi⁻¹

/-- `I ∩ J`, meaningful when `I` meets `J`. -/
def inter (I J : Ivl F) : Ivl F := Ivl.of (max I.lo J.lo) (min I.hi J.hi)

@[ivl] theorem add_lo (I J : Ivl F) : (I.add J).lo = I.lo + J.lo := rfl
@[ivl] theorem add_hi (I J : Ivl F) : (I.add J).hi = I.hi + J.hi := rfl
@[ivl] theorem neg_lo (I : Ivl F) : I.neg.lo = -I.hi := rfl
@[ivl] theorem neg_hi (I : Ivl F) : I.neg.hi = -I.lo := rfl
@[ivl] theorem inter_lo (I J : Ivl F) : (I.inter J).lo = min (max I.lo J.lo) (min I.hi J.hi) := rfl
@[ivl] theorem inter_hi (I J : Ivl F) : (I.inter J).hi = max (max I.lo J.lo) (min I.hi J.hi) := rfl

theorem add_len (I J : Ivl F) : (I.add J).len = I.len + J.len := by ivl

theorem neg_len (I : Ivl F) : I.neg.len = I.len := by ivl

theorem mem_add {I J : Ivl F} {p q : F} (hp : p ∈ I) (hq : q ∈ J) : p + q ∈ I.add J := by ivl

theorem mem_neg {I : Ivl F} {p : F} (hp : p ∈ I) : -p ∈ I.neg := by ivl

theorem mem_mul {I J : Ivl F} {p q : F} (hp : p ∈ I) (hq : q ∈ J) : p * q ∈ I.mul J :=
  mul_mem_hull (mem_iff_bet.1 hp) (mem_iff_bet.1 hq)

theorem mem_inter {I J : Ivl F} {p : F} (hp : p ∈ I) (hq : p ∈ J) : p ∈ I.inter J := by
  have := I.le; have := J.le; ivl

theorem inter_subset_left {I J : Ivl F} (h : I.Meets J) : I.inter J ⊆ I := by
  have := I.le; have := J.le; ivl

theorem inter_subset_right {I J : Ivl F} (h : I.Meets J) : I.inter J ⊆ J := by
  have := I.le; have := J.le; ivl

/-- For `0 ∉ I`, `1 / I` runs from `1 / hi` to `1 / lo`. -/
theorem inv_ends {I : Ivl F} (h0 : (0 : F) ∉ I) : I.inv.lo = I.hi⁻¹ ∧ I.inv.hi = I.lo⁻¹ := by
  have hle := I.le
  have h : I.hi⁻¹ ≤ I.lo⁻¹ := by
    rcases lt_or_ge 0 I.lo with hpos | hneg
    · exact inv_anti₀ hpos hle
    · have hhi : I.hi < 0 := by ivl
      exact (inv_le_inv_of_neg hhi (by linarith)).2 hle
  simp [inv, Ivl.of, h]

theorem mem_inv {I : Ivl F} (h0 : (0 : F) ∉ I) {p : F} (hp : p ∈ I) : p⁻¹ ∈ I.inv := by
  obtain ⟨e1, e2⟩ := inv_ends h0
  have hle := I.le
  rw [mem_def, e1, e2]
  rcases lt_or_ge 0 I.lo with hpos | hneg
  · exact ⟨inv_anti₀ (by ivl) hp.2, inv_anti₀ hpos hp.1⟩
  · have hhi : I.hi < 0 := by ivl
    exact ⟨(inv_le_inv_of_neg hhi (by ivl)).2 hp.2, (inv_le_inv_of_neg (by ivl) (by ivl)).2 hp.1⟩

theorem prod_diff {u u' v v' M LI LJ : F} (hu : |u| ≤ M) (hv' : |v'| ≤ M) (h1 : |u - u'| ≤ LI)
    (h2 : |v - v'| ≤ LJ) : u * v - u' * v' ≤ M * (LI + LJ) := by
  have hM : 0 ≤ M := (abs_nonneg u).trans hu
  calc u * v - u' * v' = u * (v - v') + v' * (u - u') := by ring
    _ ≤ |u * (v - v')| + |v' * (u - u')| := add_le_add (le_abs_self _) (le_abs_self _)
    _ = |u| * |v - v'| + |v'| * |u - u'| := by rw [abs_mul, abs_mul]
    _ ≤ M * LJ + M * LI :=
        add_le_add (mul_le_mul hu h2 (abs_nonneg _) hM) (mul_le_mul hv' h1 (abs_nonneg _) hM)
    _ = M * (LI + LJ) := by ring

theorem mulHi_eq (a b c d : F) :
    ∃ u v, (u = a ∨ u = b) ∧ (v = c ∨ v = d) ∧ mulHi a b c d = u * v := by
  unfold mulHi
  rcases max_choice (max (a * c) (a * d)) (max (b * c) (b * d)) with h | h <;> rw [h]
  · rcases max_choice (a * c) (a * d) with h' | h' <;> rw [h']
    · exact ⟨_, _, Or.inl rfl, Or.inl rfl, rfl⟩
    · exact ⟨_, _, Or.inl rfl, Or.inr rfl, rfl⟩
  · rcases max_choice (b * c) (b * d) with h' | h' <;> rw [h']
    · exact ⟨_, _, Or.inr rfl, Or.inl rfl, rfl⟩
    · exact ⟨_, _, Or.inr rfl, Or.inr rfl, rfl⟩

theorem mulLo_eq (a b c d : F) :
    ∃ u v, (u = a ∨ u = b) ∧ (v = c ∨ v = d) ∧ mulLo a b c d = u * v := by
  unfold mulLo
  rcases min_choice (min (a * c) (a * d)) (min (b * c) (b * d)) with h | h <;> rw [h]
  · rcases min_choice (a * c) (a * d) with h' | h' <;> rw [h']
    · exact ⟨_, _, Or.inl rfl, Or.inl rfl, rfl⟩
    · exact ⟨_, _, Or.inl rfl, Or.inr rfl, rfl⟩
  · rcases min_choice (b * c) (b * d) with h' | h' <;> rw [h']
    · exact ⟨_, _, Or.inr rfl, Or.inl rfl, rfl⟩
    · exact ⟨_, _, Or.inr rfl, Or.inr rfl, rfl⟩

/-- If `M` bounds the absolute values of the elements of `I` and `J`, then
`|I · J| ≤ M (|I| + |J|)`. -/
theorem mul_len_le {I J : Ivl F} {M : F} (hI : ∀ p ∈ I, |p| ≤ M) (hJ : ∀ p ∈ J, |p| ≤ M) :
    (I.mul J).len ≤ M * (I.len + J.len) := by
  have hIle := I.le; have hJle := J.le
  have ha := hI I.lo (by ivl); have hb := hI I.hi (by ivl)
  have hc := hJ J.lo (by ivl); have hd := hJ J.hi (by ivl)
  obtain ⟨u, v, hu, hv, e1⟩ := mulHi_eq I.lo I.hi J.lo J.hi
  obtain ⟨u', v', hu', hv', e2⟩ := mulLo_eq I.lo I.hi J.lo J.hi
  show mulHi I.lo I.hi J.lo J.hi - mulLo I.lo I.hi J.lo J.hi ≤ M * (I.len + J.len)
  rw [e1, e2]
  refine prod_diff ?_ ?_ ?_ ?_
  · rcases hu with rfl | rfl <;> assumption
  · rcases hv' with rfl | rfl <;> assumption
  · rw [abs_le]; rcases hu with rfl | rfl <;> rcases hu' with rfl | rfl <;> ivl
  · rw [abs_le]; rcases hv with rfl | rfl <;> rcases hv' with rfl | rfl <;> ivl

/-- If `0 ∉ I` and `μ > 0` is below the absolute values of the elements of `I`, then
`|1 / I| ≤ |I| / μ²`. -/
theorem inv_len_le {I : Ivl F} (h0 : (0 : F) ∉ I) {μ : F} (hμ : 0 < μ) (h : ∀ p ∈ I, μ ≤ |p|) :
    I.inv.len ≤ I.len / μ ^ 2 := by
  obtain ⟨e1, e2⟩ := inv_ends h0
  have hle := I.le
  have ha := h I.lo (by ivl); have hb := h I.hi (by ivl)
  have hlo : I.lo ≠ 0 := fun h' => h0 (by ivl)
  have hhi : I.hi ≠ 0 := fun h' => h0 (by ivl)
  show I.inv.hi - I.inv.lo ≤ (I.hi - I.lo) / μ ^ 2
  rw [e1, e2, inv_sub_inv hlo hhi]
  refine div_le_div_of_nonneg_left (by linarith) (by positivity) ?_
  rcases lt_or_ge 0 I.lo with hpos | hneg
  · rw [abs_of_pos hpos] at ha
    rw [abs_of_pos (by linarith)] at hb
    nlinarith
  · have hhi' : I.hi < 0 := by ivl
    rw [abs_of_neg hhi'] at hb
    rw [abs_of_neg (by linarith)] at ha
    nlinarith

end Ivl

/-! ## Interval soundness (Lemma 7.1) -/

section Soundness

variable [Archimedean F] {x y : Relation F} {I J : Ivl F}

/-- Lemma 7.1.  `I + J` is an `(x + y)`-interval. -/
theorem rel_add (hI : x.rel I.lo I.hi) (hJ : y.rel J.lo J.hi) :
    (x + y).rel (I.add J).lo (I.add J).hi :=
  addFam_subset x y ⟨I.lo, I.hi, J.lo, J.hi, hI, hJ, I.le, J.le, rfl⟩

/-- Lemma 7.1.  `-I` is a `(-x)`-interval. -/
theorem rel_neg (hI : x.rel I.lo I.hi) : (-x).rel I.neg.lo I.neg.hi :=
  negFam_subset x ⟨I.lo, I.hi, hI, I.le, rfl⟩

/-- Lemma 7.1.  `I · J` is an `xy`-interval. -/
theorem rel_mul (hI : x.rel I.lo I.hi) (hJ : y.rel J.lo J.hi) :
    (x * y).rel (I.mul J).lo (I.mul J).hi :=
  mulFam_subset x y ⟨I.lo, I.hi, J.lo, J.hi, hI, hJ, I.le, J.le, rfl⟩

/-- Lemma 7.1.  If `0 ∉ I`, then `x ≠ 0̄`. -/
theorem ne_zero_of_rel (hI : x.rel I.lo I.hi) (h0 : (0 : F) ∉ I) : x ≠ 0 := by
  rintro rfl
  exact h0 (root_mem (Relation.ofPoint_isRoot 0) hI)

/-- Lemma 7.1.  If `0 ∉ I`, then `1 / I` is a `1/x`-interval. -/
theorem rel_inv (hI : x.rel I.lo I.hi) (h0 : (0 : F) ∉ I) : (x⁻¹).rel I.inv.lo I.inv.hi := by
  obtain ⟨e1, e2⟩ := Ivl.inv_ends h0
  rw [e1, e2]
  exact invFam_subset x ⟨I.lo, I.hi, hI, I.le, fun hb => h0 (Ivl.mem_iff_bet.2 hb), rfl⟩

/-- (D1) in the form used below: `I ∩ J` is an `x`-interval. -/
theorem rel_inter' (hI : x.rel I.lo I.hi) (hJ : x.rel J.lo J.hi) :
    x.rel (I.inter J).lo (I.inter J).hi := by
  obtain ⟨K, h1, h2, hK⟩ := rel_inter hI hJ
  have hm := rel_meets hI hJ
  have := I.le; have := J.le
  have e1 : (I.inter J).lo = K.lo := by ivl
  have e2 : (I.inter J).hi = K.hi := by ivl
  rw [e1, e2]; exact hK

end Soundness

/-! ## Outward rounding (Section 10) -/

/-- Outward rounding: an interval with ends in `D` containing `K`, longer by less than `2ε`. -/
theorem exists_round (D : Set F) [IsBase D] (K : Ivl F) {ε : F} (hε : 0 < ε) :
    ∃ K' : Ivl F, K'.In D ∧ K ⊆ K' ∧ K'.len < K.len + 2 * ε := by
  obtain ⟨s, hs, hs1, hs2⟩ := exists_base_between D (show K.lo - ε < K.lo by linarith)
  obtain ⟨t, ht, ht1, ht2⟩ := exists_base_between D (show K.hi < K.hi + ε by linarith)
  have := K.le
  exact ⟨⟨s, t, by linarith⟩, ⟨hs, ht⟩, by ivl, by ivl⟩

/-! ## Arithmetic of fine generators (Proposition 4.2) -/

namespace FineGen

variable [Archimedean F] {x y : Relation F} (Gx Gy : FineGen F)
  (hx : ∀ I ∈ Gx.outputs, x.rel I.lo I.hi) (hy : ∀ J ∈ Gy.outputs, y.rel J.lo J.hi)

/-- `G_{x+y}(ε) = G_x(ε/2) + G_y(ε/2)`. -/
noncomputable def add : FineGen F :=
  ofRel (x + y) (fun ε => {K | ∃ I ∈ Gx.out (ε / 2), ∃ J ∈ Gy.out (ε / 2), K = I.add J})
    (fun ε hε => by
      obtain ⟨I, hI⟩ := Gx.nonempty (ε / 2) (by linarith)
      obtain ⟨J, hJ⟩ := Gy.nonempty (ε / 2) (by linarith)
      exact ⟨_, I, hI, J, hJ, rfl⟩)
    (fun ε hε K hK => by
      obtain ⟨I, hI, J, hJ, rfl⟩ := hK
      have := Gx.short _ (by linarith) I hI
      have := Gy.short _ (by linarith) J hJ
      rw [Ivl.add_len]; linarith)
    (fun ε hε K hK => by
      obtain ⟨I, hI, J, hJ, rfl⟩ := hK
      exact rel_add (hx I ⟨_, by linarith, hI⟩) (hy J ⟨_, by linarith, hJ⟩))

/-- Proposition 4.2.  `G_{x+y}` generates `x + y`. -/
theorem add_rel : (add Gx Gy hx hy).rel = x + y := ofRel_rel _ _ _ _ _

/-- `G_{-x}(ε) = -G_x(ε)`. -/
noncomputable def neg : FineGen F :=
  ofRel (-x) (fun ε => {K | ∃ I ∈ Gx.out ε, K = I.neg})
    (fun ε hε => by obtain ⟨I, hI⟩ := Gx.nonempty ε hε; exact ⟨_, I, hI, rfl⟩)
    (fun ε hε K hK => by
      obtain ⟨I, hI, rfl⟩ := hK
      rw [Ivl.neg_len]; exact Gx.short ε hε I hI)
    (fun ε hε K hK => by
      obtain ⟨I, hI, rfl⟩ := hK
      exact rel_neg (hx I ⟨ε, hε, hI⟩))

/-- Proposition 4.2.  `G_{-x}` generates `-x`. -/
theorem neg_rel : (neg Gx hx).rel = -x := ofRel_rel _ _ _ _ _

/-- A bound for the inclusive `1`-halo of an interval is at least `1`. -/
theorem one_le_bound {P0 : Ivl F} {M : F} (hM : ∀ p ∈ P0.pad 1, |p| ≤ M) : 1 ≤ M := by
  have h1 := hM (P0.lo - 1) (by have := P0.le; ivl)
  have h2 := hM (P0.hi + 1) (by have := P0.le; ivl)
  rw [abs_le] at h1 h2
  have := P0.le
  linarith

/-- `G_{xy}(ε) = G_x(ε') · G_y(ε')` with `ε' = min(1, ε / (2M))`, where `M` bounds the absolute
values of the elements of the inclusive `1`-halos of `P₀` and `Q₀`, and every output of `G_x`
meets `P₀` and every output of `G_y` meets `Q₀`. -/
noncomputable def mul (P0 Q0 : Ivl F) (M : F) (hP0 : ∀ I ∈ Gx.outputs, I.Meets P0)
    (hQ0 : ∀ J ∈ Gy.outputs, J.Meets Q0) (hMP : ∀ p ∈ P0.pad 1, |p| ≤ M)
    (hMQ : ∀ p ∈ Q0.pad 1, |p| ≤ M) : FineGen F :=
  ofRel (x * y)
    (fun ε => {K | ∃ I ∈ Gx.out (min 1 (ε / (2 * M))), ∃ J ∈ Gy.out (min 1 (ε / (2 * M))),
      K = I.mul J})
    (fun ε hε => by
      have hM := one_le_bound hMP
      have hε' : 0 < min 1 (ε / (2 * M)) := lt_min one_pos (by positivity)
      obtain ⟨I, hI⟩ := Gx.nonempty _ hε'
      obtain ⟨J, hJ⟩ := Gy.nonempty _ hε'
      exact ⟨_, I, hI, J, hJ, rfl⟩)
    (fun ε hε K hK => by
      have hM := one_le_bound hMP
      have hε' : 0 < min 1 (ε / (2 * M)) := lt_min one_pos (by positivity)
      obtain ⟨I, hI, J, hJ, rfl⟩ := hK
      have hIl := Gx.short _ hε' I hI
      have hJl := Gy.short _ hε' J hJ
      have hIm := hP0 I ⟨_, hε', hI⟩
      have hJm := hQ0 J ⟨_, hε', hJ⟩
      have h1 : min 1 (ε / (2 * M)) ≤ 1 := min_le_left _ _
      have h2 : min 1 (ε / (2 * M)) ≤ ε / (2 * M) := min_le_right _ _
      have hIM : ∀ p ∈ I, |p| ≤ M := fun p hp => hMP p (by ivl)
      have hJM : ∀ p ∈ J, |p| ≤ M := fun p hp => hMQ p (by ivl)
      refine (Ivl.mul_len_le hIM hJM).trans_lt ?_
      have h3 : I.len + J.len < 2 * (ε / (2 * M)) := by linarith
      calc M * (I.len + J.len) < M * (2 * (ε / (2 * M))) :=
            mul_lt_mul_of_pos_left h3 (by linarith)
        _ = ε := by field_simp)
    (fun ε hε K hK => by
      have hM := one_le_bound hMP
      have hε' : 0 < min 1 (ε / (2 * M)) := lt_min one_pos (by positivity)
      obtain ⟨I, hI, J, hJ, rfl⟩ := hK
      exact rel_mul (hx I ⟨_, hε', hI⟩) (hy J ⟨_, hε', hJ⟩))

/-- Proposition 4.2.  `G_{xy}` generates `xy`. -/
theorem mul_rel (P0 Q0 : Ivl F) (M : F) (hP0 : ∀ I ∈ Gx.outputs, I.Meets P0)
    (hQ0 : ∀ J ∈ Gy.outputs, J.Meets Q0) (hMP : ∀ p ∈ P0.pad 1, |p| ≤ M)
    (hMQ : ∀ p ∈ Q0.pad 1, |p| ≤ M) :
    (mul Gx Gy hx hy P0 Q0 M hP0 hQ0 hMP hMQ).rel = x * y := ofRel_rel _ _ _ _ _

/-- The facts behind the reciprocal: for an `x`-interval `P*` not containing `0`, with `μ` the
smaller of the absolute values of its ends, and an `x`-interval `I` shorter than `ε μ²`, the
interval `1 / (I ∩ P*)` is a `1/x`-interval shorter than `ε`. -/
theorem inv_aux {Ps I : Ivl F} (hPs : x.rel Ps.lo Ps.hi) (h0 : (0 : F) ∉ Ps)
    (hI : x.rel I.lo I.hi) {ε : F} (hlen : I.len < ε * (min |Ps.lo| |Ps.hi|) ^ 2) :
    (x⁻¹).rel (I.inter Ps).inv.lo (I.inter Ps).inv.hi ∧ (I.inter Ps).inv.len < ε := by
  have hm := rel_meets hI hPs
  have hsub := Ivl.inter_subset_right hm
  have hsub' := Ivl.inter_subset_left hm
  have hPle := Ps.le
  have h0' : (0 : F) ∉ I.inter Ps := fun h => h0 (by ivl)
  have hμ : 0 < min |Ps.lo| |Ps.hi| :=
    lt_min (abs_pos.2 fun h => h0 (by ivl)) (abs_pos.2 fun h => h0 (by ivl))
  have hbd : ∀ p ∈ I.inter Ps, min |Ps.lo| |Ps.hi| ≤ |p| := by
    intro p hp
    have hpP : p ∈ Ps := by ivl
    rcases lt_or_ge 0 Ps.lo with hpos | hneg
    · have : 0 < p := by ivl
      rw [abs_of_pos this]
      exact (min_le_left _ _).trans (by rw [abs_of_pos hpos]; ivl)
    · have hhi : Ps.hi < 0 := by ivl
      have : p < 0 := by ivl
      rw [abs_of_neg this]
      exact (min_le_right _ _).trans (by rw [abs_of_neg hhi]; ivl)
  refine ⟨rel_inv (rel_inter' hI hPs) h0', (Ivl.inv_len_le h0' hμ hbd).trans_lt ?_⟩
  rw [div_lt_iff₀ (by positivity)]
  have : (I.inter Ps).len ≤ I.len := by ivl
  linarith

/-- `G_{1/x}(ε) = 1 / (G_x(ε μ²) ∩ P*)`. -/
noncomputable def inv (Ps : Ivl F) (hPs : x.rel Ps.lo Ps.hi) (h0 : (0 : F) ∉ Ps) : FineGen F :=
  ofRel x⁻¹
    (fun ε => {K | ∃ I ∈ Gx.out (ε * (min |Ps.lo| |Ps.hi|) ^ 2), K = (I.inter Ps).inv})
    (fun ε hε => by
      have hμ : 0 < min |Ps.lo| |Ps.hi| :=
        lt_min (abs_pos.2 fun h => h0 (by have := Ps.le; ivl))
          (abs_pos.2 fun h => h0 (by have := Ps.le; ivl))
      obtain ⟨I, hI⟩ := Gx.nonempty (ε * (min |Ps.lo| |Ps.hi|) ^ 2) (by positivity)
      exact ⟨_, I, hI, rfl⟩)
    (fun ε hε K hK => by
      have hμ : 0 < min |Ps.lo| |Ps.hi| :=
        lt_min (abs_pos.2 fun h => h0 (by have := Ps.le; ivl))
          (abs_pos.2 fun h => h0 (by have := Ps.le; ivl))
      obtain ⟨I, hI, rfl⟩ := hK
      have hpos : 0 < ε * (min |Ps.lo| |Ps.hi|) ^ 2 := by positivity
      exact (inv_aux hPs h0 (hx I ⟨_, hpos, hI⟩) (Gx.short _ hpos I hI)).2)
    (fun ε hε K hK => by
      have hμ : 0 < min |Ps.lo| |Ps.hi| :=
        lt_min (abs_pos.2 fun h => h0 (by have := Ps.le; ivl))
          (abs_pos.2 fun h => h0 (by have := Ps.le; ivl))
      obtain ⟨I, hI, rfl⟩ := hK
      have hpos : 0 < ε * (min |Ps.lo| |Ps.hi|) ^ 2 := by positivity
      exact (inv_aux hPs h0 (hx I ⟨_, hpos, hI⟩) (Gx.short _ hpos I hI)).1)

/-- Proposition 4.2.  `G_{1/x}` generates `1/x`. -/
theorem inv_rel (Ps : Ivl F) (hPs : x.rel Ps.lo Ps.hi) (h0 : (0 : F) ∉ Ps) :
    (inv Gx hx Ps hPs h0).rel = x⁻¹ := ofRel_rel _ _ _ _ _

/-- Section 10.  Run a generator with target `ε / 2` and round its output outward to ends in
`D`, with width `ε / 4`. -/
def round (D : Set F) [IsBase D] : FineGen F :=
  ofRel x (fun ε => {K | K.In D ∧ ∃ J ∈ Gx.out (ε / 2), J ⊆ K ∧ K.len < J.len + 2 * (ε / 4)})
    (fun ε hε => by
      obtain ⟨J, hJ⟩ := Gx.nonempty (ε / 2) (by linarith)
      obtain ⟨K, hK, h1, h2⟩ := exists_round D J (show 0 < ε / 4 by linarith)
      exact ⟨K, hK, J, hJ, h1, h2⟩)
    (fun ε hε K hK => by
      obtain ⟨-, J, hJ, -, h2⟩ := hK
      have := Gx.short _ (by linarith) J hJ
      linarith)
    (fun ε hε K hK => by
      obtain ⟨-, J, hJ, h1, -⟩ := hK
      exact rel_mono (hx J ⟨_, by linarith, hJ⟩) h1)

/-- Section 10.  The rounded generator has outputs with ends in `D` and generates the same
relation. -/
theorem round_in (D : Set F) [IsBase D] : (round Gx hx D).In D := by
  rintro K ⟨ε, hε, hK, -⟩; exact hK

theorem round_rel (D : Set F) [IsBase D] : (round Gx hx D).rel = x := ofRel_rel _ _ _ _ _

end FineGen

/-- Proposition 4.2.  If a fine generator generates `z`, the complete oracle `R_G` has relation
`z`.  With the generators above this gives complete oracles computing `x + y`, `-x`, `xy` and
`1/x`; the result depends only on the relations, so equivalent inputs give equivalent outputs. -/
theorem FineGen.oracle_rel_eq [Archimedean F] {D : Set F} [IsBase D] {G : FineGen F}
    (hD : G.In D) {z : Relation F} (hz : G.rel = z) :
    (FineGen.oracle hD).rel (FineGen.oracle_isComplete hD).toIsProto = z := by
  rw [FineGen.oracle_rel, hz]

/-- For a proto-oracle with relation `x ≠ 0̄` there is a prophecy not containing `0`
(found by the certification search for `0 ∣ 0`). -/
theorem OracleType.exists_pro_not_mem_zero [Archimedean F] {D : Set F} [IsBase D]
    {R : OracleType D} (h : R.IsProto) (hx : R.rel h ≠ 0) : ∃ P ∈ R.Pro, (0 : F) ∉ P := by
  by_contra hcon
  push Not at hcon
  refine hx (Oracles.isRoot_iff.1 ((OracleType.rel_iff h (I := Ivl.pt 0)).2 fun P hP => ?_))
  have := hcon P hP
  ivl

end Oracles
