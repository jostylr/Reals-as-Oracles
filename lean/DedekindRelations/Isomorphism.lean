import DedekindRelations.Dedekind

/-!
# The isomorphism theorem (Section 12.3 of the paper)

An order isomorphism between two ordered fields that fixes a common dense subfield respects
the arithmetic.  The paper applies this to the bijection between relations and Dedekind
cuts.  Here it is also used to identify `F̄` with Mathlib's real numbers.
-/

namespace DedekindRelations

open Classical OrderedFieldBase

set_option linter.unusedSectionVars false

section General

variable {F K L : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [Field L] [LinearOrder L] [IsStrictOrderedRing L]

/-- One inequality for sums. -/
theorem not_add_lt_of_dense (i : F →+* K) (j : F →+* L) (hi : StrictMono i)
    (di : ∀ x y : K, x < y → ∃ q, x < i q ∧ i q < y)
    (dj : ∀ x y : L, x < y → ∃ q, x < j q ∧ j q < y)
    (φ : K ≃o L) (hφ : ∀ q, φ (i q) = j q) (x y : K) : ¬ φ x + φ y < φ (x + y) := by
  intro hlt
  obtain ⟨r, hr1, hr2⟩ := dj _ _ hlt
  have h1 : i r < x + y := by rw [← hφ] at hr2; exact φ.lt_iff_lt.1 hr2
  obtain ⟨a, ha1, ha2⟩ := di (i r - y) x (by linarith)
  obtain ⟨c, hc1, hc2⟩ := di (i r - i a) y (by linarith)
  have h2 : i r < i (a + c) := by rw [map_add]; linarith
  have h3 : r < a + c := hi.lt_iff_lt.1 h2
  have h4 : j a < φ x := by rw [← hφ]; exact φ.lt_iff_lt.2 ha2
  have h5 : j c < φ y := by rw [← hφ]; exact φ.lt_iff_lt.2 hc2
  have hj : StrictMono j := by
    intro p q hpq
    rw [← hφ, ← hφ]; exact φ.lt_iff_lt.2 (hi hpq)
  have h6 : j r < j (a + c) := hj h3
  rw [map_add] at h6
  linarith

/-- One inequality for products of positive elements. -/
theorem not_mul_lt_of_dense (i : F →+* K) (j : F →+* L) (hi : StrictMono i)
    (di : ∀ x y : K, x < y → ∃ q, x < i q ∧ i q < y)
    (dj : ∀ x y : L, x < y → ∃ q, x < j q ∧ j q < y)
    (φ : K ≃o L) (hφ : ∀ q, φ (i q) = j q) {x y : K} (hx : 0 < x) (hy : 0 < y) :
    ¬ φ x * φ y < φ (x * y) := by
  intro hlt
  have hj : StrictMono j := by
    intro p q hpq
    rw [← hφ, ← hφ]; exact φ.lt_iff_lt.2 (hi hpq)
  have hφ0 : φ 0 = 0 := by simpa using hφ 0
  have hφx : 0 < φ x := by rw [← hφ0]; exact φ.lt_iff_lt.2 hx
  have hφy : 0 < φ y := by rw [← hφ0]; exact φ.lt_iff_lt.2 hy
  obtain ⟨r, hr1, hr2⟩ := dj _ _ hlt
  have h1 : i r < x * y := by rw [← hφ] at hr2; exact φ.lt_iff_lt.1 hr2
  have h1' : i r / y < x := by rw [div_lt_iff₀ hy]; exact h1
  obtain ⟨a, ha1, ha2⟩ := di (max 0 (i r / y)) x (max_lt hx h1')
  have ha0 : 0 < i a := lt_of_le_of_lt (le_max_left _ _) ha1
  have ha3 : i r / y < i a := lt_of_le_of_lt (le_max_right _ _) ha1
  have ha4 : i r / i a < y := by
    rw [div_lt_iff₀ hy] at ha3
    rw [div_lt_iff₀ ha0]; linarith [mul_comm (i a) y]
  obtain ⟨c, hc1, hc2⟩ := di (max 0 (i r / i a)) y (max_lt hy ha4)
  have hc0 : 0 < i c := lt_of_le_of_lt (le_max_left _ _) hc1
  have hc3 : i r / i a < i c := lt_of_le_of_lt (le_max_right _ _) hc1
  have h2 : i r < i (a * c) := by
    rw [map_mul]
    rw [div_lt_iff₀ ha0] at hc3
    linarith [mul_comm (i a) (i c)]
  have h3 : r < a * c := hi.lt_iff_lt.1 h2
  have ha_pos : 0 < a := by
    have : i 0 < i a := by simpa using ha0
    exact hi.lt_iff_lt.1 this
  have hc_pos : 0 < c := by
    have : i 0 < i c := by simpa using hc0
    exact hi.lt_iff_lt.1 this
  have h4 : j a < φ x := by rw [← hφ]; exact φ.lt_iff_lt.2 ha2
  have h5 : j c < φ y := by rw [← hφ]; exact φ.lt_iff_lt.2 hc2
  have hja : 0 < j a := by simpa using hj ha_pos
  have hjc : 0 < j c := by simpa using hj hc_pos
  have h6 : j r < j (a * c) := hj h3
  rw [map_mul] at h6
  have h7 : j a * j c < φ x * φ y := mul_lt_mul'' h4 h5 hja.le hjc.le
  linarith

variable (i : F →+* K) (j : F →+* L) (hi : StrictMono i)
  (di : ∀ x y : K, x < y → ∃ q, x < i q ∧ i q < y)
  (dj : ∀ x y : L, x < y → ∃ q, x < j q ∧ j q < y)
  (φ : K ≃o L) (hφ : ∀ q, φ (i q) = j q)
include hi di dj hφ

theorem orderIso_map_add (x y : K) : φ (x + y) = φ x + φ y := by
  have hj : StrictMono j := by
    intro p q hpq
    rw [← hφ, ← hφ]; exact φ.lt_iff_lt.2 (hi hpq)
  have hφ' : ∀ q, φ.symm (j q) = i q := fun q => by rw [← hφ, φ.symm_apply_apply]
  have h1 := not_add_lt_of_dense i j hi di dj φ hφ x y
  have h2 := not_add_lt_of_dense j i hj dj di φ.symm hφ' (φ x) (φ y)
  simp only [φ.symm_apply_apply] at h2
  have h3 : ¬ φ (x + y) < φ x + φ y := fun h => h2 (by
    rw [← φ.lt_iff_lt, φ.apply_symm_apply]; exact h)
  exact le_antisymm (not_lt.1 h1) (not_lt.1 h3)

theorem orderIso_map_zero : φ 0 = 0 := by simpa using hφ 0

theorem orderIso_map_neg (x : K) : φ (-x) = -φ x := by
  have h := orderIso_map_add i j hi di dj φ hφ x (-x)
  rw [add_neg_cancel, orderIso_map_zero i j hi di dj φ hφ] at h
  linarith

theorem orderIso_map_mul_of_pos {x y : K} (hx : 0 < x) (hy : 0 < y) :
    φ (x * y) = φ x * φ y := by
  have hj : StrictMono j := by
    intro p q hpq
    rw [← hφ, ← hφ]; exact φ.lt_iff_lt.2 (hi hpq)
  have hφ' : ∀ q, φ.symm (j q) = i q := fun q => by rw [← hφ, φ.symm_apply_apply]
  have hφ0 := orderIso_map_zero i j hi di dj φ hφ
  have hφx : 0 < φ x := by rw [← hφ0]; exact φ.lt_iff_lt.2 hx
  have hφy : 0 < φ y := by rw [← hφ0]; exact φ.lt_iff_lt.2 hy
  have h1 := not_mul_lt_of_dense i j hi di dj φ hφ hx hy
  have h2 := not_mul_lt_of_dense j i hj dj di φ.symm hφ' hφx hφy
  simp only [φ.symm_apply_apply] at h2
  have h3 : ¬ φ (x * y) < φ x * φ y := fun h => h2 (by
    rw [← φ.lt_iff_lt, φ.apply_symm_apply]; exact h)
  exact le_antisymm (not_lt.1 h1) (not_lt.1 h3)

theorem orderIso_map_mul (x y : K) : φ (x * y) = φ x * φ y := by
  have hφ0 := orderIso_map_zero i j hi di dj φ hφ
  have hneg := orderIso_map_neg i j hi di dj φ hφ
  have hpos := fun {x y : K} (hx : 0 < x) (hy : 0 < y) =>
    orderIso_map_mul_of_pos i j hi di dj φ hφ hx hy
  have h1 : ∀ x y : K, 0 < y → φ (x * y) = φ x * φ y := by
    intro x y hy
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have := hpos (neg_pos.2 hx) hy
      rw [neg_mul, hneg, hneg] at this
      linarith
    · simp [hφ0]
    · exact hpos hx hy
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · have := h1 x (-y) (neg_pos.2 hy)
    rw [mul_neg, hneg, hneg] at this
    linarith
  · simp [hφ0]
  · exact h1 x y hy

/-- Theorem 10, general form: an order isomorphism of ordered fields that fixes a common dense
subfield is an isomorphism of ordered fields. -/
def orderRingIsoOfDense : K ≃+*o L where
  toFun := φ
  invFun := φ.symm
  left_inv := φ.left_inv
  right_inv := φ.right_inv
  map_mul' := orderIso_map_mul i j hi di dj φ hφ
  map_add' := orderIso_map_add i j hi di dj φ hφ
  map_le_map_iff' := φ.map_rel_iff

end General

/-! ## Application to the relations -/

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Archimedean F]

/-- Theorem 10: an order isomorphism from `F̄` to an ordered field `L` containing `F` as a dense
subfield, that sends `q̄` to `q`, is an isomorphism of ordered fields.  In the paper, `L` is the
field of Dedekind cuts and the isomorphism is the canonical bijection, which preserves order
by `Relation.lt_iff_ltSet_ssubset`. -/
noncomputable def Relation.orderRingIso {L : Type*} [Field L] [LinearOrder L]
    [IsStrictOrderedRing L] (j : F →+* L)
    (dj : ∀ x y : L, x < y → ∃ q, x < j q ∧ j q < y)
    (φ : Relation F ≃o L) (hφ : ∀ q, φ (Relation.ofPoint q) = j q) : Relation F ≃+*o L :=
  orderRingIsoOfDense Relation.ofPointHom j (fun _ _ h => Relation.ofPoint_lt_ofPoint.2 h)
    (fun _ _ h => Relation.exists_ofPoint_between h) dj φ hφ

/-! ## The real numbers -/

namespace Relation

theorem not_isLUB_empty (a : Relation F) : ¬ IsLUB (∅ : Set (Relation F)) a := by
  intro h
  have := h.2 (show a - 1 ∈ upperBounds (∅ : Set (Relation F)) by simp [upperBounds])
  linarith

theorem not_isGLB_empty (a : Relation F) : ¬ IsGLB (∅ : Set (Relation F)) a := by
  intro h
  have := h.2 (show a + 1 ∈ lowerBounds (∅ : Set (Relation F)) by simp [lowerBounds])
  linarith

theorem exists_isGLB_of_bddBelow {S : Set (Relation F)} (hne : S.Nonempty) (hbdd : BddBelow S) :
    ∃ t, IsGLB S t := by
  obtain ⟨s, hs⟩ := hne
  obtain ⟨t, ht⟩ := exists_isLUB_of_bddAbove (S := lowerBounds S) hbdd ⟨s, fun _ hb => hb hs⟩
  exact ⟨t, isLUB_lowerBounds.1 ht⟩

/-- `F̄` as a conditionally complete linear order, the form of completeness Mathlib uses. -/
noncomputable instance instConditionallyCompleteLinearOrder :
    ConditionallyCompleteLinearOrder (Relation F) :=
  { Relation.instLinearOrder, (inferInstance : Lattice (Relation F)) with
    sSup := fun S => if h : ∃ a, IsLUB S a then h.choose else 0
    sInf := fun S => if h : ∃ a, IsGLB S a then h.choose else 0
    isLUB_sSup_of_isLUB := fun S a ha => by
      have h : ∃ a, IsLUB S a := ⟨a, ha⟩
      simp only [h, dite_true]
      exact h.choose_spec
    isGLB_sInf_of_isGLB := fun S a ha => by
      have h : ∃ a, IsGLB S a := ⟨a, ha⟩
      simp only [h, dite_true]
      exact h.choose_spec
    exists_isLUB_of_nonempty_bddAbove := fun _ => exists_isLUB_of_bddAbove
    exists_isGLB_of_nonempty_bddBelow := fun _ => exists_isGLB_of_bddBelow
    csSup_of_not_bddAbove := fun S hS => by
      have h1 : ¬ ∃ a, IsLUB S a := fun ⟨a, ha⟩ => hS ⟨a, ha.1⟩
      have h2 : ¬ ∃ a, IsLUB (∅ : Set (Relation F)) a := fun ⟨a, ha⟩ => not_isLUB_empty a ha
      simp only [h1, h2, dite_false]
    csInf_of_not_bddBelow := fun S hS => by
      have h1 : ¬ ∃ a, IsGLB S a := fun ⟨a, ha⟩ => hS ⟨a, ha.1⟩
      have h2 : ¬ ∃ a, IsGLB (∅ : Set (Relation F)) a := fun ⟨a, ha⟩ => not_isGLB_empty a ha
      simp only [h1, h2, dite_false] }

/-- The relations of an Archimedean ordered field are Mathlib's real numbers, as ordered
fields.  This is not in the paper; it confirms that the construction gives the reals. -/
noncomputable def realIso : Relation F ≃+*o ℝ :=
  ConditionallyCompleteLinearOrderedField.inducedOrderRingIso (Relation F) ℝ

end Relation

end DedekindRelations
