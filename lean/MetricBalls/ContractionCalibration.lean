import MetricBalls.Calibration
import MetricBalls.RulerContractions

/-! # Calibrating a contraction rule

This module is downstream of the ruler proof. Its real-valued results are
separate from the axiom audit of the fixed point construction. -/

namespace MetricBalls.Rulers
open Scale
variable {E L : Type*} [AddCommMonoid L] [LinearOrder L] [IsOrderedCancelAddMonoid L]
  [Scale L] {e : L} {κ : L → L}

/-- Adding the original calibration makes the numerator strictly increasing
even for the zero rule. Normalize the sum and appeal to uniqueness twice. -/
theorem Calibration.scalar (c : Calibration L) (he : 0 < e) (unit : c.val e = 1)
    (add : ∀ r s, κ (r + s) = κ r + κ s) (mono : Monotone κ) (r : L) :
    c.val (κ r) = c.val (κ e) * c.val r := by
  have zero : κ 0 = 0 := by
    exact add_left_cancel ((add 0 0).symm.trans (by rw [add_zero,add_zero]) :
      κ 0 + κ 0 = κ 0 + 0)
  have pos : 0 < 1 + c.val (κ e) :=
    add_pos_of_pos_of_nonneg zero_lt_one
      (by simpa only [map_zero] using c.strict.monotone (least (κ e)))
  let μ : L →+ ℝ := {
    toFun := fun a => (c.val a + c.val (κ a)) / (1 + c.val (κ e))
    map_zero' := by simp [zero]
    map_add' := by
      intro a b
      rw [add,map_add,map_add,add_add_add_comm,add_div] }
  have strict : StrictMono μ := fun _ _ h =>
    div_lt_div_of_pos_right
      (add_lt_add_of_lt_of_le (c.strict h) (c.strict.monotone (mono h.le))) pos
  have one : μ e = 1 := by
    change (c.val e + c.val (κ e)) / (1 + c.val (κ e)) = 1
    rw [unit, div_self pos.ne']
  have eq : μ = c.val :=
    (Scale.unique he μ strict one).trans (Scale.unique he _ c.strict unit).symm
  have at_r : (c.val r + c.val (κ r)) / (1 + c.val (κ e)) = c.val r :=
    DFunLike.congr_fun eq r
  have h := (div_eq_iff pos.ne').mp at_r
  rw [mul_add,mul_one,mul_comm (c.val r)] at h
  exact add_left_cancel h

/-- The multiplier lies in [0,1) and carries available lengths to available lengths. -/
theorem Calibration.factor (c : Calibration L) (he : 0 < e) (unit : c.val e = 1)
    (add : ∀ r s, κ (r + s) = κ r + κ s) (mono : Monotone κ)
    (shrink : ∀ r, 0 < r → κ r < r) :
    0 ≤ c.val (κ e) ∧ c.val (κ e) < 1 ∧
    ∀ r, ∃ s, c.val s = c.val (κ e) * c.val r := by
  exact ⟨by simpa only [map_zero] using c.strict.monotone (least (κ e)),
    (c.strict (shrink e he)).trans_eq unit,
    fun r => ⟨κ r,c.scalar he unit add mono r⟩⟩

/-- Under the recovery formula of Theorem 7 the two contraction tests agree.
The length of the segment from p to q need not be an available ruler. -/
theorem Calibration.contraction_iff (c : Calibration L) (he : 0 < e) (unit : c.val e = 1)
    (add : ∀ r s, κ (r + s) = κ r + κ s) (mono : Monotone κ)
    (shrink : ∀ r, 0 < r → κ r < r) (S : Space E L) (d : E → E → ℝ)
    (nonneg : ∀ p q, 0 ≤ d p q) (recover : ∀ p q r, S.sweep p r q ↔ d p q ≤ c.val r)
    (f : E → E) :
    Fixed.Contracts S f κ ↔
    ∀ p q, d (f p) (f q) ≤ c.val (κ e) * d p q := by
  obtain ⟨lo,hi,_⟩ := c.factor he unit add mono shrink
  constructor
  · intro rule p q
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨r,hr,hr'⟩ := c.between _ (d p q + ε) (nonneg p q) (lt_add_of_pos_right _ hε)
    have h := (recover _ _ _).mp (rule.maps ((recover p q r).mpr hr.le))
    rw [c.scalar he unit add mono] at h
    refine h.trans ((mul_le_mul_of_nonneg_left hr'.le lo).trans ?_)
    rw [mul_add]
    exact add_le_add le_rfl (mul_le_of_le_one_left hε.le hi.le)
  · intro bound
    refine ⟨add,mono,shrink,?_⟩
    intro p q r h
    apply (recover _ _ _).mpr
    rw [c.scalar he unit add mono]
    exact (bound p q).trans (mul_le_mul_of_nonneg_left ((recover p q r).mp h) lo)

end MetricBalls.Rulers
