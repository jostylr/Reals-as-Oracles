import MetricBalls.Rulers
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Calibration from an arbitrarily chosen positive unit -/
namespace MetricBalls.Rulers
open Scale
noncomputable section
variable {L : Type*} [AddCommMonoid L] [LinearOrder L] [IsOrderedCancelAddMonoid L]
  [Scale L]

structure Calibration (L : Type*) [AddCommMonoid L] [LinearOrder L] where
  val : L →+ ℝ
  strict : StrictMono val
  between : ∀ a b : ℝ, 0 ≤ a → a < b → ∃ r, a < val r ∧ val r < b

namespace Scale

def readings (e a : L) : Set ℝ :=
  {z | ∃ m n : ℕ, 0 < n ∧ m • e ≤ n • a ∧ z = (m : ℝ) / n}

def value (e a : L) := sSup (readings e a)

variable {e : L} (he : 0 < e)
include he

omit [IsOrderedCancelAddMonoid L] in
theorem bracket (a : L) : ∃ m : ℕ, m • e ≤ a ∧ a < (m+1) • e := by
  have h := overtake he a
  have lt := Nat.find_spec h
  cases eq : Nat.find h with
  | zero =>
    rw [eq, zero_smul ℕ] at lt
    exact (lt.not_ge (least a)).elim
  | succ m =>
    rw [eq] at lt
    exact ⟨m, le_of_not_gt (Nat.find_min h (m := m) (by rw [eq]; exact Nat.lt_succ_self m)), lt⟩

omit [Scale L] in
theorem upper {a : L} {k l : ℕ} (hl : 0 < l) (h : l • a ≤ k • e) :
    (k : ℝ) / l ∈ upperBounds (readings e a) := by
  rintro _ ⟨m,n,hn,hm,rfl⟩
  have H : (l*m) • e ≤ (n*k) • e := by
    rw [mul_smul,mul_smul]
    exact (nsmul_le_nsmul_right hm l).trans
      ((smul_comm l n a).le.trans (nsmul_le_nsmul_right h n))
  have le := (nsmul_left_strictMono he).le_iff_le.mp H
  apply (div_le_div_iff₀ (by exact_mod_cast hn : (0:ℝ) < n)
    (by exact_mod_cast hl : (0:ℝ) < l)).mpr
  rw [mul_comm, mul_comm (k : ℝ)]
  exact_mod_cast le

omit [Scale L] in
theorem bounds {a : L} {m k n : ℕ} (hn : 0 < n) (lo : m • e ≤ n • a)
    (hi : n • a ≤ k • e) : (m : ℝ) ≤ n * value e a ∧ (n:ℝ) * value e a ≤ k := by
  have h := upper he hn hi
  have mem : (m:ℝ) / n ∈ readings e a := ⟨m,n,hn,lo,rfl⟩
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  rw [mul_comm (n:ℝ)]
  exact ⟨(div_le_iff₀ hp).mp (le_csSup ⟨_,h⟩ mem),
    (le_div_iff₀ hp).mp (csSup_le ⟨_,mem⟩ h)⟩

omit he [Scale L] [IsOrderedCancelAddMonoid L] in
private theorem squeeze (x y : ℝ) (h : ∀ n : ℕ, 0 < n → n*x ≤ n*y+2) : x ≤ y := by
  by_contra! lt
  obtain ⟨n,hn⟩ := exists_nat_gt (2 / (x-y))
  have pos := sub_pos.mpr lt
  have hp : 0 < n := by exact_mod_cast (lt_trans (by positivity) hn : (0:ℝ) < n)
  linarith [(div_lt_iff₀ pos).mp hn,h n hp]

theorem value_add (a b : L) : value e (a+b) = value e a + value e b := by
  have H (n : ℕ) (hn : 0 < n) :
      (n:ℝ) * value e (a+b) ≤ n * (value e a + value e b) + 2 ∧
      (n:ℝ) * (value e a + value e b) ≤ n * value e (a+b) + 2 := by
    obtain ⟨i,hi,hi'⟩ := bracket he (n • a)
    obtain ⟨j,hj,hj'⟩ := bracket he (n • b)
    have A := bounds he hn hi hi'.le
    have B := bounds he hn hj hj'.le
    have C := bounds he (a := a+b) (m := i+j) (k := (i+1)+(j+1)) hn
      (by rw [add_smul,smul_add]; exact add_le_add hi hj)
      (by rw [add_smul,smul_add]; exact add_le_add hi'.le hj'.le)
    push_cast at A B C
    constructor <;> linarith
  exact le_antisymm (squeeze _ _ fun n h => (H n h).1) (squeeze _ _ fun n h => (H n h).2)

def unitMap : L →+ ℝ where
  toFun := value e
  map_add' := value_add he
  map_zero' := by
    have h := value_add he 0 0
    rw [zero_add] at h
    linarith

theorem unit_one : unitMap he e = 1 := by
  have h := bounds he (a := e) (n := 1) (m := 1) (k := 1) (by decide) le_rfl le_rfl
  change value e e = 1
  simpa using le_antisymm h.2 h.1

theorem unit_mono : Monotone (unitMap he) := by
  intro a b hab
  obtain ⟨m,_,hm⟩ := bracket he b
  change value e a ≤ value e b
  apply csSup_le
  · exact ⟨_,0,1,by decide,by simpa using least a,rfl⟩
  · rintro _ ⟨i,j,hj,hij,rfl⟩
    exact le_csSup ⟨_,upper he (a := b) (k := m+1) (l := 1) (by decide) (by simpa using hm.le)⟩
      ⟨i,j,hj,hij.trans (nsmul_le_nsmul_right hab _),rfl⟩

theorem unit_strict : StrictMono (unitMap he) := by
  intro a b hab
  obtain ⟨t,ht,h⟩ := room hab
  obtain ⟨n,hn⟩ := overtake ht e
  have p := unit_mono he hn.le
  rw [unit_one,map_nsmul,nsmul_eq_mul] at p
  have pos : 0 < unitMap he t := by
    by_contra! le
    linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) n) le]
  have step := unit_mono he h.le
  rw [map_add] at step
  linarith

theorem unique (f : L →+ ℝ) (hs : StrictMono f) (hu : f e = 1) : f = unitMap he := by
  ext a
  have H (n : ℕ) (hn : 0 < n) :
      (n:ℝ)*f a ≤ n*value e a + 2 ∧ (n:ℝ)*value e a ≤ n*f a + 2 := by
    obtain ⟨m,lo,hi⟩ := bracket he (n • a)
    have h := bounds he hn lo hi.le
    have r := hs.monotone lo
    have s := hs hi
    simp only [map_nsmul,nsmul_eq_mul,hu,mul_one] at r s
    push_cast at s h
    constructor <;> linarith
  exact le_antisymm (squeeze _ _ fun n h => (H n h).1) (squeeze _ _ fun n h => (H n h).2)

theorem fit (n : ℕ) : ∃ t, 0 < t ∧ n • t < e := by
  induction n with
  | zero => exact ⟨e,he,by simpa⟩
  | succ n ih =>
    obtain ⟨t,ht,h⟩ := ih
    obtain ⟨s,hs,hs'⟩ := room h
    refine ⟨min t s,lt_min ht hs,?_⟩
    rw [succ_nsmul]
    exact lt_of_le_of_lt (add_le_add (nsmul_le_nsmul_right (min_le_left _ _) n)
      (min_le_right _ _)) hs'

theorem unit_dense (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) :
    ∃ r, a < unitMap he r ∧ unitMap he r < b := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1 / (b-a))
  obtain ⟨t,ht,ht'⟩ := fit he n
  have u : 0 < unitMap he t := by simpa using unit_strict he ht
  have v := unit_strict he ht'
  rw [unit_one,map_nsmul,nsmul_eq_mul] at v
  have w := (div_lt_iff₀ (sub_pos.mpr hab)).mp hn
  have small : unitMap he t < b-a := by
    by_contra! bad
    exact (w.trans_le (mul_le_mul_of_nonneg_left bad (Nat.cast_nonneg n))).not_ge v.le
  obtain ⟨m,hm⟩ := exists_nat_gt (a / unitMap he t)
  have ex : ∃ k : ℕ, a < k * unitMap he t := ⟨m,(div_lt_iff₀ u).mp hm⟩
  have top := Nat.find_spec ex
  cases eq : Nat.find ex with
  | zero =>
    rw [eq, Nat.cast_zero, zero_mul] at top
    exact (top.not_ge ha).elim
  | succ k =>
    have le : (k:ℝ)*unitMap he t ≤ a := le_of_not_gt (Nat.find_min ex (m := k) (by rw [eq]; exact Nat.lt_succ_self k))
    rw [eq] at top
    refine ⟨(k+1) • t,?_⟩
    rw [map_nsmul,nsmul_eq_mul]
    refine ⟨top,?_⟩
    push_cast
    linarith

def calibrate : Calibration L where
  val := unitMap he
  strict := unit_strict he
  between := unit_dense he

end Scale
end
end MetricBalls.Rulers
