import MetricBalls.RulerContractions
import MetricBalls.Identification
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Examples for rulers

Dividing a ruler into three (Section 4.3), the same point as a fixed point
(Conclusion), the independence of the five rules (Section 3.1), and the
lexicographic scales after Theorem 6. -/
namespace MetricBalls.Rulers
open Scale

section Line
variable {L : Type*} [AddCommMonoid L] [LinearOrder L] [IsOrderedCancelAddMonoid L] [Scale L]

/-- Use the rulers themselves as points, laid out from zero. -/
def line (L : Type*) [AddCommMonoid L] [LinearOrder L] [IsOrderedCancelAddMonoid L]
    [Scale L] : Space L L where
  sweep p r q := p ≤ q + r ∧ q ≤ p + r
  zero := by
    intro p q
    simpa only [add_zero] using ⟨fun h => le_antisymm h.1 h.2,fun h => ⟨h.le,h.ge⟩⟩
  mono h le := ⟨h.1.trans (add_le_add le_rfl le),h.2.trans (add_le_add le_rfl le)⟩
  symm h := ⟨h.2,h.1⟩
  reach p q := ⟨p+q,by
    rw [add_left_comm]; simpa only [add_zero] using add_le_add (le_refl p) (least (q+q)),by
    rw [← add_assoc]; simpa only [zero_add] using add_le_add (least (p+p)) (le_refl q)⟩
  join := by
    intro p q z r s h k
    constructor
    · calc p ≤ q + r := h.1
        _ ≤ z + s + r := add_le_add k.1 le_rfl
        _ = z + (r+s) := by rw [add_assoc,add_comm s]
    · calc z ≤ q + s := k.2
        _ ≤ p + r + s := add_le_add h.2 le_rfl
        _ = p + (r+s) := add_assoc _ _ _
  closed := by
    intro p q r H
    constructor <;> refine le_of_not_gt fun bad => ?_ <;>
      obtain ⟨t,ht,gap⟩ := room bad <;>
      have h := H (r+t) (by simpa using add_lt_add_of_le_of_lt (le_refl r) ht)
    · exact (h.1.trans_lt (by rwa [← add_assoc])).false
    · exact (h.2.trans_lt (by rwa [← add_assoc])).false

/-- The stopping marks. Three copies of p fit in e, and one more ruler t overshoots. -/
def Stops (e p t : L) : Prop := 0 < t ∧ 3 • p ≤ e ∧ e < 3 • (p + t)

omit [Scale L] in
private theorem three_le {a b : L} : 3 • a ≤ 3 • b ↔ a ≤ b := by
  refine ⟨fun h => le_of_not_gt fun lt => h.not_gt ?_,fun h => nsmul_le_nsmul_right h 3⟩
  simpa only [succ_nsmul,zero_nsmul,zero_add] using add_lt_add (add_lt_add lt lt) lt

omit [Scale L] in
private theorem three_lt {a b : L} : 3 • a < 3 • b ↔ a < b := by
  rw [← not_le,← not_le,three_le]

/-- At each positive ruler there is a stopping mark reached by laying copies from zero. -/
theorem stops_exists {e t : L} (ht : 0 < t) : ∃ m : ℕ, Stops e (m • t) t := by
  have h3 : 0 < 3 • t := by simpa using three_lt.mpr ht
  obtain ⟨m,lo,hi⟩ := Scale.bracket h3 e
  refine ⟨m,ht,?_,?_⟩
  · rwa [smul_comm]
  · rwa [← succ_nsmul,smul_comm]

theorem stops_fine (e : L) : Fine (line L) (Stops e) := by
  constructor
  · intro t ht
    obtain ⟨s,hs,gap⟩ := room ht
    obtain ⟨m,hm⟩ := stops_exists (e := e) hs
    exact ⟨_,s,hm,by simpa using gap⟩
  · intro p r q s hp hq
    constructor
    · refine (three_lt.mp (hp.2.1.trans_lt hq.2.2)).le.trans ?_
      exact add_le_add le_rfl (by simpa only [zero_add] using add_le_add (least r) (le_refl s))
    · refine (three_lt.mp (hq.2.1.trans_lt hp.2.2)).le.trans ?_
      exact add_le_add le_rfl (by simpa only [add_zero] using add_le_add (le_refl r) (least s))

/-- The third of e, located without assuming that e can be divided by three. -/
def third (e : L) : Point (line L) := (stops_fine e).generate

private theorem le_of_small {a b : L} (h : ∀ t, 0 < t → a ≤ b + 3 • t + 3 • t) : a ≤ b := by
  refine le_of_not_gt fun lt => ?_
  obtain ⟨u,hu,gap⟩ := room₂ lt
  obtain ⟨t,ht,lt'⟩ := Scale.fit hu 3
  exact ((h t ht).trans_lt ((add_le_add (add_le_add le_rfl lt'.le) lt'.le).trans_lt gap)).false

/-- The exact test in Section 4.3. -/
theorem third_iff (e c r : L) :
    (third e).atBall c r ↔ 3 • c ≤ e + 3 • r ∧ e ≤ 3 • c + 3 • r := by
  constructor
  · intro h
    constructor <;> apply le_of_small <;> intro t ht <;>
      obtain ⟨m,hm⟩ := stops_exists (e := e) ht <;>
      obtain ⟨h1,h2⟩ := h _ _ hm
    · calc 3 • c ≤ 3 • (m • t + (r+t)) := three_le.mpr h1
        _ = 3 • (m • t) + 3 • r + 3 • t := by rw [smul_add,smul_add,add_assoc]
        _ ≤ e + 3 • r + 3 • t := add_le_add (add_le_add hm.2.1 le_rfl) le_rfl
        _ ≤ _ := by simpa only [add_zero] using
            add_le_add (le_refl (e + 3 • r + 3 • t)) (least (3 • t))
    · calc e ≤ 3 • (m • t + t) := hm.2.2.le
        _ ≤ 3 • (c + (r+t) + t) := three_le.mpr (add_le_add h2 le_rfl)
        _ = _ := by simp only [smul_add,add_assoc]
  · rintro ⟨h1,h2⟩ p t hp
    constructor
    · apply (three_lt.mp ?_).le
      calc 3 • c ≤ e + 3 • r := h1
        _ < 3 • (p+t) + 3 • r := by 
            rw [add_comm e,add_comm (3 • (p+t))]
            exact add_lt_add_of_le_of_lt le_rfl hp.2.2
        _ = 3 • (p + (r+t)) := by simp only [smul_add,add_comm,add_left_comm]
    · refine le_trans (three_le.mp (?_ : 3 • p ≤ 3 • (c + r)))
        (add_le_add le_rfl (by simpa only [add_zero] using add_le_add (le_refl r) hp.1.le))
      rw [smul_add]
      exact hp.2.1.trans h2

/-- The third is an old point exactly when three copies of some mark make up e. -/
theorem third_old (e p : L) : third e = root (line L) p ↔ 3 • p = e := by
  rw [← zero_iff,third_iff]
  simp only [smul_zero,add_zero]
  exact ⟨fun h => le_antisymm h.1 h.2,fun h => ⟨h.le,h.ge⟩⟩

/-- Rulers that can be divided into four, as dyadic rulers can. -/
structure Quarter (k : L → L) : Prop where
  add (r t) : k (r+t) = k r + k t
  four (r) : 4 • k r = r

variable {k : L → L} (h : Quarter k)

omit [Scale L] in
private theorem four_le {a b : L} : 4 • a ≤ 4 • b → a ≤ b := by
  intro le
  refine le_of_not_gt fun lt => le.not_gt ?_
  simpa only [succ_nsmul,zero_nsmul,zero_add] using add_lt_add (add_lt_add (add_lt_add lt lt) lt) lt

include h

omit [Scale L] in
theorem Quarter.mono : Monotone k := fun a b le =>
  four_le (by rwa [h.four,h.four])

/-- The map p ↦ (p + e)/4 contracts sweeps by a quarter. -/
theorem quarter_contracts (e : L) : Fixed.Contracts (line L) (fun p => k (p+e)) k where
  add := h.add
  mono := h.mono
  shrink := by
    intro r hr
    refine lt_of_not_ge fun le => ?_
    have a : r + r ≤ r := by
      calc r + r ≤ k r + k r := add_le_add le le
        _ ≤ k r + k r + (k r + k r) := by
          simpa only [add_zero] using add_le_add (le_refl (k r + k r)) (least (k r + k r))
        _ = 4 • k r := by simp only [succ_nsmul,zero_nsmul,zero_add,add_assoc]
        _ = r := h.four r
    exact (a.trans_lt (by simpa only [add_zero] using add_lt_add_of_le_of_lt (le_refl r) hr)).false
  maps := by
    intro p q r hpq
    constructor
    · rw [← h.add]
      apply h.mono
      calc p + e ≤ q + r + e := add_le_add hpq.1 le_rfl
        _ = q + e + r := add_right_comm _ _ _
    · rw [← h.add]
      apply h.mono
      calc q + e ≤ p + r + e := add_le_add hpq.2 le_rfl
        _ = p + e + r := add_right_comm _ _ _

/-- The Conclusion. The third located by stopping marks is the fixed point of
p ↦ (p + e)/4, so the two experiments mark the same point. -/
theorem third_fixed (e : L) :
    Fixed.lift (quarter_contracts h e) (third e) = third e := by
  apply (Fixed.fixed_iff _ _).mpr
  intro p r hp
  obtain ⟨h1,h2⟩ := (third_iff e p r).mp hp
  have swap (a : L) : 4 • (3 • k a) = 3 • a := by rw [smul_comm,h.four]
  have split : 4 • e = 3 • e + e := succ_nsmul e 3
  apply (third_iff e _ _).mpr
  constructor <;> apply four_le <;> simp only [smul_add,swap,split]
  · calc 3 • p + 3 • e ≤ e + 3 • r + 3 • e := add_le_add h1 le_rfl
      _ = 3 • e + e + 3 • r := by rw [add_right_comm,add_comm e]
  · calc 3 • e + e ≤ 3 • e + (3 • p + 3 • r) := add_le_add le_rfl h2
      _ = 3 • p + 3 • e + 3 • r := by rw [← add_assoc,add_comm (3 • e)]

theorem third_unique (e : L) (x : Point (line L))
    (hx : Fixed.lift (quarter_contracts h e) x = x) : x = third e :=
  Fixed.fixed_unique _ hx (third_fixed h e)

/-- The successful estimates themselves are exactly the locating family.
Three quarters of the radius witness the displacement, even without subtraction. -/
theorem third_bounds (e : L) :
    Fixed.Bound (line L) (fun p => k (p + e)) k = (third e).atBall := by
  funext p r
  apply propext
  constructor
  · intro b
    exact Fixed.estimate (quarter_contracts h e) (third_fixed h e) b 0
  · intro hp
    obtain ⟨h₁, h₂⟩ := (third_iff e p r).mp hp
    have swap : 4 • (3 • k r) = 3 • r := by rw [smul_comm, h.four]
    have split : 4 • p = p + 3 • p := by rw [succ_nsmul, add_comm]
    refine ⟨3 • k r, ?_, ?_⟩
    · change p ≤ k (p + e) + 3 • k r ∧ k (p + e) ≤ p + 3 • k r
      constructor <;> apply four_le <;> rw [smul_add, h.four, swap, split, add_assoc]
      · exact add_le_add (le_refl p) h₁
      · exact add_le_add (le_refl p) h₂
    · exact (show 3 • k r + k r = r from (succ_nsmul (k r) 3).symm.trans (h.four r)).le

end Line

/-! ### Independence of the five rules, with rational rulers -/

instance : Scale ℚ≥0 where
  least a := a.2
  positive := ⟨1,one_pos⟩
  room := by
    intro a b h
    refine ⟨(b-a)/2,by have := tsub_pos_of_lt h; positivity,?_⟩
    have lt : (b-a)/2 < b-a := half_lt_self (tsub_pos_of_lt h)
    calc a + (b-a)/2 < a + (b-a) := by gcongr
      _ = b := add_tsub_cancel_of_le h.le
  overtake := by
    intro a ha b
    obtain ⟨n,hn⟩ := exists_nat_gt (b/a)
    exact ⟨n,by rw [nsmul_eq_mul]; exact (div_lt_iff₀ ha).mp hn⟩

/-- Two points a unit apart. -/
def two : Space Bool ℚ≥0 where
  sweep p r q := p = q ∨ 1 ≤ r
  zero := by simp
  mono h le := h.imp_right fun k => k.trans le
  symm h := h.imp_left Eq.symm
  reach _ _ := ⟨1,Or.inr le_rfl⟩
  join := by
    rintro p q z r s (rfl|h) (rfl|k)
    · exact Or.inl rfl
    · exact Or.inr (k.trans (le_add_of_nonneg_left (Scale.least r)))
    · exact Or.inr (h.trans (le_add_of_nonneg_right (Scale.least s)))
    · exact Or.inr (h.trans (le_add_of_nonneg_right (Scale.least s)))
  closed := by
    intro p q r H
    by_cases e : p = q
    · exact Or.inl e
    · exact Or.inr (le_of_forall_gt_imp_ge_of_dense fun s hs => (H s hs).resolve_left e)

section Rules
variable {E : Type*} (S : Space E ℚ≥0) (A : E → ℚ≥0 → Prop)
def Exists' := ∃ p r, A p r
def Consistent := ∀ p r q t u, A p r → S.sweep p t q → r + t ≤ u → A q u
def Meets' := ∀ p r q s, A p r → A q s → S.sweep p (r + s) q
def Closed' := ∀ p r, (∀ s, r < s → A p s) → A p r
end Rules

theorem without_existence : let A := fun (_ : Bool) (_ : ℚ≥0) => False
    ¬ Exists' A ∧ Consistent two A ∧ Meets' two A ∧ Shrinks A ∧ Closed' A :=
  ⟨by rintro ⟨_,_,h⟩; exact h,fun _ _ _ _ _ h => h.elim,fun _ _ _ _ h => h.elim,
    fun _ _ h => h.elim,fun _ r h => h (r+1) (lt_add_of_pos_right r one_pos)⟩

theorem without_consistency : let A := fun (p : Bool) (_ : ℚ≥0) => p = true
    Exists' A ∧ ¬ Consistent two A ∧ Meets' two A ∧ Shrinks A ∧ Closed' A := by
  refine ⟨⟨true,0,rfl⟩,?_,?_,?_,?_⟩
  · intro h
    exact absurd (h true 0 false 1 1 rfl (Or.inr le_rfl) (by simp)) (by simp)
  · rintro p r q s rfl rfl
    exact Or.inl rfl
  · intro p r _ s hs
    exact ⟨true,0,rfl,pos_of_ne_zero (by rintro rfl; simp at hs)⟩
  · exact fun p r h => h (r+1) (lt_add_of_pos_right r one_pos)

theorem without_meeting : let A := fun (_ : Bool) (_ : ℚ≥0) => True
    Exists' A ∧ Consistent two A ∧ ¬ Meets' two A ∧ Shrinks A ∧ Closed' A := by
  refine ⟨⟨true,0,trivial⟩,fun _ _ _ _ _ _ _ _ => trivial,?_,?_,fun _ _ _ => trivial⟩
  · intro h
    simpa [two] using h true 0 false 0 trivial trivial
  · intro p r _ s hs
    exact ⟨true,0,trivial,pos_of_ne_zero (by rintro rfl; simp at hs)⟩

/-- The missing midpoint. -/
theorem without_shrinking : let A := fun (_ : Bool) (r : ℚ≥0) => 1 ≤ r + r
    Exists' A ∧ Consistent two A ∧ Meets' two A ∧ ¬ Shrinks A ∧ Closed' A := by
  refine ⟨⟨true,1,by norm_num⟩,?_,?_,?_,?_⟩
  · intro p r q t u h _ le
    have : r ≤ u := (le_add_of_nonneg_right (Scale.least t)).trans le
    exact h.trans (add_le_add this this)
  · intro p r q s h k
    refine Or.inr (le_of_not_gt fun lt => ?_)
    have := add_lt_add_of_le_of_lt (add_le_add h k) lt
    have e : r + r + (s + s) = r + s + (r + s) := by ring
    have : (1:ℚ≥0) + 1 < 1 + 1 := by
      calc (1:ℚ≥0) + 1 ≤ r + r + (s+s) := add_le_add h k
        _ = r + s + (r+s) := e
        _ < 1 + 1 := add_lt_add lt lt
    exact this.false
  · intro h
    obtain ⟨_,t,ht,lt⟩ := h true (1/2) (by norm_num) (1/2) (by norm_num)
    have : t + t < 1/2 + 1/2 := add_lt_add lt lt
    exact (ht.trans_lt (this.trans_eq (by norm_num))).false
  · intro p r h
    refine le_of_not_gt fun lt => ?_
    obtain ⟨t,ht,gap⟩ := room₂ lt
    have := h (r+t) (lt_add_of_pos_right r ht)
    exact (this.trans_lt (by convert gap using 1; ring)).false

/-- Room to spare at p, so that only the boundary answers are missing. -/
theorem without_closed : let A := fun (p : Bool) (r : ℚ≥0) => if p then 0 < r else 1 < r
    Exists' A ∧ Consistent two A ∧ Meets' two A ∧ Shrinks A ∧ ¬ Closed' A := by
  refine ⟨⟨true,1,by simp⟩,?_,?_,?_,?_⟩
  · intro p r q t u h k le
    have ru : r ≤ u := (le_add_of_nonneg_right (Scale.least t)).trans le
    cases p <;> cases q <;> simp only [two] at * <;> simp at *
    · exact h.trans_le (ru)
    · exact (one_pos.trans h).trans_le (ru)
    · exact lt_of_lt_of_le (lt_of_le_of_lt k (lt_add_of_pos_left t h)) le
    · exact h.trans_le (ru)
  · intro p r q s h k
    cases p <;> cases q <;> simp only [two] at * <;> simp at *
    · exact h.le.trans (le_add_of_nonneg_right (Scale.least s))
    · exact k.le.trans (le_add_of_nonneg_left (Scale.least r))
  · intro p r _ s hs
    have pos : 0 < s := pos_of_ne_zero (by rintro rfl; simp at hs)
    exact ⟨true,s/2,by simpa using pos,half_lt_self pos⟩
  · intro h
    simpa using h true 0 (fun s hs => by simpa using hs)

/-! ### Lexicographic scales -/

/-- The cone after Theorem 6, zero together with the pairs of positive first entry. -/
def cone (a : ℚ ×ₗ ℤ) : Prop := a = 0 ∨ 0 < (ofLex a).1

/-- No ruler of the cone fits between (1,0) and (1,1). -/
theorem cone_no_room : ¬ ∃ t, cone t ∧ 0 < t ∧
    toLex ((1:ℚ),(0:ℤ)) + t < toLex ((1:ℚ),(1:ℤ)) := by
  rintro ⟨t,rfl|h,pos,lt⟩
  · exact pos.false
  · rcases Prod.Lex.lt_iff.mp lt with k | ⟨k,_⟩
    · have : (1:ℚ) + (ofLex t).1 < 1 := k
      linarith
    · have : (1:ℚ) + (ofLex t).1 = 1 := k
      linarith

/-- Every positive ruler of the cone overtakes every other. -/
theorem cone_overtake {a b : ℚ ×ₗ ℤ} (ha : 0 < (ofLex a).1) : ∃ n : ℕ, b < n • a := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((ofLex b).1/(ofLex a).1)
  refine ⟨n,Prod.Lex.lt_iff.mpr (Or.inl ?_)⟩
  change (ofLex b).1 < n • (ofLex a).1
  rw [nsmul_eq_mul]
  exact (div_lt_iff₀ ha).mp hn

/-- Every positive ruler of the cone has two shorter copies below it. -/
theorem cone_small {a : ℚ ×ₗ ℤ} (ha : 0 < (ofLex a).1) :
    ∃ t, 0 < (ofLex t).1 ∧ t + t < a := by
  refine ⟨toLex ((ofLex a).1/3,0),by change 0 < (ofLex a).1/3; positivity,
    Prod.Lex.lt_iff.mpr (Or.inl ?_)⟩
  change (ofLex a).1/3 + (ofLex a).1/3 < (ofLex a).1
  linarith

/-- No additive strictly increasing reading of the cone in the reals exists. -/
theorem cone_no_calibration (f : ℚ ×ₗ ℤ → ℝ)
    (add : ∀ a b, cone a → cone b → f (a+b) = f a + f b)
    (strict : ∀ a b, cone a → cone b → a < b → f a < f b) : False := by
  let u : ℤ → ℚ ×ₗ ℤ := fun n => toLex (1,n)
  have hu (n) : cone (u n) := Or.inr (show (0:ℚ) < 1 by norm_num)
  have step (n : ℤ) : f (u (n+1)) - f (u n) = f (u 1) - f (u 0) := by
    have e : u (n+1) + u 0 = u n + u 1 := by
      change toLex ((1:ℚ)+1,n+1+0) = toLex ((1:ℚ)+1,n+1)
      rw [add_zero]
    have := congrArg f e
    rw [add _ _ (hu _) (hu _),add _ _ (hu _) (hu _)] at this
    linarith
  have total (n : ℕ) : f (u n) = f (u 0) + n * (f (u 1) - f (u 0)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have := step n
      push_cast
      linarith
  have pos : 0 < f (u 1) - f (u 0) := sub_pos.mpr (strict _ _ (hu _) (hu _)
    (Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl,show (0:ℤ) < 1 by norm_num⟩)))
  let top : ℚ ×ₗ ℤ := toLex (2,0)
  obtain ⟨n,hn⟩ := exists_nat_gt ((f top - f (u 0))/(f (u 1) - f (u 0)))
  have a := (div_lt_iff₀ pos).mp hn
  have b := strict (u n) top (hu _) (Or.inr (show (0:ℚ) < 2 by norm_num))
    (Prod.Lex.lt_iff.mpr (Or.inl (show (1:ℚ) < 2 by norm_num)))
  rw [total] at b
  linarith

/-- In the lexicographic plane halving gives Room, but (0,1) never passes (1,0). -/
theorem plane_room {a b : ℚ ×ₗ ℚ} (h : a < b) : ∃ t, 0 < t ∧ a + t < b := by
  rcases Prod.Lex.lt_iff.mp h with k | ⟨k,l⟩
  · refine ⟨toLex (((ofLex b).1-(ofLex a).1)/2,0),Prod.Lex.lt_iff.mpr (Or.inl ?_),
      Prod.Lex.lt_iff.mpr (Or.inl ?_)⟩
    · change (0:ℚ) < ((ofLex b).1-(ofLex a).1)/2
      linarith
    · change (ofLex a).1 + ((ofLex b).1-(ofLex a).1)/2 < (ofLex b).1
      linarith
  · refine ⟨toLex (0,((ofLex b).2-(ofLex a).2)/2),Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl,?_⟩),
      Prod.Lex.lt_iff.mpr (Or.inr ⟨?_,?_⟩)⟩
    · change (0:ℚ) < ((ofLex b).2-(ofLex a).2)/2
      linarith
    · change (ofLex a).1 + 0 = (ofLex b).1
      rw [add_zero,k]
    · change (ofLex a).2 + ((ofLex b).2-(ofLex a).2)/2 < (ofLex b).2
      linarith

theorem plane_not_archimedean (n : ℕ) :
    n • toLex ((0:ℚ),(1:ℚ)) < toLex ((1:ℚ),(0:ℚ)) := by
  apply Prod.Lex.lt_iff.mpr (Or.inl ?_)
  change n • (0:ℚ) < 1
  simp

end MetricBalls.Rulers
