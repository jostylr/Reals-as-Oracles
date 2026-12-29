import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Tactic.ByContra

/-!
# Rulers before calibration (sections 2–5)

No metric, subtraction, or division on lengths is used in this file. The family is a
predicate on a centre and a ruler, so that equal traces need not give equal answers.
-/

namespace MetricBalls.Rulers

variable {L E : Type*} [AddCommMonoid L] [LinearOrder L] [IsOrderedCancelAddMonoid L]

class Scale (L : Type*) [AddCommMonoid L] [LinearOrder L] : Prop where
  least (a : L) : 0 ≤ a
  positive : ∃ a : L, 0 < a
  room {a b : L} : a < b → ∃ t : L, 0 < t ∧ a + t < b
  overtake {a : L} (ha : 0 < a) (b : L) : ∃ n : ℕ, b < n • a

variable [Scale L]

open Scale

theorem room₂ {a b : L} (h : a < b) : ∃ t : L, 0 < t ∧ a + t + t < b := by
  obtain ⟨u, hu, hu'⟩ := room h
  obtain ⟨v, hv, hv'⟩ := room hu'
  exact ⟨min u v, lt_min hu hv, lt_of_le_of_lt
    (add_le_add (add_le_add le_rfl (min_le_left u v)) (min_le_right u v)) hv'⟩

theorem small {b : L} (h : 0 < b) : ∃ t : L, 0 < t ∧ t + t < b := by
  simpa only [zero_add] using room₂ h

structure Space (E L : Type*) [AddCommMonoid L] [LinearOrder L] where
  sweep : E → L → E → Prop
  zero {p q} : sweep p 0 q ↔ p = q
  mono {p q r s} : sweep p r q → r ≤ s → sweep p s q
  symm {p q r} : sweep p r q → sweep q r p
  reach (p q) : ∃ r, sweep p r q
  join {p q z r s} : sweep p r q → sweep q s z → sweep p (r + s) z
  closed {p q r} : (∀ s, r < s → sweep p s q) → sweep p r q

variable (S : Space E L)

def Tiny (F : E → L → Prop) := ∀ t : L, 0 < t → ∃ p r, F p r ∧ r < t
def Shrinks (F : E → L → Prop) := ∀ p r, F p r → ∀ s, r < s + s → ∃ q t, F q t ∧ t < s

theorem tiny_iff (F : E → L → Prop) :
    Tiny F ↔ (∃ p r, F p r) ∧ Shrinks F := by
  constructor
  · intro h
    obtain ⟨u, hu⟩ := positive (L := L)
    obtain ⟨p,r,hp,_⟩ := h u hu
    refine ⟨⟨p,r,hp⟩, fun q t _ s hs => h s ?_⟩
    apply lt_of_not_ge
    intro he
    exact hs.not_ge (le_trans (add_le_add he he) (by simpa only [add_zero] using least t))
  · rintro ⟨⟨p,r,hp⟩,sh⟩ t ht
    obtain ⟨n,hn⟩ := overtake ht r
    induction n generalizing p r with
    | zero =>
      rw [zero_nsmul] at hn
      exact (hn.not_ge (least r)).elim
    | succ n ih =>
      rcases n with _ | m
      · exact ⟨p,r,hp,by simpa only [Nat.zero_add,one_nsmul] using hn⟩
      have le : t ≤ (m+1) • t := by
        rw [succ_nsmul]
        simpa only [zero_add] using add_le_add (least (m • t)) (le_refl t)
      rw [succ_nsmul] at hn
      obtain ⟨q,s,hq,hs⟩ := sh p r hp _ (hn.trans_le (add_le_add le_rfl le))
      exact ih q s hq hs

structure Fine (F : E → L → Prop) : Prop where
  tiny : Tiny F
  meet : ∀ {p r q s}, F p r → F q s → S.sweep p (r + s) q

structure Point where
  atBall : E → L → Prop
  fine : Fine S atBall
  move : ∀ {p r q t u}, atBall p r → S.sweep p t q → r + t ≤ u → atBall q u
  closed : ∀ {p r}, (∀ s, r < s → atBall p s) → atBall p r

variable {S}

omit [IsOrderedCancelAddMonoid L] [Scale L] in
@[ext] theorem Point.ext {x y : Point S}
    (h : ∀ p r, x.atBall p r ↔ y.atBall p r) : x = y := by
  cases x; cases y
  congr
  exact funext fun p => funext fun r => propext (h p r)

omit [IsOrderedCancelAddMonoid L] [Scale L] in
theorem Point.mono (x : Point S) {p r s} (h : x.atBall p r) (hrs : r ≤ s) :
    x.atBall p s := x.move h (S.zero.mpr rfl) (by simpa)

omit [IsOrderedCancelAddMonoid L] [Scale L] in
theorem Point.layer (x : Point S) {t : L} (ht : 0 < t) : ∃ p, x.atBall p t := by
  obtain ⟨p,r,hp,hr⟩ := x.fine.tiny t ht
  exact ⟨p,x.mono hp hr.le⟩

theorem Point.test (x : Point S) (p : E) (r : L) :
    x.atBall p r ↔ ∀ q s, x.atBall q s → S.sweep p (r+s) q := by
  refine ⟨fun hp _ _ hq => x.fine.meet hp hq, fun h => x.closed ?_⟩
  intro u hu
  obtain ⟨t,ht,hgap⟩ := room₂ hu
  obtain ⟨q,hq⟩ := x.layer ht
  exact x.move hq (S.symm (h q t hq)) (by rw [add_comm t]; exact hgap.le)

variable {F : E → L → Prop}

def Fine.generate (h : Fine S F) : Point S where
  atBall p r := ∀ q s, F q s → S.sweep p (r+s) q
  fine := by
    constructor
    · intro t ht
      obtain ⟨p,r,hp,hr⟩ := h.tiny t ht
      exact ⟨p,r,fun _ _ hq => h.meet hp hq,hr⟩
    · intro p r q s hp hq
      apply S.closed
      intro u hu
      obtain ⟨t,ht,hgap⟩ := room₂ hu
      obtain ⟨c,v,hc,hv⟩ := h.tiny t ht
      apply S.mono (S.join (hp c v hc) (S.symm (hq c v hc)))
      calc
        _ = r+s+v+v := by rw [← add_assoc, add_right_comm r v s]
        _ ≤ r+s+t+t := add_le_add (add_le_add le_rfl hv.le) hv.le
        _ ≤ u := hgap.le
  move := by
    intro p r q t u hp hpq hle z s hz
    apply S.mono (S.join (S.symm hpq) (hp z s hz))
    rw [← add_assoc, add_comm t r]
    exact add_le_add hle le_rfl
  closed := by
    intro p r H q s hq
    apply S.closed
    intro u hu
    obtain ⟨t,ht,hgap⟩ := room hu
    apply S.mono (H (r+t) (by simpa using add_lt_add_of_le_of_lt (le_refl r) ht) q s hq)
    rw [add_right_comm]; exact hgap.le

theorem Fine.contains (h : Fine S F) {p r} (hp : F p r) : h.generate.atBall p r :=
  fun _ _ hq => h.meet hp hq

theorem Fine.unique (h : Fine S F) (x : Point S) (sub : ∀ p r, F p r → x.atBall p r) :
    x = h.generate := by
  have inc : ∀ p r, x.atBall p r → h.generate.atBall p r :=
    fun _ _ hp q s hq => x.fine.meet hp (sub q s hq)
  exact Point.ext fun p r => ⟨inc p r, fun hp => (x.test p r).mpr
    fun q s hq => h.generate.fine.meet hp (inc q s hq)⟩

theorem generation (h : Fine S F) : ∃! x : Point S, ∀ p r, F p r → x.atBall p r :=
  ⟨h.generate, fun _ _ hp => h.contains hp, h.unique⟩

def root (S : Space E L) (p : E) : Point S where
  atBall q r := S.sweep p r q
  fine := ⟨fun _ ht => ⟨p,0,S.zero.mpr rfl,ht⟩, fun hp hq => S.join (S.symm hp) hq⟩
  move hp hq hle := S.mono (S.join hp hq) hle
  closed := fun H => S.closed H

omit [IsOrderedCancelAddMonoid L] [Scale L] in
theorem zero_iff (x : Point S) (p : E) : x.atBall p 0 ↔ x = root S p := by
  constructor
  · intro hp
    apply Point.ext
    intro q r
    exact ⟨fun hq => by simpa [root] using x.fine.meet hp hq,
      fun h => x.move hp h (by simp)⟩
  · rintro rfl
    exact S.zero.mpr rfl

/-- The three-leg test. -/
def trip (x : Point S) (u : L) (y : Point S) : Prop :=
  ∀ p r, x.atBall p r → ∀ q s, y.atBall q s → S.sweep p (r+u+s) q

def completion (S : Space E L) : Space (Point S) L where
  sweep := trip
  zero := by
    intro x y
    constructor
    · intro h
      apply Point.ext
      intro p r
      constructor
      · intro hp
        apply (y.test p r).mpr
        intro q s hq
        simpa only [add_zero] using h p r hp q s hq
      · intro hp
        apply (x.test p r).mpr
        intro q s hq
        simpa only [add_zero, add_comm s r] using S.symm (h q s hq p r hp)
    · rintro rfl p r hp q s hq
      simpa using x.fine.meet hp hq
  mono := by
    intro x y r s h le p a hp q b hq
    exact S.mono (h p a hp q b hq) (add_le_add (add_le_add le_rfl le) le_rfl)
  symm := by
    intro x y u h p r hp q s hq
    rw [show r+u+s = s+u+r by simp only [add_left_comm, add_comm]]
    exact S.symm (h q s hq p r hp)
  reach := by
    intro x y
    obtain ⟨t,ht⟩ := positive (L := L)
    obtain ⟨a,ha⟩ := x.layer ht
    obtain ⟨b,hb⟩ := y.layer ht
    obtain ⟨w,hw⟩ := S.reach a b
    refine ⟨t+w+t, ?_⟩
    intro p r hp q s hq
    rw [show r+(t+w+t)+s = (r+t+w)+(t+s) by simp only [add_left_comm, add_comm]]
    exact S.join (S.join (x.fine.meet hp ha) hw) (y.fine.meet hb hq)
  join := by
    intro x y z u v h k p r hp q s hq
    apply S.closed
    intro a ha
    obtain ⟨t,ht,ht'⟩ := room₂ ha
    obtain ⟨c,hc⟩ := y.layer ht
    apply S.mono (S.join (h p r hp c t hc) (k c t hc q s hq))
    rw [show r+u+t+(t+v+s) = r+(u+v)+s+t+t by simp only [add_left_comm, add_comm]]
    exact ht'.le
  closed := by
    intro x y u H p r hp q s hq
    apply S.closed
    intro a ha
    obtain ⟨t,ht,ht'⟩ := room ha
    have h : u < u+t := by simpa using add_lt_add_of_le_of_lt (le_refl u) ht
    apply S.mono (H _ h p r hp q s hq)
    rw [show r+(u+t)+s = r+u+s+t by simp only [add_left_comm, add_comm]]
    exact ht'.le

theorem sweep_root (x : Point S) (u : L) (p : E) :
    (completion S).sweep x u (root S p) ↔ x.atBall p u := by
  constructor
  · intro H
    apply (x.test p u).mpr
    intro q s hq
    have h : (root S p).atBall p 0 := S.zero.mpr rfl
    simpa only [add_zero, add_comm s u] using S.symm (H q s hq p 0 h)
  · intro hp q s hq c t hc
    exact S.join (x.fine.meet hq hp) hc

theorem dense (x : Point S) {r : L} (hr : 0 < r) :
    ∃ p, (completion S).sweep x r (root S p) := by
  obtain ⟨p,hp⟩ := x.layer hr
  exact ⟨p,(sweep_root x r p).mpr hp⟩

theorem rooted_iff (x : Point S) (p : E) :
    x = root S p ↔ ∀ q r, x.atBall q r → S.sweep q r p := by
  rw [← zero_iff, x.test]
  simp only [zero_add]
  exact ⟨fun h q r hq => S.symm (h q r hq), fun h q r hq => S.symm (h q r hq)⟩

/-- Flatten a family over the completion without selecting representatives. -/
theorem complete (H : Point (completion S)) : ∃ y, H = root (completion S) y := by
  let A : E → L → Prop := fun p u =>
    ∃ x r s, H.atBall x r ∧ x.atBall p s ∧ u = r+s
  have ha : Fine S A := by
    constructor
    · intro u hu
      obtain ⟨t,ht,htu⟩ := small hu
      obtain ⟨x,hx⟩ := H.layer ht
      obtain ⟨p,hp⟩ := x.layer ht
      exact ⟨p,t+t,⟨x,t,t,hx,hp,rfl⟩,htu⟩
    · rintro p _ q _ ⟨x,r,s,hx,hp,rfl⟩ ⟨y,u,v,hy,hq,rfl⟩
      rw [show r+s+(u+v) = s+(r+u)+v by simp only [add_left_comm, add_comm]]
      exact H.fine.meet hx hy p s hp q v hq
  refine ⟨ha.generate, (rooted_iff H _).mpr ?_⟩
  intro x r hx p s hp q t hq
  rw [add_comm s r]
  exact ha.generate.fine.meet (ha.contains ⟨x,r,s,hx,hp,rfl⟩) hq

end MetricBalls.Rulers
