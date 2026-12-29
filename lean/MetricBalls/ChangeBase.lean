import MetricBalls.Rulers
import Mathlib.Algebra.Group.Hom.Defs

/-! # One-point extensions, restriction of centres and lengths, and comparison -/
namespace MetricBalls.Rulers
open Scale

variable {L E D K : Type*} [AddCommMonoid L] [LinearOrder L] [IsOrderedCancelAddMonoid L]
  [Scale L] {S : Space E L}

def pull (T : Space D L) (i : E → D) (hi : Function.Injective i) : Space E L where
  sweep p r q := T.sweep (i p) r (i q)
  zero := T.zero.trans hi.eq_iff
  mono := T.mono
  symm := T.symm
  reach p q := T.reach (i p) (i q)
  join := T.join
  closed := T.closed

/-- A proposed extra point, possibly equal to an old one. -/
structure Extra (S : Space E L) (D : Type*) where
  space : Space D L
  old : E → D
  mark : D
  trace : ∀ p r q, space.sweep (old p) r (old q) ↔ S.sweep p r q
  denseAt : ∀ t : L, 0 < t → ∃ p, space.sweep mark t (old p)
  exhaust : ∀ z, z = mark ∨ ∃ p, z = old p

def Extra.read (e : Extra S D) : Point S where
  atBall p r := e.space.sweep e.mark r (e.old p)
  fine := by
    constructor
    · intro t ht
      obtain ⟨u, hu, hu'⟩ := room ht
      obtain ⟨p,hp⟩ := e.denseAt u hu
      exact ⟨p,u,hp,by simpa using hu'⟩
    · intro p r q s hp hq
      exact (e.trace p _ q).mp (e.space.join (e.space.symm hp) hq)
  move := by
    intro p r q t u hp h hle
    exact e.space.mono (e.space.join hp ((e.trace p t q).mpr h)) hle
  closed := fun h => e.space.closed h

def extension (x : Point S) : Extra S {z : Point S // z = x ∨ ∃ p, z = root S p} where
  space := pull (completion S) Subtype.val Subtype.val_injective
  old p := ⟨root S p, Or.inr ⟨p,rfl⟩⟩
  mark := ⟨x, Or.inl rfl⟩
  trace p r q := sweep_root (root S p) r q
  denseAt _ ht := dense x ht
  exhaust := by
    rintro ⟨z,h⟩
    rcases h with h|⟨p,h⟩
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr ⟨p,Subtype.ext h⟩

theorem read_extension (x : Point S) : (extension x).read = x :=
  Point.ext fun p r => sweep_root x r p

variable [AddCommMonoid K] [LinearOrder K] [IsOrderedCancelAddMonoid K] [Scale K]
  {T : Space D K}

/-- Change of base along a map of centres and a coinitial additive map of lengths. -/
structure Base (T : Space D K) (S : Space E L) where
  i : D → E
  f : K →+ L
  strict : StrictMono f
  short : ∀ t : L, 0 < t → ∃ k, 0 < k ∧ f k < t
  trace : ∀ p r q, S.sweep (i p) (f r) (i q) ↔ T.sweep p r q

namespace Base
variable (b : Base T S)

def answers (x : Point T) (p : E) (r : L) :=
  ∃ q k, x.atBall q k ∧ b.i q = p ∧ b.f k = r

omit [IsOrderedCancelAddMonoid L] [Scale L] [IsOrderedCancelAddMonoid K] [Scale K] in
theorem fine (x : Point T) : Fine S (b.answers x) := by
  constructor
  · intro t ht
    obtain ⟨k,hk,hu⟩ := b.short t ht
    obtain ⟨p,hp⟩ := x.layer hk
    exact ⟨_,_,⟨p,k,hp,rfl,rfl⟩,hu⟩
  · rintro _ _ _ _ ⟨p,r,hp,rfl,rfl⟩ ⟨q,s,hq,rfl,rfl⟩
    rw [← map_add]
    exact (b.trace p _ q).mpr (x.fine.meet hp hq)

def lift (x : Point T) : Point S := (b.fine x).generate

theorem restrict (x : Point T) (p : D) (r : K) :
    (b.lift x).atBall (b.i p) (b.f r) ↔ x.atBall p r := by
  constructor
  · intro h
    apply (x.test p r).mpr
    intro q s hq
    apply (b.trace p _ q).mp
    rw [map_add]
    exact h _ _ ⟨q,s,hq,rfl,rfl⟩
  · exact fun h => (b.fine x).contains ⟨p,r,h,rfl,rfl⟩

theorem injective : Function.Injective b.lift := by
  intro x y h
  apply Point.ext
  intro p r
  rw [← b.restrict x, ← b.restrict y, h]

theorem preserves (x y : Point T) (u : K) :
    trip (b.lift x) (b.f u) (b.lift y) ↔ trip x u y := by
  constructor
  · intro H p r hp q s hq
    apply (b.trace p _ q).mp
    simp only [map_add]
    exact H _ _ ((b.restrict x p r).mpr hp) _ _ ((b.restrict y q s).mpr hq)
  · intro H p r hp q s hq
    apply S.closed
    intro w hw
    obtain ⟨a,ha,ha'⟩ := room₂ hw
    obtain ⟨t,ht,ht'⟩ := small ha
    obtain ⟨k,hk,hk'⟩ := b.short t ht
    obtain ⟨c,hc⟩ := x.layer hk
    obtain ⟨d,hd⟩ := y.layer hk
    have hcd := (b.trace c _ d).mpr (H c k hc d k hd)
    simp only [map_add] at hcd
    have hp' := (b.lift x).fine.meet hp ((b.restrict x c k).mpr hc)
    have hq' := (b.lift y).fine.meet ((b.restrict y d k).mpr hd) hq
    apply S.mono (S.join (S.join hp' hcd) hq')
    have le : b.f k + b.f k ≤ a := (add_le_add hk'.le hk'.le).trans ht'.le
    calc
      _ = r+b.f u+s+(b.f k+b.f k)+(b.f k+b.f k) := by simp only [add_left_comm, add_comm]
      _ ≤ r+b.f u+s+a+a := add_le_add (add_le_add le_rfl le) le
      _ ≤ w := ha'.le

theorem image (y : Point S) :
    (∃ x, b.lift x = y) ↔ ∀ t : L, 0 < t → ∃ p, y.atBall (b.i p) t := by
  constructor
  · rintro ⟨x,rfl⟩ t ht
    obtain ⟨k,hk,hkt⟩ := b.short t ht
    obtain ⟨p,hp⟩ := x.layer hk
    exact ⟨p,(b.lift x).mono ((b.restrict x p k).mpr hp) hkt.le⟩
  · intro h
    let A := fun p r => y.atBall (b.i p) (b.f r)
    have ha : Fine T A := by
      constructor
      · intro t ht
        obtain ⟨k,hk,hkt⟩ := room ht
        obtain ⟨p,hp⟩ := h _ (show 0 < b.f k by simpa using b.strict hk)
        exact ⟨p,k,hp,by simpa using hkt⟩
      · intro p r q s hp hq
        apply (b.trace p _ q).mp
        rw [map_add]
        exact y.fine.meet hp hq
    refine ⟨ha.generate, ?_⟩
    let B := fun p r => ∃ q k, A q k ∧ b.i q = p ∧ b.f k = r
    have hb : Fine S B := by
      constructor
      · intro t ht
        obtain ⟨k,hk,hkt⟩ := b.short t ht
        obtain ⟨p,hp⟩ := h _ (show 0 < b.f k by simpa using b.strict hk)
        exact ⟨_,_,⟨p,k,hp,rfl,rfl⟩,hkt⟩
      · rintro _ _ _ _ ⟨p,r,hp,rfl,rfl⟩ ⟨q,s,hq,rfl,rfl⟩
        exact y.fine.meet hp hq
    apply Eq.trans (hb.unique (b.lift ha.generate) ?_) (hb.unique y ?_).symm
    · rintro _ _ ⟨p,r,hp,rfl,rfl⟩
      exact (b.restrict _ p r).mpr (ha.contains hp)
    · rintro _ _ ⟨p,r,hp,rfl,rfl⟩
      exact hp

theorem onto : Function.Surjective b.lift ↔
    ∀ p t, 0 < t → ∃ q, S.sweep p t (b.i q) := by
  constructor
  · intro h p
    exact (b.image (root S p)).mp (h _)
  · intro h y
    apply (b.image y).mpr
    intro t ht
    obtain ⟨s,hs,hst⟩ := small ht
    obtain ⟨p,hp⟩ := y.layer hs
    obtain ⟨q,hq⟩ := h p s hs
    exact ⟨q,y.move hp hq hst.le⟩

end Base

end MetricBalls.Rulers
