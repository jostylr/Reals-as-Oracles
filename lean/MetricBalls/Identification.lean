import Mathlib.Data.Set.Finite.Basic
import MetricBalls.ChangeBase
import MetricBalls.Calibration
import MetricBalls.Comparison
import MetricBalls.Branches

/-! # Uniqueness and converse statements for the ruler construction -/
namespace MetricBalls.Rulers

variable {E L K D : Type*} [AddCommMonoid L] [LinearOrder L] [IsOrderedCancelAddMonoid L]

omit [IsOrderedCancelAddMonoid L] in
/-- A numerical calibration forces both of the extra ruler axioms. -/
theorem Calibration.toScale (c : Calibration L) (lo : ∀ a : L, 0 ≤ a) : Scale L where
  least := lo
  positive := by
    obtain ⟨r,hr,_⟩ := c.between 0 1 le_rfl zero_lt_one
    exact ⟨r,c.strict.lt_iff_lt.mp (by simpa using hr)⟩
  room := by
    intro a b h
    obtain ⟨r,hr,h'⟩ := c.between 0 _ le_rfl (sub_pos.mpr (c.strict h))
    refine ⟨r,c.strict.lt_iff_lt.mp (by simpa using hr),c.strict.lt_iff_lt.mp ?_⟩
    rw [map_add]
    linarith
  overtake := by
    intro a ha b
    have hp : 0 < c.val a := by simpa using c.strict ha
    obtain ⟨n,hn⟩ := exists_nat_gt (c.val b / c.val a)
    refine ⟨n,c.strict.lt_iff_lt.mp ?_⟩
    rw [map_nsmul,nsmul_eq_mul]
    exact (div_lt_iff₀ hp).mp hn

variable [Scale L] {S : Space E L}

/- Any naming of an extension gives the same point for each old centre and the mark. -/
namespace Extra
variable (e : Extra S D)

def asPoint (z : D) : Point S where
  atBall p r := e.space.sweep z r (e.old p)
  fine := by
    constructor
    · intro t ht
      rcases e.exhaust z with rfl | ⟨p,rfl⟩
      · exact e.read.fine.tiny t ht
      · exact ⟨p,0,e.space.zero.mpr rfl,ht⟩
    · intro p r q s hp hq
      exact (e.trace p _ q).mp (e.space.join (e.space.symm hp) hq)
  move := by
    intro p r q t u hp h hle
    exact e.space.mono (e.space.join hp ((e.trace p t q).mpr h)) hle
  closed := fun h => e.space.closed h

omit [IsOrderedCancelAddMonoid L] in
theorem old_point (p : E) : e.asPoint (e.old p) = root S p :=
  Point.ext fun q r => e.trace p r q

theorem isometry (a b : D) (r : L) :
    e.space.sweep a r b ↔ (completion S).sweep (e.asPoint a) r (e.asPoint b) := by
  rcases e.exhaust b with rfl | ⟨p,rfl⟩
  · rcases e.exhaust a with rfl | ⟨p,rfl⟩
    · exact iff_of_true (e.space.mono (e.space.zero.mpr rfl) (Scale.least r))
        ((completion S).mono ((completion S).zero.mpr rfl) (Scale.least r))
    · rw [e.old_point]
      exact ⟨fun h => (completion S).symm ((sweep_root _ _ _).mpr (e.space.symm h)),
        fun h => e.space.symm ((sweep_root _ _ _).mp ((completion S).symm h))⟩
  · rw [e.old_point]
    exact (sweep_root (e.asPoint a) r p).symm

theorem injective : Function.Injective e.asPoint := by
  intro a b h
  exact e.space.zero.mp ((e.isometry a b 0).mpr ((completion S).zero.mpr h))

omit [IsOrderedCancelAddMonoid L] in
theorem image (x : Point S) :
    (∃ z, e.asPoint z = x) ↔ x = e.read ∨ ∃ p, x = root S p := by
  constructor
  · rintro ⟨z,rfl⟩
    rcases e.exhaust z with rfl|⟨p,rfl⟩
    · exact Or.inl (Point.ext fun _ _ => Iff.rfl)
    · exact Or.inr ⟨p,e.old_point p⟩
  · rintro (rfl|⟨p,rfl⟩)
    · exact ⟨e.mark,Point.ext fun _ _ => Iff.rfl⟩
    · exact ⟨e.old p,e.old_point p⟩

end Extra

variable [AddCommMonoid K] [LinearOrder K] [IsOrderedCancelAddMonoid K] [Scale K]
  {T : Space E K}

theorem mutual_inverse {f : Point S → Point T} {g : Point T → Point S}
    (hf : Extends f) (hg : Extends g) : Function.LeftInverse g f := by
  intro x
  have ref : Refines x (g (f x)) := by
    intro r hr
    obtain ⟨t,ht,h⟩ := (extends_iff g).mp hg (f x) r hr
    obtain ⟨s,hs,k⟩ := (extends_iff f).mp hf x t ht
    exact ⟨s,hs,fun p hp => h p (k p hp)⟩
  have self : Refines x x := fun r hr => ⟨r,hr,fun _ hp => hp⟩
  exact ref.unique self.overlap

omit [Scale L] [IsOrderedCancelAddMonoid L] in
theorem Tree.finite_levels (T : Tree S) :
    (∀ t, 0 < t → ∃ D : Set E, D.Finite ∧ ∀ q, ∃ p ∈ D, S.sweep p t q) ↔
    (∀ n, {p | T.height p = n}.Finite) := by
  constructor
  · intro h n
    obtain ⟨D,hd,cov⟩ := h _ (T.pos n)
    apply (hd.image (T.cut n)).subset
    intro p hp
    obtain ⟨q,hq,h⟩ := cov p
    exact ⟨q,hq,((T.cylinder n q p).mp h).trans (T.fixed (le_of_eq hp))⟩
  · intro h t ht
    obtain ⟨n,hn⟩ := T.tiny t ht
    have fin : ∀ k : ℕ, {p | T.height p ≤ k}.Finite := by
      intro k
      induction k with
      | zero => simpa using h 0
      | succ k ih =>
        apply (ih.union (h (k+1))).subset
        intro p hp
        change T.height p ≤ k + 1 at hp
        exact (lt_or_eq_of_le hp).imp_left Nat.le_of_lt_succ
    refine ⟨_, fin n, ?_⟩
    intro q
    have le : T.height (T.cut n q) ≤ n := by rw [T.level]; exact min_le_left _ _
    exact ⟨_,le,S.mono ((T.cylinder n _ _).mpr (T.fixed le)) hn.le⟩

end MetricBalls.Rulers
