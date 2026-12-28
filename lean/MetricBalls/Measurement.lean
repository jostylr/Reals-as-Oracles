import MetricBalls.Calibration
import MetricBalls.Completion

/-! # From calibrated rulers to the metric completion -/

namespace MetricBalls.Rulers
open Scale LocatingFamily
noncomputable section

variable {E L : Type*} [AddCommMonoid L] [LinearOrder L] [IsOrderedCancelAddMonoid L]
  [Scale L]

namespace Calibration
variable (c : Calibration L) (S : Space E L)

omit [IsOrderedCancelAddMonoid L] in
theorem nonneg (r : L) : 0 ≤ c.val r := by simpa using c.strict.monotone (least r)

def lengths (p q : E) := {a : ℝ | ∃ r, S.sweep p r q ∧ c.val r = a}

def measure (p q : E) := sInf (c.lengths S p q)

omit [IsOrderedCancelAddMonoid L] in
theorem below (p q : E) : BddBelow (c.lengths S p q) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨r,_,rfl⟩
  exact c.nonneg r

omit [IsOrderedCancelAddMonoid L] [Scale L] in
theorem inhabited (p q : E) : (c.lengths S p q).Nonempty := by
  obtain ⟨r,h⟩ := S.reach p q
  exact ⟨_,r,h,rfl⟩

omit [IsOrderedCancelAddMonoid L] in
theorem positive_measure (p q : E) : 0 ≤ c.measure S p q := by
  apply le_csInf (c.inhabited S p q)
  rintro _ ⟨r,_,rfl⟩
  exact c.nonneg r

omit [IsOrderedCancelAddMonoid L] in
theorem recover (p q : E) (r : L) : S.sweep p r q ↔ c.measure S p q ≤ c.val r := by
  refine ⟨fun h => csInf_le (c.below S p q) ⟨r,h,rfl⟩,fun h => S.closed ?_⟩
  intro s hs
  obtain ⟨_,⟨t,ht,rfl⟩,lt⟩ := exists_lt_of_csInf_lt (c.inhabited S p q)
    (lt_of_le_of_lt h (c.strict hs))
  exact S.mono ht (c.strict.lt_iff_lt.mp lt).le

omit [IsOrderedCancelAddMonoid L] in
theorem determined {p q : E} {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ r, S.sweep p r q ↔ d ≤ c.val r) : c.measure S p q = d := by
  apply le_antisymm
  · by_contra! lt
    obtain ⟨r,hr,hr'⟩ := c.between _ _ hd lt
    exact hr'.not_ge ((c.recover S p q r).mp ((h r).mpr hr.le))
  · apply le_csInf (c.inhabited S p q)
    rintro _ ⟨r,hr,rfl⟩
    exact (h r).mp hr

@[instance_reducible]
def metric : MetricSpace E where
  dist := c.measure S
  dist_self p := c.determined S le_rfl fun r =>
    iff_of_true (S.mono (S.zero.mpr rfl) (least r)) (c.nonneg r)
  dist_comm p q := c.determined S (c.positive_measure S q p) fun r =>
    (show S.sweep p r q ↔ S.sweep q r p from ⟨S.symm,S.symm⟩).trans (c.recover S q p r)
  dist_triangle p q z := by
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨r,hr,hr'⟩ := c.between _ (c.measure S p q + ε/2)
      (c.positive_measure S p q) (by linarith)
    obtain ⟨s,hs,hs'⟩ := c.between _ (c.measure S q z + ε/2)
      (c.positive_measure S q z) (by linarith)
    have h := (c.recover S p z (r+s)).mp (S.join
      ((c.recover S p q r).mpr hr.le) ((c.recover S q z s).mpr hs.le))
    rw [map_add] at h
    linarith
  eq_of_dist_eq_zero := by
    intro p q h
    apply S.zero.mp
    apply (c.recover S p q 0).mpr
    simpa using le_of_eq h

section
variable [MetricSpace E] {S : Space E L} {c : Calibration L}
  (h : ∀ p q r, S.sweep p r q ↔ dist p q ≤ c.val r)
include h

/-- Generate a real-ball family from the calibrated test balls. -/
def realTests (x : Point S) : FineFamily E where
  balls := {B | ∃ r, x.atBall B.1 r ∧ c.val r = B.2}
  nonneg := by
    rintro ⟨p,t⟩ ⟨r,_,e⟩
    exact e ▸ c.nonneg r
  meeting := by
    rintro ⟨p,a⟩ ⟨r,hp,er⟩ ⟨q,b⟩ ⟨s,hq,es⟩
    have H := (h _ _ _).mp (x.fine.meet hp hq)
    rw [map_add,er,es] at H
    exact H
  fine := by
    intro ε he
    obtain ⟨r,hr,hr'⟩ := c.between 0 _ le_rfl he
    obtain ⟨p,hp⟩ := x.layer (c.strict.lt_iff_lt.mp (by simpa using hr : c.val 0 < c.val r))
    exact ⟨(p,c.val r),⟨r,hp,rfl⟩,hr'⟩

def toReal (x : Point S) : LocatingFamily E := (realTests h x).gen

theorem restrict_real (x : Point S) (p : E) (r : L) :
    (p,c.val r) ∈ toReal h x ↔ x.atBall p r := by
  constructor
  · intro hp
    apply (x.test p r).mpr
    intro q s hq
    rw [h, map_add]
    exact (FineFamily.mem_gen.mp hp) (q,c.val s) ⟨s,hq,rfl⟩
  · intro hp
    exact (realTests h x).subset_gen (show (p,c.val r) ∈ (realTests h x).balls from ⟨r,hp,rfl⟩)

def restrictReal (y : LocatingFamily E) : Point S where
  atBall p r := (p,c.val r) ∈ y
  fine := by
    constructor
    · intro t ht
      obtain ⟨s,hs,hs'⟩ := room ht
      obtain ⟨p,hp⟩ := y.exists_rad_lt (show 0 < c.val s by simpa using c.strict hs)
      exact ⟨p,s,mem_iff_rad.mpr hp.le,by simpa using hs'⟩
    · intro p r q s hp hq
      rw [h,map_add]
      exact y.meeting _ hp _ hq
  move := by
    intro p r q t u hp hpq hle
    apply mem_iff_rad.mpr
    have a := mem_iff_rad.mp hp
    have b := (h p q t).mp hpq
    have d := c.strict.monotone hle
    rw [map_add] at d
    have e := y.rad_le_dist_add q p
    rw [dist_comm q p] at e
    linarith
  closed := by
    intro p r H
    apply mem_iff_rad.mpr
    by_contra! lt
    obtain ⟨s,hs,hs'⟩ := c.between _ _ (c.nonneg r) lt
    exact hs'.not_ge (mem_iff_rad.mp (H s (c.strict.lt_iff_lt.mp hs)))

def square : Point S ≃ LocatingFamily E where
  toFun := toReal h
  invFun := restrictReal h
  left_inv x := Point.ext (fun p r => restrict_real h x p r)
  right_inv y := by
    symm
    apply FineFamily.gen_unique
    rintro ⟨p,a⟩ ⟨r,hp,e⟩
    change c.val r = a at e
    subst a
    exact hp

theorem square_root (p : E) : square h (root S p) = point p := by
  apply (square h).symm.injective
  rw [Equiv.symm_apply_apply]
  apply Point.ext
  intro q r
  change S.sweep p r q ↔ (q,c.val r) ∈ point p
  rw [h,mem_iff_dist,dist_point,dist_comm]

theorem square_sweep (x y : Point S) (u : L) :
    trip x u y ↔ dist (square h x) (square h y) ≤ c.val u := by
  constructor
  · intro H
    apply le_of_forall_pos_le_add
    intro ε he
    obtain ⟨t,ht,ht'⟩ := c.between 0 (ε/4) le_rfl (by linarith)
    have pos : 0 < t := c.strict.lt_iff_lt.mp (by simpa using ht)
    obtain ⟨p,hp⟩ := x.layer pos
    obtain ⟨q,hq⟩ := y.layer pos
    have a : dist (square h x) (square h y) ≤ c.val t + dist p q + c.val t :=
      LocatingFamily.dist_le_span ((restrict_real h x p t).mpr hp) ((restrict_real h y q t).mpr hq)
    have d := (h _ _ _).mp (H _ _ hp _ _ hq)
    simp only [map_add] at d
    linarith
  · intro H p r hp q s hq
    rw [h,map_add,map_add]
    have d : dist p q - c.val r - c.val s ≤ dist (square h x) (square h y) :=
      LocatingFamily.gap_le_dist ((restrict_real h x p r).mpr hp) ((restrict_real h y q s).mpr hq)
    linarith

end
end Calibration
end
end MetricBalls.Rulers
