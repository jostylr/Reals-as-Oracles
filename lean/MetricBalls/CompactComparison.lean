import MetricBalls.Identification
import MetricBalls.RulerMaps
import MetricBalls.Measurement
import MetricBalls.PositiveFilters

/-! # Stronger comparisons (Section 10)

The local form of Theorem 13, Corollary 10.1, and the tests for a uniform
homeomorphism and an isometry over the old points. -/
namespace MetricBalls.Rulers
open Scale Filter Set
variable {E L K : Type*}
  [AddCommMonoid L] [LinearOrder L] [IsOrderedCancelAddMonoid L] [Scale L]
  [AddCommMonoid K] [LinearOrder K] [IsOrderedCancelAddMonoid K] [Scale K]
  {S : Space E L} {T : Space E K}

/-- The closure of the roots of a set of old centres. -/
def closureOf (T : Space E K) (A : E → Prop) : Set (Point T) :=
  {z | ∀ t, 0 < t → ∃ p, A p ∧ z.atBall p t}

/-- Compactness of a subset, in the cluster point formulation. -/
def CompactOn (T : Space E K) (C : Set (Point T)) : Prop :=
  ∀ H : Filter (Point T), Positive.Proper H → C ∈ H →
    ∃ z ∈ C, ∀ A ∈ H, ∀ t : K, 0 < t → ∃ y ∈ A, trip z t y

omit [IsOrderedCancelAddMonoid L] [Scale L] in
theorem clusterAt_of_compactOn {x : Point S} {a : L} (ha : 0 < a)
    (hc : CompactOn T (closureOf T fun p => x.atBall p a)) : ClusterAt x T := by
  intro A ne mono sub
  let H : Filter (Point T) := {
    sets := {B | ∃ r, 0 < r ∧ ∀ p, A r p → root T p ∈ B}
    univ_sets := ⟨a,ha,fun _ _ => trivial⟩
    sets_of_superset := by
      rintro _ _ ⟨r,hr,h⟩ le
      exact ⟨r,hr,fun p hp => le (h p hp)⟩
    inter_sets := by
      rintro _ _ ⟨r,hr,h⟩ ⟨s,hs,k⟩
      exact ⟨min r s,lt_min hr hs,fun p hp =>
        ⟨h p (mono _ _ (lt_min hr hs) (min_le_left _ _) p hp),
          k p (mono _ _ (lt_min hr hs) (min_le_right _ _) p hp)⟩⟩ }
  obtain ⟨z,_,hz⟩ := hc H
    (by
      rintro B ⟨r,hr,h⟩
      obtain ⟨p,hp⟩ := ne r hr
      exact ⟨_,h p hp⟩)
    ⟨a,ha,fun p hp t _ => ⟨p,sub a ha p hp,T.mono (T.zero.mpr rfl) (least t)⟩⟩
  refine ⟨z,fun r hr t ht => ?_⟩
  obtain ⟨_,⟨p,hp,rfl⟩,h⟩ := hz (root T '' {p | A r p}) ⟨r,hr,fun p hp => ⟨p,hp,rfl⟩⟩ t ht
  exact ⟨p,hp,(sweep_root z t p).mp h⟩

omit [IsOrderedCancelAddMonoid L] in
/-- Theorem 13, assuming only that one closure of a layer of x is compact. -/
theorem local_overlap {x : Point S} {a : L} (ha : 0 < a)
    (hc : CompactOn T (closureOf T fun p => x.atBall p a)) :
    (∃ y : Point T, Overlap x y) ∧
    ∀ y : Point T, Refines x y ↔ Overlap x y ∧ ∀ z, Overlap x z → z = y := by
  have h := clusterAt_of_compactOn ha hc
  refine ⟨h.overlap,fun y => ⟨fun r => ⟨r.overlap,fun _ hz => (r.unique hz).symm⟩,fun u => ?_⟩⟩
  exact (unique_overlap_em Classical.em x y h).mpr fun z hz => (u.2 z hz).symm

omit [IsOrderedCancelAddMonoid L] [Scale L] [IsOrderedCancelAddMonoid K] [Scale K] in
theorem Overlap.symm {x : Point S} {y : Point T} (h : Overlap x y) : Overlap y x :=
  fun r hr s hs => (h s hs r hr).imp fun _ => And.symm

/-- The first assertion of Corollary 10.1. -/
theorem extends_iff_overlap (hc : CompactSweeps T) :
    (∃ f : Point S → Point T, Extends f) ↔
      ∀ (x : Point S) (y z : Point T), Overlap x y → Overlap x z → y = z := by
  have cl (x : Point S) := (clusterProperty (K := L) hc).clusterAt x
  constructor
  · rintro ⟨f,h⟩ x y z hy hz
    have r := (extends_iff f).mp h x
    exact (r.unique hy).symm.trans (r.unique hz)
  · intro h
    apply extension_criterion.mpr
    intro x
    obtain ⟨y,hy⟩ := (cl x).overlap
    have r := (unique_overlap_em Classical.em x y (cl x)).mpr fun z hz => h x y z hy hz
    exact (comparison x).mpr ⟨y,r,fun _ hz => hz.unique r.overlap⟩

/-- A homeomorphism over the old points. -/
def Homeo (f : Point S → Point T) : Prop :=
  Extends f ∧ ∃ g : Point T → Point S, Extends g ∧
    Function.LeftInverse g f ∧ Function.RightInverse g f

/-- A uniform homeomorphism over the old points. -/
def UniformHomeo (f : Point S → Point T) : Prop :=
  (∀ p, f (root S p) = root T p) ∧ RulerMaps.Uniform (completion S) (completion T) f ∧
  ∃ g : Point T → Point S, (∀ p, g (root T p) = root S p) ∧
    RulerMaps.Uniform (completion T) (completion S) g ∧
    Function.LeftInverse g f ∧ Function.RightInverse g f

theorem extends_of_uniform {f : Point S → Point T}
    (old : ∀ p, f (root S p) = root T p)
    (h : RulerMaps.Uniform (completion S) (completion T) f) : Extends f :=
  ⟨old,fun x s hs => (h s hs).imp fun _ k => ⟨k.1,k.2 x⟩⟩

theorem homeo_iff_tests : (∃ f : Point S → Point T, Homeo f) ↔
    (∀ x : Point S, Test x T) ∧ ∀ y : Point T, Test y S := by
  rw [← extension_criterion, ← extension_criterion]
  constructor
  · rintro ⟨f,h,g,k,_⟩
    exact ⟨⟨f,h⟩,g,k⟩
  · rintro ⟨⟨f,h⟩,g,k⟩
    exact ⟨f,h,g,k,mutual_inverse h k,mutual_inverse k h⟩

/-- The uniform test on the old sweeps, stated for both directions at once. -/
theorem uniformHomeo_iff : (∃ f : Point S → Point T, UniformHomeo f) ↔
    RulerMaps.Uniform S T id ∧ RulerMaps.Uniform T S id := by
  constructor
  · rintro ⟨f,old,h,g,old',k,_⟩
    constructor
    · intro s hs
      obtain ⟨r,hr,H⟩ := h s hs
      refine ⟨r,hr,fun p q hpq => ?_⟩
      have a := H _ _ ((sweep_root (root S p) r q).mpr hpq)
      rw [old,old] at a
      exact (sweep_root (root T p) s q).mp a
    · intro s hs
      obtain ⟨r,hr,H⟩ := k s hs
      refine ⟨r,hr,fun p q hpq => ?_⟩
      have a := H _ _ ((sweep_root (root T p) r q).mpr hpq)
      rw [old',old'] at a
      exact (sweep_root (root S p) s q).mp a
  · rintro ⟨h,k⟩
    have a := RulerMaps.extend_uniform id h
    have b := RulerMaps.extend_uniform id k
    have a' := RulerMaps.extend_root id h
    have b' := RulerMaps.extend_root id k
    exact ⟨_,a',a,_,b',b,mutual_inverse (extends_of_uniform a' a) (extends_of_uniform b' b),
      mutual_inverse (extends_of_uniform b' b) (extends_of_uniform a' a)⟩

omit [IsOrderedCancelAddMonoid K] [Scale K] in
/-- For a compact source the pointwise test holds uniformly over the old points. -/
theorem uniform_of_compact (hc : CompactSweeps S) (h : ∀ x : Point S, Test x T) :
    RulerMaps.Uniform S T id := by
  intro s hs
  by_contra! bad
  obtain ⟨x,hx⟩ := clusterProperty (K := L) hc
    (fun r p => ∃ q, S.sweep p r q ∧ ¬ T.sweep p s q) bad
    (fun _ _ _ le _ hp => hp.imp fun _ k => ⟨S.mono k.1 le,k.2⟩)
  obtain ⟨r,hr,H⟩ := h x s hs
  obtain ⟨u,hu,uu⟩ := small hr
  obtain ⟨p,⟨q,hpq,no⟩,hp⟩ := hx u hu u hu
  refine no (H p q (x.mono hp ?_) (x.move hp hpq uu.le))
  exact le_trans (by simpa only [add_zero] using add_le_add (le_refl u) (least u)) uu.le

/-- Corollary 10.1, the equivalences for two compact completions. -/
theorem compact_comparison (hs : CompactSweeps S) (ht : CompactSweeps T) :
    ((∃ f : Point S → Point T, Function.Bijective f ∧ ∀ x y, Overlap x y ↔ f x = y) ↔
      ∃ f : Point S → Point T, Homeo f) ∧
    ((∃ f : Point S → Point T, Homeo f) ↔ ∃ f : Point S → Point T, UniformHomeo f) := by
  have graph {f : Point S → Point T} (h : Extends f) (x y) : Overlap x y ↔ f x = y := by
    have r := (extends_iff f).mp h x
    exact ⟨fun o => r.unique o,fun e => e ▸ r.overlap⟩
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · rintro ⟨f,bij,h⟩
    apply homeo_iff_tests.mpr
    constructor
    · apply extension_criterion.mp
      exact (extends_iff_overlap ht).mpr fun x y z hy hz =>
        ((h x y).mp hy).symm.trans ((h x z).mp hz)
    · apply extension_criterion.mp
      exact (extends_iff_overlap hs).mpr fun x y z hy hz =>
        bij.1 (((h y x).mp hy.symm).trans ((h z x).mp hz.symm).symm)
  · rintro ⟨f,h,g,_,l,r⟩
    exact ⟨f,⟨l.injective,r.surjective⟩,graph h⟩
  · intro h
    obtain ⟨a,b⟩ := homeo_iff_tests.mp h
    exact uniformHomeo_iff.mpr ⟨uniform_of_compact hs a,uniform_of_compact ht b⟩
  · rintro ⟨f,old,h,g,old',k,l,r⟩
    exact ⟨f,extends_of_uniform old h,g,extends_of_uniform old' k,l,r⟩

section
variable (c : Calibration L) (e : Calibration K)

theorem measure_root (p q : E) :
    c.measure (completion S) (root S p) (root S q) = c.measure S p q :=
  c.determined _ (c.positive_measure S p q) fun r =>
    (sweep_root (root S p) r q).trans (c.recover S p q r)

omit [IsOrderedCancelAddMonoid L] [IsOrderedCancelAddMonoid K] in
private theorem uniform_of_measure (h : ∀ p q, c.measure S p q = e.measure T p q) :
    RulerMaps.Uniform S T id := by
  intro s hs
  obtain ⟨r,hr,hr'⟩ := c.between 0 (e.val s) le_rfl (by simpa using e.strict hs)
  refine ⟨r,c.strict.lt_iff_lt.mp (by simpa using hr),fun p q hpq => ?_⟩
  exact (e.recover T p q s).mpr ((h p q).symm.le.trans
    (((c.recover S p q r).mp hpq).trans hr'.le))

/-- After fixing units, the completions are isometric over the old points exactly
when the two infima of successful lengths agree. -/
theorem isometry_iff :
    (∃ f : Point S → Point T, Function.Bijective f ∧ (∀ p, f (root S p) = root T p) ∧
      ∀ x y, e.measure (completion T) (f x) (f y) = c.measure (completion S) x y) ↔
    ∀ p q, c.measure S p q = e.measure T p q := by
  constructor
  · rintro ⟨f,_,old,h⟩ p q
    have a := h (root S p) (root S q)
    rw [old,old,measure_root,measure_root] at a
    exact a.symm
  · intro h
    obtain ⟨f,old,u,g,old',v,l,r⟩ := uniformHomeo_iff.mpr
      ⟨uniform_of_measure c e h,uniform_of_measure e c fun p q => (h p q).symm⟩
    refine ⟨f,⟨l.injective,r.surjective⟩,old,fun x y => ?_⟩
    let dX := c.metric (completion S)
    let dY := e.metric (completion T)
    have near (x : Point S) (ε : ℝ) (hε : 0 < ε) : ∃ p,
        c.measure (completion S) x (root S p) < ε ∧
        e.measure (completion T) (f x) (root T p) < ε := by
      obtain ⟨a,ha,ha'⟩ := c.between 0 ε le_rfl hε
      obtain ⟨b,hb,hb'⟩ := e.between 0 ε le_rfl hε
      obtain ⟨p,hp,hq⟩ := ((extends_iff f).mp (extends_of_uniform old u) x).overlap
        a (c.strict.lt_iff_lt.mp (by simpa using ha)) b
        (e.strict.lt_iff_lt.mp (by simpa using hb))
      exact ⟨p,((c.recover _ _ _ _).mp ((sweep_root x a p).mpr hp)).trans_lt ha',
        ((e.recover _ _ _ _).mp ((sweep_root (f x) b p).mpr hq)).trans_lt hb'⟩
    have cX (x y) : c.measure (completion S) x y = c.measure (completion S) y x :=
      dX.dist_comm x y
    have cY (x y) : e.measure (completion T) x y = e.measure (completion T) y x :=
      dY.dist_comm x y
    have tX (x y z) : c.measure (completion S) x z ≤
        c.measure (completion S) x y + c.measure (completion S) y z := dX.dist_triangle x y z
    have tY (x y z) : e.measure (completion T) x z ≤
        e.measure (completion T) x y + e.measure (completion T) y z := dY.dist_triangle x y z
    apply le_antisymm <;> apply le_of_forall_pos_le_add <;> intro ε hε
    all_goals
      obtain ⟨p,hp,hp'⟩ := near x (ε/4) (by linarith)
      obtain ⟨q,hq,hq'⟩ := near y (ε/4) (by linarith)
      have m : c.measure (completion S) (root S p) (root S q) =
          e.measure (completion T) (root T p) (root T q) := by
        rw [measure_root,measure_root,h]
    · linarith [tY (f x) (root T p) (f y),tY (root T p) (root T q) (f y),
        cY (root T q) (f y),tX (root S p) x (root S q),tX x y (root S q),cX (root S p) x]
    · linarith [tX x (root S p) y,tX (root S p) (root S q) y,cX (root S q) y,
        tY (root T p) (f x) (root T q),tY (f x) (f y) (root T q),cY (root T p) (f x)]

end
end MetricBalls.Rulers
