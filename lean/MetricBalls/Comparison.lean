import MetricBalls.Rulers

/-! # Comparing two systems of sweeps on the same set, before calibration -/
namespace MetricBalls.Rulers
open Scale

variable {E L K : Type*}
  [AddCommMonoid L] [LinearOrder L] [IsOrderedCancelAddMonoid L] [Scale L]
  [AddCommMonoid K] [LinearOrder K] [IsOrderedCancelAddMonoid K] [Scale K]
  {S : Space E L} {T : Space E K}

def Refines (x : Point S) (y : Point T) : Prop :=
  ∀ s, 0 < s → ∃ r, 0 < r ∧ ∀ p, x.atBall p r → y.atBall p s

def Overlap (x : Point S) (y : Point T) : Prop :=
  ∀ r, 0 < r → ∀ s, 0 < s → ∃ p, x.atBall p r ∧ y.atBall p s

def Test (x : Point S) (T : Space E K) : Prop :=
  ∀ s, 0 < s → ∃ r, 0 < r ∧ ∀ p q, x.atBall p r → x.atBall q r → T.sweep p s q

omit [IsOrderedCancelAddMonoid L] [Scale L] [IsOrderedCancelAddMonoid K] [Scale K] in
theorem Refines.overlap {x : Point S} {y : Point T} (h : Refines x y) : Overlap x y := by
  intro r hr s hs
  obtain ⟨u,hu,H⟩ := h s hs
  obtain ⟨p,hp⟩ := x.layer (lt_min hr hu)
  exact ⟨p,x.mono hp (min_le_left _ _),H p (x.mono hp (min_le_right _ _))⟩

omit [IsOrderedCancelAddMonoid L] [Scale L] in
theorem Refines.unique {x : Point S} {y z : Point T} (h : Refines x y) (k : Overlap x z) :
    y = z := by
  apply (completion T).zero.mp
  apply (completion T).closed
  intro s hs
  obtain ⟨a,ha,ha'⟩ := small hs
  obtain ⟨r,hr,H⟩ := h a ha
  obtain ⟨p,hp,hz⟩ := k r hr a ha
  exact (completion T).mono ((completion T).join ((sweep_root y _ _).mpr (H p hp))
    ((completion T).symm ((sweep_root z _ _).mpr hz))) ha'.le

/-- Produce the target family directly from its source layers. -/
def candidates (x : Point S) (T : Space E K) (p : E) (s : K) :=
  ∃ r, 0 < r ∧ x.atBall p r ∧ ∀ q, x.atBall q r → T.sweep p s q

omit [IsOrderedCancelAddMonoid L] [Scale L] [IsOrderedCancelAddMonoid K] in
theorem candidate_fine {x : Point S} (h : Test x T) : Fine T (candidates x T) := by
  constructor
  · intro t ht
    obtain ⟨s,hs,hst⟩ := room ht
    obtain ⟨r,hr,H⟩ := h s hs
    obtain ⟨p,hp⟩ := x.layer hr
    exact ⟨p,s,⟨r,hr,hp,fun q => H p q hp⟩,by simpa using hst⟩
  · rintro p s q t ⟨a,ha,_,H⟩ ⟨b,hb,_,J⟩
    obtain ⟨c,hc⟩ := x.layer (lt_min ha hb)
    exact T.join (H c (x.mono hc (min_le_left _ _)))
      (T.symm (J c (x.mono hc (min_le_right _ _))))

omit [IsOrderedCancelAddMonoid L] [Scale L] in
theorem refines_generated {x : Point S} (h : Test x T) :
    Refines x (candidate_fine h).generate := by
  intro s hs
  obtain ⟨r,hr,H⟩ := h s hs
  exact ⟨r,hr,fun p hp => (candidate_fine h).contains ⟨r,hr,hp,fun q => H p q hp⟩⟩

omit [IsOrderedCancelAddMonoid L] [Scale L] in
theorem comparison (x : Point S) : Test x T ↔ ∃! y : Point T, Refines x y := by
  constructor
  · intro h
    have ref := refines_generated h
    exact ⟨_,ref,fun _ hy => hy.unique ref.overlap⟩
  · rintro ⟨y,H,_⟩ s hs
    obtain ⟨t,ht,ht'⟩ := small hs
    obtain ⟨r,hr,h⟩ := H t ht
    exact ⟨r,hr,fun p q hp hq => T.mono (y.fine.meet (h p hp) (h q hq)) ht'.le⟩

/-- Continuity at every point, expressed entirely in positive sweeps. -/
def Extends (f : Point S → Point T) : Prop :=
  (∀ p, f (root S p) = root T p) ∧
  ∀ x s, 0 < s → ∃ r, 0 < r ∧ ∀ z, trip x r z → trip (f x) s (f z)

theorem extends_iff (f : Point S → Point T) : Extends f ↔ ∀ x, Refines x (f x) := by
  constructor
  · rintro ⟨old,cont⟩ x s hs
    obtain ⟨r,hr,H⟩ := cont x s hs
    refine ⟨r,hr,fun p hp => (sweep_root _ _ p).mp ?_⟩
    rw [← old p]
    exact H _ ((sweep_root x r p).mpr hp)
  · intro ref
    constructor
    · intro p
      apply (zero_iff _ p).mp
      apply Point.closed
      intro s hs
      obtain ⟨r,_,H⟩ := ref (root S p) s hs
      exact H p (S.mono (S.zero.mpr rfl) (least r))
    · intro x s hs
      obtain ⟨t,ht,ht'⟩ := small hs
      obtain ⟨r,hr,H⟩ := ref x t ht
      obtain ⟨u,hu,hu'⟩ := small hr
      refine ⟨u,hu,?_⟩
      intro z hz
      obtain ⟨p,hp,hq⟩ := (ref z).overlap u hu t ht
      have hp' := (sweep_root x r p).mp ((completion S).mono
        ((completion S).join hz ((sweep_root z u p).mpr hp)) hu'.le)
      exact (completion T).mono ((completion T).join ((sweep_root _ _ p).mpr (H p hp'))
        ((completion T).symm ((sweep_root _ _ p).mpr hq))) ht'.le

theorem extension_criterion : (∃ f : Point S → Point T, Extends f) ↔
    ∀ x : Point S, Test x T := by
  constructor
  · rintro ⟨f,h⟩ x
    have r := (extends_iff f).mp h x
    exact (comparison x).mpr ⟨_,r,fun _ hz => hz.unique r.overlap⟩
  · intro h
    exact ⟨fun x => (candidate_fine (h x)).generate,
      (extends_iff _).mpr fun x => refines_generated (h x)⟩

/-- Nested nonempty sets of old centres have a common adherent point.
This is the nested case of the compactness test in section 11. -/
def ClusterProperty (T : Space E K) (L : Type*) [AddCommMonoid L] [LinearOrder L] :=
  ∀ A : L → E → Prop, (∀ r, 0 < r → ∃ p, A r p) →
    (∀ r s, 0 < r → r ≤ s → ∀ p, A r p → A s p) →
    ∃ y : Point T, ∀ r, 0 < r → ∀ t, 0 < t → ∃ p, A r p ∧ y.atBall p t

/-- The part of the cluster property used at one source point. Only families of
centres lying in the layers of x are asked for a common adherent point. -/
def ClusterAt (x : Point S) (T : Space E K) :=
  ∀ A : L → E → Prop, (∀ r, 0 < r → ∃ p, A r p) →
    (∀ r s, 0 < r → r ≤ s → ∀ p, A r p → A s p) →
    (∀ r, 0 < r → ∀ p, A r p → x.atBall p r) →
    ∃ y : Point T, ∀ r, 0 < r → ∀ t, 0 < t → ∃ p, A r p ∧ y.atBall p t

omit [IsOrderedCancelAddMonoid L] [Scale L] [IsOrderedCancelAddMonoid K] [Scale K] in
theorem ClusterProperty.clusterAt (hc : ClusterProperty T L) (x : Point S) : ClusterAt x T :=
  fun A ne mono _ => hc A ne mono

omit [IsOrderedCancelAddMonoid L] [Scale L] [IsOrderedCancelAddMonoid K] [Scale K] in
/-- The first assertion of Theorem 13. Some target point overlaps x. -/
theorem ClusterAt.overlap {x : Point S} (hc : ClusterAt x T) : ∃ y : Point T, Overlap x y :=
  hc (fun r p => x.atBall p r) (fun _ hr => x.layer hr) (fun _ _ _ le _ hp => x.mono hp le)
    (fun _ _ _ hp => hp)

omit [IsOrderedCancelAddMonoid L] in
theorem unique_overlap_em (em : ∀ P : Prop, P ∨ ¬ P)
    (x : Point S) (y : Point T) (hc : ClusterAt x T) :
    Refines x y ↔ ∀ z, Overlap x z → y = z := by
  refine ⟨fun h _ hz => h.unique hz, ?_⟩
  intro H s hs
  rcases em (∃ r, 0 < r ∧ ∀ p, x.atBall p r → y.atBall p s) with yes | no
  · exact yes
  have bad (r) (hr : 0 < r) : ∃ p, x.atBall p r ∧ ¬ y.atBall p s := by
    rcases em (∃ p, x.atBall p r ∧ ¬ y.atBall p s) with yes | missing
    · exact yes
    apply False.elim
    apply no
    refine ⟨r,hr,fun p hp => ?_⟩
    rcases em (y.atBall p s) with hy | hy
    · exact hy
    exact (missing ⟨p,hp,hy⟩).elim
  obtain ⟨z,hz⟩ := hc (fun r p => x.atBall p r ∧ ¬ y.atBall p s) bad
    (fun _ _ _ le _ hp => ⟨x.mono hp.1 le,hp.2⟩) (fun _ _ _ hp => hp.1)
  have ov : Overlap x z := by
    intro r hr t ht
    obtain ⟨p,hp,hq⟩ := hz r hr t ht
    exact ⟨p,hp.1,hq⟩
  obtain ⟨a,ha⟩ := positive (L := L)
  obtain ⟨p,hp,hq⟩ := hz a ha s hs
  rw [← H z ov] at hq
  exact (hp.2 hq).elim

omit [IsOrderedCancelAddMonoid L] in
theorem unique_overlap (x : Point S) (y : Point T) (hc : ClusterProperty T L) :
    Refines x y ↔ ∀ z, Overlap x z → y = z := by
  exact unique_overlap_em Classical.em x y (hc.clusterAt x)

end MetricBalls.Rulers
