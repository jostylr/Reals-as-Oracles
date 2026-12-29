import MetricBalls.SweepCompactness

/-! Positive properness for the filter formulations of Theorem 14. -/
namespace MetricBalls.Rulers.Positive
open Scale Filter Set
variable {L E : Type*} [AddCommMonoid L] [LinearOrder L] [IsOrderedCancelAddMonoid L]
  [Scale L] {S : Space E L}

/-- Every requirement has a witness, in place of nontriviality by negation. -/
def Proper {X : Type*} (F : Filter X) := ∀ A ∈ F, A.Nonempty

def Compact (S : Space E L) : Prop :=
  ∀ H : Filter (Point S), Proper H → ∃ x, ∀ A ∈ H, ∀ t : L, 0 < t →
    ∃ y ∈ A, trip x t y

theorem via_centers : Compact S ↔
    ∀ F : Filter E, Proper F → ∃ x : Point S, Clusters x F := by
  constructor
  · intro h F hf
    let H : Filter (Point S) := {
      sets := {A | {p | root S p ∈ A} ∈ F}
      univ_sets := F.univ_sets
      sets_of_superset := fun h le => F.sets_of_superset h (fun _ hp => le hp)
      inter_sets := fun h k => F.inter_sets h k }
    have hn : Proper H := by
      intro A ha
      obtain ⟨p,hp⟩ := hf {p | root S p ∈ A} ha
      exact ⟨root S p,hp⟩
    obtain ⟨x,hx⟩ := h H hn
    refine ⟨x,?_⟩
    intro A hA t ht
    have hb : root S '' A ∈ H := F.sets_of_superset hA (fun p hp => ⟨p,hp,rfl⟩)
    obtain ⟨_,⟨p,hp,rfl⟩,q⟩ := hx _ hb t ht
    exact ⟨p,hp,(sweep_root x t p).mp q⟩
  · intro h H hn
    have ht : Proper (thicken S H) := by
      rintro A ⟨B,hB,t,ht,h⟩
      obtain ⟨y,hy⟩ := hn B hB
      obtain ⟨p,hp⟩ := y.layer ht
      exact ⟨p,h y hy p hp⟩
    obtain ⟨x,hx⟩ := h _ ht
    refine ⟨x,?_⟩
    intro A hA t ht
    obtain ⟨u,hu,hu'⟩ := small ht
    have hb : {p | ∃ y ∈ A, y.atBall p u} ∈ thicken S H :=
      ⟨A,hA,u,hu,fun y hy p hp => ⟨y,hy,hp⟩⟩
    obtain ⟨p,⟨y,hy,hp⟩,hq⟩ := hx _ hb u hu
    exact ⟨y,hy,(completion S).mono ((completion S).join ((sweep_root x u p).mpr hq)
      ((completion S).symm ((sweep_root y u p).mpr hp))) hu'.le⟩

theorem via_enlargement : Compact S ↔ ∀ F : Filter E, Proper F →
    ∃ G : Filter E, (∀ A ∈ F, A ∈ G) ∧ Proper G ∧ Precise S G := by
  rw [via_centers]
  constructor
  · intro h F hn
    obtain ⟨x,hx⟩ := h F hn
    let G : Filter E := {
      sets := {A | ∃ B ∈ F, ∃ t, 0 < t ∧ ∀ p ∈ B, x.atBall p t → p ∈ A}
      univ_sets := by
        obtain ⟨t,ht⟩ := positive (L := L)
        exact ⟨univ,F.univ_sets,t,ht,fun _ _ _ => trivial⟩
      sets_of_superset := by
        rintro _ _ ⟨B,hB,t,ht,k⟩ le
        exact ⟨B,hB,t,ht,fun p hp hv => le (k p hp hv)⟩
      inter_sets := by
        rintro _ _ ⟨B,hB,t,ht,k⟩ ⟨C,hC,s,hs,l⟩
        exact ⟨B ∩ C,F.inter_sets hB hC,min t s,lt_min ht hs,fun p hp hv =>
          ⟨k p hp.1 (x.mono hv (min_le_left _ _)),l p hp.2 (x.mono hv (min_le_right _ _))⟩⟩ }
    refine ⟨G,?_,?_,?_⟩
    · intro A hA
      obtain ⟨t,ht⟩ := positive (L := L)
      exact ⟨A,hA,t,ht,fun _ hp _ => hp⟩
    · rintro A ⟨B,hB,t,ht,k⟩
      obtain ⟨p,hp,hq⟩ := hx B hB t ht
      exact ⟨p,k p hp hq⟩
    · intro t ht
      obtain ⟨s,hs,hst⟩ := small ht
      obtain ⟨p,hp⟩ := x.layer hs
      exact ⟨p,s+s,hs.trans_le (by simpa only [zero_add] using add_le_add (least s) (le_refl s)),hst,
        univ,F.univ_sets,s,hs,fun _ _ hq => x.fine.meet hp hq⟩
  · intro h F hn
    obtain ⟨G,le,ng,pr⟩ := h F hn
    let A := fun p r => 0 < r ∧ {q | S.sweep p r q} ∈ G
    have ha : Fine S A := by
      constructor
      · intro t ht
        obtain ⟨p,r,hr,hrt,hp⟩ := pr t ht
        exact ⟨p,r,⟨hr,hp⟩,hrt⟩
      · intro p r q s hp hq
        obtain ⟨z,hz⟩ := ng _ (G.inter_sets hp.2 hq.2)
        exact S.join hz.1 (S.symm hz.2)
    refine ⟨ha.generate,?_⟩
    intro B hB t ht
    obtain ⟨u,hu,hut⟩ := small ht
    obtain ⟨p,r,hr,hru,hp⟩ := pr u hu
    obtain ⟨q,hq⟩ := ng _ (G.inter_sets (le B hB) hp)
    exact ⟨q,hq.1,ha.generate.move (ha.contains ⟨hr,hp⟩) hq.2
      ((add_le_add hru.le hru.le).trans hut.le)⟩

/-- Uniqueness of an overlap forces refinement for a compact target. -/
theorem unique_overlap {K : Type*} [AddCommMonoid K] [LinearOrder K] [Scale K]
    (em : ∀ P : Prop, P ∨ ¬ P) {T : Space E K} (x : Point T) (y : Point S)
    (hc : Compact S) : Refines x y ↔ ∀ z, Overlap x z → y = z :=
  unique_overlap_em em x y ((cluster_of_witnesses (via_centers.mp hc)).clusterAt x)

end MetricBalls.Rulers.Positive
