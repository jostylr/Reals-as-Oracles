import MetricBalls.Comparison
import Mathlib.Order.Filter.Basic

/-!
# Compactness by sweeps

Use the proper filter of supersets of finite intersections to express the
finite intersection property. A smaller filter in Lean contains more sets.
-/

namespace MetricBalls.Rulers
open Scale Filter Set
variable {L E : Type*} [AddCommMonoid L] [LinearOrder L] [IsOrderedCancelAddMonoid L]
  [Scale L] {S : Space E L}

def Clusters (x : Point S) (F : Filter E) :=
  ∀ A ∈ F, ∀ t : L, 0 < t → ∃ p ∈ A, x.atBall p t

def Precise (S : Space E L) (F : Filter E) :=
  ∀ t : L, 0 < t → ∃ p r, 0 < r ∧ r < t ∧ {q | S.sweep p r q} ∈ F

/-- Condition (a), using the cluster point formulation on the completed space. -/
def CompactSweeps (S : Space E L) : Prop :=
  ∀ H : Filter (Point S), H.NeBot → ∃ x, ∀ A ∈ H, ∀ t : L, 0 < t →
    ∃ y ∈ A, trip x t y

def thicken (S : Space E L) (H : Filter (Point S)) : Filter E where
  sets := {A | ∃ B ∈ H, ∃ t : L, 0 < t ∧ ∀ y ∈ B, ∀ p, y.atBall p t → p ∈ A}
  univ_sets := by
    obtain ⟨t,ht⟩ := positive (L := L)
    exact ⟨univ,univ_mem,t,ht,fun _ _ _ _ => trivial⟩
  sets_of_superset := by
    rintro A C ⟨B,hB,t,ht,h⟩ le
    exact ⟨B,hB,t,ht,fun y hy p hp => le (h y hy p hp)⟩
  inter_sets := by
    rintro A C ⟨B,hB,t,ht,h⟩ ⟨D,hD,s,hs,k⟩
    exact ⟨B ∩ D,inter_mem hB hD,min t s,lt_min ht hs,fun y hy p hp =>
      ⟨h y hy.1 p (y.mono hp (min_le_left _ _)),k y hy.2 p (y.mono hp (min_le_right _ _))⟩⟩

theorem compact_iff_clusters : CompactSweeps S ↔
    ∀ F : Filter E, F.NeBot → ∃ x : Point S, Clusters x F := by
  constructor
  · intro h F hf
    let H : Filter (Point S) := {
      sets := {A | {p | root S p ∈ A} ∈ F}
      univ_sets := F.univ_sets
      sets_of_superset := fun h le => F.sets_of_superset h (fun _ hp => le hp)
      inter_sets := fun h k => F.inter_sets h k }
    have hn : H.NeBot := by
      apply neBot_iff.mpr
      intro he
      have bad : (∅ : Set E) ∈ F := (show ∅ ∈ H from empty_mem_iff_bot.mpr he)
      exact hf.ne' (empty_mem_iff_bot.mp bad)
    obtain ⟨x,hx⟩ := h H hn
    refine ⟨x,?_⟩
    intro A hA t ht
    have hb : root S '' A ∈ H := F.sets_of_superset hA (fun p hp => ⟨p,hp,rfl⟩)
    obtain ⟨_,⟨p,hp,rfl⟩,q⟩ := hx _ hb t ht
    exact ⟨p,hp,(sweep_root x t p).mp q⟩
  · intro h H hn
    have ht : (thicken S H).NeBot := by
      apply neBot_iff.mpr
      intro he
      obtain ⟨B,hB,t,ht,h⟩ := (show ∅ ∈ thicken S H from empty_mem_iff_bot.mpr he)
      obtain ⟨y,hy⟩ := hn.nonempty_of_mem hB
      obtain ⟨p,hp⟩ := y.layer ht
      exact h y hy p hp
    obtain ⟨x,hx⟩ := h _ ht
    refine ⟨x,?_⟩
    intro A hA t ht
    obtain ⟨u,hu,hu'⟩ := small ht
    have hb : {p | ∃ y ∈ A, y.atBall p u} ∈ thicken S H :=
      ⟨A,hA,u,hu,fun y hy p hp => ⟨y,hy,hp⟩⟩
    obtain ⟨p,⟨y,hy,hp⟩,hq⟩ := hx _ hb u hu
    exact ⟨y,hy,(completion S).mono ((completion S).join ((sweep_root x u p).mpr hq)
      ((completion S).symm ((sweep_root y u p).mpr hp))) hu'.le⟩

def layers (x : Point S) : Filter E where
  sets := {A | ∃ t, 0 < t ∧ ∀ p, x.atBall p t → p ∈ A}
  univ_sets := by
    obtain ⟨t,ht⟩ := positive (L := L)
    exact ⟨t,ht,fun _ _ => trivial⟩
  sets_of_superset := by
    rintro A B ⟨t,ht,h⟩ le
    exact ⟨t,ht,fun p hp => le (h p hp)⟩
  inter_sets := by
    rintro A B ⟨t,ht,h⟩ ⟨u,hu,k⟩
    exact ⟨min t u,lt_min ht hu,fun p hp =>
      ⟨h p (x.mono hp (min_le_left _ _)),k p (x.mono hp (min_le_right _ _))⟩⟩

theorem compact_iff_enlarge : CompactSweeps S ↔ ∀ F : Filter E, F.NeBot →
    ∃ G : Filter E, G ≤ F ∧ G.NeBot ∧ Precise S G := by
  rw [compact_iff_clusters]
  constructor
  · intro h F hn
    obtain ⟨x,hx⟩ := h F hn
    refine ⟨F ⊓ layers x,inf_le_left,?_,?_⟩
    · apply neBot_iff.mpr
      intro he
      obtain ⟨A,hA,B,hB,e⟩ := mem_inf_iff.mp (empty_mem_iff_bot.mpr he)
      obtain ⟨t,ht,k⟩ := hB
      obtain ⟨p,hp,hq⟩ := hx A hA t ht
      exact (show p ∈ (∅ : Set E) from e.symm ▸ (show p ∈ A ∩ B from ⟨hp,k p hq⟩))
    · intro t ht
      obtain ⟨s,hs,hst⟩ := small ht
      obtain ⟨p,hp⟩ := x.layer hs
      refine ⟨p,s+s,?_,hst,?_⟩
      · simpa using add_lt_add hs hs
      · apply (show F ⊓ layers x ≤ layers x from inf_le_right)
        exact ⟨s,hs,fun _ hq => x.fine.meet hp hq⟩
  · intro h F hn
    obtain ⟨G,le,ng,pr⟩ := h F hn
    let A := fun p r => 0 < r ∧ {q | S.sweep p r q} ∈ G
    have ha : Fine S A := by
      constructor
      · intro t ht
        obtain ⟨p,r,hr,hrt,hp⟩ := pr t ht
        exact ⟨p,r,⟨hr,hp⟩,hrt⟩
      · intro p r q s hp hq
        obtain ⟨z,hz⟩ := ng.nonempty_of_mem (inter_mem hp.2 hq.2)
        exact S.join hz.1 (S.symm hz.2)
    refine ⟨ha.generate,?_⟩
    intro B hB t ht
    obtain ⟨u,hu,hut⟩ := small ht
    obtain ⟨p,r,hr,hru,hp⟩ := pr u hu
    obtain ⟨q,hq⟩ := ng.nonempty_of_mem (inter_mem (le hB) hp)
    exact ⟨q,hq.1,ha.generate.move (ha.contains ⟨hr,hp⟩) hq.2
      ((add_le_add hru.le hru.le).trans hut.le)⟩

omit [IsOrderedCancelAddMonoid L] [Scale L] in
/-- Compactness implies the nested case used by the overlap argument. -/
theorem cluster_of_witnesses {K : Type*} [AddCommMonoid K] [LinearOrder K] [Scale K]
    (hc : ∀ F : Filter E, (∀ B ∈ F, B.Nonempty) → ∃ x : Point S, Clusters x F) : ClusterProperty S K := by
  intro A nonempty mono
  let F : Filter E := {
    sets := {B | ∃ r, 0 < r ∧ ∀ p, A r p → p ∈ B}
    univ_sets := by
      obtain ⟨r,hr⟩ := positive (L := K)
      exact ⟨r,hr,fun _ _ => trivial⟩
    sets_of_superset := by
      rintro _ _ ⟨r,hr,h⟩ le
      exact ⟨r,hr,fun p hp => le (h p hp)⟩
    inter_sets := by
      rintro _ _ ⟨r,hr,h⟩ ⟨s,hs,k⟩
      exact ⟨min r s,lt_min hr hs,fun p hp =>
        ⟨h p (mono _ _ (lt_min hr hs) (min_le_left _ _) p hp),
          k p (mono _ _ (lt_min hr hs) (min_le_right _ _) p hp)⟩⟩ }
  obtain ⟨x,hx⟩ := hc F (by
    rintro B ⟨r,hr,h⟩
    obtain ⟨p,hp⟩ := nonempty r hr
    exact ⟨p,h p hp⟩)
  exact ⟨x,fun r hr => hx {p | A r p} ⟨r,hr,fun _ h => h⟩⟩

theorem clusterProperty {K : Type*} [AddCommMonoid K] [LinearOrder K] [Scale K]
    (hc : CompactSweeps S) : ClusterProperty S K := by
  apply cluster_of_witnesses
  intro F hn
  apply compact_iff_clusters.mp hc F
  apply neBot_iff.mpr
  intro he
  obtain ⟨p,hp⟩ := hn ∅ (empty_mem_iff_bot.mpr he)
  exact hp

end MetricBalls.Rulers
