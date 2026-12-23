import Mathlib

/-!
The set-theoretic part of Section 8. A cut records the two oriented closed
sides. Its opposite can overlap it. No convexity or topology is used here.
The parameter W lists the available orientations, and Box records the
nonempty bounded intersections on which the rules operate.
-/

namespace LinearStructures.Walls

open Set

structure Cut (S : Type*) where
  side : Set S
  opp : Set S
  cover : ∀ p, p ∈ side ∨ p ∈ opp

variable {S : Type*}

structure Guard (W : Set (Cut S)) where
  inner : Cut S
  outer : Cut S
  inner_mem : inner ∈ W
  outer_mem : outer ∈ W
  distinct : inner.side ≠ outer.side ∨ inner.opp ≠ outer.opp
  gap : ∀ p ∈ inner.side, p ∉ outer.opp

variable {W : Set (Cut S)} {Box x : Set (Set S)} {K H : Set S}

def Witness (x : Set (Set S)) (A : Set S) : Prop := ∃ J ∈ x, J ⊆ A

def OnWall (x : Set (Set S)) (c : Cut S) : Prop :=
  Witness x c.side ∧ Witness x c.opp

def trim (K : Set S) (gs : List (Guard W)) (f : Guard W → Cut S) : Set S :=
  {p | p ∈ K ∧ ∀ g ∈ gs, p ∈ (f g).side}

def Reject (W : Set (Cut S)) (x : Set (Set S)) (K H : Set S) : Prop :=
  ∃ gs : List (Guard W), gs ≠ [] ∧ trim K gs Guard.inner ∈ x ∧
    ¬ (trim H gs Guard.outer).Nonempty

structure Geometry (W : Set (Cut S)) (Box : Set (Set S)) : Prop where
  inhabited : ∀ J ∈ Box, J.Nonempty
  cut : ∀ J ∈ Box, ∀ c ∈ W, (J ∩ c.side).Nonempty → J ∩ c.side ∈ Box
  opposite : ∀ J ∈ Box, ∀ c ∈ W, (J ∩ c.opp).Nonempty → J ∩ c.opp ∈ Box

structure Locating (W : Set (Cut S)) (Box x : Set (Set S)) : Prop where
  boxes : x ⊆ Box
  existence : x.Nonempty
  consistency : ∀ J ∈ x, ∀ L ∈ Box, J ⊆ L → L ∈ x
  singular : ∀ g : Guard W, OnWall x g.inner → ¬ OnWall x g.outer
  refinement : ∀ J ∈ x, ∀ c ∈ W, (J ∩ c.side).Nonempty →
    J ∩ c.side ∈ x ∨ Reject W x J (J ∩ c.side)

/-- The retained part misses the proposed piece, even if the two
closed sides overlap. -/
theorem Reject.retained (hr : Reject W x K H) :
    ∃ J ∈ x, J ⊆ K ∧ ∀ p ∈ J, p ∉ H := by
  obtain ⟨gs, _, hJ, hempty⟩ := hr
  refine ⟨_, hJ, fun _ hp => hp.1, ?_⟩
  intro p hp hH
  apply hempty
  refine ⟨p, hH, ?_⟩
  intro g hg
  exact (g.outer.cover p).resolve_right (g.gap p (hp.2 g hg))

/-- Proposition 8.2. Even a touching cut is allowed. -/
theorem Locating.separation (hx : Locating W Box x) (h : Geometry W Box)
    (hk : K ∈ x) {c : Cut S} (hc : c ∈ W) :
    K ∩ c.side ∈ x ∨ K ∩ c.opp ∈ x := by
  have keep : ∀ J ∈ x, J ⊆ K → (∀ p ∈ J, p ∉ K ∩ c.side) → K ∩ c.opp ∈ x := by
    intro J hj hsub hmiss
    have hs : J ⊆ K ∩ c.opp := by
      intro p hp
      exact ⟨hsub hp, (c.cover p).resolve_left (fun e => hmiss p hp ⟨hsub hp, e⟩)⟩
    exact hx.consistency J hj _ (h.opposite K (hx.boxes hk) c hc
      ((h.inhabited J (hx.boxes hj)).mono hs)) hs
  by_cases he : (K ∩ c.side).Nonempty
  · rcases hx.refinement K hk c hc he with ha | hr
    · exact Or.inl ha
    · obtain ⟨J, hj, hs, hm⟩ := hr.retained
      exact Or.inr (keep J hj hs hm)
  · exact Or.inr (keep K hk (fun _ hp => hp) (fun p _ hp => he ⟨p, hp⟩))

theorem Locating.witness (hx : Locating W Box x) (h : Geometry W Box)
    {c : Cut S} (hc : c ∈ W) : Witness x c.side ∨ Witness x c.opp := by
  obtain ⟨J, hj⟩ := hx.existence
  rcases hx.separation h hj hc with hs | ho
  · exact Or.inl ⟨_, hs, fun _ hp => hp.2⟩
  · exact Or.inr ⟨_, ho, fun _ hp => hp.2⟩

theorem Locating.excludes (hx : Locating W Box x) (g : Guard W)
    (hi : Witness x g.inner.side) : ¬ Witness x g.outer.opp := by
  intro ho
  obtain ⟨A, ha, hA⟩ := hi
  obtain ⟨B, hb, hB⟩ := ho
  apply hx.singular g
  · exact ⟨⟨A, ha, hA⟩, B, hb, fun p hp =>
      (g.inner.cover p).resolve_left (fun e => g.gap p e (hB hp))⟩
  · exact ⟨⟨A, ha, fun p hp => (g.outer.cover p).resolve_right (g.gap p (hA hp))⟩,
      B, hb, hB⟩

/-- Lemma 8.3 for a finite list of oriented cuts. -/
theorem Locating.successive (hx : Locating W Box x) (h : Geometry W Box)
    (gs : List (Guard W)) (f : Guard W → Cut S)
    (hf : ∀ g ∈ gs, f g ∈ W) (hm : ∀ g ∈ gs, ¬ Witness x (f g).opp)
    (hk : K ∈ x) : trim K gs f ∈ x := by
  induction gs generalizing K with
  | nil => simpa [trim] using hk
  | cons a gs ih =>
    have ha : a ∈ a :: gs := by simp
    have hk' := (hx.separation h hk (hf a ha)).resolve_right
      (fun ho => hm a ha ⟨_, ho, fun _ hp => hp.2⟩)
    have he : trim K (a :: gs) f = trim (K ∩ (f a).side) gs f := by
      ext p
      simp [trim, and_assoc]
    rw [he]
    exact ih (fun g hg => hf g (by simp [hg]))
      (fun g hg => hm g (by simp [hg])) hk'

theorem Locating.exclusive (hx : Locating W Box x) (h : Geometry W Box)
    (hr : Reject W x K H) : H ∉ x := by
  intro hh
  obtain ⟨gs, _, hj, hmiss⟩ := hr
  have hm : ∀ g ∈ gs, ¬ Witness x g.outer.opp := by
    intro g hg
    exact hx.excludes g ⟨_, hj, fun _ hp => hp.2 g hg⟩
  exact hmiss (h.inhabited _ (hx.boxes
    (hx.successive h gs Guard.outer (fun g _ => g.outer_mem) hm hh)))

end LinearStructures.Walls
