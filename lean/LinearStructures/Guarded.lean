import LinearStructures.WallCompare

/-!
# Walls with specified guards (Section 1 of `spacetime.tex`)

In Section 8 every containment of a closed side in a strict side of another wall is a guard.
Here only some of these containments count, and Singular and Refinement refer to them alone.
This file proves the general statements of Sections 8.2 to 8.4 in this setting, together with
the facts from Section 10 needed for gluing.  `Space.ofWalls` recovers the earlier notion.
-/

namespace LinearStructures.Guarded

open Set
open Walls (Cut Witness OnWall inter inter_nil inter_cons inter_append)

variable {S : Type*}

/-- Walls, a notion of bounded set, and the pairs that may serve as guards. -/
structure Space (S : Type*) where
  W : Set (Cut S)
  flip : ∀ c ∈ W, c.flip ∈ W
  Bdd : Set S → Prop
  mono : ∀ A B, A ⊆ B → Bdd B → Bdd A
  guard : Cut S → Cut S → Prop
  guard_flip : ∀ D C, guard D C → guard C.flip D.flip

/-- `D ≺ C` is one of the specified guards, and `D` lies in the strict side of `C`. -/
structure Prec (𝒮 : Space S) (D C : Cut S) : Prop where
  inner_mem : D ∈ 𝒮.W
  outer_mem : C ∈ 𝒮.W
  chosen : 𝒮.guard D C
  gap : ∀ p ∈ D.side, p ∉ C.opp

variable {𝒮 : Space S}

theorem Prec.sub {D C : Cut S} (h : Prec 𝒮 D C) : D.side ⊆ C.side :=
  fun p hp => (C.cover p).resolve_right (h.gap p hp)

theorem Prec.sub_opp {D C : Cut S} (h : Prec 𝒮 D C) : C.opp ⊆ D.opp :=
  fun p hp => (D.cover p).resolve_left (fun e => h.gap p e hp)

namespace Space

variable (𝒮)

/-- A box: nonempty, bounded, a finite intersection of closed sides. -/
def Box : Set (Set S) :=
  {J | J.Nonempty ∧ 𝒮.Bdd J ∧ ∃ L : List (Cut S), (∀ c ∈ L, c ∈ 𝒮.W) ∧ J = inter L}

variable {𝒮}

theorem box_inter {J : Set S} (hJ : J ∈ 𝒮.Box) {L : List (Cut S)} (hL : ∀ c ∈ L, c ∈ 𝒮.W)
    (hne : (J ∩ inter L).Nonempty) : J ∩ inter L ∈ 𝒮.Box := by
  obtain ⟨_, hb, M, hM, rfl⟩ := hJ
  refine ⟨hne, 𝒮.mono _ _ inter_subset_left hb, M ++ L, ?_, (inter_append M L).symm⟩
  intro c hc
  exact (List.mem_append.1 hc).elim (hM c) (hL c)

theorem box_side {J : Set S} (hJ : J ∈ 𝒮.Box) {c : Cut S} (hc : c ∈ 𝒮.W)
    (hne : (J ∩ c.side).Nonempty) : J ∩ c.side ∈ 𝒮.Box := by
  have := box_inter (L := [c]) hJ (by simpa using hc) (by simpa using hne)
  simpa using this

theorem inhabited {J : Set S} (hJ : J ∈ 𝒮.Box) : J.Nonempty := hJ.1

theorem prec_flip {D C : Cut S} (h : Prec 𝒮 D C) : Prec 𝒮 C.flip D.flip :=
  ⟨𝒮.flip _ h.outer_mem, 𝒮.flip _ h.inner_mem, 𝒮.guard_flip _ _ h.chosen,
    fun p hp hq => h.gap p hq hp⟩

/-- Refinement for one proposed piece: finitely many guards reject it. -/
def Rejects (𝒮 : Space S) (x : Set (Set S)) (K H : Set S) : Prop :=
  ∃ L : List (Cut S × Cut S), L ≠ [] ∧ (∀ g ∈ L, Prec 𝒮 g.1 g.2) ∧
    K ∩ inter (L.map Prod.fst) ∈ x ∧ H ∩ inter (L.map Prod.snd) = ∅

/-- Locating families: Existence, Consistency, Singular and Refinement. -/
structure Loc (𝒮 : Space S) (x : Set (Set S)) : Prop where
  boxes : x ⊆ 𝒮.Box
  existence : x.Nonempty
  consistency : ∀ J ∈ x, ∀ L ∈ 𝒮.Box, J ⊆ L → L ∈ x
  singular : ∀ D C, Prec 𝒮 D C → OnWall x D → ¬ OnWall x C
  refinement : ∀ J ∈ x, ∀ c ∈ 𝒮.W, (J ∩ c.side).Nonempty →
    J ∩ c.side ∈ x ∨ 𝒮.Rejects x J (J ∩ c.side)

/-- The guards of Section 8: all containments between different walls. -/
def ofWalls (𝒯 : Walls.Space S) : Space S where
  W := 𝒯.W
  flip := 𝒯.flip
  Bdd := 𝒯.Bdd
  mono := 𝒯.mono
  guard := Walls.Prec 𝒯.W
  guard_flip := fun _ _ h => Walls.Space.prec_flip h

theorem prec_ofWalls {𝒯 : Walls.Space S} {D C : Cut S} :
    Prec (ofWalls 𝒯) D C ↔ Walls.Prec 𝒯.W D C :=
  ⟨fun h => h.chosen, fun h => ⟨h.inner_mem, h.outer_mem, h, h.gap⟩⟩

/-- With these guards the locating families are those of Section 8. -/
theorem loc_ofWalls {𝒯 : Walls.Space S} {x : Set (Set S)} : (ofWalls 𝒯).Loc x ↔ 𝒯.Loc x := by
  have e : ∀ K H, (ofWalls 𝒯).Rejects x K H ↔ Walls.Reject 𝒯.W x K H := fun K H => by
    rw [Walls.Space.reject_iff]; simp only [Rejects, Walls.Space.Rejects, prec_ofWalls]
  constructor
  · intro h
    exact ⟨h.boxes, h.existence, h.consistency, fun g => h.singular _ _ (prec_ofWalls.2 g.prec),
      fun J hJ c hc hne => (h.refinement J hJ c hc hne).imp_right (e _ _).1⟩
  · intro h
    exact ⟨h.boxes, h.existence, h.consistency,
      fun D C hDC => h.singular (prec_ofWalls.1 hDC).guard,
      fun J hJ c hc hne => (h.refinement J hJ c hc hne).imp_right (e _ _).2⟩

end Space

open Space

variable {x y : Set (Set S)}

theorem _root_.LinearStructures.Guarded.Space.Loc.mono (hx : 𝒮.Loc x) {J L : Set S} (hJ : J ∈ x)
    (hL : L ∈ 𝒮.Box) (h : J ⊆ L) : L ∈ x := hx.consistency J hJ L hL h

/-- A rejecting member misses the rejected piece. -/
theorem Space.Rejects.retained {K H : Set S} (hr : 𝒮.Rejects x K H) :
    ∃ J ∈ x, J ⊆ K ∧ ∀ p ∈ J, p ∉ H := by
  obtain ⟨L, _, hL, hJ, he⟩ := hr
  refine ⟨_, hJ, inter_subset_left, fun p hp hH => ?_⟩
  refine (eq_empty_iff_forall_notMem.1 he p) ⟨hH, fun c hc => ?_⟩
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hc
  exact (hL g hg).sub (hp.2 _ (List.mem_map_of_mem hg))

/-- Proposition 8.2 for specified guards. -/
theorem Space.Loc.separation (hx : 𝒮.Loc x) {K : Set S} (hK : K ∈ x) {c : Cut S} (hc : c ∈ 𝒮.W) :
    K ∩ c.side ∈ x ∨ K ∩ c.opp ∈ x := by
  have keep : ∀ J ∈ x, J ⊆ K → (∀ p ∈ J, p ∉ K ∩ c.side) → K ∩ c.opp ∈ x := by
    intro J hJ hsub hmiss
    have hs : J ⊆ K ∩ c.opp := fun p hp =>
      ⟨hsub hp, (c.cover p).resolve_left fun e => hmiss p hp ⟨hsub hp, e⟩⟩
    exact hx.mono hJ (box_side (c := c.flip) (hx.boxes hK) (𝒮.flip c hc)
      ((inhabited (hx.boxes hJ)).mono hs)) hs
  by_cases he : (K ∩ c.side).Nonempty
  · rcases hx.refinement K hK c hc he with ha | hr
    · exact Or.inl ha
    · obtain ⟨J, hJ, hs, hm⟩ := hr.retained
      exact Or.inr (keep J hJ hs hm)
  · exact Or.inr (keep K hK le_rfl fun p _ hp => he ⟨p, hp⟩)

theorem Space.Loc.witness (hx : 𝒮.Loc x) {c : Cut S} (hc : c ∈ 𝒮.W) :
    Witness x c.side ∨ Witness x c.opp := by
  obtain ⟨J, hJ⟩ := hx.existence
  exact (hx.separation hJ hc).imp (fun h => ⟨_, h, inter_subset_right⟩)
    fun h => ⟨_, h, inter_subset_right⟩

theorem Space.Loc.not_both (hx : 𝒮.Loc x) {D C : Cut S} (h : Prec 𝒮 D C)
    (hD : Witness x D.side) : ¬ Witness x C.opp := fun hC =>
  hx.singular D C h ⟨hD, hC.imp fun _ hA => ⟨hA.1, hA.2.trans h.sub_opp⟩⟩
    ⟨hD.imp fun _ hA => ⟨hA.1, hA.2.trans h.sub⟩, hC⟩

/-- Lemma 8.3 with a plain list of cuts. -/
theorem Space.Loc.cuts (hx : 𝒮.Loc x) {K : Set S} (hK : K ∈ x) {L : List (Cut S)}
    (hL : ∀ c ∈ L, c ∈ 𝒮.W) (hm : ∀ c ∈ L, ¬ Witness x c.opp) : K ∩ inter L ∈ x := by
  induction L generalizing K with
  | nil => simpa using hK
  | cons a L ih =>
    have h1 := (hx.separation hK (hL a (by simp))).resolve_right
      fun h => hm a (by simp) ⟨_, h, inter_subset_right⟩
    have := ih h1 (fun c hc => hL c (by simp [hc])) (fun c hc => hm c (by simp [hc]))
    rwa [inter_cons, ← inter_assoc]

/-- Proposition 8.4: a box inside a member is a member or is rejected with finitely many
guards. -/
theorem Space.Loc.finite_decision (hx : 𝒮.Loc x) {J K : Set S} (hK : K ∈ x) (hJ : J ∈ 𝒮.Box)
    (hJK : J ⊆ K) : J ∈ x ∨ 𝒮.Rejects x K J := by
  obtain ⟨hne, _, L, hL, rfl⟩ := hJ
  suffices ∀ M : List (Cut S), (∀ c ∈ M, c ∈ 𝒮.W) → ∀ K' ∈ x, K' ⊆ K → inter L ⊆ K' →
      K' ∩ inter M = inter L → inter L ∈ x ∨ 𝒮.Rejects x K (inter L) from
    this L hL K hK le_rfl hJK (inter_eq_right.2 hJK)
  intro M
  induction M with
  | nil => intro _ K' hK' _ _ h; left; rw [← h]; simpa using hK'
  | cons a M ih =>
    intro hM K' hK' hsub hLK h
    have hLa : inter L ⊆ K' ∩ a.side := fun p hp => by
      rw [← h] at hp; exact ⟨hp.1, by simpa using hp.2 a (by simp)⟩
    rcases hx.refinement K' hK' a (hM a (by simp)) (hne.mono hLa) with h1 | h1
    · refine ih (fun c hc => hM c (by simp [hc])) _ h1 (inter_subset_left.trans hsub) hLa ?_
      rw [← h, inter_cons, inter_assoc]
    · right
      obtain ⟨G, hG, hG1, hG2, hG3⟩ := h1
      refine ⟨G, hG, hG1, hx.mono hG2 (Space.box_inter (hx.boxes hK) ?_ ?_) ?_, ?_⟩
      · intro c hc
        obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hc
        exact (hG1 g hg).inner_mem
      · exact (inhabited (hx.boxes hG2)).mono (inter_subset_inter_left _ hsub)
      · exact inter_subset_inter_left _ hsub
      · exact subset_empty_iff.1 (hG3 ▸ inter_subset_inter_left _ hLa)

theorem Space.Loc.not_mem_of_rejects (hx : 𝒮.Loc x) {K H : Set S} (h : 𝒮.Rejects x K H) :
    H ∉ x := by
  intro hH
  obtain ⟨L, _, hL, hJ, he⟩ := h
  refine (inhabited (hx.boxes (hx.cuts hH (L := L.map Prod.snd) ?_ ?_))).ne_empty he
  · intro c hc
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hc
    exact (hL g hg).outer_mem
  · intro c hc
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hc
    exact hx.not_both (hL g hg) ⟨_, hJ, fun p hp => hp.2 _ (List.mem_map_of_mem hg)⟩

/-! ### Closure and distinction by walls -/

/-- A test box for `x`: an intersection of closed sides `C`, each with a witness in some
`D ≺ C`. -/
def IsTest (𝒮 : Space S) (x : Set (Set S)) (L : List (Cut S)) : Prop :=
  inter L ∈ 𝒮.Box ∧ ∀ C ∈ L, ∃ D, Prec 𝒮 D C ∧ Witness x D.side

/-- Guards interpolate. -/
def Interpolates (𝒮 : Space S) : Prop :=
  ∀ D C, Prec 𝒮 D C → ∃ E, Prec 𝒮 D E ∧ Prec 𝒮 E C

/-- Any two boxes lie in a box. -/
def Directed' (𝒮 : Space S) : Prop :=
  ∀ J ∈ 𝒮.Box, ∀ K ∈ 𝒮.Box, ∃ L ∈ 𝒮.Box, J ⊆ L ∧ K ⊆ L

theorem Space.Loc.inter_guards (hx : 𝒮.Loc x) {K : Set S} (hK : K ∈ x) {L : List (Cut S)}
    (hL : ∀ C ∈ L, ∃ D, Prec 𝒮 D C ∧ Witness x D.side) : K ∩ inter L ∈ x := by
  refine hx.cuts hK (fun c hc => ?_) fun c hc => ?_
  · obtain ⟨D, h, _⟩ := hL c hc; exact h.outer_mem
  · obtain ⟨D, h, hw⟩ := hL c hc; exact hx.not_both h hw

theorem Space.Loc.meets_test (hx : 𝒮.Loc x) {K : Set S} (hK : K ∈ x) {L : List (Cut S)}
    (hL : IsTest 𝒮 x L) : (K ∩ inter L).Nonempty :=
  inhabited (hx.boxes (hx.inter_guards hK hL.2))

/-- A rejected box misses a test box. -/
theorem Space.Loc.exists_test (hx : 𝒮.Loc x) (hdir : Directed' 𝒮)
    (htest : ∀ K ∈ x, ∃ L, IsTest 𝒮 x L ∧ K ⊆ inter L) {J : Set S} (hJ : J ∈ 𝒮.Box)
    (hJx : J ∉ x) : ∃ L, IsTest 𝒮 x L ∧ J ∩ inter L = ∅ := by
  obtain ⟨M, hM⟩ := hx.existence
  obtain ⟨K, hK, hJK, hMK⟩ := hdir J hJ M (hx.boxes hM)
  have hKx := hx.mono hM hK hMK
  obtain ⟨G, _, hG, h1, h2⟩ := (hx.finite_decision hKx hJ hJK).resolve_left hJx
  obtain ⟨T, hT, hKT⟩ := htest K hKx
  have hout : ∀ c ∈ G.map Prod.snd, c ∈ 𝒮.W := by
    intro c hc
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hc
    exact (hG g hg).outer_mem
  have hsub : K ∩ inter (G.map Prod.fst) ⊆ inter T ∩ inter (G.map Prod.snd) := by
    rintro p ⟨hp, hq⟩
    refine ⟨hKT hp, fun c hc => ?_⟩
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hc
    exact (hG g hg).sub (hq _ (List.mem_map_of_mem hg))
  refine ⟨T ++ G.map Prod.snd, ⟨?_, ?_⟩, ?_⟩
  · rw [inter_append]
    exact Space.box_inter hT.1 hout ((inhabited (hx.boxes h1)).mono hsub)
  · intro C hC
    rcases List.mem_append.1 hC with hC | hC
    · exact hT.2 C hC
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hC
      exact ⟨g.1, hG g hg, _, h1, fun p hp => hp.2 _ (List.mem_map_of_mem hg)⟩
  · rw [inter_append, ← subset_empty_iff, ← h2]
    exact fun p hp => ⟨hp.1, hp.2.2⟩

/-- Theorem 3, first statement: a box is a member exactly when it meets every test box. -/
theorem Space.Loc.mem_iff_tests (hx : 𝒮.Loc x) (hdir : Directed' 𝒮)
    (htest : ∀ K ∈ x, ∃ L, IsTest 𝒮 x L ∧ K ⊆ inter L) {J : Set S} (hJ : J ∈ 𝒮.Box) :
    J ∈ x ↔ ∀ L, IsTest 𝒮 x L → (J ∩ inter L).Nonempty := by
  refine ⟨fun h L hL => hx.meets_test h hL, fun h => ?_⟩
  by_contra hJx
  obtain ⟨L, hL, he⟩ := hx.exists_test hdir htest hJ hJx
  exact (h L hL).ne_empty he

/-- Theorem 3, second statement: distinct families have witnesses in opposite closed sides of
gapped walls. -/
theorem Space.Loc.separated (hx : 𝒮.Loc x) (hy : 𝒮.Loc y) (hdir : Directed' 𝒮)
    (htx : ∀ K ∈ x, ∃ L, IsTest 𝒮 x L ∧ K ⊆ inter L)
    (hty : ∀ K ∈ y, ∃ L, IsTest 𝒮 y L ∧ K ⊆ inter L) (hne : x ≠ y) :
    ∃ D C, Prec 𝒮 D C ∧ Witness x D.side ∧ Witness y C.opp := by
  have key : ∀ {u v : Set (Set S)}, 𝒮.Loc u → 𝒮.Loc v →
      (∀ K ∈ u, ∃ L, IsTest 𝒮 u L ∧ K ⊆ inter L) → ∀ J ∈ v, J ∉ u →
      ∃ D C, Prec 𝒮 D C ∧ Witness u D.side ∧ Witness v C.opp := by
    intro u v hu hv ht J hJ hJu
    obtain ⟨L, hL, he⟩ := hu.exists_test hdir ht (hv.boxes hJ) hJu
    by_contra hcon
    push Not at hcon
    have hW : ∀ c ∈ L, c ∈ 𝒮.W := fun c hc => by
      obtain ⟨D, h, _⟩ := hL.2 c hc; exact h.outer_mem
    have := hv.cuts hJ hW fun c hc => by
      obtain ⟨D, h, hw⟩ := hL.2 c hc; exact hcon D c h hw
    exact (inhabited (hv.boxes this)).ne_empty he
  by_cases h : ∃ J ∈ y, J ∉ x
  · obtain ⟨J, hJ, hJx⟩ := h
    exact key hx hy htx J hJ hJx
  · push Not at h
    obtain ⟨J, hJ, hJy⟩ : ∃ J ∈ x, J ∉ y := by
      by_contra hc
      push Not at hc
      exact hne (Subset.antisymm hc h)
    obtain ⟨D, C, hp, h1, h2⟩ := key hy hx hty J hJ hJy
    exact ⟨C.flip, D.flip, Space.prec_flip hp, h2, h1⟩

/-- Two separated witnesses do not belong to one family. -/
theorem Space.Loc.ne_of_separated (hx : 𝒮.Loc x) {D C : Cut S} (h : Prec 𝒮 D C)
    (h1 : Witness x D.side) (h2 : Witness y C.opp) : x ≠ y :=
  fun e => hx.not_both h h1 (e ▸ h2)

def pointFam (𝒮 : Space S) (p : S) : Set (Set S) := {K | K ∈ 𝒮.Box ∧ p ∈ K}

/-- Every point of a strict side lies in a closed side of a different wall inside it. -/
def Shrinks (𝒮 : Space S) (p : S) : Prop :=
  ∀ C ∈ 𝒮.W, p ∉ C.opp → ∃ D, Prec 𝒮 D C ∧ p ∈ D.side

theorem pointFam_onWall {p : S} (hp : ∃ K ∈ 𝒮.Box, p ∈ K) {c : Cut S} (hc : c ∈ 𝒮.W) :
    Witness (pointFam 𝒮 p) c.side ↔ p ∈ c.side := by
  refine ⟨fun ⟨J, hJ, h⟩ => h hJ.2, fun h => ?_⟩
  obtain ⟨K, hK, hpK⟩ := hp
  exact ⟨_, ⟨Space.box_side hK hc ⟨p, hpK, h⟩, hpK, h⟩, inter_subset_right⟩

/-- Proposition 8.5 for specified guards. -/
theorem pointFam_loc {p : S} (hp : ∃ K ∈ 𝒮.Box, p ∈ K) (hsh : Shrinks 𝒮 p)
    (hint : Interpolates 𝒮) : 𝒮.Loc (pointFam 𝒮 p) where
  boxes := fun _ h => h.1
  existence := hp
  consistency := fun _ hJ _ hL h => ⟨hL, h hJ.2⟩
  singular := by
    rintro D C h ⟨⟨J, hJ, hJs⟩, -⟩ ⟨-, K, hK, hKs⟩
    exact h.gap p (hJs hJ.2) (hKs hK.2)
  refinement := by
    intro K hK c hc hne
    by_cases hpc : p ∈ c.side
    · exact Or.inl ⟨Space.box_side hK.1 hc hne, hK.2, hpc⟩
    obtain ⟨D, hD, hpD⟩ := hsh c.flip (𝒮.flip c hc) hpc
    obtain ⟨E, h1, h2⟩ := hint _ _ hD
    refine Or.inr ⟨[(D, E)], by simp, by simpa using h1, by
      have : K ∩ D.side ∈ pointFam 𝒮 p :=
        ⟨Space.box_side hK.1 h1.inner_mem ⟨p, hK.2, hpD⟩, hK.2, hpD⟩
      simpa using this, ?_⟩
    rw [eq_empty_iff_forall_notMem]
    rintro q ⟨⟨_, hq⟩, hqE⟩
    exact h2.gap q (by simpa using hqE) hq

open Topology

/-- The hypotheses of Section 8.4. -/
structure Good (𝒮 : Space S) : Prop where
  interp : Interpolates 𝒮
  inBox : ∀ p, ∃ K ∈ 𝒮.Box, p ∈ K
  shrinks : ∀ p, Shrinks 𝒮 p
  bound : ∀ J ∈ 𝒮.Box, ∀ K ∈ 𝒮.Box, ∃ L : List (Cut S), inter L ∈ 𝒮.Box ∧
    ∀ C ∈ L, ∃ D, Prec 𝒮 D C ∧ J ⊆ D.side ∧ K ⊆ D.side
  sep : ∀ p q : S, p ≠ q → ∃ D C, Prec 𝒮 D C ∧ p ∈ D.side ∧ q ∈ C.opp

/-- The set `X` of locating families. -/
def Fam (𝒮 : Space S) : Type _ := {x : Set (Set S) // 𝒮.Loc x}

variable {𝒮 : Space S}

/-- The families with a witness in the closed side `D` (the sets `V_D` of Section 10.3). -/
def V (𝒮 : Space S) (D : Cut S) : Set (Fam 𝒮) := {x | Witness x.1 D.side}

/-- The families with a member in some `D ≺ C`. -/
def U (𝒮 : Space S) (C : Cut S) : Set (Fam 𝒮) := {x | ∃ D, Prec 𝒮 D C ∧ x ∈ V 𝒮 D}

/-- The families containing `K`. -/
def hat (𝒮 : Space S) (K : Set S) : Set (Fam 𝒮) := {x | K ∈ x.1}

instance : TopologicalSpace (Fam 𝒮) :=
  TopologicalSpace.generateFrom {O | ∃ C ∈ 𝒮.W, O = U 𝒮 C}

theorem isOpen_U {C : Cut S} (hC : C ∈ 𝒮.W) : IsOpen (U 𝒮 C) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨C, hC, rfl⟩

theorem mem_U_of {D C : Cut S} (h : Prec 𝒮 D C) {x : Fam 𝒮} (hx : x ∈ V 𝒮 D) : x ∈ U 𝒮 C :=
  ⟨D, h, hx⟩

theorem not_V_opp_of_U {C : Cut S} {x : Fam 𝒮} (hx : x ∈ U 𝒮 C) : ¬ Witness x.1 C.opp := by
  obtain ⟨D, h, hw⟩ := hx
  exact x.2.not_both h hw

/-- Basic neighborhoods are finite intersections of the `U C`. -/
theorem exists_basic {O : Set (Fam 𝒮)} (hO : IsOpen O) {x : Fam 𝒮} (hx : x ∈ O) :
    ∃ L : List (Cut S), (∀ C ∈ L, x ∈ U 𝒮 C) ∧ ∀ y : Fam 𝒮, (∀ C ∈ L, y ∈ U 𝒮 C) → y ∈ O := by
  induction hO with
  | basic O h =>
    obtain ⟨C, _, rfl⟩ := h
    exact ⟨[C], by simpa using hx, fun y h => h C (by simp)⟩
  | univ => exact ⟨[], by simp, fun _ _ => trivial⟩
  | inter A B _ _ ihA ihB =>
    obtain ⟨L, h1, h2⟩ := ihA hx.1
    obtain ⟨M, h3, h4⟩ := ihB hx.2
    refine ⟨L ++ M, fun C hC => (List.mem_append.1 hC).elim (h1 C) (h3 C), fun y h => ⟨?_, ?_⟩⟩
    · exact h2 y fun C hC => h C (List.mem_append.2 (.inl hC))
    · exact h4 y fun C hC => h C (List.mem_append.2 (.inr hC))
  | sUnion 𝒪 _ ih =>
    obtain ⟨A, hA, hxA⟩ := hx
    obtain ⟨L, h1, h2⟩ := ih A hA hxA
    exact ⟨L, h1, fun y h => ⟨A, hA, h2 y h⟩⟩

theorem isOpen_basic {L : List (Cut S)} (hL : ∀ C ∈ L, C ∈ 𝒮.W) :
    IsOpen {y : Fam 𝒮 | ∀ C ∈ L, y ∈ U 𝒮 C} := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have := (isOpen_U (hL a (by simp))).inter (ih fun C hC => hL C (by simp [hC]))
    convert this using 1
    ext y; simp

namespace Good

variable (h𝒮 : Good 𝒮)
include h𝒮

theorem directed : Directed' 𝒮 := by
  intro J hJ K hK
  obtain ⟨L, hL, h⟩ := h𝒮.bound J hJ K hK
  exact ⟨_, hL, fun p hp C hC => by
    obtain ⟨D, hD, h1, _⟩ := h C hC; exact hD.sub (h1 hp), fun p hp C hC => by
    obtain ⟨D, hD, _, h1⟩ := h C hC; exact hD.sub (h1 hp)⟩

theorem test {x : Set (Set S)} (hx : 𝒮.Loc x) : ∀ K ∈ x, ∃ L, IsTest 𝒮 x L ∧ K ⊆ inter L := by
  intro K hK
  obtain ⟨L, hL, h⟩ := h𝒮.bound K (hx.boxes hK) K (hx.boxes hK)
  exact ⟨L, ⟨hL, fun C hC => by
    obtain ⟨D, hD, h1, _⟩ := h C hC; exact ⟨D, hD, K, hK, h1⟩⟩, fun p hp C hC => by
    obtain ⟨D, hD, h1, _⟩ := h C hC; exact hD.sub (h1 hp)⟩

/-- The family of an old point. -/
def old (p : S) : Fam 𝒮 := ⟨pointFam 𝒮 p, pointFam_loc (h𝒮.inBox p) (h𝒮.shrinks p) h𝒮.interp⟩

theorem old_mem_V {p : S} {D : Cut S} (hD : D ∈ 𝒮.W) : h𝒮.old p ∈ V 𝒮 D ↔ p ∈ D.side :=
  pointFam_onWall (h𝒮.inBox p) hD

/-- On old points `U C` cuts out exactly the strict side. -/
theorem old_mem_U {p : S} {C : Cut S} (hC : C ∈ 𝒮.W) : h𝒮.old p ∈ U 𝒮 C ↔ p ∉ C.opp := by
  constructor
  · rintro ⟨D, h, hw⟩
    exact h.gap p ((h𝒮.old_mem_V h.inner_mem).1 hw)
  · intro h
    obtain ⟨D, hD, hp⟩ := h𝒮.shrinks p C hC h
    exact ⟨D, hD, (h𝒮.old_mem_V hD.inner_mem).2 hp⟩

theorem old_mem_hat {p : S} {K : Set S} (hK : K ∈ 𝒮.Box) : h𝒮.old p ∈ hat 𝒮 K ↔ p ∈ K :=
  ⟨fun h => h.2, fun h => ⟨hK, h⟩⟩

/-- The old point map is injective. -/
theorem old_injective : Function.Injective h𝒮.old := by
  intro p q h
  by_contra hne
  obtain ⟨D, C, hp, h1, h2⟩ := h𝒮.sep p q hne
  have h3 := (h𝒮.old_mem_V hp.inner_mem).2 h1
  rw [h, h𝒮.old_mem_V hp.inner_mem] at h3
  exact hp.gap q h3 h2

/-- Two families have separated witnesses. -/
theorem separated {x y : Fam 𝒮} (hne : x ≠ y) :
    ∃ D C, Prec 𝒮 D C ∧ x ∈ V 𝒮 D ∧ y ∈ V 𝒮 C.flip :=
  x.2.separated y.2 h𝒮.directed (h𝒮.test x.2) (h𝒮.test y.2) fun h => hne (Subtype.ext h)

theorem t2 : T2Space (Fam 𝒮) := by
  refine ⟨fun x y hne => ?_⟩
  obtain ⟨D, C, h, hx, hy⟩ := h𝒮.separated hne
  obtain ⟨E, h1, h2⟩ := h𝒮.interp D C h
  obtain ⟨F, h3, h4⟩ := h𝒮.interp E C h2
  refine ⟨U 𝒮 E, U 𝒮 F.flip, isOpen_U h1.outer_mem, isOpen_U (𝒮.flip _ h3.outer_mem),
    ⟨D, h1, hx⟩, ⟨C.flip, Space.prec_flip h4, hy⟩, ?_⟩
  rw [disjoint_left]
  rintro z ⟨D', hD', A, hA, hAD⟩ ⟨F', hF', B, hB, hBF⟩
  exact z.2.not_both h3 ⟨A, hA, hAD.trans hD'.sub⟩ ⟨B, hB, hBF.trans hF'.sub⟩

omit h𝒮 in
/-- A member cut down by the sides of a basic neighborhood is a member. -/
theorem cut_basic {x : Fam 𝒮} {K : Set S} (hK : K ∈ x.1) {L : List (Cut S)}
    (hL : ∀ C ∈ L, x ∈ U 𝒮 C) : K ∩ inter L ∈ x.1 :=
  x.2.inter_guards hK hL

/-- Every basic neighborhood of a family containing `K` meets `K` in an old point. -/
theorem exists_old {x : Fam 𝒮} {K : Set S} (hK : K ∈ x.1) {O : Set (Fam 𝒮)} (hO : IsOpen O)
    (hx : x ∈ O) : ∃ p ∈ K, h𝒮.old p ∈ O := by
  obtain ⟨L, h1, h2⟩ := exists_basic hO hx
  have : ∀ C, ∃ E, C ∈ L → Prec 𝒮 E C ∧ x ∈ U 𝒮 E := by
    intro C
    by_cases hC : C ∈ L
    · obtain ⟨D, hD, hw⟩ := h1 C hC
      obtain ⟨E, h3, h4⟩ := h𝒮.interp D C hD
      exact ⟨E, fun _ => ⟨h4, D, h3, hw⟩⟩
    · exact ⟨C, fun h => (hC h).elim⟩
  choose E hE using this
  obtain ⟨p, hpK, hp⟩ := inhabited (x.2.boxes (cut_basic (L := L.map E) hK (by
    intro C hC
    obtain ⟨C', hC', rfl⟩ := List.mem_map.1 hC
    exact (hE C' hC').2)))
  refine ⟨p, hpK, h2 _ fun C hC => ?_⟩
  have := hE C hC
  exact (h𝒮.old_mem_U this.1.outer_mem).2 (this.1.gap p (hp _ (List.mem_map_of_mem hC)))

/-- The old points are dense. -/
theorem denseRange_old : DenseRange h𝒮.old := by
  intro x
  rw [mem_closure_iff]
  intro O hO hx
  obtain ⟨K, hK⟩ := x.2.existence
  obtain ⟨p, _, hp⟩ := h𝒮.exists_old hK hO hx
  exact ⟨_, hp, p, rfl⟩

/-- The families containing `K` form the closure of its old points. -/
theorem closure_old {K : Set S} (hK : K ∈ 𝒮.Box) : closure (h𝒮.old '' K) = hat 𝒮 K := by
  apply Subset.antisymm
  · intro x hx
    by_contra hKx
    obtain ⟨L, hL, he⟩ := x.2.exists_test h𝒮.directed (h𝒮.test x.2) hK hKx
    have hW : ∀ C ∈ L, C ∈ 𝒮.W := fun C hC => by
      obtain ⟨D, h, _⟩ := hL.2 C hC; exact h.outer_mem
    obtain ⟨_, hy, p, hp, rfl⟩ := mem_closure_iff.1 hx _ (isOpen_basic hW) hL.2
    have := cut_basic ((h𝒮.old_mem_hat hK).2 hp) hy
    exact (inhabited ((h𝒮.old p).2.boxes this)).ne_empty he
  · intro x hx
    rw [mem_closure_iff]
    intro O hO hxO
    obtain ⟨p, hp, hpO⟩ := h𝒮.exists_old hx hO hxO
    exact ⟨_, hpO, p, hp, rfl⟩

theorem isClosed_hat {K : Set S} (hK : K ∈ 𝒮.Box) : IsClosed (hat 𝒮 K) :=
  h𝒮.closure_old hK ▸ isClosed_closure

/-- The families containing a box form a compact set. -/
theorem isCompact_hat (K : Set S) : IsCompact (hat 𝒮 K) := by
  rw [isCompact_iff_ultrafilter_le_nhds']
  intro f hf
  -- the tests: finite lists of sides `C`, each with `V D` in the ultrafilter for some `D ≺ C`
  let T : List (Cut S) → Prop := fun L => ∀ C ∈ L, ∃ D, Prec 𝒮 D C ∧ V 𝒮 D ∈ f
  have happ : ∀ L M, T L → T M → T (L ++ M) := fun L M hL hM C hC =>
    (List.mem_append.1 hC).elim (hL C) (hM C)
  have hKT : ∀ L, T L → (K ∩ inter L).Nonempty := by
    intro L hL
    have : ∀ M : List (Cut S), T M → {y : Fam 𝒮 | ∀ C ∈ M, y ∈ U 𝒮 C} ∈ f := by
      intro M
      induction M with
      | nil => exact fun _ => Filter.mem_of_superset Filter.univ_mem fun y _ C hC => by simp at hC
      | cons a M ih =>
        intro hM
        obtain ⟨D, hD, hw⟩ := hM a (by simp)
        filter_upwards [hw, ih fun C hC => hM C (by simp [hC])] with y h1 h2
        intro C hC
        rcases List.mem_cons.1 hC with rfl | hC
        · exact ⟨D, hD, h1⟩
        · exact h2 C hC
    obtain ⟨y, hy, hyL⟩ := f.nonempty_of_mem (Filter.inter_mem hf (this L hL))
    exact inhabited (y.2.boxes (cut_basic hy hyL))
  have hside : ∀ E ∈ 𝒮.W, V 𝒮 E ∈ f ∨ V 𝒮 E.flip ∈ f := by
    intro E hE
    refine Ultrafilter.union_mem_iff.1 (Filter.mem_of_superset Filter.univ_mem fun y _ => ?_)
    exact y.2.witness hE
  let x : Set (Set S) := {J | J ∈ 𝒮.Box ∧ ∀ L, T L → (J ∩ inter L).Nonempty}
  have hsing : ∀ {D C}, Prec 𝒮 D C → Witness x D.side → ¬ Witness x C.opp := by
    rintro D C h ⟨A, hA, hAD⟩ ⟨B, hB, hBC⟩
    obtain ⟨E, h1, h2⟩ := h𝒮.interp D C h
    rcases hside E h1.outer_mem with hE | hE
    · obtain ⟨p, hp, hpC⟩ := hB.2 [C] (by simpa [T] using ⟨E, h2, hE⟩)
      -- `E ≺ C` gives the test `F` with `E ≺ F ≺ C`
      obtain ⟨F, h3, h4⟩ := h𝒮.interp E C h2
      obtain ⟨p, hp, hpF⟩ := hB.2 [F] (by simpa [T] using ⟨E, h3, hE⟩)
      exact h4.gap p (by simpa using hpF) (hBC hp)
    · obtain ⟨F, h3, h4⟩ := h𝒮.interp D E h1
      obtain ⟨p, hp, hpF⟩ := hA.2 [F.flip] (by
        simpa [T] using ⟨E.flip, Space.prec_flip h4, hE⟩)
      exact h3.gap p (hAD hp) (by simpa using hpF)
  obtain ⟨y₀, hy₀⟩ := f.nonempty_of_mem hf
  have hKbox : K ∈ 𝒮.Box := y₀.2.boxes hy₀
  have hx : 𝒮.Loc x := by
    refine ⟨fun _ h => h.1, ⟨K, hKbox, hKT⟩, ?_, ?_, ?_⟩
    · intro J hJ L hL h
      exact ⟨hL, fun M hM => (hJ.2 M hM).mono (inter_subset_inter_left _ h)⟩
    · rintro D C h ⟨⟨A, hA, h1⟩, -⟩ ⟨-, h2⟩
      exact hsing h ⟨A, hA, h1⟩ h2
    · intro J hJ c hc hne
      by_cases hH : J ∩ c.side ∈ x
      · exact Or.inl hH
      right
      obtain ⟨L, hL, he⟩ : ∃ L, T L ∧ ¬ (J ∩ c.side ∩ inter L).Nonempty := by
        by_contra hcon
        push Not at hcon
        exact hH ⟨Space.box_side hJ.1 hc hne, hcon⟩
      have : ∀ C, ∃ E, C ∈ L → Prec 𝒮 E C ∧ ∃ D, Prec 𝒮 D E ∧ V 𝒮 D ∈ f := by
        intro C
        by_cases hC : C ∈ L
        · obtain ⟨D, hD, hw⟩ := hL C hC
          obtain ⟨E, h3, h4⟩ := h𝒮.interp D C hD
          exact ⟨E, fun _ => ⟨h4, D, h3, hw⟩⟩
        · exact ⟨C, fun h => (hC h).elim⟩
      choose E hE using this
      have hTE : T (L.map E) := by
        intro C hC
        obtain ⟨C', hC', rfl⟩ := List.mem_map.1 hC
        exact (hE C' hC').2
      refine ⟨L.map fun C => (E C, C), ?_, ?_, ?_, ?_⟩
      · intro h
        have : L = [] := by simpa using h
        subst this
        exact he (by simpa using hne)
      · intro g hg
        obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hg
        exact (hE C hC).1
      · have : J ∩ inter (L.map E) ∈ x := by
          refine ⟨Space.box_inter hJ.1 ?_ (hJ.2 _ hTE), fun M hM => ?_⟩
          · intro C hC
            obtain ⟨C', hC', rfl⟩ := List.mem_map.1 hC
            exact (hE C' hC').1.inner_mem
          · rw [inter_assoc, ← inter_append]
            exact hJ.2 _ (happ _ _ hTE hM)
        simpa [Function.comp_def] using this
      · simpa [Function.comp_def] using not_nonempty_iff_eq_empty.1 he
  let z : Fam 𝒮 := ⟨x, hx⟩
  refine ⟨z, ⟨hKbox, hKT⟩, ?_⟩
  rw [show 𝓝 z = _ from TopologicalSpace.nhds_generateFrom]
  simp only [le_iInf_iff, Filter.le_principal_iff]
  rintro _ ⟨hz, C, hC, rfl⟩
  obtain ⟨D, hD, A, hA, hAD⟩ : z ∈ U 𝒮 C := hz
  obtain ⟨E, h1, h2⟩ := h𝒮.interp D C hD
  obtain ⟨F, h3, h4⟩ := h𝒮.interp E C h2
  rcases hside F h3.outer_mem with hF | hF
  · exact Filter.mem_of_superset hF fun y hy => ⟨F, h4, hy⟩
  · obtain ⟨p, hp, hpE⟩ := hA.2 [E.flip] (by simpa [T] using ⟨F.flip, Space.prec_flip h3, hF⟩)
    exact (h1.gap p (hAD hp) (by simpa using hpE)).elim

/-- Every family has a neighborhood inside some `hat K`. -/
theorem exists_nhd (x : Fam 𝒮) : ∃ K ∈ 𝒮.Box, hat 𝒮 K ∈ 𝓝 x := by
  obtain ⟨K, hK⟩ := x.2.existence
  obtain ⟨L, hL, _⟩ := h𝒮.test x.2 K hK
  have hW : ∀ C ∈ L, C ∈ 𝒮.W := fun C hC => by
    obtain ⟨D, h, _⟩ := hL.2 C hC; exact h.outer_mem
  refine ⟨_, hL.1, Filter.mem_of_superset ((isOpen_basic hW).mem_nhds hL.2) fun y hy => ?_⟩
  obtain ⟨M, hM⟩ := y.2.existence
  exact y.2.mono (cut_basic hM hy) hL.1 inter_subset_right

theorem locallyCompact : LocallyCompactSpace (Fam 𝒮) := by
  have := h𝒮.t2
  have : WeaklyLocallyCompactSpace (Fam 𝒮) := ⟨fun x => by
    obtain ⟨K, _, h⟩ := h𝒮.exists_nhd x
    exact ⟨_, h𝒮.isCompact_hat K, h⟩⟩
  infer_instance

/-- The topology of strict sides on the old points. -/
@[reducible] def _root_.LinearStructures.Guarded.strictTop (𝒮 : Space S) : TopologicalSpace S :=
  TopologicalSpace.generateFrom {O | ∃ C ∈ 𝒮.W, O = C.oppᶜ}

/-- The topology of strict sides is the one induced from the space of families. -/
theorem isEmbedding_old : @IsEmbedding _ _ (strictTop 𝒮) _ h𝒮.old := by
  let := strictTop 𝒮
  refine ⟨⟨?_⟩, h𝒮.old_injective⟩
  change strictTop 𝒮 = TopologicalSpace.induced h𝒮.old (TopologicalSpace.generateFrom _)
  rw [induced_generateFrom_eq, strictTop]
  congr 1
  ext O
  constructor
  · rintro ⟨C, hC, rfl⟩
    exact ⟨_, ⟨C, hC, rfl⟩, by ext p; exact h𝒮.old_mem_U hC⟩
  · rintro ⟨_, ⟨C, hC, rfl⟩, rfl⟩
    exact ⟨C, hC, by ext p; exact h𝒮.old_mem_U hC⟩

/-- Every compact set of families lies in some `hat K` (used in Section 10). -/
theorem compact_subset_hat [Nonempty S] {A : Set (Fam 𝒮)} (hA : IsCompact A) :
    ∃ K ∈ 𝒮.Box, A ⊆ hat 𝒮 K := by
  refine hA.induction_on (p := fun A => ∃ K ∈ 𝒮.Box, A ⊆ hat 𝒮 K) ?_ ?_ ?_ ?_
  · obtain ⟨K, hK, _⟩ := h𝒮.inBox (Classical.arbitrary S)
    exact ⟨K, hK, empty_subset _⟩
  · rintro s t hst ⟨K, hK, h⟩
    exact ⟨K, hK, hst.trans h⟩
  · rintro s t ⟨K, hK, h⟩ ⟨M, hM, h'⟩
    obtain ⟨L, hL, h1, h2⟩ := h𝒮.directed K hK M hM
    exact ⟨L, hL, union_subset (fun y hy => y.2.mono (h hy) hL h1)
      fun y hy => y.2.mono (h' hy) hL h2⟩
  · intro x _
    obtain ⟨K, hK, h⟩ := h𝒮.exists_nhd x
    exact ⟨_, mem_nhdsWithin_of_mem_nhds h, K, hK, le_rfl⟩

end Good

open Walls (Sep)

theorem V_disjoint {D C : Cut S} (h : Prec 𝒮 D C) : Disjoint (V 𝒮 D) (V 𝒮 C.flip) := by
  rw [disjoint_left]
  exact fun x hx hx' => x.2.not_both h hx hx'

theorem V_subset_U {D C : Cut S} (h : Prec 𝒮 D C) : V 𝒮 D ⊆ U 𝒮 C := fun _ hx => ⟨D, h, hx⟩

theorem U_subset_V {C : Cut S} : U 𝒮 C ⊆ V 𝒮 C :=
  fun _ ⟨_, h, A, hA, hAD⟩ => ⟨A, hA, hAD.trans h.sub⟩

namespace Good

variable (h𝒮 : Good 𝒮)
include h𝒮

/-- The families with a witness in a closed side form the closure of its old points. -/
theorem closure_side {D : Cut S} (hD : D ∈ 𝒮.W) : closure (h𝒮.old '' D.side) = V 𝒮 D := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨K, hK, hKx⟩ := h𝒮.exists_nhd x
    obtain ⟨O, hOK, hO, hxO⟩ := mem_nhds_iff.1 hKx
    have h1 : x ∈ closure (h𝒮.old '' (K ∩ D.side)) := by
      rw [mem_closure_iff]
      intro O' hO' hx'
      obtain ⟨_, ⟨hp1, hp2⟩, p, hp, rfl⟩ := mem_closure_iff.1 hx _ (hO.inter hO') ⟨hxO, hx'⟩
      exact ⟨_, hp2, p, ⟨(h𝒮.old_mem_hat hK).1 (hOK hp1), hp⟩, rfl⟩
    have hne : (K ∩ D.side).Nonempty := by
      rcases eq_empty_or_nonempty (K ∩ D.side) with h | h
      · rw [h] at h1; simp at h1
      · exact h
    rw [h𝒮.closure_old (Space.box_side hK hD hne)] at h1
    exact ⟨_, h1, inter_subset_right⟩
  · rintro x ⟨A, hA, hAD⟩
    have h1 : x ∈ hat 𝒮 A := hA
    rw [← h𝒮.closure_old (x.2.boxes hA)] at h1
    exact closure_mono (image_mono hAD) h1

theorem isClosed_V {D : Cut S} (hD : D ∈ 𝒮.W) : IsClosed (V 𝒮 D) :=
  h𝒮.closure_side hD ▸ isClosed_closure

/-- Distinct families have neighborhoods whose old points are separated by one guard. -/
theorem sep_nhds {x y : Fam 𝒮} (hne : x ≠ y) : ∃ D C, Prec 𝒮 D C ∧
    ∃ A ∈ 𝓝 x, ∃ B ∈ 𝓝 y, A ⊆ V 𝒮 D ∧ B ⊆ V 𝒮 C.flip := by
  obtain ⟨D, C, h, hx, hy⟩ := h𝒮.separated hne
  obtain ⟨E, h1, h2⟩ := h𝒮.interp D C h
  obtain ⟨F, h3, h4⟩ := h𝒮.interp E C h2
  exact ⟨E, F, h3, U 𝒮 E, (isOpen_U h1.outer_mem).mem_nhds ⟨D, h1, hx⟩, U 𝒮 F.flip,
    (isOpen_U (𝒮.flip _ h3.outer_mem)).mem_nhds ⟨C.flip, Space.prec_flip h4, hy⟩,
    U_subset_V, U_subset_V⟩

theorem sep_iff {D C : Cut S} (h : Prec 𝒮 D C) {p q : S} : Sep D C p q ↔
    (h𝒮.old p ∈ V 𝒮 D ∧ h𝒮.old q ∈ V 𝒮 C.flip) ∨
    (h𝒮.old q ∈ V 𝒮 D ∧ h𝒮.old p ∈ V 𝒮 C.flip) := by
  rw [h𝒮.old_mem_V h.inner_mem, h𝒮.old_mem_V h.inner_mem,
    h𝒮.old_mem_V (𝒮.flip _ h.outer_mem), h𝒮.old_mem_V (𝒮.flip _ h.outer_mem)]
  rfl

/-- On a compact set of pairs of distinct families finitely many guards separate all the pairs
of old points. -/
theorem guards_of_compact {A : Set (Fam 𝒮 × Fam 𝒮)} (hA : IsCompact A)
    (hne : ∀ z ∈ A, z.1 ≠ z.2) :
    ∃ G : List (Cut S × Cut S), (∀ g ∈ G, Prec 𝒮 g.1 g.2) ∧
      ∀ p q, (h𝒮.old p, h𝒮.old q) ∈ A → ∃ g ∈ G, Sep g.1 g.2 p q := by
  refine hA.induction_on (p := fun A => ∃ G : List (Cut S × Cut S), (∀ g ∈ G, Prec 𝒮 g.1 g.2) ∧
      ∀ p q, (h𝒮.old p, h𝒮.old q) ∈ A → ∃ g ∈ G, Sep g.1 g.2 p q) ?_ ?_ ?_ ?_
  · exact ⟨[], by simp, by simp⟩
  · rintro s t hst ⟨G, h1, h2⟩
    exact ⟨G, h1, fun p q h => h2 p q (hst h)⟩
  · rintro s t ⟨G, h1, h2⟩ ⟨G', h3, h4⟩
    refine ⟨G ++ G', fun g hg => (List.mem_append.1 hg).elim (h1 g) (h3 g), fun p q h => ?_⟩
    rcases h with h | h
    · obtain ⟨g, hg, h5⟩ := h2 p q h
      exact ⟨g, List.mem_append.2 (.inl hg), h5⟩
    · obtain ⟨g, hg, h5⟩ := h4 p q h
      exact ⟨g, List.mem_append.2 (.inr hg), h5⟩
  · rintro ⟨x, y⟩ hz
    obtain ⟨D, C, h, A', hA', B, hB, h1, h2⟩ := h𝒮.sep_nhds (hne _ hz)
    refine ⟨_, mem_nhdsWithin_of_mem_nhds (prod_mem_nhds hA' hB), [(D, C)], by simpa using h, ?_⟩
    rintro p q ⟨h3, h4⟩
    exact ⟨_, List.mem_singleton.2 rfl, (h𝒮.sep_iff h).2 (Or.inl ⟨h1 h3, h2 h4⟩)⟩

/-- Near a family, finitely many guards separate no two old points. -/
theorem nhds_no_sep (x : Fam 𝒮) (G : List (Cut S × Cut S)) (hG : ∀ g ∈ G, Prec 𝒮 g.1 g.2) :
    ∃ N ∈ 𝓝 x, ∀ p q, h𝒮.old p ∈ N → h𝒮.old q ∈ N → ∀ g ∈ G, ¬ Sep g.1 g.2 p q := by
  induction G with
  | nil => exact ⟨univ, Filter.univ_mem, by simp⟩
  | cons g G ih =>
    obtain ⟨N, hN, h1⟩ := ih fun g hg => hG g (by simp [hg])
    have hg := hG g (by simp)
    have : ∃ M ∈ 𝓝 x, ∀ p q, h𝒮.old p ∈ M → h𝒮.old q ∈ M → ¬ Sep g.1 g.2 p q := by
      by_cases hx : x ∈ V 𝒮 g.1
      · refine ⟨(V 𝒮 g.2.flip)ᶜ, (h𝒮.isClosed_V (𝒮.flip _ hg.outer_mem)).isOpen_compl.mem_nhds
          fun h' => disjoint_left.1 (V_disjoint hg) hx h', fun p q hp hq hs => ?_⟩
        rcases (h𝒮.sep_iff hg).1 hs with ⟨_, h⟩ | ⟨_, h⟩
        · exact hq h
        · exact hp h
      · refine ⟨(V 𝒮 g.1)ᶜ, (h𝒮.isClosed_V hg.inner_mem).isOpen_compl.mem_nhds hx,
          fun p q hp hq hs => ?_⟩
        rcases (h𝒮.sep_iff hg).1 hs with ⟨h, _⟩ | ⟨h, _⟩
        · exact hp h
        · exact hq h
    obtain ⟨M, hM, h2⟩ := this
    refine ⟨N ∩ M, Filter.inter_mem hN hM, fun p q hp hq g' hg' => ?_⟩
    rcases List.mem_cons.1 hg' with rfl | hg'
    · exact h2 p q hp.2 hq.2
    · exact h1 p q hp.1 hq.1 g' hg'

end Good

end LinearStructures.Guarded
