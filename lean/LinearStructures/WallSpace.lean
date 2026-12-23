import LinearStructures.Walls

/-!
# Boxes, guards and locating families (Section 8, the abstract results)

`Space S` is a set of cuts closed under exchanging the two closed sides, with a notion of
bounded set.  A box is a nonempty bounded finite intersection of closed sides.  `x` is a
locating family when it satisfies `Locating` of `Walls.lean`.
-/

namespace LinearStructures.Walls

open Set

variable {S : Type*}

/-- The same wall with its two closed sides exchanged. -/
def Cut.flip (c : Cut S) : Cut S := ⟨c.opp, c.side, fun p => (c.cover p).symm⟩

@[simp] theorem Cut.flip_side (c : Cut S) : c.flip.side = c.opp := rfl
@[simp] theorem Cut.flip_opp (c : Cut S) : c.flip.opp = c.side := rfl
@[simp] theorem Cut.flip_flip (c : Cut S) : c.flip.flip = c := rfl

theorem Cut.ext' {c d : Cut S} (h : c.side = d.side) (h' : c.opp = d.opp) : c = d := by
  cases c; cases d; simp_all

/-- `D ≺ C`: a closed side `D` of a different wall contained in the strict side of `C`. -/
structure Prec (W : Set (Cut S)) (D C : Cut S) : Prop where
  inner_mem : D ∈ W
  outer_mem : C ∈ W
  ne : D ≠ C
  gap : ∀ p ∈ D.side, p ∉ C.opp

/-- A guard is a pair `D ≺ C`. -/
def Prec.guard {W : Set (Cut S)} {D C : Cut S} (h : Prec W D C) : Guard W :=
  ⟨D, C, h.inner_mem, h.outer_mem, by
    by_contra hc
    push Not at hc
    exact h.ne (Cut.ext' hc.1 hc.2), h.gap⟩

theorem Guard.prec {W : Set (Cut S)} (g : Guard W) : Prec W g.inner g.outer :=
  ⟨g.inner_mem, g.outer_mem, fun h => by
    rcases g.distinct with h' | h' <;> exact h' (by rw [h]), g.gap⟩

theorem Prec.sub {W : Set (Cut S)} {D C : Cut S} (h : Prec W D C) : D.side ⊆ C.side :=
  fun p hp => (C.cover p).resolve_right (h.gap p hp)

theorem Prec.sub_opp {W : Set (Cut S)} {D C : Cut S} (h : Prec W D C) : C.opp ⊆ D.opp :=
  fun p hp => (D.cover p).resolve_left (fun e => h.gap p e hp)

/-- The points of finitely many closed sides. -/
def inter (L : List (Cut S)) : Set S := {p | ∀ c ∈ L, p ∈ c.side}

@[simp] theorem inter_nil : inter ([] : List (Cut S)) = univ := by simp [inter]

@[simp] theorem inter_cons (c : Cut S) (L : List (Cut S)) :
    inter (c :: L) = c.side ∩ inter L := by ext p; simp [inter]

theorem inter_append (L M : List (Cut S)) : inter (L ++ M) = inter L ∩ inter M := by
  ext p; simp only [inter, List.mem_append, mem_ofPred_eq, mem_inter_iff]
  exact ⟨fun h => ⟨fun c hc => h c (.inl hc), fun c hc => h c (.inr hc)⟩,
    fun h c hc => hc.elim (h.1 c) (h.2 c)⟩

/-- A choice of walls together with a notion of bounded set. -/
structure Space (S : Type*) where
  W : Set (Cut S)
  flip : ∀ c ∈ W, c.flip ∈ W
  Bdd : Set S → Prop
  mono : ∀ A B, A ⊆ B → Bdd B → Bdd A

namespace Space

variable (𝒮 : Space S)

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

theorem geometry (𝒮 : Space S) : Geometry 𝒮.W 𝒮.Box where
  inhabited := fun _ h => h.1
  cut := fun _ hJ _ hc hne => box_side hJ hc hne
  opposite := fun _ hJ c hc hne => box_side (c := c.flip) hJ (𝒮.flip c hc) hne

theorem prec_flip {D C : Cut S} (h : Prec 𝒮.W D C) : Prec 𝒮.W C.flip D.flip :=
  ⟨𝒮.flip _ h.outer_mem, 𝒮.flip _ h.inner_mem, fun e => h.ne (by
    have := congrArg Cut.flip e; simpa using this.symm), fun p hp hq => h.gap p hq hp⟩

theorem prec_trans {D E C : Cut S} (h : Prec 𝒮.W D E) (h' : Prec 𝒮.W E C)
    (hne : D ≠ C) : Prec 𝒮.W D C :=
  ⟨h.inner_mem, h'.outer_mem, hne, fun p hp => h'.gap p (h.sub hp)⟩

/-- `x` is a locating family of the walled space. -/
abbrev Loc (𝒮 : Space S) (x : Set (Set S)) : Prop := Locating 𝒮.W 𝒮.Box x

/-- Refinement for one proposed piece, with the guards as a list of pairs. -/
def Rejects (𝒮 : Space S) (x : Set (Set S)) (K H : Set S) : Prop :=
  ∃ L : List (Cut S × Cut S), L ≠ [] ∧ (∀ g ∈ L, Prec 𝒮.W g.1 g.2) ∧
    K ∩ inter (L.map Prod.fst) ∈ x ∧ H ∩ inter (L.map Prod.snd) = ∅

theorem reject_iff {x : Set (Set S)} {K H : Set S} :
    Reject 𝒮.W x K H ↔ 𝒮.Rejects x K H := by
  constructor
  · rintro ⟨gs, hne, h1, h2⟩
    refine ⟨gs.map fun g => (g.inner, g.outer), by simpa using hne, ?_, ?_, ?_⟩
    · intro g hg
      obtain ⟨a, _, rfl⟩ := List.mem_map.1 hg
      exact a.prec
    · convert h1 using 1
      ext p; simp [trim, inter]
    · rw [← not_nonempty_iff_eq_empty]
      convert h2 using 2
      ext p; simp [trim, inter]
  · rintro ⟨L, hne, hL, h1, h2⟩
    refine ⟨L.attach.map fun g => (hL g.1 g.2).guard, by simpa using hne, ?_, ?_⟩
    · convert h1 using 1
      ext p; simp [trim, inter, Prec.guard]
    · rw [not_nonempty_iff_eq_empty, ← h2]
      ext p; simp [trim, inter, Prec.guard]
      exact fun _ => forall_comm

end Space

open Space

variable {𝒮 : Space S} {x y : Set (Set S)}

theorem Locating.mono (hx : 𝒮.Loc x) {J L : Set S} (hJ : J ∈ x) (hL : L ∈ 𝒮.Box) (h : J ⊆ L) :
    L ∈ x := hx.consistency J hJ L hL h

theorem Locating.not_both (hx : 𝒮.Loc x) {D C : Cut S} (h : Prec 𝒮.W D C)
    (hD : Witness x D.side) : ¬ Witness x C.opp := hx.excludes h.guard hD

/-- Lemma 8.3 with a plain list of cuts. -/
theorem Locating.cuts (hx : 𝒮.Loc x) {K : Set S} (hK : K ∈ x) {L : List (Cut S)}
    (hL : ∀ c ∈ L, c ∈ 𝒮.W) (hm : ∀ c ∈ L, ¬ Witness x c.opp) : K ∩ inter L ∈ x := by
  induction L generalizing K with
  | nil => simpa using hK
  | cons a L ih =>
    have h1 := (hx.separation 𝒮.geometry hK (hL a (by simp))).resolve_right
      fun h => hm a (by simp) ⟨_, h, inter_subset_right⟩
    have := ih h1 (fun c hc => hL c (by simp [hc])) (fun c hc => hm c (by simp [hc]))
    rwa [inter_cons, ← inter_assoc]

/-- A member that lies in no closed side of a wall on which `x` lies. -/
def Roomy (𝒮 : Space S) (x : Set (Set S)) (K : Set S) : Prop :=
  K ∈ x ∧ ∀ c ∈ 𝒮.W, OnWall x c → ¬ K ⊆ c.side

/-- Lemma 8.3, second statement: a member intersected with a roomy member is a member. -/
theorem Locating.inter_roomy (hx : 𝒮.Loc x) {K R : Set S} (hK : K ∈ x) (hR : Roomy 𝒮 x R) :
    K ∩ R ∈ x := by
  obtain ⟨_, _, L, hL, rfl⟩ := hx.boxes hR.1
  refine hx.cuts hK hL fun c hc hw => ?_
  have hs : inter L ⊆ c.side := fun p hp => hp c hc
  exact hR.2 c (hL c hc) ⟨⟨_, hR.1, hs⟩, hw⟩ hs

/-- "In particular a member intersected with any finite number of roomy members is a member." -/
theorem Locating.inter_roomys (hx : 𝒮.Loc x) {K : Set S} (hK : K ∈ x) (Rs : List (Set S))
    (hR : ∀ R ∈ Rs, Roomy 𝒮 x R) : {p | p ∈ K ∧ ∀ R ∈ Rs, p ∈ R} ∈ x := by
  induction Rs generalizing K with
  | nil => simpa using hK
  | cons R Rs ih =>
    have := ih (hx.inter_roomy hK (hR R (by simp))) fun R' h => hR R' (by simp [h])
    convert this using 1
    ext p; simp [and_assoc]

/-- Proposition 8.4: a box inside a member is a member or is rejected with finitely many
guards. -/
theorem Locating.finite_decision (hx : 𝒮.Loc x) {J K : Set S} (hK : K ∈ x) (hJ : J ∈ 𝒮.Box)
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
      obtain ⟨G, hG, hG1, hG2, hG3⟩ := Space.reject_iff.1 h1
      refine ⟨G, hG, hG1, hx.mono hG2 (Space.box_inter (hx.boxes hK) ?_ ?_) ?_, ?_⟩
      · intro c hc
        obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hc
        exact (hG1 g hg).inner_mem
      · exact (𝒮.geometry.inhabited _ (hx.boxes hG2)).mono (inter_subset_inter_left _ hsub)
      · exact inter_subset_inter_left _ hsub
      · exact subset_empty_iff.1 (hG3 ▸ inter_subset_inter_left _ hLa)

theorem Locating.not_mem_of_rejects (hx : 𝒮.Loc x) {K H : Set S} (h : 𝒮.Rejects x K H) :
    H ∉ x := hx.exclusive 𝒮.geometry (Space.reject_iff.2 h)

/-! ### Closure and distinction by walls -/

/-- A test box for `x`: an intersection of closed sides `C`, each with a witness in some
`D ≺ C`. -/
def IsTest (𝒮 : Space S) (x : Set (Set S)) (L : List (Cut S)) : Prop :=
  inter L ∈ 𝒮.Box ∧ ∀ C ∈ L, ∃ D, Prec 𝒮.W D C ∧ Witness x D.side

/-- Guards interpolate. -/
def Interpolates (𝒮 : Space S) : Prop :=
  ∀ D C, Prec 𝒮.W D C → ∃ E, Prec 𝒮.W D E ∧ Prec 𝒮.W E C

/-- Any two boxes lie in a box. -/
def Directed' (𝒮 : Space S) : Prop :=
  ∀ J ∈ 𝒮.Box, ∀ K ∈ 𝒮.Box, ∃ L ∈ 𝒮.Box, J ⊆ L ∧ K ⊆ L

theorem Locating.inter_guards (hx : 𝒮.Loc x) {K : Set S} (hK : K ∈ x) {L : List (Cut S)}
    (hL : ∀ C ∈ L, ∃ D, Prec 𝒮.W D C ∧ Witness x D.side) : K ∩ inter L ∈ x := by
  refine hx.cuts hK (fun c hc => ?_) fun c hc => ?_
  · obtain ⟨D, h, _⟩ := hL c hc; exact h.outer_mem
  · obtain ⟨D, h, hw⟩ := hL c hc; exact hx.not_both h hw

theorem Locating.meets_test (hx : 𝒮.Loc x) {K : Set S} (hK : K ∈ x) {L : List (Cut S)}
    (hL : IsTest 𝒮 x L) : (K ∩ inter L).Nonempty :=
  𝒮.geometry.inhabited _ (hx.boxes (hx.inter_guards hK hL.2))

/-- A rejected box misses a test box. -/
theorem Locating.exists_test (hx : 𝒮.Loc x) (hdir : Directed' 𝒮)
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
    exact Space.box_inter hT.1 hout ((𝒮.geometry.inhabited _ (hx.boxes h1)).mono hsub)
  · intro C hC
    rcases List.mem_append.1 hC with hC | hC
    · exact hT.2 C hC
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hC
      exact ⟨g.1, hG g hg, _, h1, fun p hp => hp.2 _ (List.mem_map_of_mem hg)⟩
  · rw [inter_append, ← subset_empty_iff, ← h2]
    exact fun p hp => ⟨hp.1, hp.2.2⟩

/-- Theorem 3, first statement: a box is a member exactly when it meets every test box. -/
theorem Locating.mem_iff_tests (hx : 𝒮.Loc x) (hdir : Directed' 𝒮)
    (htest : ∀ K ∈ x, ∃ L, IsTest 𝒮 x L ∧ K ⊆ inter L) {J : Set S} (hJ : J ∈ 𝒮.Box) :
    J ∈ x ↔ ∀ L, IsTest 𝒮 x L → (J ∩ inter L).Nonempty := by
  refine ⟨fun h L hL => hx.meets_test h hL, fun h => ?_⟩
  by_contra hJx
  obtain ⟨L, hL, he⟩ := hx.exists_test hdir htest hJ hJx
  exact (h L hL).ne_empty he

/-- Theorem 3, second statement: distinct families have witnesses in opposite closed sides of
gapped walls. -/
theorem Locating.separated (hx : 𝒮.Loc x) (hy : 𝒮.Loc y) (hdir : Directed' 𝒮)
    (htx : ∀ K ∈ x, ∃ L, IsTest 𝒮 x L ∧ K ⊆ inter L)
    (hty : ∀ K ∈ y, ∃ L, IsTest 𝒮 y L ∧ K ⊆ inter L) (hne : x ≠ y) :
    ∃ D C, Prec 𝒮.W D C ∧ Witness x D.side ∧ Witness y C.opp := by
  have key : ∀ {u v : Set (Set S)}, 𝒮.Loc u → 𝒮.Loc v →
      (∀ K ∈ u, ∃ L, IsTest 𝒮 u L ∧ K ⊆ inter L) → ∀ J ∈ v, J ∉ u →
      ∃ D C, Prec 𝒮.W D C ∧ Witness u D.side ∧ Witness v C.opp := by
    intro u v hu hv ht J hJ hJu
    obtain ⟨L, hL, he⟩ := hu.exists_test hdir ht (hv.boxes hJ) hJu
    by_contra hcon
    push Not at hcon
    have hW : ∀ c ∈ L, c ∈ 𝒮.W := fun c hc => by
      obtain ⟨D, h, _⟩ := hL.2 c hc; exact h.outer_mem
    have := hv.cuts hJ hW fun c hc => by
      obtain ⟨D, h, hw⟩ := hL.2 c hc; exact hcon D c h hw
    exact (𝒮.geometry.inhabited _ (hv.boxes this)).ne_empty he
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
theorem Locating.ne_of_separated (hx : 𝒮.Loc x) {D C : Cut S} (h : Prec 𝒮.W D C)
    (h1 : Witness x D.side) (h2 : Witness y C.opp) : x ≠ y :=
  fun e => hx.not_both h h1 (e ▸ h2)

/-- Theorem 3, converse: Existence, Consistency, Singular, Separation and the test-box
criterion give Refinement when guards interpolate. -/
theorem locating_of_tests (hint : Interpolates 𝒮) (hb : x ⊆ 𝒮.Box) (hex : x.Nonempty)
    (hcon : ∀ J ∈ x, ∀ L ∈ 𝒮.Box, J ⊆ L → L ∈ x)
    (hsing : ∀ g : Guard 𝒮.W, OnWall x g.inner → ¬ OnWall x g.outer)
    (hsep : ∀ K ∈ x, ∀ c ∈ 𝒮.W, K ∩ c.side ∈ x ∨ K ∩ c.opp ∈ x)
    (hcrit : ∀ J ∈ 𝒮.Box, (∀ L, IsTest 𝒮 x L → (J ∩ inter L).Nonempty) → J ∈ x) :
    𝒮.Loc x := by
  refine ⟨hb, hex, hcon, hsing, fun K hK c hc hne => ?_⟩
  by_cases hH : K ∩ c.side ∈ x
  · exact Or.inl hH
  right
  obtain ⟨L, hL, he⟩ : ∃ L, IsTest 𝒮 x L ∧ ¬ (K ∩ c.side ∩ inter L).Nonempty := by
    by_contra h
    push Not at h
    exact hH (hcrit _ (Space.box_side (hb hK) hc hne) fun L hL => h L hL)
  have hex2 : ∀ C ∈ L, ∃ D E, Prec 𝒮.W D E ∧ Prec 𝒮.W E C ∧ Witness x D.side := by
    intro C hC
    obtain ⟨D, h, hw⟩ := hL.2 C hC
    obtain ⟨E, h1, h2⟩ := hint D C h
    exact ⟨D, E, h1, h2, hw⟩
  have hex3 : ∀ C, ∃ E, C ∈ L → Prec 𝒮.W E C ∧ ¬ Witness x E.opp := by
    intro C
    by_cases hC : C ∈ L
    · obtain ⟨D, E, h1, h2, A, hA, hAD⟩ := hex2 C hC
      refine ⟨E, fun _ => ⟨h2, ?_⟩⟩
      rintro ⟨B, hB, hBE⟩
      apply hsing h1.guard
      · exact ⟨⟨A, hA, hAD⟩, B, hB, hBE.trans h1.sub_opp⟩
      · exact ⟨⟨A, hA, hAD.trans h1.sub⟩, B, hB, hBE⟩
    · exact ⟨C, fun h => (hC h).elim⟩
  choose E hE using hex3
  have hkeep : ∀ M : List (Cut S), (∀ C ∈ M, C ∈ L) → ∀ K' ∈ x, K' ∩ inter (M.map E) ∈ x := by
    intro M
    induction M with
    | nil => intro _ K' h; simpa using h
    | cons a M ih =>
      intro hM K' hK'
      have ha := hE a (hM a (by simp))
      have h1 := (hsep K' hK' (E a) ha.1.inner_mem).resolve_right
        fun h => ha.2 ⟨_, h, inter_subset_right⟩
      have := ih (fun C hC => hM C (by simp [hC])) _ h1
      rwa [List.map_cons, inter_cons, ← inter_assoc]
  refine Space.reject_iff.2 ⟨L.map fun C => (E C, C), ?_, ?_, ?_, ?_⟩
  · rintro h
    have : L = [] := by simpa using h
    subst this
    exact he (by simpa using hne)
  · intro g hg
    obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hg
    exact (hE C hC).1
  · simpa [Function.comp_def] using hkeep L (fun _ h => h) K hK
  · simpa [Function.comp_def] using not_nonempty_iff_eq_empty.1 he

/-! ### Old points -/

/-- The boxes containing `p`. -/
def pointFam (𝒮 : Space S) (p : S) : Set (Set S) := {K | K ∈ 𝒮.Box ∧ p ∈ K}

/-- Every point of a strict side lies in a closed side of a different wall inside it. -/
def Shrinks (𝒮 : Space S) (p : S) : Prop :=
  ∀ C ∈ 𝒮.W, p ∉ C.opp → ∃ D, Prec 𝒮.W D C ∧ p ∈ D.side

/-- One-guard Refinement. -/
def OneGuard (𝒮 : Space S) (x : Set (Set S)) : Prop :=
  ∀ K ∈ x, ∀ c ∈ 𝒮.W, (K ∩ c.side).Nonempty → K ∩ c.side ∉ x →
    ∃ D C, Prec 𝒮.W D C ∧ K ∩ D.side ∈ x ∧ K ∩ c.side ∩ C.side = ∅

theorem pointFam_onWall {p : S} (hp : ∃ K ∈ 𝒮.Box, p ∈ K) {c : Cut S} (hc : c ∈ 𝒮.W) :
    Witness (pointFam 𝒮 p) c.side ↔ p ∈ c.side := by
  refine ⟨fun ⟨J, hJ, h⟩ => h hJ.2, fun h => ?_⟩
  obtain ⟨K, hK, hpK⟩ := hp
  exact ⟨_, ⟨Space.box_side hK hc ⟨p, hpK, h⟩, hpK, h⟩, inter_subset_right⟩

theorem pointFam_oneGuard {p : S} (hsh : Shrinks 𝒮 p) (hint : Interpolates 𝒮) :
    OneGuard 𝒮 (pointFam 𝒮 p) := by
  intro K hK c hc hne hn
  have hpc : p ∉ c.side := fun h => hn ⟨Space.box_side hK.1 hc hne, hK.2, h⟩
  obtain ⟨D, hD, hpD⟩ := hsh c.flip (𝒮.flip c hc) hpc
  obtain ⟨E, h1, h2⟩ := hint _ _ hD
  refine ⟨D, E, h1, ⟨Space.box_side hK.1 h1.inner_mem ⟨p, hK.2, hpD⟩, hK.2, hpD⟩, ?_⟩
  rw [eq_empty_iff_forall_notMem]
  rintro q ⟨⟨_, hq⟩, hqE⟩
  exact h2.gap q hqE hq

theorem OneGuard.refinement (h : OneGuard 𝒮 x) {K : Set S} (hK : K ∈ x) {c : Cut S}
    (hc : c ∈ 𝒮.W) (hne : (K ∩ c.side).Nonempty) :
    K ∩ c.side ∈ x ∨ Reject 𝒮.W x K (K ∩ c.side) := by
  by_cases hn : K ∩ c.side ∈ x
  · exact Or.inl hn
  · obtain ⟨D, C, hp, h1, h2⟩ := h K hK c hc hne hn
    exact Or.inr (Space.reject_iff.2 ⟨[(D, C)], by simp, by simpa using hp, by simpa using h1,
      by simpa using h2⟩)

/-- Proposition 8.5: an old point gives a locating family, even with one guard. -/
theorem pointFam_loc {p : S} (hp : ∃ K ∈ 𝒮.Box, p ∈ K) (hsh : Shrinks 𝒮 p)
    (hint : Interpolates 𝒮) : 𝒮.Loc (pointFam 𝒮 p) where
  boxes := fun _ h => h.1
  existence := hp
  consistency := fun _ hJ _ hL h => ⟨hL, h hJ.2⟩
  singular := by
    rintro g ⟨⟨J, hJ, hJs⟩, -⟩ ⟨-, K, hK, hKs⟩
    exact g.gap p (hJs hJ.2) (hKs hK.2)
  refinement := fun _ hK _ hc hne => (pointFam_oneGuard hsh hint).refinement hK hc hne

/-- Proposition 8.5: the family of `p` lies on precisely the walls with `p` in the middle. -/
theorem pointFam_lies_on {p : S} (hp : ∃ K ∈ 𝒮.Box, p ∈ K) {c : Cut S} (hc : c ∈ 𝒮.W) :
    OnWall (pointFam 𝒮 p) c ↔ p ∈ c.side ∧ p ∈ c.opp :=
  and_congr (pointFam_onWall hp hc) (pointFam_onWall (c := c.flip) hp (𝒮.flip c hc))

end LinearStructures.Walls
