import LinearStructures.Cones

/-!
# Every Hausdorff space-time from the cones of small regions (Corollary 3.2 of `spacetime.tex`)
-/

namespace LinearStructures.Guarded

open Set Topology Filter
open Walls (Cut Witness OnWall inter)

namespace Causal

variable {M : Type*} [TopologicalSpace M] (𝒞 : Causal M)

/-- Any two events have a common strict past and a common strict future. -/
def Directed : Prop :=
  ∀ c c', (∃ a, 𝒞.ll a c ∧ 𝒞.ll a c') ∧ ∃ b, 𝒞.ll c b ∧ 𝒞.ll c' b

/-- The open region of the events strictly between `a` and `b`. -/
abbrev Region (a b : M) := {z : M // 𝒞.ll a z ∧ 𝒞.ll z b}

theorem isOpen_region (a b : M) : IsOpen {z | 𝒞.ll a z ∧ 𝒞.ll z b} :=
  (𝒞.open_future a).inter (𝒞.open_past b)

/-- The facts (C1) to (C4) hold in the region between two events. -/
def restrict (a b : M) : Causal (𝒞.Region a b) where
  le p q := 𝒞.le p.1 q.1
  ll p q := 𝒞.ll p.1 q.1
  refl p := 𝒞.refl _
  antisymm p q h h' := Subtype.ext (𝒞.antisymm _ _ h h')
  trans _ _ _ := 𝒞.trans _ _ _
  le_of_ll _ _ := 𝒞.le_of_ll _ _
  irrefl _ := 𝒞.irrefl _
  le_ll _ _ _ := 𝒞.le_ll _ _ _
  ll_le _ _ _ := 𝒞.ll_le _ _ _
  open_future p := (𝒞.open_future p.1).preimage continuous_subtypeVal
  open_past p := (𝒞.open_past p.1).preimage continuous_subtypeVal
  near_future p := by
    refine mem_closure_iff_nhds.2 fun N hN => ?_
    have := (𝒞.isOpen_region a b).isOpenEmbedding_subtypeVal.image_mem_nhds.2 hN
    obtain ⟨_, ⟨z, hz, rfl⟩, h⟩ := mem_closure_iff_nhds.1 (𝒞.near_future p.1) _ this
    exact ⟨z, hz, h⟩
  near_past p := by
    refine mem_closure_iff_nhds.2 fun N hN => ?_
    have := (𝒞.isOpen_region a b).isOpenEmbedding_subtypeVal.image_mem_nhds.2 hN
    obtain ⟨_, ⟨z, hz, rfl⟩, h⟩ := mem_closure_iff_nhds.1 (𝒞.near_past p.1) _ this
    exact ⟨z, hz, h⟩
  closed := 𝒞.closed.preimage (continuous_subtypeVal.prodMap continuous_subtypeVal)
  compact c d h := by
    rw [Subtype.isCompact_iff]
    convert 𝒞.compact c.1 d.1 h using 1
    ext z
    constructor
    · rintro ⟨z, hz, rfl⟩; exact hz
    · rintro ⟨h1, h2⟩
      exact ⟨⟨z, 𝒞.ll_le _ _ _ c.2.1 h1, 𝒞.le_ll _ _ _ h2 d.2.2⟩, ⟨h1, h2⟩, rfl⟩
  small u N hN := by
    have := (𝒞.isOpen_region a b).isOpenEmbedding_subtypeVal.image_mem_nhds.2 hN
    obtain ⟨c, d, h1, h2, h3⟩ := 𝒞.small u.1 _ this
    have hcd := 𝒞.le_of_ll _ _ (𝒞.ll_trans h1 h2)
    obtain ⟨c', _, hc⟩ := h3 ⟨𝒞.refl c, hcd⟩
    obtain ⟨d', _, hd⟩ := h3 ⟨hcd, 𝒞.refl d⟩
    subst hc hd
    refine ⟨c', d', h1, h2, fun z hz => ?_⟩
    obtain ⟨z', hz', e⟩ := h3 hz
    exact Subtype.ext e ▸ hz'

theorem restrict_past (a b : M) (c c' : 𝒞.Region a b) :
    ∃ d : 𝒞.Region a b, 𝒞.ll d.1 c.1 ∧ 𝒞.ll d.1 c'.1 := by
  obtain ⟨z, ⟨h1, h2⟩, h3⟩ := mem_closure_iff.1 (𝒞.near_future a) _
    ((𝒞.open_past c.1).inter (𝒞.open_past c'.1)) ⟨c.2.1, c'.2.1⟩
  exact ⟨⟨z, h3, 𝒞.ll_trans h1 c.2.2⟩, h1, h2⟩

theorem restrict_directed (a b : M) : (𝒞.restrict a b).Directed := by
  refine fun c c' => ⟨𝒞.restrict_past a b c c', ?_⟩
  obtain ⟨z, ⟨h1, h2⟩, h3⟩ := mem_closure_iff.1 (𝒞.near_past b) _
    ((𝒞.open_future c.1).inter (𝒞.open_future c'.1)) ⟨c.2.2, c'.2.2⟩
  exact ⟨⟨z, 𝒞.ll_trans c.2.1 h1, h3⟩, h1, h2⟩

variable {𝒞} {S : Set M}

/-- Between a common past and two events there are two events of `S`. -/
theorem Directed.past_S (hd : 𝒞.Directed) (hS : Dense S) (c c' : M) :
    ∃ a ∈ S, ∃ a' ∈ S, 𝒞.ll a a' ∧ 𝒞.le a' c ∧ 𝒞.le a' c' := by
  obtain ⟨⟨z, h1, h2⟩, _⟩ := hd c c'
  obtain ⟨w, ⟨h3, h4⟩, h5⟩ := mem_closure_iff.1 (𝒞.near_future z) _
    ((𝒞.open_past c).inter (𝒞.open_past c')) ⟨h1, h2⟩
  obtain ⟨a', ha', h6, h7⟩ := exists_between hS h5
  obtain ⟨a, ha, _, h8⟩ := exists_between hS h6
  exact ⟨a, ha, a', ha', h8, 𝒞.le_of_ll _ _ (𝒞.ll_trans h7 h3),
    𝒞.le_of_ll _ _ (𝒞.ll_trans h7 h4)⟩

theorem Directed.rev (hd : 𝒞.Directed) : 𝒞.rev.Directed := fun c c' => (hd c c').symm

/-- With common pasts and futures the walls satisfy the hypotheses of Section 8.4. -/
theorem good (hS : Dense S) (hd : 𝒞.Directed) : Good (𝒞.sp S) where
  interp := by
    rintro _ _ ⟨_, _, ⟨l, m, hl, hm, h, rfl, rfl⟩, _⟩
    suffices ∃ k : Lab M, k.pt ∈ S ∧ 𝒞.G l k ∧ 𝒞.G k m by
      obtain ⟨k, hk, h1, h2⟩ := this
      exact ⟨_, h1.prec hl hk, h2.prec hk hm⟩
    have key : ∀ q r, ¬ 𝒞.le q r → ∃ r' ∈ S, 𝒞.ll r r' ∧ ¬ 𝒞.le q r' := by
      intro q r h
      obtain ⟨z, h1, h2⟩ := mem_closure_iff.1 (𝒞.near_future r) _
        (𝒞.closed_future q).isOpen_compl h
      obtain ⟨r', ⟨h3, h4⟩, hr⟩ := hS.inter_open_nonempty _
        ((𝒞.closed_future q).isOpen_compl.inter (𝒞.open_future r)) ⟨z, h1, h2⟩
      exact ⟨r', hr, h4, h3⟩
    cases h with
    | ff h => obtain ⟨c, hc, h1, h2⟩ := exists_between hS h; exact ⟨.fut c, hc, .ff h2, .ff h1⟩
    | ff' h => obtain ⟨c, hc, h1, h2⟩ := exists_between hS h; exact ⟨.futc c, hc, .ff' h1, .ff' h2⟩
    | pp h => obtain ⟨c, hc, h1, h2⟩ := exists_between hS h; exact ⟨.past c, hc, .pp h1, .pp h2⟩
    | pp' h => obtain ⟨c, hc, h1, h2⟩ := exists_between hS h; exact ⟨.pastc c, hc, .pp' h2, .pp' h1⟩
    | fp h => obtain ⟨r', hr, h1, h2⟩ := key _ _ h; exact ⟨.pastc r', hr, .fp h2, .pp' h1⟩
    | fp' h => obtain ⟨r', hr, h1, h2⟩ := key _ _ h; exact ⟨.past r', hr, .pp h1, .fp' h2⟩
  inBox p := by
    obtain ⟨a, ha, a', _, b', _, b, hb, h1, h2, h3, h4, _⟩ :=
      small_S hS (𝒞 := 𝒞) (u := p.1) univ_mem
    have hp : p ∈ 𝒞.dia S a b :=
      ⟨𝒞.le_of_ll _ _ (𝒞.ll_trans h1 h2), 𝒞.le_of_ll _ _ (𝒞.ll_trans h3 h4)⟩
    exact ⟨_, dia_mem_box ha hb (𝒞.ll_trans (𝒞.ll_trans h1 h2) (𝒞.ll_trans h3 h4)) ⟨p, hp⟩ le_rfl,
      hp⟩
  shrinks := by
    rintro p _ ⟨l, hl, rfl⟩ hp
    obtain ⟨D, hD, A, hA, h⟩ := (F_mem_U hS hl).2 (show p.1 ∈ 𝒞.op l from hp)
    have hA : A ∈ 𝒞.F S p.1 := hA
    rw [F_old] at hA
    exact ⟨D, hD, h hA.2⟩
  bound := by
    intro J hJ K hK
    obtain ⟨hne, ⟨c, _, d, _, _, h1⟩, _⟩ := hJ
    obtain ⟨-, ⟨c', _, d', _, _, h2⟩, _⟩ := hK
    obtain ⟨a, ha, a', ha', h3, h4, h5⟩ := hd.past_S hS c c'
    obtain ⟨b, hb, b', hb', h6, h7, h8⟩ := hd.rev.past_S hS d d'
    have hsub : J ⊆ 𝒞.dia S a b := fun z hz =>
      ⟨𝒞.trans _ _ _ (𝒞.le_of_ll _ _ h3) (𝒞.trans _ _ _ h4 (h1 z hz).1),
        𝒞.trans _ _ _ (𝒞.trans _ _ _ (h1 z hz).2 h7) (𝒞.le_of_ll _ _ h6)⟩
    have hab : 𝒞.ll a b := by
      obtain ⟨z, hz⟩ := hne
      exact 𝒞.ll_le _ _ _ (𝒞.ll_le _ _ _ h3 (𝒞.trans _ _ _ h4 (h1 z hz).1)) (hsub hz).2
    refine ⟨[𝒞.cut S (.fut a), 𝒞.cut S (.past b)], dia_eq a b ▸ dia_mem_box ha hb hab hne hsub, ?_⟩
    intro C hC
    rcases List.mem_pair.1 hC with rfl | rfl
    · exact ⟨_, (G.ff h3).prec ha' ha, fun z hz => 𝒞.trans _ _ _ h4 (h1 z hz).1,
        fun z hz => 𝒞.trans _ _ _ h5 (h2 z hz).1⟩
    · exact ⟨_, (G.pp (𝒞 := 𝒞) h6).prec hb' hb, fun z hz => 𝒞.trans _ _ _ (h1 z hz).2 h7,
        fun z hz => 𝒞.trans _ _ _ (h2 z hz).2 h8⟩
  sep p q hne := by
    by_cases h : 𝒞.le p.1 q.1
    · have h' : ¬ 𝒞.le q.1 p.1 := fun h' => hne (Subtype.ext (𝒞.antisymm _ _ h h'))
      exact ⟨_, _, (G.fp' h').prec p.2 q.2, 𝒞.refl _, 𝒞.refl _⟩
    · exact ⟨_, _, (G.fp h).prec p.2 q.2, 𝒞.refl _, 𝒞.refl _⟩

end Causal

/-! ### Patches from local causal orders -/

section Local

variable {Y : Type*} [TopologicalSpace Y] {S : Set Y} (hS : Dense S)
  {O : Y → Set Y} (hO : ∀ u, IsOpen (O u)) (𝒞 : ∀ u, Causal (O u))

/-- The region between two events of the neighborhood `O u`, as a map into `Y`. -/
def reg (i : Σ u, O u × O u) (z : (𝒞 i.1).Region i.2.1 i.2.2) : Y := z.1.1

include hO in
theorem reg_emb (i) : IsOpenEmbedding (reg 𝒞 i) :=
  (hO i.1).isOpenEmbedding_subtypeVal.comp
    ((𝒞 i.1).isOpen_region i.2.1 i.2.2).isOpenEmbedding_subtypeVal

variable (S) in
/-- The old events in the region. -/
def regS (i : Σ u, O u × O u) : Set ((𝒞 i.1).Region i.2.1 i.2.2) := reg 𝒞 i ⁻¹' S

include hS hO in
theorem regS_dense (i) : Dense (regS S 𝒞 i) := hS.preimage (reg_emb hO 𝒞 i).isOpenMap

/-- The patches: the old events between two events of some `O u`, with the cones computed in
`O u`. -/
noncomputable def conePatches (hu : ∀ u, u ∈ O u) : Patches S (Σ u, O u × O u) where
  T i := regS S 𝒞 i
  e i z := ⟨reg 𝒞 i z.1, z.2⟩
  inj i z z' h := Subtype.ext ((reg_emb hO 𝒞 i).injective
    (Subtype.ext_iff.1 h :))
  cover s := by
    obtain ⟨a, b, h1, h2, _⟩ := (𝒞 s.1).small ⟨s.1, hu s.1⟩ univ univ_mem
    exact ⟨⟨s.1, a, b⟩, ⟨⟨⟨s.1, hu s.1⟩, h1, h2⟩, s.2⟩, rfl⟩
  sp i := ((𝒞 i.1).restrict i.2.1 i.2.2).sp (regS S 𝒞 i)
  good i := Causal.good (regS_dense hS hO 𝒞 i) ((𝒞 i.1).restrict_directed _ _)

/-- **Corollary 3.2.**  A Hausdorff space in which every point has an open neighborhood with an
order satisfying (C1) to (C4) is recovered from any dense set by the cones of small regions. -/
theorem local_cones [T2Space Y] (hu : ∀ u, u ∈ O u) : (conePatches hS hO 𝒞 hu).Agree ∧
    ∃ Φ : (conePatches hS hO 𝒞 hu).Glued ≃ₜ Y, ∀ s : S, Φ ((conePatches hS hO 𝒞 hu).old s) = s := by
  let P := conePatches hS hO 𝒞 hu
  choose Φ _ h2 using fun i => ((𝒞 i.1).restrict i.2.1 i.2.2).completion (regS_dense hS hO 𝒞 i)
  have h : P.Inside (fun s : S => s.1) fun i => reg 𝒞 i ∘ (Φ i).symm := by
    refine ⟨fun i => (reg_emb hO 𝒞 i).comp (Φ i).symm.isOpenEmbedding, fun i p => ?_,
      Subtype.val_injective, ?_, fun y => ?_⟩
    · have : (P.good i).old p = Φ i p.1 := Subtype.ext (h2 i p).symm
      change reg 𝒞 i ((Φ i).symm ((P.good i).old p)) = reg 𝒞 i p.1
      rw [this, Homeomorph.symm_apply_apply]
    · rintro i s ⟨x, hx⟩
      exact ⟨⟨(Φ i).symm x, show reg 𝒞 i ((Φ i).symm x) ∈ S by
        rw [show reg 𝒞 i ((Φ i).symm x) = s.1 from hx]; exact s.2⟩, Subtype.ext hx⟩
    · obtain ⟨a, b, h1, h2, _⟩ := (𝒞 y).small ⟨y, hu y⟩ univ univ_mem
      exact ⟨⟨y, a, b⟩, Φ ⟨y, a, b⟩ ⟨⟨y, hu y⟩, h1, h2⟩, by
        change reg 𝒞 _ ((Φ _).symm (Φ _ _)) = y
        rw [Homeomorph.symm_apply_apply]; rfl⟩
  obtain ⟨Ψ, _, h3⟩ := h.homeo
  exact ⟨h.agree, Ψ, h3⟩

end Local

end LinearStructures.Guarded
