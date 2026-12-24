import LinearStructures.Guarded

/-!
# Gluing local walls (Section 3 of `spacetime.tex`)

A set `S` is covered by patches, each a walled space of its own.  When the patches agree, their
spaces of locating families glue to one space, in which each is open and `S` is dense.  Two
points of different patches are identified when they are surrounded by the same subsets of `S`.
-/

namespace LinearStructures.Guarded

open Set Topology Filter
open Walls (Cut Sep)

universe u v w

/-- A cover of `S` by walled spaces satisfying the hypotheses of Section 8.4. -/
structure Patches (S : Type u) (I : Type v) where
  T : I → Type w
  e : ∀ i, T i → S
  inj : ∀ i, Function.Injective (e i)
  cover : ∀ s, ∃ i p, e i p = s
  sp : ∀ i, Space (T i)
  good : ∀ i, Good (sp i)

namespace Patches

variable {S : Type u} {I : Type v} (P : Patches.{u, v, w} S I)

/-- The completed patch. -/
abbrev X (i : I) := Fam (P.sp i)

/-- The subsets of `S` that surround `x`: those containing all old points near `x`. -/
def tr (i : I) (x : P.X i) : Filter S := map (P.e i) (comap (P.good i).old (𝓝 x))

/-- A common region: inside a box of each of two patches. -/
def Region (i j : I) (A : Set S) : Prop :=
  (∃ K ∈ (P.sp i).Box, A ⊆ P.e i '' K) ∧ ∃ L ∈ (P.sp j).Box, A ⊆ P.e j '' L

/-- The two conditions for agreement. -/
structure Agree : Prop where
  old : ∀ i j p q, P.e i p = P.e j q → ∃ A, P.Region i j A ∧
    A ∈ P.tr i ((P.good i).old p) ∧ A ∈ P.tr j ((P.good j).old q)
  lists : ∀ i j A, P.Region i j A → ∀ D C, Prec (P.sp i) D C →
    ∃ G : List (Cut (P.T j) × Cut (P.T j)), (∀ g ∈ G, Prec (P.sp j) g.1 g.2) ∧
      ∀ p p' q q', P.e i p = P.e j q → P.e i p' = P.e j q' → P.e i p ∈ A → P.e i p' ∈ A →
        Sep D C p p' → ∃ g ∈ G, Sep g.1 g.2 q q'

variable {P}

theorem mem_tr {i : I} {x : P.X i} {A : Set S} :
    A ∈ P.tr i x ↔ ∃ N ∈ 𝓝 x, ∀ p, (P.good i).old p ∈ N → P.e i p ∈ A := by
  simp only [tr, mem_map, mem_comap]; rfl

instance (i : I) : T2Space (P.X i) := (P.good i).t2
instance (i : I) : LocallyCompactSpace (P.X i) := (P.good i).locallyCompact

instance tr_neBot (i : I) (x : P.X i) : (P.tr i x).NeBot := by
  refine Filter.NeBot.map (comap_neBot fun N hN => ?_) _
  obtain ⟨_, h1, p, rfl⟩ := mem_closure_iff_nhds.1 ((P.good i).denseRange_old x) N hN
  exact ⟨p, h1⟩

theorem trace_mem {i : I} {x : P.X i} {N : Set (P.X i)} (hN : N ∈ 𝓝 x) :
    P.e i '' ((P.good i).old ⁻¹' N) ∈ P.tr i x :=
  mem_tr.2 ⟨N, hN, fun p hp => ⟨p, hp, rfl⟩⟩

/-- Points of one patch are determined by the sets surrounding them. -/
theorem eq_of_le {i : I} {x x' : P.X i} (h : P.tr i x ≤ P.tr i x') : x = x' := by
  by_contra hne
  obtain ⟨U, V, hU, hV, h1, h2, h3⟩ := t2_separation hne
  obtain ⟨_, ⟨p, hp, rfl⟩, q, hq, e⟩ := (P.tr i x).nonempty_of_mem
    (inter_mem (trace_mem (hU.mem_nhds h1)) (h (trace_mem (hV.mem_nhds h2))))
  rw [P.inj i e] at hq
  exact disjoint_left.1 h3 hp hq

theorem Region.symm {i j : I} {A : Set S} (h : P.Region i j A) : P.Region j i A := ⟨h.2, h.1⟩

/-- Points surrounded by the same sets have a common region about them. -/
theorem exists_region {i j : I} {x : P.X i} {y : P.X j} (h : P.tr i x = P.tr j y) :
    ∃ A, P.Region i j A ∧ A ∈ P.tr i x := by
  obtain ⟨K, hK, h1⟩ := (P.good i).exists_nhd x
  obtain ⟨L, hL, h2⟩ := (P.good j).exists_nhd y
  refine ⟨P.e i '' K ∩ P.e j '' L, ⟨⟨K, hK, inter_subset_left⟩, L, hL, inter_subset_right⟩,
    inter_mem (mem_of_superset (trace_mem h1) ?_) (h ▸ mem_of_superset (trace_mem h2) ?_)⟩
  · exact image_mono fun p hp => ((P.good i).old_mem_hat hK).1 hp
  · exact image_mono fun p hp => ((P.good j).old_mem_hat hL).1 hp

/-- Inside a common region the old points near `x` converge in the other patch. -/
theorem Agree.exists_lim (ha : P.Agree) {i j : I} {A : Set S} (hA : P.Region i j A) {x : P.X i}
    (hx : A ∈ P.tr i x) : ∃ y : P.X j, P.tr i x ≤ P.tr j y := by
  obtain ⟨L, hL, hAL⟩ := hA.2
  have hr : range (P.e j) ∈ P.tr i x :=
    mem_of_superset hx (hAL.trans (image_subset_range _ _))
  let G := comap (P.e j) (P.tr i x)
  have hG : map (P.e j) G = P.tr i x := map_comap_of_mem hr
  have hGn : G.NeBot := by
    rw [← map_neBot_iff (P.e j), hG]; infer_instance
  have hGA : ∀ᶠ q in G, P.e j q ∈ A := preimage_mem_comap hx
  have hev : ∀ᶠ q in G, (P.good j).old q ∈ hat (P.sp j) L := by
    filter_upwards [hGA] with q hq
    obtain ⟨q', hq', e⟩ := hAL hq
    exact ((P.good j).old_mem_hat hL).2 (P.inj j e ▸ hq')
  obtain ⟨y, _, hcl⟩ := ((P.good j).isCompact_hat L).exists_mapClusterPt (tendsto_principal.2 hev)
  have hlim : Tendsto (P.good j).old G (𝓝 y) := by
    refine ((P.good j).isCompact_hat L).tendsto_nhds_of_unique_mapClusterPt hev fun y' _ hy' => ?_
    by_contra hne
    obtain ⟨D, C, hDC, B, hB, B', hB', h1, h2⟩ := (P.good j).sep_nhds hne
    obtain ⟨M, hM1, hM2⟩ := ha.lists j i A hA.symm D C hDC
    obtain ⟨N, hN, h3⟩ := (P.good i).nhds_no_sep x M hM1
    have hN' := hGA.and (preimage_mem_comap (trace_mem hN))
    obtain ⟨q, hq, hqA, p, hp, ep⟩ := ((hy'.frequently hB).and_eventually hN').exists
    obtain ⟨q', hq', hqA', p', hp', ep'⟩ := ((hcl.frequently hB').and_eventually hN').exists
    obtain ⟨g, hg, hs⟩ := hM2 q q' p p' ep.symm ep'.symm hqA hqA'
      (((P.good j).sep_iff hDC).2 (Or.inl ⟨h1 hq, h2 hq'⟩))
    exact h3 p p' hp hp' g hg hs
  exact ⟨y, hG ▸ map_mono hlim.le_comap⟩

theorem Agree.eq_of_le (ha : P.Agree) {i j : I} {A : Set S} (hA : P.Region i j A) {x : P.X i}
    {y : P.X j} (h : P.tr i x ≤ P.tr j y) (hy : A ∈ P.tr j y) : P.tr i x = P.tr j y := by
  obtain ⟨x', hx'⟩ := ha.exists_lim hA.symm hy
  obtain rfl := Patches.eq_of_le (h.trans hx')
  exact h.antisymm hx'

theorem pure_le_tr (i : I) (p : P.T i) : pure (P.e i p) ≤ P.tr i ((P.good i).old p) := by
  intro A hA
  obtain ⟨N, hN, h⟩ := mem_tr.1 hA
  exact h p (mem_of_mem_nhds hN)

/-- An old point near which every surrounding set of `y` can be found is `y`. -/
theorem old_of_pure_le {j : I} {y : P.X j} {s : S} (h : pure s ≤ P.tr j y) :
    ∃ q, P.e j q = s ∧ (P.good j).old q = y := by
  obtain ⟨q, _, hq⟩ : s ∈ P.e j '' ((P.good j).old ⁻¹' univ) := h (trace_mem univ_mem)
  refine ⟨q, hq, ?_⟩
  by_contra hne
  obtain ⟨q', hq', e⟩ : s ∈ P.e j '' ((P.good j).old ⁻¹' {(P.good j).old q}ᶜ) :=
    h (trace_mem (isOpen_compl_singleton.mem_nhds fun e => hne e.symm))
  exact hq' (by rw [P.inj j (e.trans hq.symm)]; rfl)

/-- An old point is surrounded by the same sets in every patch containing it. -/
theorem Agree.tr_old (ha : P.Agree) {i j : I} {p : P.T i} {q : P.T j} (h : P.e i p = P.e j q) :
    P.tr i ((P.good i).old p) = P.tr j ((P.good j).old q) := by
  obtain ⟨A, hA, h1, h2⟩ := ha.old i j p q h
  obtain ⟨y, hy⟩ := ha.exists_lim hA h1
  obtain ⟨q', hq', rfl⟩ := old_of_pure_le ((pure_le_tr i p).trans hy)
  obtain rfl := P.inj j (hq'.trans h)
  exact ha.eq_of_le hA hy h2

variable (P) in
/-- The glued space.  Points of the patches are identified when the same sets surround them. -/
def Glued : Type u := {F : Filter S // ∃ i, ∃ x : P.X i, F = P.tr i x}

variable (P) in
/-- The map of a completed patch into the glued space. -/
def ι (i : I) (x : P.X i) : P.Glued := ⟨P.tr i x, i, x, rfl⟩

theorem ι_eq_iff {i j : I} {x : P.X i} {y : P.X j} : P.ι i x = P.ι j y ↔ P.tr i x = P.tr j y :=
  Subtype.ext_iff

/-- The quotient topology. -/
instance : TopologicalSpace P.Glued := ⨆ i, .coinduced (P.ι i) inferInstance

theorem isOpen_glued {U : Set P.Glued} : IsOpen U ↔ ∀ i, IsOpen (P.ι i ⁻¹' U) := by
  simp only [isOpen_iSup_iff, isOpen_coinduced]

theorem exists_rep (z : P.Glued) : ∃ i, ∃ x : P.X i, P.ι i x = z := by
  obtain ⟨F, i, x, rfl⟩ := z; exact ⟨i, x, rfl⟩

theorem continuous_ι (i : I) : Continuous (P.ι i) := ⟨fun _ hU => isOpen_glued.1 hU i⟩

theorem ι_injective (i : I) : Function.Injective (P.ι i) := fun _ _ h =>
  Patches.eq_of_le (ι_eq_iff.1 h).le

theorem Agree.isOpenMap_ι (ha : P.Agree) (i : I) : IsOpenMap (P.ι i) := by
  intro V hV
  refine isOpen_glued.2 fun j => isOpen_iff_mem_nhds.2 ?_
  rintro y ⟨x, hx, hxy⟩
  rw [ι_eq_iff] at hxy
  obtain ⟨A, hA, hAx⟩ := exists_region hxy
  obtain ⟨N, hN, hNA⟩ := mem_tr.1 hAx
  obtain ⟨W, ⟨hWx, hWc⟩, hW⟩ := (closed_nhds_basis x).mem_iff.1
    (inter_mem (hV.mem_nhds hx) (interior_mem_nhds.2 hN))
  have h1 := inter_mem hAx (trace_mem hWx)
  rw [hxy] at h1
  obtain ⟨M, hM, h2⟩ := mem_tr.1 h1
  filter_upwards [interior_mem_nhds.2 hM] with y' hy'
  have h3 : A ∩ P.e i '' ((P.good i).old ⁻¹' W) ∈ P.tr j y' :=
    mem_tr.2 ⟨M, mem_interior_iff_mem_nhds.1 hy', h2⟩
  obtain ⟨x', hx'⟩ := ha.exists_lim hA.symm (mem_of_superset h3 inter_subset_left)
  have hx'W : x' ∈ W := by
    by_contra hn
    obtain ⟨_, ⟨_, p, hp, rfl⟩, q, hq, e⟩ := (P.tr j y').nonempty_of_mem
      (inter_mem h3 (hx' (trace_mem (hWc.isOpen_compl.mem_nhds hn))))
    exact hq (P.inj i e ▸ hp)
  have hAx' : A ∈ P.tr i x' :=
    mem_tr.2 ⟨N, mem_interior_iff_mem_nhds.1 (hW hx'W).2, hNA⟩
  exact ⟨x', (hW hx'W).1, ι_eq_iff.2 (ha.eq_of_le hA.symm hx' hAx').symm⟩

/-- Theorem 2: each completed patch is an open subspace of the glued space. -/
theorem Agree.isOpenEmbedding_ι (ha : P.Agree) (i : I) : IsOpenEmbedding (P.ι i) :=
  .of_continuous_injective_isOpenMap (continuous_ι i) (ι_injective i) (ha.isOpenMap_ι i)

/-- Theorem 2: the glued space is locally compact. -/
theorem Agree.locallyCompact (ha : P.Agree) : LocallyCompactSpace P.Glued := by
  refine ⟨fun z n hn => ?_⟩
  obtain ⟨i, x, rfl⟩ := exists_rep z
  obtain ⟨K, hK, h1, h2⟩ := local_compact_nhds ((continuous_ι i).continuousAt hn)
  exact ⟨_, (ha.isOpenEmbedding_ι i).image_mem_nhds.2 hK, image_subset_iff.2 h1,
    h2.image (continuous_ι i)⟩

/-- Theorem 2: every point has an open Hausdorff neighborhood. -/
theorem Agree.locallyHausdorff (ha : P.Agree) (z : P.Glued) :
    ∃ U : Set P.Glued, IsOpen U ∧ z ∈ U ∧ T2Space U := by
  obtain ⟨i, x, rfl⟩ := exists_rep z
  exact ⟨_, (ha.isOpenEmbedding_ι i).isOpen_range, ⟨x, rfl⟩,
    (ha.isOpenEmbedding_ι i).isEmbedding.toHomeomorph.t2Space⟩

variable (P) in
/-- The old points in the glued space. -/
noncomputable def old (s : S) : P.Glued :=
  P.ι _ ((P.good _).old (P.cover s).choose_spec.choose)

theorem Agree.old_eq (ha : P.Agree) (i : I) (p : P.T i) :
    P.old (P.e i p) = P.ι i ((P.good i).old p) :=
  ι_eq_iff.2 (ha.tr_old (P.cover (P.e i p)).choose_spec.choose_spec)

/-- Theorem 2: different old points stay different. -/
theorem Agree.old_injective (ha : P.Agree) : Function.Injective P.old := by
  intro s s' h
  obtain ⟨i, p, rfl⟩ := P.cover s
  obtain ⟨j, q, rfl⟩ := P.cover s'
  rw [ha.old_eq, ha.old_eq, ι_eq_iff] at h
  obtain ⟨q', hq', e⟩ := old_of_pure_le (h ▸ pure_le_tr i p)
  rw [← hq', (P.good j).old_injective e]

/-- Theorem 2: the old points are dense. -/
theorem Agree.denseRange_old (ha : P.Agree) : DenseRange P.old := by
  intro z
  obtain ⟨i, x, rfl⟩ := exists_rep z
  rw [mem_closure_iff_nhds]
  intro N hN
  obtain ⟨_, h1, p, rfl⟩ := mem_closure_iff_nhds.1 ((P.good i).denseRange_old x) _
    ((continuous_ι i).continuousAt hN)
  exact ⟨_, h1, P.e i p, ha.old_eq i p⟩

/-- Two points have neighborhoods with no old point in common. -/
def Apart {i j : I} (x : P.X i) (y : P.X j) : Prop := ∃ N ∈ 𝓝 x, ∃ M ∈ 𝓝 y, ∀ p q,
  (P.good i).old p ∈ N → (P.good j).old q ∈ M → P.e i p ≠ P.e j q

/-- Theorem 2: the test for the glued space to be Hausdorff. -/
theorem Agree.t2_iff (ha : P.Agree) : T2Space P.Glued ↔
    ∀ i j (x : P.X i) (y : P.X j), P.ι i x ≠ P.ι j y → Apart x y := by
  constructor
  · intro _ i j x y hne
    obtain ⟨U, V, hU, hV, h1, h2, h3⟩ := t2_separation hne
    refine ⟨_, (continuous_ι i).continuousAt (hU.mem_nhds h1), _,
      (continuous_ι j).continuousAt (hV.mem_nhds h2), fun p q hp hq e => ?_⟩
    have := ι_eq_iff.2 (ha.tr_old e)
    exact disjoint_left.1 h3 hp (show _ ∈ V from this ▸ hq)
  · intro h
    refine ⟨fun z z' hne => ?_⟩
    obtain ⟨i, x, rfl⟩ := exists_rep z
    obtain ⟨j, y, rfl⟩ := exists_rep z'
    obtain ⟨N, hN, M, hM, h1⟩ := h i j x y hne
    refine ⟨_, _, ha.isOpenMap_ι i _ isOpen_interior, ha.isOpenMap_ι j _ isOpen_interior,
      ⟨x, mem_interior_iff_mem_nhds.2 hN, rfl⟩, ⟨y, mem_interior_iff_mem_nhds.2 hM, rfl⟩, ?_⟩
    rw [disjoint_left]
    rintro _ ⟨x', hx', rfl⟩ ⟨y', hy', e⟩
    have h2 := trace_mem (mem_interior_iff_mem_nhds.1 hy')
    rw [ι_eq_iff.1 e] at h2
    obtain ⟨_, ⟨p, hp, rfl⟩, q, hq, e'⟩ := (P.tr i x').nonempty_of_mem
      (inter_mem (trace_mem (mem_interior_iff_mem_nhds.1 hx')) h2)
    exact h1 p q hp hq e'.symm

/-! ### Patches that come from a space -/

variable (P) in
/-- `S` lies in a Hausdorff space `Y`, and the completed patches are open subspaces of `Y` that
cover it, each patch being the part of `S` in its subspace. -/
structure Inside {Y : Type*} [TopologicalSpace Y] (j : S → Y) (φ : ∀ i, P.X i → Y) : Prop where
  emb : ∀ i, IsOpenEmbedding (φ i)
  old : ∀ i p, φ i ((P.good i).old p) = j (P.e i p)
  inj : Function.Injective j
  mem : ∀ i s, j s ∈ range (φ i) → s ∈ range (P.e i)
  cover : ∀ y, ∃ i, y ∈ range (φ i)

section Inside

variable {Y : Type*} [TopologicalSpace Y] {j : S → Y} {φ : ∀ i, P.X i → Y}

theorem Inside.tr_eq (h : P.Inside j φ) (i : I) (x : P.X i) :
    P.tr i x = comap j (𝓝 (φ i x)) := by
  ext A
  rw [mem_tr, mem_comap]
  constructor
  · rintro ⟨N, hN, h1⟩
    refine ⟨_, (h.emb i).image_mem_nhds.2 hN, ?_⟩
    rintro s ⟨z, hz, e⟩
    obtain ⟨p, rfl⟩ := h.mem i s ⟨z, e⟩
    rw [← h.old] at e
    exact h1 p ((h.emb i).injective e ▸ hz)
  · rintro ⟨M, hM, h1⟩
    exact ⟨_, (h.emb i).continuous.continuousAt hM, fun p hp => h1 (by
      rw [mem_preimage, ← h.old]; exact hp)⟩

/-- Proposition 3.1, first part: such patches agree. -/
theorem Inside.agree [T2Space Y] (h : P.Inside j φ) : P.Agree := by
  constructor
  · intro i k p q e
    have h1 : P.tr i ((P.good i).old p) = P.tr k ((P.good k).old q) := by
      rw [h.tr_eq, h.tr_eq, h.old, h.old, e]
    obtain ⟨A, hA, h2⟩ := exists_region h1
    exact ⟨A, hA, h2, h1 ▸ h2⟩
  · rintro i k A ⟨⟨K, hK, hAK⟩, L, hL, hAL⟩ D C hDC
    have hc : ∀ E ∈ (P.sp i).W, IsClosed (φ k ⁻¹' (φ i '' (hat (P.sp i) K ∩ V (P.sp i) E))) :=
      fun E hE => ((((P.good i).isCompact_hat K).inter_right
        ((P.good i).isClosed_V hE)).image (h.emb i).continuous).isClosed.preimage
          (h.emb k).continuous
    have hLc := (P.good k).isCompact_hat L
    obtain ⟨G, h1, h2⟩ := (P.good k).guards_of_compact ((hLc.prod hLc).inter_right
      (((hc D hDC.inner_mem).preimage continuous_fst).inter
        ((hc C.flip ((P.sp i).flip _ hDC.outer_mem)).preimage continuous_snd))) (by
      rintro ⟨x, y⟩ ⟨_, ⟨a, ha, e⟩, b, hb, e'⟩ (rfl : x = y)
      obtain rfl := (h.emb i).injective (e.trans e'.symm)
      exact disjoint_left.1 (V_disjoint hDC) ha.2 hb.2)
    have key : ∀ p q, P.e i p = P.e k q → P.e i p ∈ A → (P.good k).old q ∈ hat (P.sp k) L ∧
        ∀ E ∈ (P.sp i).W, p ∈ E.side →
          (P.good k).old q ∈ φ k ⁻¹' (φ i '' (hat (P.sp i) K ∩ V (P.sp i) E)) := by
      intro p q e hp
      constructor
      · obtain ⟨q', hq', e'⟩ := hAL hp
        exact ((P.good k).old_mem_hat hL).2 (P.inj k (e'.trans e) ▸ hq')
      · intro E hE hpE
        obtain ⟨p', hp', e'⟩ := hAK hp
        exact ⟨(P.good i).old p, ⟨((P.good i).old_mem_hat hK).2 (P.inj i e' ▸ hp'),
          ((P.good i).old_mem_V hE).2 hpE⟩, by rw [h.old, h.old, e]⟩
    refine ⟨G, h1, fun p p' q q' e e' hp hp' hs => ?_⟩
    have a := key p q e hp
    have a' := key p' q' e' hp'
    have hC := (P.sp i).flip _ hDC.outer_mem
    rcases hs with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact h2 q q' ⟨⟨a.1, a'.1⟩, a.2 D hDC.inner_mem h3, a'.2 C.flip hC h4⟩
    · obtain ⟨g, hg, hs⟩ := h2 q' q ⟨⟨a'.1, a.1⟩, a'.2 D hDC.inner_mem h3, a.2 C.flip hC h4⟩
      exact ⟨g, hg, hs.symm⟩

theorem Inside.ι_eq_iff [T2Space Y] (h : P.Inside j φ) {i k : I} {x : P.X i} {y : P.X k} :
    P.ι i x = P.ι k y ↔ φ i x = φ k y := by
  rw [Patches.ι_eq_iff]
  constructor
  · intro e
    have h1 : Tendsto j (P.tr i x) (𝓝 (φ i x)) := by rw [h.tr_eq]; exact tendsto_comap
    have h2 : Tendsto j (P.tr i x) (𝓝 (φ k y)) := by rw [e, h.tr_eq]; exact tendsto_comap
    exact tendsto_nhds_unique h1 h2
  · intro e
    rw [h.tr_eq, h.tr_eq, e]

/-- Proposition 3.1, second part: gluing gives the space back. -/
theorem Inside.homeo [T2Space Y] (h : P.Inside j φ) : ∃ Φ : P.Glued ≃ₜ Y,
    (∀ i x, Φ (P.ι i x) = φ i x) ∧ ∀ s, Φ (P.old s) = j s := by
  choose i x hx using fun z : P.Glued => exists_rep z
  let f : P.Glued → Y := fun z => φ (i z) (x z)
  have hf : ∀ k y, f (P.ι k y) = φ k y := fun k y => h.ι_eq_iff.1 (hx (P.ι k y))
  have hc : Continuous f := by
    refine ⟨fun U hU => isOpen_glued.2 fun k => ?_⟩
    have : P.ι k ⁻¹' (f ⁻¹' U) = φ k ⁻¹' U := by ext y; simp [hf]
    rw [this]; exact hU.preimage (h.emb k).continuous
  have ho : IsOpenMap f := by
    intro U hU
    have : f '' U = ⋃ k, φ k '' (P.ι k ⁻¹' U) := by
      ext y
      simp only [mem_image, mem_iUnion, mem_preimage]
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨_, x z, by rwa [hx], rfl⟩
      · rintro ⟨k, y', hy', rfl⟩
        exact ⟨_, hy', hf k y'⟩
    rw [this]
    exact isOpen_iUnion fun k => (h.emb k).isOpenMap _ (isOpen_glued.1 hU k)
  have hb : Function.Bijective f := by
    constructor
    · intro z z' e
      rw [← hx z, ← hx z']; exact h.ι_eq_iff.2 e
    · intro y
      obtain ⟨k, y', rfl⟩ := h.cover y
      exact ⟨_, hf k y'⟩
  refine ⟨(Equiv.ofBijective f hb).toHomeomorphOfContinuousOpen hc ho, hf, fun s => ?_⟩
  obtain ⟨k, p, rfl⟩ := P.cover s
  rw [h.agree.old_eq]
  exact (hf k _).trans (h.old k p)

end Inside

end Patches

end LinearStructures.Guarded
