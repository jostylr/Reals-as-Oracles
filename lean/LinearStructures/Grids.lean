import LinearStructures.Guarded
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Coordinates from chains of walls (Section 4 of `spacetime.tex`)

A chain is a family of closed sides `C t`, one for each `t` in a dense set of real labels, such
that `C s ≺ C t` is a guard whenever `s < t`.  Its level function sends a family `x` to the cut
that `x` makes in the labels.  Finitely many chains that bound the boxes and separate what the
other guards separate make the space of families a closed subset of `ℝⁿ`, and all of `ℝⁿ` if
every open rectangle of the grid contains an old point.  The conditions are also necessary.
-/

namespace LinearStructures.Guarded

open Set Topology Filter
open Walls (Cut Witness Sep)

variable {S : Type*} {𝒮 : Space S}

/-- A chain of closed sides with labels in a dense set of real numbers. -/
structure Chain (𝒮 : Space S) where
  D : Set ℝ
  dense : Dense D
  C : ℝ → Cut S
  guard : ∀ s ∈ D, ∀ t ∈ D, s < t → Prec 𝒮 (C s) (C t)

namespace Chain

variable (c : Chain 𝒮)

theorem exists_label {s t : ℝ} (h : s < t) : ∃ r ∈ c.D, s < r ∧ r < t := by
  obtain ⟨r, hr, h1⟩ := c.dense.exists_between h
  exact ⟨r, hr, h1.1, h1.2⟩

theorem mem {t : ℝ} (ht : t ∈ c.D) : c.C t ∈ 𝒮.W := by
  obtain ⟨r, hr, h, _⟩ := c.exists_label (lt_add_one t)
  exact (c.guard t ht r hr h).inner_mem

/-- Every box lies between two levels of the chain. -/
def Spans : Prop :=
  ∀ K ∈ 𝒮.Box, ∃ a ∈ c.D, ∃ b ∈ c.D, K ⊆ (c.C b).side ∧ K ⊆ (c.C a).opp

/-- The level of a family: where it cuts the labels. -/
noncomputable def level (x : Fam 𝒮) : ℝ := sInf {t | t ∈ c.D ∧ x ∈ V 𝒮 (c.C t)}

variable {c}

theorem le_of_mem {x : Fam 𝒮} {s t : ℝ} (hs : s ∈ c.D) (ht : t ∈ c.D) (h1 : x ∈ V 𝒮 (c.C s).flip)
    (h2 : x ∈ V 𝒮 (c.C t)) : s ≤ t := by
  by_contra h
  exact disjoint_left.1 (V_disjoint (c.guard t ht s hs (not_le.1 h))) h2 h1

variable (hc : c.Spans)
include hc

theorem Spans.bounds (x : Fam 𝒮) :
    (∃ a ∈ c.D, x ∈ V 𝒮 (c.C a).flip) ∧ ∃ b ∈ c.D, x ∈ V 𝒮 (c.C b) := by
  obtain ⟨K, hK⟩ := x.2.existence
  obtain ⟨a, ha, b, hb, h1, h2⟩ := hc K (x.2.boxes hK)
  exact ⟨⟨a, ha, K, hK, h2⟩, b, hb, K, hK, h1⟩

theorem Spans.le_level {x : Fam 𝒮} {s : ℝ} (hs : s ∈ c.D) (h : x ∈ V 𝒮 (c.C s).flip) :
    s ≤ c.level x := by
  obtain ⟨-, b, hb, hxb⟩ := hc.bounds x
  exact le_csInf (s := {t | t ∈ c.D ∧ x ∈ V 𝒮 (c.C t)}) ⟨b, hb, hxb⟩
    fun t ht => le_of_mem hs ht.1 h ht.2

theorem Spans.level_le {x : Fam 𝒮} {t : ℝ} (ht : t ∈ c.D) (h : x ∈ V 𝒮 (c.C t)) :
    c.level x ≤ t := by
  obtain ⟨⟨a, ha, hxa⟩, -⟩ := hc.bounds x
  exact csInf_le ⟨a, fun t ht => le_of_mem ha ht.1 hxa ht.2⟩ ⟨ht, h⟩

theorem Spans.level_lt {x : Fam 𝒮} {t : ℝ} :
    c.level x < t ↔ ∃ s ∈ c.D, s < t ∧ x ∈ V 𝒮 (c.C s) := by
  constructor
  · intro h
    obtain ⟨-, b, hb, hxb⟩ := hc.bounds x
    obtain ⟨s, hs, h1⟩ := exists_lt_of_csInf_lt (s := {t | t ∈ c.D ∧ x ∈ V 𝒮 (c.C t)})
      ⟨b, hb, hxb⟩ h
    exact ⟨s, hs.1, h1, hs.2⟩
  · rintro ⟨s, hs, h1, h2⟩
    exact (hc.level_le hs h2).trans_lt h1

theorem Spans.lt_level {x : Fam 𝒮} {t : ℝ} :
    t < c.level x ↔ ∃ s ∈ c.D, t < s ∧ x ∈ V 𝒮 (c.C s).flip := by
  constructor
  · intro h
    obtain ⟨s, hs, h1, h2⟩ := c.exists_label h
    refine ⟨s, hs, h1, (x.2.witness (c.mem hs)).resolve_left fun h3 => ?_⟩
    exact (hc.level_le hs h3).not_gt h2
  · rintro ⟨s, hs, h1, h2⟩
    exact h1.trans_le (hc.le_level hs h2)

theorem Spans.mem_V {x : Fam 𝒮} {t : ℝ} (ht : t ∈ c.D) (h : c.level x < t) : x ∈ V 𝒮 (c.C t) := by
  obtain ⟨s, hs, h1, h2⟩ := hc.level_lt.1 h
  exact U_subset_V (V_subset_U (c.guard s hs t ht h1) h2)

theorem Spans.mem_V_flip {x : Fam 𝒮} {t : ℝ} (ht : t ∈ c.D) (h : t < c.level x) :
    x ∈ V 𝒮 (c.C t).flip := by
  obtain ⟨s, hs, h1, h2⟩ := hc.lt_level.1 h
  exact U_subset_V (V_subset_U (Space.prec_flip (c.guard t ht s hs h1)) h2)

theorem Spans.not_mem_V_flip {x : Fam 𝒮} {t : ℝ} (ht : t ∈ c.D) (h : c.level x < t) :
    x ∉ V 𝒮 (c.C t).flip := fun h' => (hc.le_level ht h').not_gt h

theorem Spans.not_mem_V {x : Fam 𝒮} {t : ℝ} (ht : t ∈ c.D) (h : t < c.level x) :
    x ∉ V 𝒮 (c.C t) := fun h' => (hc.level_le ht h').not_gt h

/-- Level functions are continuous. -/
theorem Spans.continuous : Continuous c.level := by
  rw [continuous_iff_lower_upperSemicontinuous]
  constructor
  · intro x t h
    obtain ⟨r, hr, h1, h2⟩ := c.exists_label h
    obtain ⟨s, hs, h3, h4⟩ := hc.lt_level.1 h2
    filter_upwards [(isOpen_U (𝒮.flip _ (c.mem hr))).mem_nhds
      (V_subset_U (Space.prec_flip (c.guard r hr s hs h3)) h4)] with y hy
    exact h1.trans_le (hc.le_level hr (U_subset_V hy))
  · intro x t h
    obtain ⟨r, hr, h1, h2⟩ := c.exists_label h
    obtain ⟨s, hs, h3, h4⟩ := hc.level_lt.1 h1
    filter_upwards [(isOpen_U (c.mem hr)).mem_nhds
      (V_subset_U (c.guard s hs r hr h3) h4)] with y hy
    exact (hc.level_le hr (U_subset_V hy)).trans_lt h2

end Chain

variable {ι : Type*} [Fintype ι] (c : ι → Chain 𝒮)

/-- The old points in a closed rectangle of the grid. -/
def rect (a b : ι → ℝ) : Set S :=
  {p | ∀ i, p ∈ ((c i).C (b i)).side ∧ p ∈ ((c i).C (a i)).opp}

/-- The boxes and the rectangles of the grid bound each other. -/
structure Bounding : Prop where
  spans : ∀ i, (c i).Spans
  inBox : ∀ a b : ι → ℝ, (∀ i, a i ∈ (c i).D ∧ b i ∈ (c i).D) → (rect c a b).Nonempty →
    ∃ K ∈ 𝒮.Box, rect c a b ⊆ K

/-- On each box, what a guard separates is separated by one of finitely many guards of the
grid. -/
def Resolving : Prop :=
  ∀ K ∈ 𝒮.Box, ∀ D C, Prec 𝒮 D C → ∃ L : List (ι × ℝ × ℝ),
    (∀ g ∈ L, g.2.1 ∈ (c g.1).D ∧ g.2.2 ∈ (c g.1).D ∧ g.2.1 < g.2.2) ∧
    ∀ p ∈ K, ∀ q ∈ K, Sep D C p q → ∃ g ∈ L, Sep ((c g.1).C g.2.1) ((c g.1).C g.2.2) p q

/-- Every open rectangle of the grid contains an old point. -/
def Filled : Prop :=
  ∀ a b : ι → ℝ, (∀ i, a i ∈ (c i).D ∧ b i ∈ (c i).D ∧ a i < b i) →
    ∃ p, ∀ i, p ∉ ((c i).C (a i)).side ∧ p ∉ ((c i).C (b i)).opp

/-- All the levels together. -/
noncomputable def levels (x : Fam 𝒮) : ι → ℝ := fun i => (c i).level x

variable {c}

omit [Fintype ι] in
theorem continuous_levels (h : ∀ i, (c i).Spans) : Continuous (levels c) :=
  continuous_pi fun i => (h i).continuous

variable (h𝒮 : Good 𝒮)
include h𝒮

/-- A guard of the grid does not separate old points near two families with the same levels. -/
theorem not_sep_near {c : Chain 𝒮} (hc : c.Spans) {x y : Fam 𝒮} (hxy : c.level x = c.level y)
    {s t : ℝ} (hs : s ∈ c.D) (ht : t ∈ c.D) (hst : s < t) :
    ∃ A ∈ 𝓝 x, ∃ B ∈ 𝓝 y, ∀ p q, h𝒮.old p ∈ A → h𝒮.old q ∈ B → ¬ Sep (c.C s) (c.C t) p q := by
  rcases lt_or_ge (c.level x) t with h | h
  · refine ⟨_, (hc.continuous.isOpen_preimage _ isOpen_Iio).mem_nhds h, _,
      (hc.continuous.isOpen_preimage _ isOpen_Iio).mem_nhds (hxy ▸ h), fun p q hp hq hsep => ?_⟩
    rcases (h𝒮.sep_iff (c.guard s hs t ht hst)).1 hsep with ⟨_, h1⟩ | ⟨_, h1⟩
    · exact hc.not_mem_V_flip ht hq h1
    · exact hc.not_mem_V_flip ht hp h1
  · have h := hst.trans_le h
    refine ⟨_, (hc.continuous.isOpen_preimage _ isOpen_Ioi).mem_nhds h, _,
      (hc.continuous.isOpen_preimage _ isOpen_Ioi).mem_nhds (hxy ▸ h), fun p q hp hq hsep => ?_⟩
    rcases (h𝒮.sep_iff (c.guard s hs t ht hst)).1 hsep with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hc.not_mem_V hs hp h1
    · exact hc.not_mem_V hs hq h1

omit [Fintype ι] in
theorem levels_injective (h : ∀ i, (c i).Spans) (hr : Resolving c) :
    Function.Injective (levels c) := by
  intro x y hxy
  by_contra hne
  obtain ⟨D, C, hDC, A, hA, B, hB, hAD, hBC⟩ := h𝒮.sep_nhds hne
  obtain ⟨J, hJ, hJx⟩ := h𝒮.exists_nhd x
  obtain ⟨M, hM, hMy⟩ := h𝒮.exists_nhd y
  obtain ⟨K, hK, hJK, hMK⟩ := h𝒮.directed J hJ M hM
  obtain ⟨L, hL, hsep⟩ := hr K hK D C hDC
  have key : ∀ L' : List (ι × ℝ × ℝ),
      (∀ g ∈ L', g.2.1 ∈ (c g.1).D ∧ g.2.2 ∈ (c g.1).D ∧ g.2.1 < g.2.2) →
      ∃ A ∈ 𝓝 x, ∃ B ∈ 𝓝 y, ∀ p q, h𝒮.old p ∈ A → h𝒮.old q ∈ B →
        ∀ g ∈ L', ¬ Sep ((c g.1).C g.2.1) ((c g.1).C g.2.2) p q := by
    intro L'
    induction L' with
    | nil => exact fun _ => ⟨univ, univ_mem, univ, univ_mem, by simp⟩
    | cons g L' ih =>
      intro hg
      obtain ⟨A₁, hA₁, B₁, hB₁, h1⟩ := ih fun g' hg' => hg g' (by simp [hg'])
      obtain ⟨g1, g2, g3⟩ := hg g (by simp)
      obtain ⟨A₂, hA₂, B₂, hB₂, h2⟩ := not_sep_near h𝒮 (h g.1) (congrFun hxy g.1) g1 g2 g3
      refine ⟨_, inter_mem hA₁ hA₂, _, inter_mem hB₁ hB₂, fun p q hp hq g' hg' => ?_⟩
      rcases List.mem_cons.1 hg' with rfl | hg'
      · exact h2 p q hp.2 hq.2
      · exact h1 p q hp.1 hq.1 g' hg'
  obtain ⟨A', hA', B', hB', hno⟩ := key L hL
  obtain ⟨_, ⟨⟨hp1, hp2⟩, hp3⟩, p, rfl⟩ :=
    mem_closure_iff_nhds.1 (h𝒮.denseRange_old x) _ (inter_mem (inter_mem hA hA') hJx)
  obtain ⟨_, ⟨⟨hq1, hq2⟩, hq3⟩, q, rfl⟩ :=
    mem_closure_iff_nhds.1 (h𝒮.denseRange_old y) _ (inter_mem (inter_mem hB hB') hMy)
  obtain ⟨g, hg, hs⟩ := hsep p (hJK ((h𝒮.old_mem_hat hJ).1 hp3)) q
    (hMK ((h𝒮.old_mem_hat hM).1 hq3)) ((h𝒮.sep_iff hDC).2 (Or.inl ⟨hAD hp1, hBC hq1⟩))
  exact hno p q hp2 hq2 g hg hs

/-- Preimages of compact sets are compact. -/
theorem levels_proper (h : Bounding c) : IsProperMap (levels c) := by
  have := h𝒮.t2
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨continuous_levels h.spans, fun A hA => ?_⟩
  choose lo hlo using fun i => (hA.image (continuous_apply i)).bddBelow
  choose hi hhi using fun i => (hA.image (continuous_apply i)).bddAbove
  choose a ha _ ha1 using fun i => (c i).exists_label (sub_one_lt (lo i))
  choose b hb hb1 _ using fun i => (c i).exists_label (lt_add_one (hi i))
  have hin : ∀ x, levels c x ∈ A → ∀ i, a i < (c i).level x ∧ (c i).level x < b i := fun x hx i =>
    ⟨(ha1 i).trans_le (hlo i ⟨_, hx, rfl⟩), (hhi i ⟨_, hx, rfl⟩).trans_lt (hb1 i)⟩
  have hO : IsOpen {x : Fam 𝒮 | ∀ i, a i < (c i).level x ∧ (c i).level x < b i} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => (isOpen_lt continuous_const (h.spans i).continuous).inter
      (isOpen_lt (h.spans i).continuous continuous_const)
  have hrect : ∀ p, h𝒮.old p ∈ {x : Fam 𝒮 | ∀ i, a i < (c i).level x ∧ (c i).level x < b i} →
      p ∈ rect c a b := fun p hp i =>
    ⟨(h𝒮.old_mem_V ((c i).mem (hb i))).1 ((h.spans i).mem_V (hb i) (hp i).2),
      (h𝒮.old_mem_V (𝒮.flip _ ((c i).mem (ha i)))).1 ((h.spans i).mem_V_flip (ha i) (hp i).1)⟩
  rcases eq_empty_or_nonempty (levels c ⁻¹' A) with he | ⟨x, hx⟩
  · rw [he]; exact isCompact_empty
  obtain ⟨_, hp, p, rfl⟩ := mem_closure_iff.1 (h𝒮.denseRange_old x) _ hO (hin x hx)
  obtain ⟨K, hK, hsub⟩ := h.inBox a b (fun i => ⟨ha i, hb i⟩) ⟨p, hrect p hp⟩
  refine (h𝒮.isCompact_hat K).of_isClosed_subset
    (hA.isClosed.preimage (continuous_levels h.spans)) fun y hy => ?_
  rw [← h𝒮.closure_old hK, mem_closure_iff]
  intro O hO' hyO
  obtain ⟨_, ⟨h1, h2⟩, q, rfl⟩ :=
    mem_closure_iff.1 (h𝒮.denseRange_old y) _ (hO'.inter hO) ⟨hyO, hin y hy⟩
  exact ⟨_, h1, q, hsub (hrect q h2), rfl⟩

/-- Chains that bound the boxes and resolve the guards give coordinates: the space of families
is a closed subset of `ℝⁿ`. -/
theorem levels_closedEmbedding (h : Bounding c) (hr : Resolving c) :
    IsClosedEmbedding (levels c) :=
  .of_continuous_injective_isClosedMap (continuous_levels h.spans)
    (levels_injective h𝒮 h.spans hr) (levels_proper h𝒮 h).isClosedMap

theorem levels_dense (h : ∀ i, (c i).Spans) (hf : Filled c) : DenseRange (levels c) := by
  intro z
  rw [mem_closure_iff_nhds]
  intro N hN
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hN
  choose a ha ha1 ha2 using fun i => (c i).exists_label (sub_lt_self (z i) (half_pos hε))
  choose b hb hb1 hb2 using fun i => (c i).exists_label (lt_add_of_pos_right (z i) (half_pos hε))
  obtain ⟨p, hp⟩ := hf a b fun i => ⟨ha i, hb i, (ha2 i).trans (hb1 i)⟩
  refine ⟨_, hball ?_, h𝒮.old p, rfl⟩
  refine ((dist_pi_le_iff (half_pos hε).le).2 fun i => ?_).trans_lt (half_lt_self hε)
  have h1 := (h i).level_le (hb i) ((h𝒮.old_mem_V ((c i).mem (hb i))).2
    (((c i).C (b i)).cover p |>.resolve_right (hp i).2))
  have h2 := (h i).le_level (ha i) ((h𝒮.old_mem_V (𝒮.flip _ ((c i).mem (ha i)))).2
    (((c i).C (a i)).cover p |>.resolve_left (hp i).1))
  rw [Real.dist_eq, abs_le]
  have := ha1 i; have := hb2 i
  constructor <;> simp only [levels] <;> linarith

/-- The grid theorem. -/
noncomputable def gridHomeo (h : Bounding c) (hr : Resolving c) (hf : Filled c) :
    Fam 𝒮 ≃ₜ (ι → ℝ) :=
  (levels_closedEmbedding h𝒮 h hr).isEmbedding.toHomeomorphOfSurjective fun z => by
    have h1 := (levels_closedEmbedding h𝒮 h hr).isClosed_range.closure_eq
    have h2 := levels_dense h𝒮 h.spans hf z
    rwa [h1] at h2

theorem gridHomeo_apply (h : Bounding c) (hr : Resolving c) (hf : Filled c) (x : Fam 𝒮) (i : ι) :
    gridHomeo h𝒮 h hr hf x i = (c i).level x := rfl

/-! ### The conditions are necessary -/

omit [Fintype ι] in
/-- If the levels embed the space of families as a closed subset, the conditions hold. -/
theorem bounding_of_closedEmbedding (h : ∀ i, (c i).Spans) (he : IsClosedEmbedding (levels c)) :
    Bounding c := by
  refine ⟨h, fun a b hab ⟨p, _⟩ => ?_⟩
  have : Nonempty S := ⟨p⟩
  obtain ⟨K, hK, hsub⟩ := h𝒮.compact_subset_hat (he.isCompact_preimage (isCompact_Icc (a := a) (b := b)))
  refine ⟨K, hK, fun q hq => (h𝒮.old_mem_hat hK).1 (hsub ⟨fun i => ?_, fun i => ?_⟩)⟩
  · exact (h i).le_level (hab i).1 ((h𝒮.old_mem_V (𝒮.flip _ ((c i).mem (hab i).1))).2 (hq i).2)
  · exact (h i).level_le (hab i).2 ((h𝒮.old_mem_V ((c i).mem (hab i).2)).2 (hq i).1)

omit [Fintype ι] in
theorem resolving_of_injective (h : ∀ i, (c i).Spans) (he : Function.Injective (levels c)) :
    Resolving c := by
  intro K hK D C hDC
  have := h𝒮.t2
  let A : Set (Fam 𝒮 × Fam 𝒮) :=
    (hat 𝒮 K ×ˢ hat 𝒮 K) ∩ (V 𝒮 D ×ˢ V 𝒮 C.flip ∪ V 𝒮 C.flip ×ˢ V 𝒮 D)
  have hV1 := h𝒮.isClosed_V hDC.inner_mem
  have hV2 := h𝒮.isClosed_V (𝒮.flip _ hDC.outer_mem)
  have hA : IsCompact A := ((h𝒮.isCompact_hat K).prod (h𝒮.isCompact_hat K)).inter_right
    ((hV1.prod hV2).union (hV2.prod hV1))
  have hne : ∀ z ∈ A, z.1 ≠ z.2 := by
    rintro ⟨x, y⟩ ⟨-, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ (rfl : x = y)
    · exact disjoint_left.1 (V_disjoint hDC) h1 h2
    · exact disjoint_left.1 (V_disjoint hDC) h2 h1
  suffices ∃ L : List (ι × ℝ × ℝ),
      (∀ g ∈ L, g.2.1 ∈ (c g.1).D ∧ g.2.2 ∈ (c g.1).D ∧ g.2.1 < g.2.2) ∧
      ∀ p q, (h𝒮.old p, h𝒮.old q) ∈ A →
        ∃ g ∈ L, Sep ((c g.1).C g.2.1) ((c g.1).C g.2.2) p q by
    obtain ⟨L, h1, h2⟩ := this
    refine ⟨L, h1, fun p hp q hq hs => h2 p q ⟨⟨(h𝒮.old_mem_hat hK).2 hp,
      (h𝒮.old_mem_hat hK).2 hq⟩, ?_⟩⟩
    rcases (h𝒮.sep_iff hDC).1 hs with h3 | h3
    · exact Or.inl h3
    · exact Or.inr h3.symm
  refine hA.induction_on (p := fun A => ∃ L : List (ι × ℝ × ℝ),
      (∀ g ∈ L, g.2.1 ∈ (c g.1).D ∧ g.2.2 ∈ (c g.1).D ∧ g.2.1 < g.2.2) ∧
      ∀ p q, (h𝒮.old p, h𝒮.old q) ∈ A →
        ∃ g ∈ L, Sep ((c g.1).C g.2.1) ((c g.1).C g.2.2) p q) ?_ ?_ ?_ ?_
  · exact ⟨[], by simp, by simp⟩
  · rintro s t hst ⟨L, h1, h2⟩
    exact ⟨L, h1, fun p q h => h2 p q (hst h)⟩
  · rintro s t ⟨L, h1, h2⟩ ⟨L', h3, h4⟩
    refine ⟨L ++ L', fun g hg => (List.mem_append.1 hg).elim (h1 g) (h3 g), fun p q h => ?_⟩
    rcases h with h | h
    · obtain ⟨g, hg, h5⟩ := h2 p q h
      exact ⟨g, List.mem_append.2 (.inl hg), h5⟩
    · obtain ⟨g, hg, h5⟩ := h4 p q h
      exact ⟨g, List.mem_append.2 (.inr hg), h5⟩
  · rintro ⟨x, y⟩ hz
    obtain ⟨i, hi⟩ := Function.ne_iff.1 fun e => hne _ hz (he e)
    -- one guard of the grid separates neighborhoods of `x` and `y`
    have key : ∀ x y : Fam 𝒮, (c i).level x < (c i).level y → ∃ g : ι × ℝ × ℝ,
        (g.2.1 ∈ (c g.1).D ∧ g.2.2 ∈ (c g.1).D ∧ g.2.1 < g.2.2) ∧ ∃ M ∈ 𝓝 x, ∃ N ∈ 𝓝 y,
        ∀ p q, h𝒮.old p ∈ M → h𝒮.old q ∈ N → Sep ((c g.1).C g.2.1) ((c g.1).C g.2.2) p q := by
      intro x y hxy
      obtain ⟨s, hs, h1, h2⟩ := (c i).exists_label hxy
      obtain ⟨t, ht, h3, h4⟩ := (c i).exists_label h2
      refine ⟨(i, s, t), ⟨hs, ht, h3⟩, _,
        ((h i).continuous.isOpen_preimage _ isOpen_Iio).mem_nhds h1, _,
        ((h i).continuous.isOpen_preimage _ isOpen_Ioi).mem_nhds h4, fun p q hp hq => ?_⟩
      exact (h𝒮.sep_iff ((c i).guard s hs t ht h3)).2
        (Or.inl ⟨(h i).mem_V hs hp, (h i).mem_V_flip ht hq⟩)
    rcases lt_or_gt_of_ne hi with hlt | hlt
    · obtain ⟨g, hg, M, hM, N, hN, h1⟩ := key x y hlt
      exact ⟨_, mem_nhdsWithin_of_mem_nhds (prod_mem_nhds hM hN), [g], by simpa using hg,
        fun p q hpq => ⟨g, by simp, h1 p q hpq.1 hpq.2⟩⟩
    · obtain ⟨g, hg, M, hM, N, hN, h1⟩ := key y x hlt
      exact ⟨_, mem_nhdsWithin_of_mem_nhds (prod_mem_nhds hN hM), [g], by simpa using hg,
        fun p q hpq => ⟨g, by simp, (h1 q p hpq.2 hpq.1).symm⟩⟩

theorem filled_of_surjective (h : ∀ i, (c i).Spans) (he : Function.Surjective (levels c)) :
    Filled c := by
  intro a b hab
  obtain ⟨x, hx⟩ := he fun i => (a i + b i) / 2
  have hO : IsOpen {x : Fam 𝒮 | ∀ i, a i < (c i).level x ∧ (c i).level x < b i} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => (isOpen_lt continuous_const (h i).continuous).inter
      (isOpen_lt (h i).continuous continuous_const)
  obtain ⟨_, hp, p, rfl⟩ := mem_closure_iff.1 (h𝒮.denseRange_old x) _ hO fun i => by
    have := congrFun hx i
    simp only [levels] at this
    have := (hab i).2.2
    constructor <;> linarith
  refine ⟨p, fun i => ⟨fun h1 => ?_, fun h1 => ?_⟩⟩
  · exact (h i).not_mem_V (hab i).1 (hp i).1 ((h𝒮.old_mem_V ((c i).mem (hab i).1)).2 h1)
  · exact (h i).not_mem_V_flip (hab i).2.1 (hp i).2
      ((h𝒮.old_mem_V (𝒮.flip _ ((c i).mem (hab i).2.1))).2 h1)

/-- The grid theorem as an equivalence. -/
theorem grid_iff (h : ∀ i, (c i).Spans) :
    IsHomeomorph (levels c) ↔ Bounding c ∧ Resolving c ∧ Filled c := by
  constructor
  · intro he
    exact ⟨bounding_of_closedEmbedding h𝒮 h he.isClosedEmbedding,
      resolving_of_injective h𝒮 h he.injective, filled_of_surjective h𝒮 h he.surjective⟩
  · rintro ⟨h1, h2, h3⟩
    exact (gridHomeo h𝒮 h1 h2 h3).isHomeomorph

end LinearStructures.Guarded
