import LinearStructures.Grids
import LinearStructures.Gluing

/-!
# Grids and topological manifolds (Section 4 of `spacetime.tex`)

`gridSpace` puts the coordinate walls at rational levels on any set with injective coordinates
that take values densely.  It satisfies the conditions of the grid theorem, so its space of
families is `ℝⁿ`.  Patches with grids that agree glue to a space that is locally `ℝⁿ`, and every
Hausdorff space that is locally `ℝⁿ` arises in this way from any dense subset.
-/

namespace LinearStructures.Guarded

open Set Topology Filter
open Walls (Cut Witness Sep inter)

section Grid

variable {T ι : Type*} [Fintype ι] (c : T → ι → ℝ)

/-- The points with coordinate `i` at most `t`. -/
def lo (c : T → ι → ℝ) (i : ι) (t : ℝ) : Cut T :=
  ⟨{p | c p i ≤ t}, {p | t ≤ c p i}, fun p => le_total (c p i) t⟩

/-- Coordinate walls at rational levels.  Guards are pairs of levels of one coordinate. -/
def gridSpace : Space T where
  W := {C | ∃ i, ∃ t : ℚ, C = lo c i t ∨ C = (lo c i t).flip}
  flip := by
    rintro _ ⟨i, t, rfl | rfl⟩
    · exact ⟨i, t, Or.inr rfl⟩
    · exact ⟨i, t, Or.inl rfl⟩
  Bdd K := Bornology.IsBounded (c '' K)
  mono _ _ h hb := hb.subset (image_mono h)
  guard D C := ∃ i, ∃ s t : ℚ, s < t ∧
    (D = lo c i s ∧ C = lo c i t ∨ D = (lo c i t).flip ∧ C = (lo c i s).flip)
  guard_flip := by
    rintro _ _ ⟨i, s, t, h, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨i, s, t, h, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨i, s, t, h, Or.inl ⟨rfl, rfl⟩⟩

variable {c}

omit [Fintype ι] in
theorem lo_prec (i : ι) {s t : ℚ} (h : s < t) : Prec (gridSpace c) (lo c i s) (lo c i t) :=
  ⟨⟨i, s, Or.inl rfl⟩, ⟨i, t, Or.inl rfl⟩, ⟨i, s, t, h, Or.inl ⟨rfl, rfl⟩⟩, fun p hp hq =>
    absurd (le_trans (show (t : ℝ) ≤ c p i from hq) hp) (not_le.2 (by exact_mod_cast h))⟩

/-- The sides of a rational rectangle. -/
noncomputable def sides (c : T → ι → ℝ) (a b : ι → ℚ) : List (Cut T) :=
  (Finset.univ : Finset ι).toList.map (fun i => lo c i (b i)) ++
    (Finset.univ : Finset ι).toList.map fun i => (lo c i (a i)).flip

theorem mem_sides {a b : ι → ℚ} {C : Cut T} :
    C ∈ sides c a b ↔ (∃ i, C = lo c i (b i)) ∨ ∃ i, C = (lo c i (a i)).flip := by
  simp [sides, eq_comm]

theorem mem_inter_sides {a b : ι → ℚ} {p : T} :
    p ∈ inter (sides c a b) ↔ ∀ i, (a i : ℝ) ≤ c p i ∧ c p i ≤ b i := by
  constructor
  · intro h i
    exact ⟨h _ (mem_sides.2 (Or.inr ⟨i, rfl⟩)), h _ (mem_sides.2 (Or.inl ⟨i, rfl⟩))⟩
  · intro h C hC
    rcases mem_sides.1 hC with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact (h i).2
    · exact (h i).1

theorem sides_box {a b : ι → ℚ} (hne : (inter (sides c a b)).Nonempty) :
    inter (sides c a b) ∈ (gridSpace c).Box := by
  refine ⟨hne, ?_, sides c a b, fun C hC => ?_, rfl⟩
  · refine (Metric.isBounded_Icc (fun i => (a i : ℝ)) fun i => (b i : ℝ)).subset ?_
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨fun i => (mem_inter_sides.1 hp i).1, fun i => (mem_inter_sides.1 hp i).2⟩
  · rcases mem_sides.1 hC with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨i, _, Or.inl rfl⟩
    · exact ⟨i, _, Or.inr rfl⟩

theorem exists_bound {K : Set T} (hK : Bornology.IsBounded (c '' K)) :
    ∃ N : ℚ, ∀ p ∈ K, ∀ i, -(N : ℝ) < c p i ∧ c p i < N := by
  obtain ⟨r, hr⟩ := hK.exists_norm_le
  obtain ⟨N, hN⟩ := exists_rat_gt r
  refine ⟨N, fun p hp i => abs_lt.1 ?_⟩
  exact ((norm_le_pi_norm (c p) i).trans (hr _ ⟨p, hp, rfl⟩)).trans_lt hN

theorem gridSpace_good (hinj : Function.Injective c) : Good (gridSpace c) where
  interp := by
    rintro _ _ ⟨_, _, ⟨i, s, t, h, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩, _⟩ <;>
      obtain ⟨r, h1, h2⟩ := exists_between h
    · exact ⟨_, lo_prec i h1, lo_prec i h2⟩
    · exact ⟨_, Space.prec_flip (lo_prec i h2), Space.prec_flip (lo_prec i h1)⟩
  inBox p := by
    obtain ⟨N, hN⟩ := exists_bound (c := c) (K := {p}) (by simp)
    have hp : p ∈ inter (sides c (fun _ => -N) fun _ => N) := mem_inter_sides.2 fun i => by
      have := hN p rfl i
      exact ⟨by push_cast; exact this.1.le, this.2.le⟩
    exact ⟨_, sides_box ⟨p, hp⟩, hp⟩
  shrinks := by
    rintro p _ ⟨i, t, rfl | rfl⟩ hp
    · obtain ⟨s, h1, h2⟩ := exists_rat_btwn (not_le.1 (show ¬ (t : ℝ) ≤ c p i from hp))
      exact ⟨_, lo_prec i (by exact_mod_cast h2), h1.le⟩
    · obtain ⟨s, h1, h2⟩ := exists_rat_btwn (not_le.1 (show ¬ c p i ≤ t from hp))
      exact ⟨_, Space.prec_flip (lo_prec i (by exact_mod_cast h1)), h2.le⟩
  bound := by
    rintro J ⟨⟨p, hp⟩, hJ, _⟩ K ⟨_, hK, _⟩
    obtain ⟨N, hN⟩ := exists_bound (c := c) (K := J ∪ K) (by
      rw [image_union]; exact hJ.union hK)
    refine ⟨sides c (fun _ => -(N + 1)) fun _ => N + 1, sides_box ⟨p, mem_inter_sides.2 fun i => ?_⟩,
      fun C hC => ?_⟩
    · have := hN p (Or.inl hp) i
      push_cast; constructor <;> linarith
    · rcases mem_sides.1 hC with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact ⟨_, lo_prec i (lt_add_one N), fun p hp => (hN p (Or.inl hp) i).2.le,
          fun p hp => (hN p (Or.inr hp) i).2.le⟩
      · refine ⟨_, Space.prec_flip (lo_prec i (neg_lt_neg (lt_add_one N))), fun p hp => ?_,
          fun p hp => ?_⟩
        · have := (hN p (Or.inl hp) i).1.le
          change ((-N : ℚ) : ℝ) ≤ _; push_cast; exact this
        · have := (hN p (Or.inr hp) i).1.le
          change ((-N : ℚ) : ℝ) ≤ _; push_cast; exact this
  sep := by
    intro p q hne
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (hinj.ne hne)
    have key : ∀ p q, c p i < c q i → ∃ s t : ℚ, s < t ∧ c p i ≤ s ∧ (t : ℝ) ≤ c q i := by
      intro p q h
      obtain ⟨s, h1, h2⟩ := exists_rat_btwn h
      obtain ⟨t, h3, h4⟩ := exists_rat_btwn h2
      exact ⟨s, t, by exact_mod_cast h3, h1.le, h4.le⟩
    rcases lt_or_gt_of_ne hi with h | h
    · obtain ⟨s, t, h1, h2, h3⟩ := key p q h
      exact ⟨_, _, lo_prec i h1, h2, h3⟩
    · obtain ⟨s, t, h1, h2, h3⟩ := key q p h
      exact ⟨_, _, Space.prec_flip (lo_prec i h1), h3, h2⟩

/-- The levels of one coordinate form a chain. -/
def loChain (c : T → ι → ℝ) (i : ι) : Chain (gridSpace c) where
  D := range ((↑) : ℚ → ℝ)
  dense := Rat.denseRange_cast
  C := lo c i
  guard := by
    rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ h
    exact lo_prec i (by exact_mod_cast h)

theorem loChain_spans (i : ι) : (loChain c i).Spans := by
  intro K hK
  obtain ⟨N, hN⟩ := exists_bound hK.2.1
  exact ⟨-N, ⟨-N, by push_cast; rfl⟩, N, ⟨N, rfl⟩, fun p hp => (hN p hp i).2.le,
    fun p hp => (hN p hp i).1.le⟩

theorem loChain_bounding : Bounding (loChain c) := by
  refine ⟨loChain_spans, fun a b hab hne => ?_⟩
  choose a' ha using fun i => (hab i).1
  choose b' hb using fun i => (hab i).2
  have : rect (loChain c) a b = inter (sides c a' b') := by
    ext p
    rw [mem_inter_sides]
    refine forall_congr' fun i => ?_
    rw [ha, hb]; exact and_comm
  rw [this] at hne ⊢
  exact ⟨_, sides_box hne, le_rfl⟩

omit [Fintype ι] in
theorem loChain_resolving : Resolving (loChain c) := by
  rintro K _ _ _ ⟨_, _, ⟨i, s, t, h, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩, _⟩ <;>
    refine ⟨[(i, s, t)], by simpa using ⟨⟨s, rfl⟩, ⟨t, rfl⟩, by exact_mod_cast h⟩,
      fun p _ q _ hs => ⟨_, List.mem_singleton.2 rfl, ?_⟩⟩
  · exact hs
  · exact hs.elim (fun h => Or.inr h.symm) fun h => Or.inl h.symm

theorem loChain_filled (hd : DenseRange c) : Filled (loChain c) := by
  intro a b hab
  have hO : IsOpen (univ.pi fun i => Ioo (a i) (b i)) :=
    isOpen_set_pi finite_univ fun i _ => isOpen_Ioo
  obtain ⟨_, h, p, rfl⟩ := mem_closure_iff.1 (hd fun i => (a i + b i) / 2) _ hO fun i _ => by
    have := (hab i).2.2
    constructor <;> linarith
  exact ⟨p, fun i => ⟨fun h1 => (h i trivial).1.not_ge h1, fun h1 => (h i trivial).2.not_ge h1⟩⟩

/-- The level of an old point is its coordinate. -/
theorem loChain_level (hinj : Function.Injective c) (p : T) (i : ι) :
    (loChain c i).level ((gridSpace_good hinj).old p) = c p i := by
  have h := loChain_spans (c := c) i
  have g := gridSpace_good hinj
  apply le_antisymm
  · refine le_of_forall_gt_imp_ge_of_dense fun t ht => ?_
    obtain ⟨s, h1, h2⟩ := exists_rat_btwn ht
    exact (h.level_le ⟨s, rfl⟩ ((g.old_mem_V ((loChain c i).mem ⟨s, rfl⟩)).2 h1.le)).trans h2.le
  · refine le_of_forall_lt_imp_le_of_dense fun t ht => ?_
    obtain ⟨s, h1, h2⟩ := exists_rat_btwn ht
    exact h1.le.trans (h.le_level ⟨s, rfl⟩
      ((g.old_mem_V ((gridSpace c).flip _ ((loChain c i).mem ⟨s, rfl⟩))).2 h2.le))

/-- Coordinate walls at rational levels on a dense set give `ℝⁿ`. -/
theorem gridSpace_homeo (hinj : Function.Injective c) (hd : DenseRange c) :
    ∃ Φ : Fam (gridSpace c) ≃ₜ (ι → ℝ), ∀ p, Φ ((gridSpace_good hinj).old p) = c p :=
  ⟨gridHomeo (gridSpace_good hinj) loChain_bounding loChain_resolving (loChain_filled hd),
    fun p => funext fun i => loChain_level hinj p i⟩

end Grid

/-! ### Gluing patches with grids -/

universe u v w

/-- Patches with grids that agree glue to a space that is locally `ℝⁿ`. -/
theorem Patches.Agree.locally_euclidean {S : Type u} {I : Type v} {P : Patches.{u, v, w} S I}
    (ha : P.Agree) {ι : Type*} [Fintype ι] (c : ∀ i, ι → Chain (P.sp i))
    (h1 : ∀ i, Bounding (c i)) (h2 : ∀ i, Resolving (c i)) (h3 : ∀ i, Filled (c i))
    (z : P.Glued) : ∃ f : (ι → ℝ) → P.Glued, IsOpenEmbedding f ∧ z ∈ range f := by
  obtain ⟨i, x, rfl⟩ := Patches.exists_rep z
  let Φ := gridHomeo (P.good i) (h1 i) (h2 i) (h3 i)
  exact ⟨P.ι i ∘ Φ.symm, (ha.isOpenEmbedding_ι i).comp Φ.symm.isOpenEmbedding, Φ x, by simp⟩

section Charts

variable {Y : Type u} [TopologicalSpace Y] {S : Set Y} (hS : Dense S) {I : Type v} {ι : Type}
  [Fintype ι] {φ : I → (ι → ℝ) → Y} (hφ : ∀ k, IsOpenEmbedding (φ k))

omit [TopologicalSpace Y] [Fintype ι] in
theorem chart_inj (k : I) : Function.Injective ((↑) : φ k ⁻¹' S → ι → ℝ) := Subtype.val_injective

omit [Fintype ι] in
include hS hφ in
theorem chart_dense (k : I) : DenseRange ((↑) : φ k ⁻¹' S → ι → ℝ) := by
  rw [DenseRange, Subtype.range_coe]
  exact hS.preimage (hφ k).isOpenMap

/-- The old points of each chart, with the coordinate walls at rational levels. -/
def chartPatches (hφ : ∀ k, IsOpenEmbedding (φ k)) (hc : ∀ y, ∃ k, y ∈ range (φ k)) :
    Patches S I where
  T k := φ k ⁻¹' S
  e k z := ⟨φ k z.1, z.2⟩
  inj k _ _ h := Subtype.ext ((hφ k).injective (Subtype.ext_iff.1 h :))
  cover s := by
    obtain ⟨k, z, hz⟩ := hc s.1
    exact ⟨k, ⟨z, by rw [mem_preimage, hz]; exact s.2⟩, Subtype.ext hz⟩
  sp k := gridSpace ((↑) : φ k ⁻¹' S → ι → ℝ)
  good k := gridSpace_good (chart_inj k)

include hS in
/-- Every Hausdorff space that is locally `ℝⁿ` is glued from patches with grids, for any dense
set of old points. -/
theorem manifold_from_grids [T2Space Y] (hc : ∀ y, ∃ k, y ∈ range (φ k)) :
    (chartPatches (S := S) hφ hc).Agree ∧ ∃ Φ : (chartPatches (S := S) hφ hc).Glued ≃ₜ Y,
      ∀ s : S, Φ ((chartPatches (S := S) hφ hc).old s) = s := by
  let P := chartPatches (S := S) hφ hc
  choose Φ h1 using fun k => gridSpace_homeo (chart_inj (S := S) (φ := φ) k) (chart_dense hS hφ k)
  have h : P.Inside (fun s : S => s.1) fun k => φ k ∘ Φ k := by
    refine ⟨fun k => (hφ k).comp (Φ k).isOpenEmbedding, fun k p => congrArg (φ k) (h1 k p),
      Subtype.val_injective, ?_, fun y => ?_⟩
    · rintro k s ⟨x, hx⟩
      exact ⟨⟨Φ k x, show φ k (Φ k x) ∈ S by rw [show φ k (Φ k x) = s.1 from hx]; exact s.2⟩,
        Subtype.ext hx⟩
    · obtain ⟨k, z, rfl⟩ := hc y
      exact ⟨k, (Φ k).symm z, congrArg (φ k) ((Φ k).apply_symm_apply z)⟩
  obtain ⟨Ψ, _, h3⟩ := h.homeo
  exact ⟨h.agree, Ψ, h3⟩

end Charts

end LinearStructures.Guarded
