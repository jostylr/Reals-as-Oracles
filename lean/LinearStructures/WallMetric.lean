import LinearStructures.WallCauchy
import MetricBalls

/-!
# A proper metric from walls (Theorem 10 and Corollary 10.3)
-/

namespace LinearStructures.Walls

open Set Topology Filter

variable {S : Type*} {𝒮 : Space S}

/-- A distance function on the space of families that induces its topology. -/
structure IsMetric (𝒮 : Space S) (d : Fam 𝒮 → Fam 𝒮 → ℝ) : Prop where
  self : ∀ x, d x x = 0
  comm : ∀ x y, d x y = d y x
  triangle : ∀ x y z, d x z ≤ d x y + d y z
  eq : ∀ x y, d x y = 0 → x = y
  top : ∀ s : Set (Fam 𝒮), IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, d x y < ε → y ∈ s

/-- The metric space structure of such a distance, on the given topology. -/
@[reducible] noncomputable def IsMetric.metricSpace {d : Fam 𝒮 → Fam 𝒮 → ℝ}
    (h : IsMetric 𝒮 d) : MetricSpace (Fam 𝒮) :=
  MetricSpace.ofDistTopology d h.self h.comm h.triangle h.top h.eq

/-- The type of guards. -/
def Guards (𝒮 : Space S) : Type _ := {g : Cut S × Cut S // Prec 𝒮.W g.1 g.2}

theorem countable_guards (hc : 𝒮.W.Countable) : Countable (Guards 𝒮) := by
  have := hc.to_subtype
  refine Function.Injective.countable (f := fun g : Guards 𝒮 =>
    ((⟨g.1.1, g.2.inner_mem⟩, ⟨g.1.2, g.2.outer_mem⟩) : 𝒮.W × 𝒮.W)) ?_
  intro g g' h
  simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
  exact Subtype.ext (Prod.ext h.1 h.2)

theorem countable_box (hc : 𝒮.W.Countable) : 𝒮.Box.Countable := by
  have := hc.to_subtype
  have h : 𝒮.Box ⊆ range fun L : List 𝒮.W => inter (L.map Subtype.val) := by
    rintro _ ⟨_, _, L, hL, rfl⟩
    exact ⟨L.attach.map fun c => ⟨c.1, hL c.1 c.2⟩, by simp [Function.comp_def]⟩
  exact (countable_range _).mono h

/-- The readings of a list of guards, added up. -/
noncomputable def stage (𝒮 : Space S) (P : List (Cut S × Cut S)) (x y : Fam 𝒮) : ℝ :=
  (P.map fun g => |scale 𝒮 g.1 g.2 x - scale 𝒮 g.1 g.2 y|).sum

theorem stage_nonneg (P : List (Cut S × Cut S)) (x y : Fam 𝒮) : 0 ≤ stage 𝒮 P x y := by
  refine List.sum_nonneg fun a ha => ?_
  obtain ⟨g, _, rfl⟩ := List.mem_map.1 ha
  exact abs_nonneg _

theorem stage_self (P : List (Cut S × Cut S)) (x : Fam 𝒮) : stage 𝒮 P x x = 0 := by
  induction P with
  | nil => rfl
  | cons a P ih => simp [stage]

theorem stage_comm (P : List (Cut S × Cut S)) (x y : Fam 𝒮) :
    stage 𝒮 P x y = stage 𝒮 P y x := by
  simp only [stage, abs_sub_comm]

theorem stage_triangle (P : List (Cut S × Cut S)) (x y z : Fam 𝒮) :
    stage 𝒮 P x z ≤ stage 𝒮 P x y + stage 𝒮 P y z := by
  induction P with
  | nil => simp [stage]
  | cons a P ih =>
    simp only [stage, List.map_cons, List.sum_cons] at ih ⊢
    linarith [abs_sub_le (scale 𝒮 a.1 a.2 x) (scale 𝒮 a.1 a.2 y) (scale 𝒮 a.1 a.2 z)]

theorem stage_ge {P : List (Cut S × Cut S)} {g : Cut S × Cut S} (hg : g ∈ P) (x y : Fam 𝒮) :
    |scale 𝒮 g.1 g.2 x - scale 𝒮 g.1 g.2 y| ≤ stage 𝒮 P x y := by
  refine List.single_le_sum (fun a ha => ?_) _ (List.mem_map_of_mem hg)
  obtain ⟨g, _, rfl⟩ := List.mem_map.1 ha
  exact abs_nonneg _

theorem stage_eq_zero {P : List (Cut S × Cut S)} {x y : Fam 𝒮}
    (h : ∀ g ∈ P, scale 𝒮 g.1 g.2 x = scale 𝒮 g.1 g.2 y) : stage 𝒮 P x y = 0 := by
  refine List.sum_eq_zero fun a ha => ?_
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 ha
  simp [h g hg]

namespace Good

variable (h𝒮 : Good 𝒮)
include h𝒮

theorem continuous_stage {P : List (Cut S × Cut S)} (hP : ∀ g ∈ P, Prec 𝒮.W g.1 g.2) :
    Continuous fun z : Fam 𝒮 × Fam 𝒮 => stage 𝒮 P z.1 z.2 := by
  induction P with
  | nil => exact continuous_const
  | cons a P ih =>
    have h1 := continuous_scale h𝒮 (hP a (by simp))
    have := ((h1.comp continuous_fst).sub (h1.comp continuous_snd)).abs.add
      (ih fun g hg => hP g (by simp [hg]))
    exact this.congr fun z => by simp [stage]

theorem stage_add {P : List (Cut S × Cut S)} (hP : ∀ g ∈ P, Prec 𝒮.W g.1 g.2) {p q r : S}
    (hb : Btw 𝒮 p q r) : stage 𝒮 P (h𝒮.old p) (h𝒮.old r) =
      stage 𝒮 P (h𝒮.old p) (h𝒮.old q) + stage 𝒮 P (h𝒮.old q) (h𝒮.old r) := by
  induction P with
  | nil => simp [stage]
  | cons a P ih =>
    have h1 := scale_add h𝒮 (hP a (by simp)) hb
    have h2 := ih fun g hg => hP g (by simp [hg])
    simp only [stage, List.map_cons, List.sum_cons] at h2 ⊢
    linarith

/-- The bounding hypothesis with the guards listed as pairs. -/
theorem bound_pairs {J K : Set S} (hJ : J ∈ 𝒮.Box) (hK : K ∈ 𝒮.Box) :
    ∃ P : List (Cut S × Cut S), inter (P.map Prod.snd) ∈ 𝒮.Box ∧
      ∀ g ∈ P, Prec 𝒮.W g.1 g.2 ∧ J ⊆ g.1.side ∧ K ⊆ g.1.side := by
  obtain ⟨L, hL, h⟩ := h𝒮.bound J hJ K hK
  have : ∀ C, ∃ D, C ∈ L → Prec 𝒮.W D C ∧ J ⊆ D.side ∧ K ⊆ D.side := by
    intro C
    by_cases hC : C ∈ L
    · obtain ⟨D, hD⟩ := h C hC; exact ⟨D, fun _ => hD⟩
    · exact ⟨C, fun h => (hC h).elim⟩
  choose E hE using this
  refine ⟨L.map fun C => (E C, C), by simpa [Function.comp_def] using hL, ?_⟩
  intro g hg
  obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hg
  exact hE C hC

/-- An exhaustion by boxes `K j` with guards `P j` such that `K j` lies in every inner side of
`P j` and `K (j + 1)` is the intersection of the outer sides. -/
theorem exists_exhaustion [Nonempty S] (hc : 𝒮.W.Countable) :
    ∃ (K : ℕ → Set S) (P : ℕ → List (Cut S × Cut S)),
      (∀ j, K j ∈ 𝒮.Box) ∧ (∀ j, ∀ g ∈ P j, Prec 𝒮.W g.1 g.2 ∧ K j ⊆ g.1.side) ∧
      (∀ j, K (j + 1) = inter ((P j).map Prod.snd)) ∧ ∀ M ∈ 𝒮.Box, ∃ j, M ⊆ K j := by
  obtain ⟨M, hM, _⟩ := h𝒮.inBox (Classical.arbitrary S)
  obtain ⟨f, hf⟩ := (countable_box hc).exists_eq_range ⟨M, hM⟩
  have hfb : ∀ j, f j ∈ 𝒮.Box := fun j => hf ▸ mem_range_self j
  choose Q hQ1 hQ2 using fun (J : 𝒮.Box) (j : ℕ) => h𝒮.bound_pairs J.2 (hfb j)
  let K : ℕ → 𝒮.Box := fun n => Nat.rec ⟨M, hM⟩ (fun j J => ⟨_, hQ1 J j⟩) n
  refine ⟨fun j => (K j).1, fun j => Q (K j) j, fun j => (K j).2,
    fun j g hg => ⟨(hQ2 (K j) j g hg).1, (hQ2 (K j) j g hg).2.1⟩, fun j => rfl, ?_⟩
  intro M' hM'
  rw [hf] at hM'
  obtain ⟨j, rfl⟩ := hM'
  refine ⟨j + 1, fun p hp C hC => ?_⟩
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hC
  have := hQ2 (K j) j g hg
  exact this.1.sub (this.2.2 hp)

omit h𝒮 in
/-- The weight of a guard in a numbering of the guards. -/
noncomputable def _root_.LinearStructures.Walls.wt (e : Guards 𝒮 → ℕ) (g : Guards 𝒮) : ℝ :=
  (1 / 2) ^ (e g)

omit h𝒮 in
/-- The reading of a guard at `x`. -/
noncomputable def _root_.LinearStructures.Walls.rd (g : Guards 𝒮) : Fam 𝒮 → ℝ :=
  scale 𝒮 g.1.1 g.1.2

omit h𝒮 in
/-- The weighted sum of the differences of all readings. -/
noncomputable def _root_.LinearStructures.Walls.dW (e : Guards 𝒮 → ℕ) (x y : Fam 𝒮) : ℝ :=
  ∑' g, wt e g * |rd g x - rd g y|

omit h𝒮 in
/-- The sum of the stages of an exhaustion. -/
noncomputable def _root_.LinearStructures.Walls.dS (P : ℕ → List (Cut S × Cut S))
    (x y : Fam 𝒮) : ℝ := ∑' j, stage 𝒮 (P j) x y

section Weighted

variable {e : Guards 𝒮 → ℕ}

omit h𝒮 in
theorem wt_pos (g : Guards 𝒮) : 0 < wt e g := by unfold wt; positivity

omit h𝒮 in
theorem wt_summable (he : Function.Injective e) : Summable (wt e) :=
  summable_geometric_two.comp_injective he

omit h𝒮 in
theorem rd_diff (g : Guards 𝒮) (x y : Fam 𝒮) : |rd g x - rd g y| ≤ 1 := by
  unfold rd
  rw [abs_le]
  constructor <;>
    linarith [scale_nonneg (D := g.1.1) (C := g.1.2) x, scale_le_one (D := g.1.1) (C := g.1.2) x,
      scale_nonneg (D := g.1.1) (C := g.1.2) y, scale_le_one (D := g.1.1) (C := g.1.2) y]

omit h𝒮 in
theorem term_nonneg (g : Guards 𝒮) (x y : Fam 𝒮) : 0 ≤ wt e g * |rd g x - rd g y| :=
  mul_nonneg (wt_pos g).le (abs_nonneg _)

omit h𝒮 in
theorem term_le (g : Guards 𝒮) (x y : Fam 𝒮) : wt e g * |rd g x - rd g y| ≤ wt e g :=
  mul_le_of_le_one_right (wt_pos g).le (rd_diff g x y)

omit h𝒮 in
theorem term_summable (he : Function.Injective e) (x y : Fam 𝒮) :
    Summable fun g => wt e g * |rd g x - rd g y| :=
  (wt_summable he).of_nonneg_of_le (fun g => term_nonneg g x y) fun g => term_le g x y

omit h𝒮 in
theorem dW_nonneg (x y : Fam 𝒮) : 0 ≤ dW e x y := tsum_nonneg fun g => term_nonneg g x y

omit h𝒮 in
theorem term_le_dW (he : Function.Injective e) (g : Guards 𝒮) (x y : Fam 𝒮) :
    wt e g * |rd g x - rd g y| ≤ dW e x y :=
  (term_summable he x y).le_tsum g fun g' _ => term_nonneg g' x y

theorem continuous_dW (he : Function.Injective e) :
    Continuous fun z : Fam 𝒮 × Fam 𝒮 => dW e z.1 z.2 := by
  refine continuous_tsum (fun g => ?_) (wt_summable he) fun g z => ?_
  · have hrc : Continuous (rd g) := continuous_scale h𝒮 g.2
    exact continuous_const.mul ((hrc.comp continuous_fst).sub (hrc.comp continuous_snd)).abs
  · rw [Real.norm_of_nonneg (term_nonneg g _ _)]; exact term_le g _ _

omit h𝒮 in
theorem dW_triangle (he : Function.Injective e) (x y z : Fam 𝒮) :
    dW e x z ≤ dW e x y + dW e y z := by
  unfold dW
  rw [← (term_summable he x y).tsum_add (term_summable he y z)]
  refine (term_summable he x z).tsum_le_tsum (fun g => ?_)
    ((term_summable he x y).add (term_summable he y z))
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (wt_pos g).le

theorem dW_add (he : Function.Injective e) {p q r : S} (hb : Btw 𝒮 p q r) :
    dW e (h𝒮.old p) (h𝒮.old r) =
      dW e (h𝒮.old p) (h𝒮.old q) + dW e (h𝒮.old q) (h𝒮.old r) := by
  unfold dW
  rw [← (term_summable he _ _).tsum_add (term_summable he _ _)]
  refine tsum_congr fun g => ?_
  unfold rd
  rw [← mul_add, scale_add h𝒮 g.2 hb]

end Weighted

/-- An exhaustion by boxes with its guards. -/
structure _root_.LinearStructures.Walls.Exhaustion (𝒮 : Space S) (K : ℕ → Set S)
    (P : ℕ → List (Cut S × Cut S)) : Prop where
  box : ∀ j, K j ∈ 𝒮.Box
  guards : ∀ j, ∀ g ∈ P j, Prec 𝒮.W g.1 g.2 ∧ K j ⊆ g.1.side
  next : ∀ j, K (j + 1) = inter ((P j).map Prod.snd)
  all : ∀ M ∈ 𝒮.Box, ∃ j, M ⊆ K j

section Stages

variable {K : ℕ → Set S} {P : ℕ → List (Cut S × Cut S)} (hE : Exhaustion 𝒮 K P)
include hE

omit h𝒮 in
theorem hat_mono {i j : ℕ} (h : i ≤ j) : hat 𝒮 (K i) ⊆ hat 𝒮 (K j) := by
  have hmono : Monotone K := by
    refine monotone_nat_of_le_succ fun j p hp => ?_
    rw [hE.next]
    intro C hC
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hC
    exact (hE.guards j g hg).1.sub ((hE.guards j g hg).2 hp)
  exact fun x hx => x.2.mono hx (hE.box _) (hmono h)

theorem stage_zero {i j : ℕ} {x : Fam 𝒮} (h : i ≤ j) (hx : x ∈ hat 𝒮 (K i)) :
    ∀ g ∈ P j, scale 𝒮 g.1 g.2 x = 0 := fun g hg =>
  scale_eq_zero h𝒮 (hE.guards _ g hg).1 ⟨_, hat_mono hE h hx, (hE.guards _ g hg).2⟩

theorem exists_hat_nhd (x : Fam 𝒮) : ∃ i, hat 𝒮 (K i) ∈ 𝓝 x := by
  obtain ⟨M, hM, h⟩ := h𝒮.exists_nhd x
  obtain ⟨i, hi⟩ := hE.all M hM
  exact ⟨i, mem_of_superset h fun y hy => y.2.mono hy (hE.box i) hi⟩

theorem exists_hat_nhd₂ (x y : Fam 𝒮) : ∃ i, hat 𝒮 (K i) ∈ 𝓝 x ∧ hat 𝒮 (K i) ∈ 𝓝 y := by
  obtain ⟨i, hi⟩ := h𝒮.exists_hat_nhd hE x
  obtain ⟨j, hj⟩ := h𝒮.exists_hat_nhd hE y
  exact ⟨max i j, mem_of_superset hi (hat_mono hE (le_max_left _ _)),
    mem_of_superset hj (hat_mono hE (le_max_right _ _))⟩

theorem stages_hasSum {i : ℕ} {x y : Fam 𝒮} (hx : x ∈ hat 𝒮 (K i)) (hy : y ∈ hat 𝒮 (K i)) :
    HasSum (fun j => stage 𝒮 (P j) x y) (∑ j ∈ Finset.range i, stage 𝒮 (P j) x y) := by
  refine hasSum_sum_of_ne_finset_zero fun j hj => ?_
  have hj : i ≤ j := by simpa using hj
  exact stage_eq_zero fun g hg => by
    rw [h𝒮.stage_zero hE hj hx g hg, h𝒮.stage_zero hE hj hy g hg]

theorem stages_summable (x y : Fam 𝒮) : Summable fun j => stage 𝒮 (P j) x y := by
  obtain ⟨i, h1, h2⟩ := h𝒮.exists_hat_nhd₂ hE x y
  exact (h𝒮.stages_hasSum hE (mem_of_mem_nhds h1) (mem_of_mem_nhds h2)).summable

theorem continuous_dS : Continuous fun z : Fam 𝒮 × Fam 𝒮 => dS P z.1 z.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x, y⟩
  obtain ⟨i, h1, h2⟩ := h𝒮.exists_hat_nhd₂ hE x y
  have : Continuous fun z : Fam 𝒮 × Fam 𝒮 => ∑ j ∈ Finset.range i, stage 𝒮 (P j) z.1 z.2 :=
    continuous_finsetSum _ fun j _ => h𝒮.continuous_stage fun g hg => (hE.guards j g hg).1
  refine this.continuousAt.congr ?_
  filter_upwards [prod_mem_nhds h1 h2] with z hz
  exact (h𝒮.stages_hasSum hE hz.1 hz.2).tsum_eq.symm

theorem dS_triangle (x y z : Fam 𝒮) : dS P x z ≤ dS P x y + dS P y z := by
  have hs := h𝒮.stages_summable hE
  unfold dS
  rw [← (hs x y).tsum_add (hs y z)]
  exact (hs x z).tsum_le_tsum (fun j => stage_triangle _ _ _ _) ((hs x y).add (hs y z))

theorem dS_add {p q r : S} (hb : Btw 𝒮 p q r) : dS P (h𝒮.old p) (h𝒮.old r) =
    dS P (h𝒮.old p) (h𝒮.old q) + dS P (h𝒮.old q) (h𝒮.old r) := by
  have hs := h𝒮.stages_summable hE
  unfold dS
  rw [← (hs _ _).tsum_add (hs _ _)]
  exact tsum_congr fun j => h𝒮.stage_add (fun g hg => (hE.guards j g hg).1) hb

/-- A family outside `hat (K (i + n))` is at distance at least `n` from one in `hat (K i)`. -/
theorem dS_far {i n : ℕ} {x y : Fam 𝒮} (hx : x ∈ hat 𝒮 (K i)) (hy : y ∉ hat 𝒮 (K (i + n))) :
    (n : ℝ) ≤ dS P x y := by
  have hone : ∀ j, i ≤ j → j < i + n → 1 ≤ stage 𝒮 (P j) x y := by
    intro j hij hj
    have hyj : y ∉ hat 𝒮 (K (j + 1)) := fun h => hy (hat_mono hE (by omega) h)
    have : ∃ g ∈ P j, y ∉ U 𝒮 g.2 := by
      by_contra hcon
      push Not at hcon
      obtain ⟨M, hM⟩ := y.2.existence
      refine hyj (y.2.mono (cut_basic (L := (P j).map Prod.snd) hM ?_) (hE.box _) ?_)
      · intro C hC
        obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hC
        exact hcon g hg
      · rw [hE.next]; exact inter_subset_right
    obtain ⟨g, hg, hyg⟩ := this
    have h1 := stage_ge hg x y
    rw [h𝒮.stage_zero hE hij hx g hg, scale_eq_one h𝒮 (hE.guards j g hg).1 hyg] at h1
    simpa using h1
  have h1 : (n : ℝ) ≤ ∑ j ∈ Finset.Ico i (i + n), stage 𝒮 (P j) x y := by
    have := Finset.card_nsmul_le_sum (Finset.Ico i (i + n)) (fun j => stage 𝒮 (P j) x y) 1
      fun j hj => hone j (Finset.mem_Ico.1 hj).1 (Finset.mem_Ico.1 hj).2
    simpa using this
  exact h1.trans ((h𝒮.stages_summable hE x y).sum_le_tsum _ fun j _ => stage_nonneg _ _ _)

omit h𝒮 hE in
theorem dS_nonneg (x y : Fam 𝒮) : 0 ≤ dS P x y := tsum_nonneg fun _ => stage_nonneg _ _ _

variable {e : Guards 𝒮 → ℕ} (he : Function.Injective e)
include he

theorem continuous_total (x : Fam 𝒮) : Continuous fun y => dW e x y + dS P x y := by
  have hp : Continuous fun y : Fam 𝒮 => (x, y) := by fun_prop
  have h1 := (h𝒮.continuous_dW he).comp hp
  have h2 := (h𝒮.continuous_dS hE).comp hp
  simp only [Function.comp_def] at h1 h2
  exact h1.add h2

omit hE in
/-- A neighborhood given by one guard contains a ball. -/
theorem ball_sub {C : Cut S} {x : Fam 𝒮} (hx : x ∈ U 𝒮 C) :
    ∃ ε > 0, ∀ y, dW e x y + dS P x y < ε → y ∈ U 𝒮 C := by
  obtain ⟨D, h, hx⟩ := hx
  let g : Guards 𝒮 := ⟨(D, C), h⟩
  refine ⟨wt e g, wt_pos _, fun y hy => ?_⟩
  by_contra hn
  have h1 : rd g x = 0 := scale_eq_zero h𝒮 h hx
  have h2 : rd g y = 1 := scale_eq_one h𝒮 h hn
  have h3 := term_le_dW he g x y
  rw [h1, h2] at h3
  norm_num at h3
  linarith [dS_nonneg (P := P) x y]

theorem isMetric_total : IsMetric 𝒮 fun x y => dW e x y + dS P x y := by
  have hself : ∀ x : Fam 𝒮, dW e x x + dS P x x = 0 := fun x => by
    simp [dW, dS, stage_self]
  refine ⟨hself, ?_, ?_, ?_, ?_⟩
  · intro x y
    simp only [dW, dS, stage_comm _ x y, abs_sub_comm (rd _ x)]
  · intro x y z
    linarith [dW_triangle he x y z, h𝒮.dS_triangle hE x y z]
  · intro x y h
    by_contra hne
    obtain ⟨D, C, hp, hx, hy⟩ := h𝒮.separated hne
    obtain ⟨ε, hε, hb⟩ := h𝒮.ball_sub (P := P) he (V_subset_U hp hx)
    exact not_V_opp_of_U (hb y (lt_of_eq_of_lt h hε)) hy
  · intro O
    constructor
    · intro hO x hx
      obtain ⟨L, h1, h2⟩ := exists_basic hO hx
      suffices ∀ L : List (Cut S), (∀ C ∈ L, x ∈ U 𝒮 C) →
          ∃ ε > 0, ∀ y, dW e x y + dS P x y < ε → ∀ C ∈ L, y ∈ U 𝒮 C by
        obtain ⟨ε, hε, h⟩ := this L h1
        exact ⟨ε, hε, fun y hy => h2 y (h y hy)⟩
      intro L
      induction L with
      | nil => intro _; exact ⟨1, one_pos, by simp⟩
      | cons a L ih =>
        intro h
        obtain ⟨ε, hε, h3⟩ := ih fun C hC => h C (by simp [hC])
        obtain ⟨ε', hε', h4⟩ := h𝒮.ball_sub (P := P) he (h a (by simp))
        refine ⟨min ε ε', lt_min hε hε', fun y hy C hC => ?_⟩
        rcases List.mem_cons.1 hC with rfl | hC
        · exact h4 y (hy.trans_le (min_le_right _ _))
        · exact h3 y (hy.trans_le (min_le_left _ _)) C hC
    · intro h
      rw [isOpen_iff_mem_nhds]
      intro x hx
      obtain ⟨ε, hε, hb⟩ := h x hx
      have : {y | dW e x y + dS P x y < ε} ∈ 𝓝 x :=
        (isOpen_lt (h𝒮.continuous_total hE he x) continuous_const).mem_nhds
          (by simpa [hself] using hε)
      exact mem_of_superset this hb

theorem proper_total (x : Fam 𝒮) (ρ : ℝ) : IsCompact {y | dW e x y + dS P x y ≤ ρ} := by
  obtain ⟨i, hi⟩ := h𝒮.exists_hat_nhd hE x
  obtain ⟨n, hn⟩ := exists_nat_gt ρ
  refine (h𝒮.isCompact_hat (K (i + n))).of_isClosed_subset
    (isClosed_le (h𝒮.continuous_total hE he x) continuous_const) fun y hy => ?_
  by_contra hy'
  have h1 := h𝒮.dS_far hE (mem_of_mem_nhds hi) hy'
  have h2 : dW e x y + dS P x y ≤ ρ := hy
  linarith [dW_nonneg (e := e) x y]

end Stages

/-- Theorem 10: with countably many walls there is a metric on the space of families inducing
its topology, a sum of weighted differences of guard readings, for which closed bounded sets
are compact and distances add along old lines. -/
theorem exists_metric [Nonempty S] (hc : 𝒮.W.Countable) :
    ∃ d : Fam 𝒮 → Fam 𝒮 → ℝ, IsMetric 𝒮 d ∧
      (∀ x r, IsCompact {y | d x y ≤ r}) ∧
      (∀ p q r, Btw 𝒮 p q r →
        d (h𝒮.old p) (h𝒮.old r) = d (h𝒮.old p) (h𝒮.old q) + d (h𝒮.old q) (h𝒮.old r)) ∧
      ∃ (w : Guards 𝒮 → ℝ) (P : ℕ → List (Cut S × Cut S)), (∀ g, 0 < w g) ∧ Summable w ∧
        (∀ j, ∀ g ∈ P j, Prec 𝒮.W g.1 g.2) ∧
        ∀ x y, d x y = (∑' g : Guards 𝒮, w g * |scale 𝒮 g.1.1 g.1.2 x - scale 𝒮 g.1.1 g.1.2 y|)
          + ∑' j, stage 𝒮 (P j) x y := by
  have := countable_guards hc
  obtain ⟨e, he⟩ := exists_injective_nat (Guards 𝒮)
  obtain ⟨K, P, h1, h2, h3, h4⟩ := h𝒮.exists_exhaustion hc
  have hE : Exhaustion 𝒮 K P := ⟨h1, h2, h3, h4⟩
  refine ⟨_, h𝒮.isMetric_total hE he, h𝒮.proper_total hE he, fun p q r hb => ?_, wt e, P,
    wt_pos, wt_summable he, fun j g hg => (h2 j g hg).1, fun x y => rfl⟩
  simp only [h𝒮.dW_add he hb, h𝒮.dS_add hE hb]
  ring

variable {d : Fam 𝒮 → Fam 𝒮 → ℝ} (hd : IsMetric 𝒮 d)

/-- The metric on old points. -/
@[reducible] noncomputable def oldMetric : MetricSpace S :=
  letI := hd.metricSpace
  MetricSpace.induced h𝒮.old h𝒮.old_injective inferInstance

/-- Theorem 10, last statement: the completion of the old points by metric balls is canonically
isometric to the space of families.  Under this isometry the least radius of a ball about `p`
in the family of balls of `x` is the distance from `p` to `x` (first part of Corollary 10.3). -/
theorem completion_isometric (hprop : ∀ x r, IsCompact {y | d x y ≤ r}) :
    letI := hd.metricSpace
    letI := h𝒮.oldMetric hd
    ∃! j : MetricBalls.LocatingFamily S → Fam 𝒮,
      Isometry j ∧ Function.Surjective j ∧ ∀ p, j (MetricBalls.LocatingFamily.point p) = h𝒮.old p := by
  let _ := hd.metricSpace
  let _ := h𝒮.oldMetric hd
  have : ProperSpace (Fam 𝒮) := ⟨fun x r => by
    convert hprop x r using 1
    ext y; rw [Metric.mem_closedBall, dist_comm]; rfl⟩
  exact MetricBalls.completion_unique (MetricBalls.complete_iff_completeSpace.2 inferInstance)
    (Isometry.of_dist_eq fun p q => rfl) h𝒮.denseRange_old

include hd in
/-- Corollary 10.3, last statement: a box belongs to `x` exactly when `x` is at distance zero
from its old points. -/
theorem mem_iff_dist_zero {x : Fam 𝒮} {K : Set S} (hK : K ∈ 𝒮.Box) :
    K ∈ x.1 ↔ ∀ ε > 0, ∃ p ∈ K, d (h𝒮.old p) x < ε := by
  let _ := hd.metricSpace
  have : K ∈ x.1 ↔ x ∈ closure (h𝒮.old '' K) := by rw [h𝒮.closure_old hK]; rfl
  rw [this, Metric.mem_closure_iff]
  simp only [exists_mem_image]
  refine forall₂_congr fun ε _ => exists_congr fun p => and_congr_right fun _ => ?_
  rw [dist_comm]; rfl

/-- Every neighborhood of `x` contains all old points of some member of `x`. -/
theorem exists_member_in {x : Fam 𝒮} {O : Set (Fam 𝒮)} (hO : IsOpen O) (hx : x ∈ O) :
    ∃ K ∈ x.1, ∀ p ∈ K, h𝒮.old p ∈ O := by
  obtain ⟨L, h1, h2⟩ := exists_basic hO hx
  have : ∀ C, ∃ E, C ∈ L → Prec 𝒮.W E C ∧ x ∈ U 𝒮 E := by
    intro C
    by_cases hC : C ∈ L
    · obtain ⟨D, hD, hw⟩ := h1 C hC
      obtain ⟨E, h3, h4⟩ := h𝒮.interp D C hD
      exact ⟨E, fun _ => ⟨h4, D, h3, hw⟩⟩
    · exact ⟨C, fun h => (hC h).elim⟩
  choose E hE using this
  obtain ⟨M, hM⟩ := x.2.existence
  refine ⟨_, cut_basic (L := L.map E) hM ?_, fun p hp => h2 _ fun C hC => ?_⟩
  · intro C hC
    obtain ⟨C', hC', rfl⟩ := List.mem_map.1 hC
    exact (hE C' hC').2
  · exact (h𝒮.old_mem_U (hE C hC).1.outer_mem).2
      ((hE C hC).1.gap p (hp.2 _ (List.mem_map_of_mem hC)))

include hd in
/-- Corollary 10.3, the two formulas: the distance from `p` to `x` is the supremum over members
`K` of the infimum of `d p q`, `q ∈ K`, and the infimum of the corresponding suprema.  The
infimum and supremum over `K` are taken over nonempty bounded sets of reals. -/
theorem dist_formulas (x : Fam 𝒮) (p : S) :
    (∀ K ∈ x.1, BddBelow ((fun q => d (h𝒮.old p) (h𝒮.old q)) '' K) ∧
      BddAbove ((fun q => d (h𝒮.old p) (h𝒮.old q)) '' K)) ∧
    IsLUB ((fun K => sInf ((fun q => d (h𝒮.old p) (h𝒮.old q)) '' K)) '' x.1) (d (h𝒮.old p) x) ∧
    IsGLB ((fun K => sSup ((fun q => d (h𝒮.old p) (h𝒮.old q)) '' K)) '' x.1) (d (h𝒮.old p) x) := by
  let _ := hd.metricSpace
  change (∀ K ∈ x.1, BddBelow ((fun q => dist (h𝒮.old p) (h𝒮.old q)) '' K) ∧
      BddAbove ((fun q => dist (h𝒮.old p) (h𝒮.old q)) '' K)) ∧
    IsLUB ((fun K => sInf ((fun q => dist (h𝒮.old p) (h𝒮.old q)) '' K)) '' x.1)
      (dist (h𝒮.old p) x) ∧
    IsGLB ((fun K => sSup ((fun q => dist (h𝒮.old p) (h𝒮.old q)) '' K)) '' x.1)
      (dist (h𝒮.old p) x)
  have hbdd : ∀ K ∈ x.1, BddBelow ((fun q => dist (h𝒮.old p) (h𝒮.old q)) '' K) ∧
      BddAbove ((fun q => dist (h𝒮.old p) (h𝒮.old q)) '' K) := by
    intro K hK
    refine ⟨⟨0, by rintro _ ⟨q, _, rfl⟩; exact dist_nonneg⟩, ?_⟩
    obtain ⟨r, hr⟩ := ((h𝒮.isCompact_hat K).image (continuous_const.dist continuous_id :
      Continuous fun y : Fam 𝒮 => dist (h𝒮.old p) y)).bddAbove
    refine ⟨r, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    exact hr ⟨_, (h𝒮.old_mem_hat (x.2.boxes hK)).2 hq, rfl⟩
  -- members approach `x`
  have hnear : ∀ K ∈ x.1, ∀ ε > 0, ∃ q ∈ K, dist (h𝒮.old q) x < ε := fun K hK =>
    (h𝒮.mem_iff_dist_zero hd (x.2.boxes hK)).1 hK
  -- some member stays near `x`
  have hsmall : ∀ ε > 0, ∃ K ∈ x.1, ∀ q ∈ K, dist (h𝒮.old q) x < ε := fun ε hε =>
    h𝒮.exists_member_in Metric.isOpen_ball (Metric.mem_ball_self hε)
  have hne : ∀ K ∈ x.1, ((fun q => dist (h𝒮.old p) (h𝒮.old q)) '' K).Nonempty := fun K hK =>
    (𝒮.geometry.inhabited _ (x.2.boxes hK)).image _
  refine ⟨hbdd, ⟨?_, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨K, hK, rfl⟩
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨q, hq, h⟩ := hnear K hK ε hε
    have h1 := csInf_le (hbdd K hK).1 ⟨q, hq, rfl⟩
    have h2 := dist_triangle_right (h𝒮.old p) (h𝒮.old q) x
    simp only at h1
    linarith
  · intro b hb
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨K, hK, h⟩ := hsmall ε hε
    have h1 : dist (h𝒮.old p) x - ε ≤ sInf ((fun q => dist (h𝒮.old p) (h𝒮.old q)) '' K) := by
      refine le_csInf (hne K hK) ?_
      rintro _ ⟨q, hq, rfl⟩
      have := dist_triangle (h𝒮.old p) (h𝒮.old q) x
      linarith [h q hq]
    linarith [hb ⟨K, hK, rfl⟩]
  · rintro _ ⟨K, hK, rfl⟩
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨q, hq, h⟩ := hnear K hK ε hε
    have := dist_triangle (h𝒮.old p) (h𝒮.old q) x
    linarith [le_csSup (hbdd K hK).2 ⟨q, hq, rfl⟩]
  · intro b hb
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨K, hK, h⟩ := hsmall ε hε
    have h1 : sSup ((fun q => dist (h𝒮.old p) (h𝒮.old q)) '' K) ≤ dist (h𝒮.old p) x + ε := by
      refine csSup_le (hne K hK) ?_
      rintro _ ⟨q, hq, rfl⟩
      have := dist_triangle_right (h𝒮.old p) (h𝒮.old q) x
      linarith [h q hq]
    linarith [hb ⟨K, hK, rfl⟩]

/-- Corollary 10.3: the least radius of a ball about `p` in the ball family of `x`. -/
theorem rad_eq :
    letI := hd.metricSpace
    letI := h𝒮.oldMetric hd
    ∀ j : MetricBalls.LocatingFamily S → Fam 𝒮, Isometry j →
      (∀ p, j (MetricBalls.LocatingFamily.point p) = h𝒮.old p) →
      ∀ x p, x.rad p = d (h𝒮.old p) (j x) := by
  let _ := hd.metricSpace
  let _ := h𝒮.oldMetric hd
  intro j hj hjp x p
  have h1 := hj.dist_eq (MetricBalls.LocatingFamily.point p) x
  rw [hjp] at h1
  have h2 := MetricBalls.LocatingFamily.dist_point_eq_rad x p
  rw [← h2, dist_comm]
  exact h1.symm

end Good

end LinearStructures.Walls
