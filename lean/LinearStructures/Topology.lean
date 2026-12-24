import LinearStructures.Example
import LinearStructures.Splicing
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Neighborhoods, open sets and convergence (Sections 2 and 6.4 of `linear-structures.tex`)

Maudlin's recovery of a topology from the lines.  A set `U` is a neighborhood of `p ∈ U` if every
line with endpoint `p` has a segment with endpoint `p` inside `U`, and it is open if it is a
neighborhood of each of its points.

* `lineTopology`: the open sets of a line system form a topology.
* `isLineOpen_iff_isOpen`: for a dense order with its convex subsets this is the order topology.
* `IsNbhd.mem_of_link`: a neighborhood of a point contains every point adjacent to it, so in a
  discrete space an open set is closed under adjacency.
* `PointExt.converges` and `uniquelyPointExtendible`: a line converges to the point of any of its
  point extensions, so unique convergence implies unique point extendibility.
-/

namespace LinearStructures

open Set Topology

variable {S : Type*} {Λ : Set (Set S)} {l : Set S}

theorem OrdLine.isEnd_iff [LinearOrder S] (h : OrdLine Λ l) {p : S} :
    IsEnd Λ l p ↔ p ∈ l ∧ ((∀ q ∈ l, p ≤ q) ∨ ∀ q ∈ l, q ≤ p) := by
  refine and_congr_right fun hp => ⟨fun hE => ?_, fun hE a ha b hb hab hm => ?_⟩
  · by_contra hc
    push Not at hc
    obtain ⟨⟨a, ha, hap⟩, b, hb, hpb⟩ := hc
    have hm : p ∈ between Λ l a b := by
      rw [h.between_eq ha hb (hap.trans hpb)]
      exact ⟨⟨hap.le, hpb.le⟩, hp⟩
    rcases hE a ha b hb (hap.trans hpb).ne hm with e | e
    · exact hap.ne' e
    · exact hpb.ne e
  · wlog hlt : a < b generalizing a b
    · rw [between_comm] at hm
      exact (this b hb a ha hab.symm hm (lt_of_le_of_ne (not_lt.1 hlt) hab.symm)).symm
    rw [h.between_eq ha hb hlt] at hm
    rcases hE with hE | hE
    · exact Or.inl (le_antisymm (hE a ha) hm.1.1)
    · exact Or.inr (le_antisymm hm.1.2 (hE b hb))

/-- A line with endpoint `p` has an order in which `p` is the largest point. -/
theorem IsLineSystem.exists_ord_max (hΛ : IsLineSystem Λ) (hl : l ∈ Λ) {p : S}
    (hp : IsEnd Λ l p) : ∃ o : LinearOrder S, @OrdLine S o Λ l ∧ ∀ q ∈ l, o.le q p :=
  (hp.exists_ord hΛ hl).1

/-- `U` is a neighborhood of `p`. -/
def IsNbhd (Λ : Set (Set S)) (U : Set S) (p : S) : Prop :=
  p ∈ U ∧ ∀ l ∈ Λ, IsEnd Λ l p → ∃ m ∈ Λ, m ⊆ l ∧ IsEnd Λ m p ∧ m ⊆ U

/-- `U` is open. -/
def IsLineOpen (Λ : Set (Set S)) (U : Set S) : Prop := ∀ p ∈ U, IsNbhd Λ U p

theorem isNbhd_univ (p : S) : IsNbhd Λ univ p :=
  ⟨trivial, fun l hl hp => ⟨l, hl, subset_rfl, hp, subset_univ l⟩⟩

theorem IsNbhd.mono {U V : Set S} {p : S} (h : IsNbhd Λ U p) (hUV : U ⊆ V) : IsNbhd Λ V p :=
  ⟨hUV h.1, fun l hl hp => by
    obtain ⟨m, hm, hml, hmp, hmU⟩ := h.2 l hl hp
    exact ⟨m, hm, hml, hmp, hmU.trans hUV⟩⟩

/-- Two segments of a line that share an endpoint of the line are nested. -/
theorem IsLineSystem.nested (hΛ : IsLineSystem Λ) (hl : l ∈ Λ) {p : S} (hp : IsEnd Λ l p)
    {m n : Set S} (hm : m ∈ Λ) (hml : m ⊆ l) (hpm : p ∈ m) (hn : n ∈ Λ) (hnl : n ⊆ l)
    (hpn : p ∈ n) : m ⊆ n ∨ n ⊆ m := by
  obtain ⟨o, ho, hmax⟩ := hΛ.exists_ord_max hl hp
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2⟩ := hc
  obtain ⟨a, ham, han⟩ := not_subset.1 h1
  obtain ⟨b, hbn, hbm⟩ := not_subset.1 h2
  rcases le_total a b with hab | hab
  · exact hbm (ho.convex hΛ hm hml a ham p hpm b (hnl hbn) hab (hmax b (hnl hbn)))
  · exact han (ho.convex hΛ hn hnl b hbn p hpn a (hml ham) hab (hmax a (hml ham)))

theorem IsLineSystem.isNbhd_inter (hΛ : IsLineSystem Λ) {U V : Set S} {p : S}
    (hU : IsNbhd Λ U p) (hV : IsNbhd Λ V p) : IsNbhd Λ (U ∩ V) p := by
  refine ⟨⟨hU.1, hV.1⟩, fun l hl hp => ?_⟩
  obtain ⟨m, hm, hml, hmp, hmU⟩ := hU.2 l hl hp
  obtain ⟨n, hn, hnl, hnp, hnV⟩ := hV.2 l hl hp
  rcases hΛ.nested hl hp hm hml hmp.1 hn hnl hnp.1 with h | h
  · exact ⟨m, hm, hml, hmp, subset_inter hmU (h.trans hnV)⟩
  · exact ⟨n, hn, hnl, hnp, subset_inter (h.trans hmU) hnV⟩

/-- The open sets of a line system form a topology. -/
@[reducible] def lineTopology (Λ : Set (Set S)) (hΛ : IsLineSystem Λ) : TopologicalSpace S where
  IsOpen := IsLineOpen Λ
  isOpen_univ := fun p _ => isNbhd_univ p
  isOpen_inter := fun _ _ hU hV p hp => hΛ.isNbhd_inter (hU p hp.1) (hV p hp.2)
  isOpen_sUnion := fun _ h p ⟨U, hU, hpU⟩ => (h U hU p hpU).mono (subset_sUnion_of_mem hU)

/-! ### Dense orders -/

section Order

variable {Q : Type*} [LinearOrder Q]

theorem isEnd_Icc {a b p : Q} (hab : a < b) (hp : p = a ∨ p = b) :
    IsEnd (convexLines Q) (Icc a b) p := by
  have hl : Icc a b ∈ convexLines Q :=
    ⟨⟨a, ⟨le_rfl, hab.le⟩, b, ⟨hab.le, le_rfl⟩, hab.ne⟩, ordConnected_Icc⟩
  rw [(ordLine_convexLines hl).isEnd_iff]
  rcases hp with rfl | rfl
  · exact ⟨⟨le_rfl, hab.le⟩, Or.inl fun q hq => hq.1⟩
  · exact ⟨⟨hab.le, le_rfl⟩, Or.inr fun q hq => hq.2⟩

variable [TopologicalSpace Q] [OrderTopology Q]

theorem mem_nhds_of_isNbhd {U : Set Q} {p : Q} (h : IsNbhd (convexLines Q) U p) : U ∈ 𝓝 p := by
  have hmem : ∀ a b, a < b → Icc a b ∈ convexLines Q := fun a b hab =>
    ⟨⟨a, ⟨le_rfl, hab.le⟩, b, ⟨hab.le, le_rfl⟩, hab.ne⟩, ordConnected_Icc⟩
  rw [← nhdsLE_sup_nhdsGE, Filter.mem_sup]
  constructor
  · by_cases ht : ∃ q, q < p
    · obtain ⟨q, hq⟩ := ht
      obtain ⟨m, hm, hml, hmp, hmU⟩ := h.2 _ (hmem q p hq) (isEnd_Icc hq (Or.inr rfl))
      obtain ⟨r, hr, hrp⟩ := hm.1.exists_ne p
      exact Filter.mem_of_superset (Icc_mem_nhdsLE (lt_of_le_of_ne (hml hr).2 hrp))
        ((hm.2.out hr hmp.1).trans hmU)
    · push Not at ht
      have : Iic p = {p} := by ext q; exact ⟨fun hq => le_antisymm hq (ht q), fun hq => le_of_eq hq⟩
      rw [this, nhdsWithin_singleton]
      exact h.1
  · by_cases ht : ∃ q, p < q
    · obtain ⟨q, hq⟩ := ht
      obtain ⟨m, hm, hml, hmp, hmU⟩ := h.2 _ (hmem p q hq) (isEnd_Icc hq (Or.inl rfl))
      obtain ⟨r, hr, hrp⟩ := hm.1.exists_ne p
      exact Filter.mem_of_superset (Icc_mem_nhdsGE (lt_of_le_of_ne (hml hr).1 hrp.symm))
        ((hm.2.out hmp.1 hr).trans hmU)
    · push Not at ht
      have : Ici p = {p} := by ext q; exact ⟨fun hq => le_antisymm (ht q) hq, fun hq => ge_of_eq hq⟩
      rw [this, nhdsWithin_singleton]
      exact h.1

theorem isNbhd_of_mem_nhds [DenselyOrdered Q] {U : Set Q} {p : Q} (h : U ∈ 𝓝 p) :
    IsNbhd (convexLines Q) U p := by
  refine ⟨mem_of_mem_nhds h, fun l hl hp => ?_⟩
  obtain ⟨hpl, hE⟩ := (ordLine_convexLines hl).isEnd_iff.1 hp
  obtain ⟨q, hq, hqp⟩ := hl.1.exists_ne p
  have hmem : ∀ a b, a < b → Icc a b ∈ convexLines Q := fun a b hab =>
    ⟨⟨a, ⟨le_rfl, hab.le⟩, b, ⟨hab.le, le_rfl⟩, hab.ne⟩, ordConnected_Icc⟩
  rcases hE with hE | hE
  · have hpq : p < q := lt_of_le_of_ne (hE q hq) hqp.symm
    obtain ⟨u, hu, hsub⟩ := (mem_nhdsGE_iff_exists_Ico_subset' hpq).1 (mem_nhdsWithin_of_mem_nhds h)
    obtain ⟨v, hv1, hv2⟩ := exists_between (lt_min (mem_Ioi.1 hu) hpq)
    exact ⟨Icc p v, hmem p v hv1, (Icc_subset_Icc_right (hv2.le.trans (min_le_right _ _))).trans
      (hl.2.out hpl hq), isEnd_Icc hv1 (Or.inl rfl),
      (Icc_subset_Ico_right (hv2.trans_le (min_le_left _ _))).trans hsub⟩
  · have hpq : q < p := lt_of_le_of_ne (hE q hq) hqp
    obtain ⟨u, hu, hsub⟩ := (mem_nhdsLE_iff_exists_Ioc_subset' hpq).1 (mem_nhdsWithin_of_mem_nhds h)
    obtain ⟨v, hv1, hv2⟩ := exists_between (max_lt (mem_Iio.1 hu) hpq)
    exact ⟨Icc v p, hmem v p hv2, (Icc_subset_Icc_left ((le_max_right _ _).trans hv1.le)).trans
      (hl.2.out hq hpl), isEnd_Icc hv2 (Or.inr rfl),
      (Icc_subset_Ioc_left ((le_max_left _ _).trans_lt hv1)).trans hsub⟩

/-- On a dense line the topology recovered from the segments is the order topology. -/
theorem isLineOpen_iff_isOpen [DenselyOrdered Q] {U : Set Q} :
    IsLineOpen (convexLines Q) U ↔ IsOpen U := by
  rw [isOpen_iff_mem_nhds]
  exact ⟨fun h p hp => mem_nhds_of_isNbhd (h p hp), fun h p hp => isNbhd_of_mem_nhds (h p hp)⟩

end Order

/-! ### Links -/

theorem subset_pair_nontrivial {m : Set S} {p q : S} (h : m ⊆ {p, q}) (hm : m.Nontrivial) :
    p ∈ m ∧ q ∈ m := by
  obtain ⟨a, ha, b, hb, hab⟩ := hm
  have h1 := h ha
  have h2 := h hb
  simp only [mem_insert_iff, mem_singleton_iff] at h1 h2
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · exact absurd rfl hab
  · exact ⟨ha, hb⟩
  · exact ⟨hb, ha⟩
  · exact absurd rfl hab

/-- Every neighborhood of a point contains the points adjacent to it. -/
theorem IsNbhd.mem_of_link (hΛ : IsLineSystem Λ) {U : Set S} {p q : S} (h : IsNbhd Λ U p)
    (hl : ({p, q} : Set S) ∈ Λ) : q ∈ U := by
  have hE : IsEnd Λ {p, q} p := by
    refine ⟨mem_insert _ _, fun a ha b hb hab _ => ?_⟩
    simp only [mem_insert_iff, mem_singleton_iff] at ha hb
    grind
  obtain ⟨m, hm, hml, -, hmU⟩ := h.2 _ hl hE
  exact hmU (subset_pair_nontrivial hml (hΛ.two m hm)).2

/-- An open set is closed under adjacency. -/
theorem IsLineOpen.mem_of_links (hΛ : IsLineSystem Λ) {U : Set S} (hU : IsLineOpen Λ U) {p q : S}
    (hp : p ∈ U) (h : Relation.ReflTransGen (fun a b => ({a, b} : Set S) ∈ Λ) p q) : q ∈ U := by
  induction h with
  | refl => exact hp
  | tail _ hab ih => exact (hU _ ih).mem_of_link hΛ hab

/-! ### Convergence and point extensions -/

/-- The points of the line `σ` from `b` on, in the direction from `a` to `b`. -/
def ray (Λ : Set (Set S)) (σ : Set S) (a b : S) : Set S := {c ∈ σ | c ≠ a ∧ b ∈ between Λ σ a c}

/-- `σ` converges to `p` in the direction from `a` to `b`: every neighborhood of `p` contains all
points of `σ` beyond some point. -/
def ConvergesTo (Λ : Set (Set S)) (σ : Set S) (a b p : S) : Prop :=
  ∀ U, IsNbhd Λ U p → ∃ d ∈ ray Λ σ a b, ray Λ σ a d ⊆ U

/-- `σ` with the point `p` added is a line, and `p` is its endpoint in the direction from `a`
to `b`. -/
structure PointExt (Λ : Set (Set S)) (σ : Set S) (a b p : S) : Prop where
  line : insert p σ ∈ Λ
  notMem : p ∉ σ
  isEnd : IsEnd Λ (insert p σ) p
  dir : b ∈ between Λ (insert p σ) a p

/-- A line converges to the point of each of its point extensions. -/
theorem PointExt.converges (hΛ : IsLineSystem Λ) {σ : Set S} (_hσ : σ ∈ Λ) {a b p : S}
    (ha : a ∈ σ) (hb : b ∈ σ) (hab : a ≠ b) (h : PointExt Λ σ a b p) : ConvergesTo Λ σ a b p := by
  obtain ⟨o, ho, hmax⟩ := hΛ.exists_ord_max h.line h.isEnd
  have hσl : σ ⊆ insert p σ := subset_insert _ _
  have hoσ : OrdLine Λ σ := by
    intro m hm hm2
    rw [ho m (hm.trans hσl) hm2]
    refine ⟨fun H x hx y hy c hc => H x hx y hy c (hσl hc), fun H x hx y hy c hc hxc hcy => ?_⟩
    rcases hc with rfl | hc
    · exact absurd (hm (le_antisymm hcy (hmax y (hσl (hm hy))) ▸ hy)) h.notMem
    · exact H x hx y hy c hc hxc hcy
  have hlt : ∀ q ∈ σ, q < p := fun q hq =>
    lt_of_le_of_ne (hmax q (hσl hq)) fun e => h.notMem (e ▸ hq)
  have hdir := h.dir
  rw [ho.between_eq (hσl ha) (mem_insert _ _) (hlt a ha)] at hdir
  have hab' : a < b := lt_of_le_of_ne hdir.1.1 hab
  have hray : ∀ d ∈ σ, a < d → ∀ c, c ∈ ray Λ σ a d ↔ c ∈ σ ∧ d ≤ c := by
    intro d hd had c
    refine and_congr_right fun hc => ⟨fun ⟨hca, hm⟩ => ?_, fun hdc => ?_⟩
    · rcases lt_or_gt_of_ne hca with hlt' | hlt'
      · rw [between_comm, hoσ.between_eq hc ha hlt'] at hm
        exact absurd hm.1.2 (not_le.2 had)
      · rw [hoσ.between_eq ha hc hlt'] at hm
        exact hm.1.2
    · have hac := had.trans_le hdc
      rw [hoσ.between_eq ha hc hac]
      exact ⟨hac.ne', ⟨had.le, hdc⟩, hd⟩
  intro U hU
  obtain ⟨m, hm, hml, hmp, hmU⟩ := hU.2 _ h.line h.isEnd
  obtain ⟨d, hdm, hdp⟩ := (hΛ.two m hm).exists_ne p
  have hd : d ∈ σ := (hml hdm).resolve_left hdp
  have key : ∀ c ∈ σ, d ≤ c → c ∈ U := fun c hc hdc =>
    hmU (ho.convex hΛ hm hml d hdm p hmp.1 c (hσl hc) hdc (hlt c hc).le)
  rcases le_total b d with hbd | hbd
  · refine ⟨d, (hray b hb hab' d).2 ⟨hd, hbd⟩, fun c hc => ?_⟩
    exact key c hc.1 ((hray d hd (hab'.trans_le hbd) c).1 hc).2
  · refine ⟨b, (hray b hb hab' b).2 ⟨hb, le_rfl⟩, fun c hc => ?_⟩
    exact key c hc.1 (hbd.trans ((hray b hb hab' c).1 hc).2)

/-- No line converges to two points at one end. -/
def UniquelyConvergent (Λ : Set (Set S)) : Prop :=
  ∀ σ ∈ Λ, ∀ a ∈ σ, ∀ b ∈ σ, a ≠ b → ∀ p q, ConvergesTo Λ σ a b p → ConvergesTo Λ σ a b q → p = q

/-- No line has two point extensions at one end. -/
def UniquelyPointExtendible (Λ : Set (Set S)) : Prop :=
  ∀ σ ∈ Λ, ∀ a ∈ σ, ∀ b ∈ σ, a ≠ b → ∀ p q, PointExt Λ σ a b p → PointExt Λ σ a b q → p = q

/-- Unique convergence implies unique point extendibility. -/
theorem uniquelyPointExtendible (hΛ : IsLineSystem Λ) (h : UniquelyConvergent Λ) :
    UniquelyPointExtendible Λ := fun σ hσ a ha b hb hab p q hp hq =>
  h σ hσ a ha b hb hab p q (hp.converges hΛ hσ ha hb hab) (hq.converges hΛ hσ ha hb hab)

end LinearStructures
