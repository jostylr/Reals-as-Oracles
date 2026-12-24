import LinearStructures.Example
import LinearStructures.OneLine

/-!
# Convex sets, hulls and hull relations (Section 6 of `linear-structures.tex`)

Lemma 6.1, Proposition 6.2 and part (a) of Theorem 2.
-/

namespace LinearStructures

open Set

variable {S : Type*} {Λ : Set (Set S)}

/-- `r` is a closed line with the endpoints `a` and `b`. -/
def Joins (Λ : Set (Set S)) (r : Set S) (a b : S) : Prop :=
  r ∈ Λ ∧ a ∈ r ∧ b ∈ r ∧ a ≠ b ∧ r = between Λ r a b

/-- A set is convex when it contains every closed line whose endpoints it contains. -/
def HConvex (Λ : Set (Set S)) (C : Set S) : Prop :=
  ∀ r a b, Joins Λ r a b → a ∈ C → b ∈ C → r ⊆ C

/-- The smallest convex set containing `A`. -/
def hull (Λ : Set (Set S)) (A : Set S) : Set S := ⋂₀ {C | HConvex Λ C ∧ A ⊆ C}

/-- A hull: the hull of a finite nonempty set. -/
def IsHull (Λ : Set (Set S)) (H : Set S) : Prop := ∃ A : Set S, A.Finite ∧ A.Nonempty ∧ H = hull Λ A

/-- Two points are the endpoints of at most one closed line. -/
def Straight (Λ : Set (Set S)) : Prop := ∀ r r' a b, Joins Λ r a b → Joins Λ r' a b → r = r'

theorem subset_hull (A : Set S) : A ⊆ hull Λ A := subset_sInter fun _ h => h.2

theorem hull_min {A C : Set S} (hC : HConvex Λ C) (h : A ⊆ C) : hull Λ A ⊆ C := sInter_subset_of_mem ⟨hC, h⟩

theorem hconvex_hull (A : Set S) : HConvex Λ (hull Λ A) := fun r a b hr ha hb _ hc C hC =>
  hC.1 r a b hr (ha C hC) (hb C hC) hc

theorem hconvex_univ : HConvex Λ (univ : Set S) := fun _ _ _ _ _ _ => subset_univ _

theorem hconvex_singleton (p : S) : HConvex Λ {p} := fun _ _ _ hr ha hb =>
  (hr.2.2.2.1 (ha.trans hb.symm)).elim

/-- An intersection of convex sets is convex. -/
theorem hconvex_sInter {F : Set (Set S)} (h : ∀ C ∈ F, HConvex Λ C) : HConvex Λ (⋂₀ F) :=
  fun r a b hr ha hb _ hc C hC => h C hC r a b hr (ha C hC) (hb C hC) hc

theorem hull_singleton (p : S) : hull Λ {p} = {p} :=
  (hull_min (hconvex_singleton p) Subset.rfl).antisymm (subset_hull _)

theorem isHull_singleton (p : S) : IsHull Λ {p} :=
  ⟨{p}, finite_singleton p, singleton_nonempty p, (hull_singleton p).symm⟩

theorem IsHull.nonempty {H : Set S} (h : IsHull Λ H) : H.Nonempty := by
  obtain ⟨A, _, h1, rfl⟩ := h; exact h1.mono (subset_hull A)

theorem IsLineSystem.joins_between (hΛ : IsLineSystem Λ) {l : Set S} (hl : l ∈ Λ) {a b : S}
    (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) : Joins Λ (between Λ l a b) a b := by
  have h1 : a ∈ between Λ l a b := left_mem_between ha
  have h2 : b ∈ between Λ l a b := right_mem_between hb
  have h := (hΛ.closedLine_of_ivl hl (Or.inr ⟨a, ha, b, hb, hab, rfl⟩) ⟨a, h1, b, h2, hab⟩).1
  exact ⟨h, h1, h2, hab, (hΛ.between_sub hl h between_subset h1 h2 hab).symm⟩

/-- Lemma 6.1: in a straight system a closed line is convex, and it is the hull of its ends. -/
theorem IsLineSystem.closed_convex (hΛ : IsLineSystem Λ) (hs : Straight Λ) {r : Set S} {a b : S}
    (hr : Joins Λ r a b) : HConvex Λ r ∧ r = hull Λ {a, b} := by
  have h : HConvex Λ r := fun t c d ht hc hd => by
    rw [hs _ _ _ _ ht (hΛ.joins_between hr.1 hc hd ht.2.2.2.1)]; exact between_subset
  refine ⟨h, Subset.antisymm ?_ (hull_min h (pair_subset hr.2.1 hr.2.2.1))⟩
  exact hconvex_hull _ r a b hr (subset_hull _ (by simp)) (subset_hull _ (by simp))

/-- Lemma 6.1: the interval between two common points of two lines is the same in both. -/
theorem IsLineSystem.between_eq_of_straight (hΛ : IsLineSystem Λ) (hs : Straight Λ) {l m : Set S}
    (hl : l ∈ Λ) (hm : m ∈ Λ) {p q : S} (hp : p ∈ l) (hq : q ∈ l) (hp' : p ∈ m) (hq' : q ∈ m)
    (hpq : p ≠ q) : between Λ l p q = between Λ m p q :=
  hs _ _ _ _ (hΛ.joins_between hl hp hq hpq) (hΛ.joins_between hm hp' hq' hpq)

/-- Every finite part has a common point. -/
def Centered (F : Set (Set S)) : Prop := ∀ G ⊆ F, G.Finite → (⋂₀ G).Nonempty

/-- A hull relation: a maximal centered set of hulls. -/
def HullRel (Λ : Set (Set S)) (x : Set (Set S)) : Prop :=
  Maximal (fun F => (∀ H ∈ F, IsHull Λ H) ∧ Centered F) x

/-- The hulls containing `p`. -/
def hpt (Λ : Set (Set S)) (p : S) : Set (Set S) := {H | IsHull Λ H ∧ p ∈ H}

/-- Proposition 6.2 (a). -/
theorem HullRel.mem_iff {x : Set (Set S)} (hx : HullRel Λ x) {H : Set S} (hH : IsHull Λ H) :
    H ∈ x ↔ ∀ G ⊆ x, G.Finite → (H ∩ ⋂₀ G).Nonempty := by
  constructor
  · intro h G hG hf
    simpa using hx.prop.2 (insert H G) (insert_subset h hG) (hf.insert H)
  · intro h
    refine hx.le_of_ge ⟨?_, ?_⟩ (subset_insert H x) (mem_insert H x)
    · rintro K (rfl | hK)
      exacts [hH, hx.prop.1 K hK]
    · intro G hG hf
      refine (h (G \ {H}) (fun K hK => (hG hK.1).resolve_left hK.2) hf.sdiff).mono ?_
      rintro p ⟨hp, hp'⟩ K hK
      by_cases e : K = H
      · exact e ▸ hp
      · exact hp' K ⟨hK, e⟩

/-- Proposition 6.2 (a), second statement. -/
theorem HullRel.superset {x : Set (Set S)} (hx : HullRel Λ x) {H K : Set S} (hH : H ∈ x)
    (hK : IsHull Λ K) (h : H ⊆ K) : K ∈ x :=
  (hx.mem_iff hK).2 fun G hG hf =>
    (((hx.mem_iff (hx.prop.1 H hH)).1 hH) G hG hf).mono (inter_subset_inter_left _ h)

theorem hpt_centered (p : S) : (∀ H ∈ hpt Λ p, IsHull Λ H) ∧ Centered (hpt Λ p) :=
  ⟨fun _ h => h.1, fun _ hG _ => ⟨p, fun _ hK => (hG hK).2⟩⟩

/-- Proposition 6.2 (b): a point gives a hull relation. -/
theorem hpt_hullRel (p : S) : HullRel Λ (hpt Λ p) := by
  refine ⟨hpt_centered p, fun F hF h H hH => ⟨hF.1 H hH, ?_⟩⟩
  obtain ⟨q, hq⟩ := hF.2 {H, {p}} (pair_subset hH (h ⟨isHull_singleton p, rfl⟩)) (by simp)
  have h1 : q = p := hq {p} (by simp)
  exact h1 ▸ hq H (by simp)

/-- Proposition 6.2 (b): the hull relation of `p` is the one with the member `{p}`. -/
theorem HullRel.eq_hpt_iff {x : Set (Set S)} (hx : HullRel Λ x) (p : S) :
    x = hpt Λ p ↔ {p} ∈ x := by
  constructor
  · rintro rfl; exact ⟨isHull_singleton p, rfl⟩
  · intro h
    refine Subset.antisymm (fun H hH => ⟨hx.prop.1 H hH, ?_⟩) fun H hH =>
      hx.superset h hH.1 (singleton_subset_iff.2 hH.2)
    obtain ⟨q, hq⟩ := hx.prop.2 {H, {p}} (pair_subset hH h) (by simp)
    have h1 : q = p := hq {p} (by simp)
    exact h1 ▸ hq H (by simp)

/-- Proposition 6.2 (b): distinct points give distinct hull relations. -/
theorem hpt_injective : Function.Injective (hpt Λ) := fun p q h =>
  (show p = q from (h ▸ (⟨isHull_singleton p, rfl⟩ : {p} ∈ hpt Λ p) : {p} ∈ hpt Λ q).2.symm)

/-- Proposition 6.2 (c): at most one point lies in every member. -/
theorem HullRel.unique_point {x : Set (Set S)} (hx : HullRel Λ x) {u v : S} (hu : ∀ H ∈ x, u ∈ H)
    (hv : ∀ H ∈ x, v ∈ H) : u = v := by
  have h : {u} ∈ x := (hx.mem_iff (isHull_singleton u)).2 fun G hG _ =>
    ⟨u, rfl, fun K hK => hu K (hG hK)⟩
  exact (hv _ h).symm

/-- Proposition 6.2 (d): every centered set of hulls lies in a hull relation. -/
theorem exists_hullRel {F : Set (Set S)} (hF : ∀ H ∈ F, IsHull Λ H) (hc : Centered F) :
    ∃ x, F ⊆ x ∧ HullRel Λ x := by
  obtain ⟨x, h1, h2⟩ := zorn_subset_nonempty {F | (∀ H ∈ F, IsHull Λ H) ∧ Centered F} (by
    intro c hc hch hne
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs => subset_sUnion_of_mem hs⟩
    · rintro H ⟨s, hs, hH⟩; exact (hc hs).1 H hH
    · intro G hG hf
      obtain ⟨s, hs, h⟩ := hch.directedOn.exists_mem_subset_of_finite_of_subset_sUnion hne hf hG
      exact (hc hs).2 G h hf) F ⟨hF, hc⟩
  exact ⟨x, h1, h2⟩

/-! ### One line (Theorem 2 (a)) -/

variable {Q : Type*} [LinearOrder Q]

theorem joins_line_iff {r : Set Q} {a b : Q} (h : a < b) :
    Joins (convexLines Q) r a b ↔ r = Icc a b := by
  constructor
  · rintro ⟨h1, h2, h3, -, h5⟩
    rw [h5, (ordLine_convexLines h1).between_eq h2 h3 h]
    exact inter_eq_left.2 (h1.2.out h2 h3)
  · rintro rfl
    have h1 : Icc a b ∈ convexLines Q :=
      ⟨⟨a, left_mem_Icc.2 h.le, b, right_mem_Icc.2 h.le, h.ne⟩, ordConnected_Icc⟩
    refine ⟨h1, left_mem_Icc.2 h.le, right_mem_Icc.2 h.le, h.ne, ?_⟩
    rw [(ordLine_convexLines h1).between_eq (left_mem_Icc.2 h.le) (right_mem_Icc.2 h.le) h,
      inter_self]

theorem Joins.symm {r : Set S} {a b : S} (h : Joins Λ r a b) : Joins Λ r b a :=
  ⟨h.1, h.2.2.1, h.2.1, h.2.2.2.1.symm, by rw [between_comm]; exact h.2.2.2.2⟩

theorem straight_line : Straight (convexLines Q) := by
  intro r r' a b h h'
  rcases lt_or_gt_of_ne h.2.2.2.1 with hab | hab
  · rw [(joins_line_iff hab).1 h, (joins_line_iff hab).1 h']
  · rw [(joins_line_iff hab).1 h.symm, (joins_line_iff hab).1 h'.symm]

/-- On a line the convex sets are the order-convex ones. -/
theorem hconvex_line_iff {C : Set Q} : HConvex (convexLines Q) C ↔ C.OrdConnected := by
  constructor
  · refine fun h => ⟨fun a ha b hb => ?_⟩
    rcases lt_trichotomy a b with hab | rfl | hab
    · exact h _ a b ((joins_line_iff hab).2 rfl) ha hb
    · rw [Icc_self]; exact singleton_subset_iff.2 ha
    · rw [Icc_eq_empty hab.not_ge]; exact empty_subset _
  · intro h r a b hr ha hb
    rcases lt_or_gt_of_ne hr.2.2.2.1 with hab | hab
    · rw [(joins_line_iff hab).1 hr]; exact h.out ha hb
    · rw [(joins_line_iff hab).1 hr.symm]; exact h.out hb ha

/-- On a line the hulls are the intervals. -/
theorem isHull_line_iff {H : Set Q} : IsHull (convexLines Q) H ↔ IsIvl H := by
  constructor
  · rintro ⟨A, hf, hne, rfl⟩
    obtain ⟨a, ha, h1⟩ := hf.exists_minimal hne
    obtain ⟨b, hb, h2⟩ := hf.exists_maximal hne
    have h1' : ∀ c ∈ A, a ≤ c := fun c hc => (le_total a c).elim id fun h => h1 hc h
    have h2' : ∀ c ∈ A, c ≤ b := fun c hc => (le_total c b).elim id fun h => h2 hc h
    refine ⟨a, b, h1' b hb, Subset.antisymm (hull_min (hconvex_line_iff.2 ordConnected_Icc)
      fun c hc => ⟨h1' c hc, h2' c hc⟩) ?_⟩
    exact (hconvex_line_iff.1 (hconvex_hull A)).out (subset_hull A ha) (subset_hull A hb)
  · rintro ⟨a, b, h, rfl⟩
    refine ⟨{a, b}, by simp, by simp, Subset.antisymm ?_ ?_⟩
    · exact (hconvex_line_iff.1 (hconvex_hull _)).out (subset_hull _ (by simp))
        (subset_hull _ (by simp))
    · exact hull_min (hconvex_line_iff.2 ordConnected_Icc)
        (pair_subset (left_mem_Icc.2 h) (right_mem_Icc.2 h))

/-- Finitely many pairwise intersecting intervals have an interval in common. -/
theorem ivl_inter_finite {G : Set (Set Q)} (hf : G.Finite) (hne : G.Nonempty)
    (h : ∀ I ∈ G, IsIvl I) (h2 : ∀ I ∈ G, ∀ J ∈ G, (I ∩ J).Nonempty) : IsIvl (⋂₀ G) := by
  suffices H : ∀ G : Set (Set Q), G.Finite → G.Nonempty → (∀ I ∈ G, IsIvl I) →
      (∀ I ∈ G, ∀ J ∈ G, (I ∩ J).Nonempty) → IsIvl (⋂₀ G) ∧
        ∀ K, IsIvl K → (∀ I ∈ G, (K ∩ I).Nonempty) → (K ∩ ⋂₀ G).Nonempty from
    (H G hf hne h h2).1
  intro G hf
  induction G, hf using Set.Finite.induction_on with
  | empty => intro h; exact (not_nonempty_empty h).elim
  | @insert I G _ _ ih =>
    intro _ h h2
    rcases G.eq_empty_or_nonempty with rfl | hG
    · simp only [insert_empty_eq, sInter_singleton]
      exact ⟨h I (by simp), fun K _ h => h I (by simp)⟩
    · obtain ⟨h3, h4⟩ := ih hG (fun J hJ => h J (mem_insert_of_mem _ hJ))
        fun J hJ K hK => h2 J (mem_insert_of_mem _ hJ) K (mem_insert_of_mem _ hK)
      have hI := h I (mem_insert _ _)
      have h5 := h4 I hI fun J hJ => h2 I (mem_insert _ _) J (mem_insert_of_mem _ hJ)
      rw [sInter_insert]
      refine ⟨hI.inter h3 h5, fun K hK hKG => ?_⟩
      obtain ⟨p, ⟨hp, hp1⟩, hp2⟩ := helly_three hK hI h3 (hKG I (mem_insert _ _)) h5
        (h4 K hK fun J hJ => hKG J (mem_insert_of_mem _ hJ))
      exact ⟨p, hp, hp1, hp2⟩

/-- Theorem 2 (a): on one line, discrete or dense, the hull relations are the relations. -/
theorem hullRel_line_iff [Nonempty Q] {x : Set (Set Q)} : HullRel (convexLines Q) x ↔ IsRel x := by
  have hc : ∀ F : Set (Set Q), (∀ I ∈ F, IsIvl I) →
      (Centered F ↔ ∀ I ∈ F, ∀ J ∈ F, (I ∩ J).Nonempty) := by
    intro F hF
    constructor
    · intro h I hI J hJ
      simpa using h {I, J} (pair_subset hI hJ) (by simp)
    · intro h G hG hf
      rcases G.eq_empty_or_nonempty with rfl | hne
      · simp
      · exact (ivl_inter_finite hf hne (fun I hI => hF I (hG hI))
          fun I hI J hJ => h I (hG hI) J (hG hJ)).nonempty
  constructor
  · intro hx
    have hi : ∀ I ∈ x, IsIvl I := fun I hI => isHull_line_iff.1 (hx.prop.1 I hI)
    have hm := (hc x hi).1 hx.prop.2
    have hcl : Closed x := by
      intro I hI h
      have hi' : ∀ J ∈ insert I x, IsIvl J := by
        rintro J (rfl | hJ)
        exacts [hI, hi J hJ]
      refine hx.le_of_ge ⟨fun J hJ => isHull_line_iff.2 (hi' J hJ), (hc _ hi').2 ?_⟩
        (subset_insert I x) (mem_insert I x)
      rintro J (rfl | hJ) K (rfl | hK)
      · simpa using hI.nonempty
      · exact h K hK
      · rw [inter_comm]; exact h J hJ
      · exact hm J hJ K hK
    refine ⟨⟨?_, hi, fun I hI J hJ h => hcl J hJ fun K hK => (hm I hI K hK).mono
      (inter_subset_inter_left _ h), fun I hI J hJ => hcl _ ((hi I hI).inter (hi J hJ)
        (hm I hI J hJ)) fun K hK => helly_three (hi I hI) (hi J hJ) (hi K hK) (hm I hI J hJ)
          (hm J hJ K hK) (hm I hI K hK)⟩, hcl⟩
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    subst hne
    obtain ⟨p⟩ := ‹Nonempty Q›
    exact hcl _ (isIvl_singleton p) (by simp)
  · intro hx
    refine ⟨⟨fun I hI => isHull_line_iff.2 (hx.1.isIvl I hI),
      (hc x hx.1.isIvl).2 fun I hI J hJ => hx.1.meet hI hJ⟩, fun F hF h I hI => ?_⟩
    have hi : ∀ I ∈ F, IsIvl I := fun I hI => isHull_line_iff.1 (hF.1 I hI)
    exact hx.2 I (hi I hI) fun J hJ => (hc F hi).1 hF.2 I hI J (h hJ)

end LinearStructures
