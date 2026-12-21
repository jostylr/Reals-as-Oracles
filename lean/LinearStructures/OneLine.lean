import Mathlib

/-!
# One line: what Separation finds (Section 3 of `linear_structures.tex`)

A line is taken with one of its two orders, so it is a linear order `Q`, and an interval is a
set `Icc a b` with `a ≤ b`.  Every notion below (interval, filter, prime, closed, point, link)
is unchanged when the order is reversed; the two side filters of a point are exchanged.
-/

namespace LinearStructures

open Set

variable {Q : Type*} [LinearOrder Q]

/-- An inclusive interval `a ∣ b`. -/
def IsIvl (I : Set Q) : Prop := ∃ a b, a ≤ b ∧ I = Icc a b

theorem isIvl_Icc {a b : Q} (h : a ≤ b) : IsIvl (Icc a b) := ⟨a, b, h, rfl⟩

theorem isIvl_singleton (p : Q) : IsIvl ({p} : Set Q) := ⟨p, p, le_rfl, Icc_self p |>.symm⟩

theorem IsIvl.nonempty {I : Set Q} (h : IsIvl I) : I.Nonempty := by
  obtain ⟨a, b, hab, rfl⟩ := h; exact nonempty_Icc.2 hab

theorem IsIvl.inter {I J : Set Q} (hI : IsIvl I) (hJ : IsIvl J) (h : (I ∩ J).Nonempty) :
    IsIvl (I ∩ J) := by
  obtain ⟨a, b, hab, rfl⟩ := hI
  obtain ⟨c, d, hcd, rfl⟩ := hJ
  rw [Icc_inter_Icc] at h ⊢
  exact ⟨_, _, nonempty_Icc.1 h, rfl⟩

/-- Three pairwise intersecting intervals have a common point. -/
theorem helly_three {I J K : Set Q} (hI : IsIvl I) (hJ : IsIvl J) (hK : IsIvl K)
    (hIJ : (I ∩ J).Nonempty) (hJK : (J ∩ K).Nonempty) (hIK : (I ∩ K).Nonempty) :
    (I ∩ J ∩ K).Nonempty := by
  obtain ⟨a, b, hab, rfl⟩ := hI
  obtain ⟨c, d, hcd, rfl⟩ := hJ
  obtain ⟨e, f, hef, rfl⟩ := hK
  rw [Icc_inter_Icc, nonempty_Icc] at hIJ hJK hIK
  rw [Icc_inter_Icc, Icc_inter_Icc, nonempty_Icc]
  simp only [max_le_iff, le_min_iff] at *
  tauto

/-- An interval filter: a nonempty set of intervals with Consistency and Intersection. -/
structure IsFilter (x : Set (Set Q)) : Prop where
  nonempty : x.Nonempty
  isIvl : ∀ I ∈ x, IsIvl I
  /-- Consistency. -/
  consistency : ∀ I ∈ x, ∀ J, IsIvl J → I ⊆ J → J ∈ x
  /-- Intersection. -/
  inter : ∀ I ∈ x, ∀ J ∈ x, I ∩ J ∈ x

/-- Separation. -/
def Separation (x : Set (Set Q)) : Prop :=
  ∀ a b c : Q, a ≤ c → c ≤ b → Icc a b ∈ x → Icc a c ∈ x ∨ Icc c b ∈ x

/-- A prime interval filter. -/
def IsPrime (x : Set (Set Q)) : Prop := IsFilter x ∧ Separation x

/-- Closed: every interval that intersects every member is a member. -/
def Closed (x : Set (Set Q)) : Prop :=
  ∀ I, IsIvl I → (∀ J ∈ x, (I ∩ J).Nonempty) → I ∈ x

/-- A relation: a closed interval filter. -/
def IsRel (x : Set (Set Q)) : Prop := IsFilter x ∧ Closed x

theorem IsFilter.meet {x : Set (Set Q)} (hx : IsFilter x) {I J : Set Q} (hI : I ∈ x)
    (hJ : J ∈ x) : (I ∩ J).Nonempty := (hx.isIvl _ (hx.inter I hI J hJ)).nonempty

/-- The point filter `p̂`. -/
def pointFilter (p : Q) : Set (Set Q) := {I | IsIvl I ∧ p ∈ I}

theorem isFilter_pointFilter (p : Q) : IsFilter (pointFilter p) where
  nonempty := ⟨{p}, isIvl_singleton p, rfl⟩
  isIvl := fun _ h => h.1
  consistency := fun _ hI _ hJ h => ⟨hJ, h hI.2⟩
  inter := fun _ hI _ hJ => ⟨hI.1.inter hJ.1 ⟨p, hI.2, hJ.2⟩, hI.2, hJ.2⟩

/-- The point filter is a relation. -/
theorem isRel_pointFilter (p : Q) : IsRel (pointFilter p) :=
  ⟨isFilter_pointFilter p, fun I hI h => by
    obtain ⟨q, hq, hq'⟩ := h {p} ⟨isIvl_singleton p, rfl⟩
    rw [mem_singleton_iff] at hq'
    exact ⟨hI, hq' ▸ hq⟩⟩

/-- A filter that contains the singleton `p ∣ p` is the point filter. -/
theorem IsFilter.eq_pointFilter {x : Set (Set Q)} (hx : IsFilter x) {p : Q} (hp : {p} ∈ x) :
    x = pointFilter p := by
  ext I
  constructor
  · intro hI
    obtain ⟨q, hq, hq'⟩ := hx.meet hI hp
    rw [mem_singleton_iff] at hq'
    exact ⟨hx.isIvl I hI, hq' ▸ hq⟩
  · rintro ⟨hI, hpI⟩
    exact hx.consistency _ hp I hI (singleton_subset_iff.2 hpI)

/-- A relation is the family of all intervals meeting each of its members; this is the
equivalence with maximal bracketing families described in Section 3: the members pairwise
intersect, no two distinct points lie in every member, and no pairwise intersecting family of
intervals is larger. -/
theorem IsRel.bracketing {x : Set (Set Q)} (hx : IsRel x) :
    (∀ I ∈ x, ∀ J ∈ x, (I ∩ J).Nonempty) ∧ (∀ u v : Q, (∀ I ∈ x, u ∈ I ∧ v ∈ I) → u = v) ∧
      ∀ y : Set (Set Q), (∀ I ∈ y, IsIvl I) → (∀ I ∈ y, ∀ J ∈ y, (I ∩ J).Nonempty) → x ⊆ y →
        y ⊆ x := by
  refine ⟨fun I hI J hJ => hx.1.meet hI hJ, fun u v h => ?_, fun y hy hm hxy I hI => ?_⟩
  · have hu : {u} ∈ x := hx.2 _ (isIvl_singleton u) fun J hJ => ⟨u, rfl, (h J hJ).1⟩
    have hv : {v} ∈ x := hx.2 _ (isIvl_singleton v) fun J hJ => ⟨v, rfl, (h J hJ).2⟩
    obtain ⟨w, hw, hw'⟩ := hx.1.meet hu hv
    rw [mem_singleton_iff] at hw hw'
    rw [← hw, hw']
  · exact hx.2 I (hy I hI) fun J hJ => hm I hI J (hxy hJ)

/-- Proposition 3.1: every relation is a prime interval filter. -/
theorem IsRel.isPrime {x : Set (Set Q)} (hx : IsRel x) : IsPrime x := by
  refine ⟨hx.1, fun a b c hac hcb hab => ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  have aux : ∀ I, IsIvl I → I ∉ x → ∃ G ∈ x, ∀ p ∈ I, p ∉ G := by
    intro I hI hIx
    by_contra hne
    push Not at hne
    exact hIx (hx.2 I hI fun J hJ => by
      obtain ⟨p, hp, hpJ⟩ := hne J hJ
      exact ⟨p, hp, hpJ⟩)
  obtain ⟨G', hG', hd'⟩ := aux _ (isIvl_Icc hac) h1
  obtain ⟨G'', hG'', hd''⟩ := aux _ (isIvl_Icc hcb) h2
  obtain ⟨p, ⟨hp', hp''⟩, hpab⟩ := hx.1.meet (hx.1.inter _ hG' _ hG'') hab
  rcases le_total p c with h | h
  · exact hd' p ⟨hpab.1, h⟩ hp'
  · exact hd'' p ⟨h, hpab.2⟩ hp''

/-! ### Discrete lines -/

/-- The link filter of two points: the intervals that contain both. -/
def linkFilter (a b : Q) : Set (Set Q) := {I | IsIvl I ∧ a ∈ I ∧ b ∈ I}

theorem linkFilter_eq {a b : Q} (hab : a ≤ b) :
    linkFilter a b = {I | IsIvl I ∧ Icc a b ⊆ I} := by
  ext I
  constructor
  · rintro ⟨hI, ha, hb⟩
    obtain ⟨c, d, hcd, rfl⟩ := hI
    exact ⟨isIvl_Icc hcd, Icc_subset_Icc ha.1 hb.2⟩
  · rintro ⟨hI, h⟩
    exact ⟨hI, h (left_mem_Icc.2 hab), h (right_mem_Icc.2 hab)⟩

theorem isFilter_linkFilter {a b : Q} (hab : a ≤ b) : IsFilter (linkFilter a b) where
  nonempty := ⟨Icc a b, isIvl_Icc hab, left_mem_Icc.2 hab, right_mem_Icc.2 hab⟩
  isIvl := fun _ h => h.1
  consistency := fun _ hI _ hJ h => ⟨hJ, h hI.2.1, h hI.2.2⟩
  inter := fun _ hI _ hJ =>
    ⟨hI.1.inter hJ.1 ⟨a, hI.2.1, hJ.2.1⟩, ⟨hI.2.1, hJ.2.1⟩, ⟨hI.2.2, hJ.2.2⟩⟩

/-- Proposition 3.2: the link filter of two adjacent points is prime. -/
theorem isPrime_linkFilter {a b : Q} (hab : a ⋖ b) : IsPrime (linkFilter a b) := by
  refine ⟨isFilter_linkFilter hab.le, fun u v c huc hcv h => ?_⟩
  obtain ⟨-, ha, hb⟩ := h
  rcases le_or_gt b c with hbc | hcb
  · exact Or.inl ⟨isIvl_Icc huc, ⟨ha.1, hab.le.trans hbc⟩, ⟨hb.1, hbc⟩⟩
  · have hca : c ≤ a := not_lt.1 fun hac => hab.2 hac hcb
    exact Or.inr ⟨isIvl_Icc hcv, ⟨hca, ha.2⟩, ⟨hca.trans hab.le, hb.2⟩⟩

/-- Proposition 3.2: a link filter is not closed. -/
theorem not_closed_linkFilter {a b : Q} (hab : a < b) : ¬ Closed (linkFilter a b) := by
  intro h
  have := h {a} (isIvl_singleton a) fun J hJ => ⟨a, rfl, hJ.2.1⟩
  exact hab.ne' (mem_singleton_iff.1 this.2.2)

/-- Proposition 3.2: on a discrete line, every prime interval filter is a point filter or the
link filter of two adjacent points. -/
theorem IsPrime.point_or_link (hfin : ∀ a b : Q, (Icc a b).Finite) {x : Set (Set Q)}
    (hx : IsPrime x) :
    (∃ p, x = pointFilter p) ∨ ∃ a b, a ⋖ b ∧ x = linkFilter a b := by
  -- a member with the fewest points
  have hfinI : ∀ I ∈ x, I.Finite := by
    intro I hI
    obtain ⟨a, b, -, rfl⟩ := hx.1.isIvl I hI
    exact hfin a b
  obtain ⟨I₀, hI₀, hmin⟩ : ∃ I₀ ∈ x, ∀ J ∈ x, I₀.ncard ≤ J.ncard := by
    obtain ⟨I, hI⟩ := hx.1.nonempty
    have := WellFounded.has_min (measure fun J : Set Q => J.ncard).wf x ⟨I, hI⟩
    obtain ⟨I₀, hI₀, hm⟩ := this
    exact ⟨I₀, hI₀, fun J hJ => not_lt.1 (hm J hJ)⟩
  have hsub : ∀ J ∈ x, I₀ ⊆ J := by
    intro J hJ
    have hmem := hx.1.inter I₀ hI₀ J hJ
    have heq : I₀ ∩ J = I₀ :=
      Set.eq_of_subset_of_ncard_le inter_subset_left (hmin _ hmem) (hfinI I₀ hI₀)
    exact inter_eq_left.1 heq
  obtain ⟨a, b, hab, rfl⟩ := hx.1.isIvl I₀ hI₀
  have hxeq : x = {I | IsIvl I ∧ Icc a b ⊆ I} := by
    ext J
    exact ⟨fun hJ => ⟨hx.1.isIvl J hJ, hsub J hJ⟩, fun hJ => hx.1.consistency _ hI₀ J hJ.1 hJ.2⟩
  have hno : ∀ c, a < c → c < b → False := by
    intro c hac hcb
    rcases hx.2 a b c hac.le hcb.le hI₀ with h | h
    · exact not_lt.2 ((hsub _ h) (right_mem_Icc.2 hab)).2 hcb
    · exact not_lt.2 ((hsub _ h) (left_mem_Icc.2 hab)).1 hac
  rcases hab.eq_or_lt with rfl | hlt
  · left
    exact ⟨a, hx.1.eq_pointFilter (by rwa [Icc_self] at hI₀)⟩
  · right
    exact ⟨a, b, ⟨hlt, fun c hac hcb => hno c hac hcb⟩, by rw [hxeq, linkFilter_eq hab]⟩

/-- Proposition 3.2: every relation on a discrete line is rooted. -/
theorem IsRel.rooted_of_discrete (hfin : ∀ a b : Q, (Icc a b).Finite) {x : Set (Set Q)}
    (hx : IsRel x) : ∃ p, x = pointFilter p := by
  rcases hx.isPrime.point_or_link hfin with h | ⟨a, b, hab, rfl⟩
  · exact h
  · exact absurd hx.2 (not_closed_linkFilter hab.lt)

/-! ### Dense lines -/

/-- The side filter of `q` toward larger points. -/
def upperSide (q : Q) : Set (Set Q) := {I | IsIvl I ∧ q ∈ I ∧ ∃ c ∈ I, q < c}

/-- The side filter of `q` toward smaller points. -/
def lowerSide (q : Q) : Set (Set Q) := {I | IsIvl I ∧ q ∈ I ∧ ∃ c ∈ I, c < q}

/-- Proposition 3.4: a side filter is a prime interval filter (upper side). -/
theorem isPrime_upperSide {q e : Q} (he : q < e) : IsPrime (upperSide q) := by
  refine ⟨⟨⟨Icc q e, isIvl_Icc he.le, left_mem_Icc.2 he.le, e, right_mem_Icc.2 he.le, he⟩,
    fun _ h => h.1, ?_, ?_⟩, ?_⟩
  · rintro I ⟨-, hq, c, hc, hqc⟩ J hJ hIJ
    exact ⟨hJ, hIJ hq, c, hIJ hc, hqc⟩
  · rintro I ⟨hI, hq, c, hc, hqc⟩ J ⟨hJ, hq', c', hc', hqc'⟩
    refine ⟨hI.inter hJ ⟨q, hq, hq'⟩, ⟨hq, hq'⟩, min c c', ?_, lt_min hqc hqc'⟩
    obtain ⟨a, b, -, rfl⟩ := hI
    obtain ⟨a', b', -, rfl⟩ := hJ
    exact ⟨⟨le_min (hq.1.trans hqc.le) (hq.1.trans hqc'.le), (min_le_left _ _).trans hc.2⟩,
      ⟨le_min (hq'.1.trans hqc.le) (hq'.1.trans hqc'.le), (min_le_right _ _).trans hc'.2⟩⟩
  · rintro a b c hac hcb ⟨-, hq, d, hd, hqd⟩
    rcases le_or_gt c q with hcq | hqc
    · exact Or.inr ⟨isIvl_Icc hcb, ⟨hcq, hq.2⟩, d, ⟨hcq.trans hqd.le, hd.2⟩, hqd⟩
    · exact Or.inl ⟨isIvl_Icc hac, ⟨hq.1, hqc.le⟩, c, ⟨hac, le_rfl⟩, hqc⟩

/-- Proposition 3.4: a side filter is a prime interval filter (lower side). -/
theorem isPrime_lowerSide {q e : Q} (he : e < q) : IsPrime (lowerSide q) := by
  refine ⟨⟨⟨Icc e q, isIvl_Icc he.le, right_mem_Icc.2 he.le, e, left_mem_Icc.2 he.le, he⟩,
    fun _ h => h.1, ?_, ?_⟩, ?_⟩
  · rintro I ⟨-, hq, c, hc, hqc⟩ J hJ hIJ
    exact ⟨hJ, hIJ hq, c, hIJ hc, hqc⟩
  · rintro I ⟨hI, hq, c, hc, hqc⟩ J ⟨hJ, hq', c', hc', hqc'⟩
    refine ⟨hI.inter hJ ⟨q, hq, hq'⟩, ⟨hq, hq'⟩, max c c', ?_, max_lt hqc hqc'⟩
    obtain ⟨a, b, -, rfl⟩ := hI
    obtain ⟨a', b', -, rfl⟩ := hJ
    exact ⟨⟨hc.1.trans (le_max_left _ _), max_le (hqc.le.trans hq.2) (hqc'.le.trans hq.2)⟩,
      ⟨hc'.1.trans (le_max_right _ _), max_le (hqc.le.trans hq'.2) (hqc'.le.trans hq'.2)⟩⟩
  · rintro a b c hac hcb ⟨-, hq, d, hd, hdq⟩
    rcases le_or_gt q c with hqc | hcq
    · exact Or.inl ⟨isIvl_Icc hac, ⟨hq.1, hqc⟩, d, ⟨hd.1, hdq.le.trans hqc⟩, hdq⟩
    · exact Or.inr ⟨isIvl_Icc hcb, ⟨hcq.le, hq.2⟩, c, ⟨le_rfl, hcb⟩, hcq⟩

/-- Proposition 3.4: a side filter is not closed. -/
theorem not_closed_upperSide (q : Q) : ¬ Closed (upperSide q) := fun h => by
  obtain ⟨-, -, c, hc, hqc⟩ := h {q} (isIvl_singleton q) fun J hJ => ⟨q, rfl, hJ.2.1⟩
  exact hqc.ne' (mem_singleton_iff.1 hc)

theorem not_closed_lowerSide (q : Q) : ¬ Closed (lowerSide q) := fun h => by
  obtain ⟨-, -, c, hc, hcq⟩ := h {q} (isIvl_singleton q) fun J hJ => ⟨q, rfl, hJ.2.1⟩
  exact hcq.ne (mem_singleton_iff.1 hc)

/-- In a prime interval filter of a dense line, no two distinct points lie in every member. -/
theorem IsPrime.no_two [DenselyOrdered Q] {x : Set (Set Q)} (hx : IsPrime x) {u v : Q}
    (huv : u < v) : ∃ I ∈ x, ¬ (u ∈ I ∧ v ∈ I) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨c, huc, hcv⟩ := exists_between huv
  obtain ⟨I, hI⟩ := hx.1.nonempty
  obtain ⟨a, b, hab, rfl⟩ := hx.1.isIvl I hI
  have h := hcon _ hI
  rcases hx.2 a b c (h.1.1.trans huc.le) (hcv.le.trans h.2.2) hI with h1 | h1
  · exact not_lt.2 (hcon _ h1).2.2 hcv
  · exact not_lt.2 (hcon _ h1).1.1 huc

/-- The relation containing a prime interval filter of a dense line: the intervals that
intersect every member. -/
theorem IsPrime.isRel_gen [DenselyOrdered Q] {x : Set (Set Q)} (hx : IsPrime x) :
    IsRel {I | IsIvl I ∧ ∀ J ∈ x, (I ∩ J).Nonempty} := by
  have hmeet : ∀ I I' : Set Q, IsIvl I → IsIvl I' → (∀ J ∈ x, (I ∩ J).Nonempty) →
      (∀ J ∈ x, (I' ∩ J).Nonempty) → (I ∩ I').Nonempty := by
    intro I I' hI hI' h h'
    by_contra hdis
    obtain ⟨a, b, hab, rfl⟩ := hI
    obtain ⟨a', b', hab', rfl⟩ := hI'
    rw [Icc_inter_Icc, nonempty_Icc, not_le, lt_max_iff, min_lt_iff, min_lt_iff] at hdis
    -- one interval lies entirely below the other; every member contains the two facing ends
    have key : ∀ u v : Q, u < v → (∀ J ∈ x, ∃ p ∈ J, p ≤ u) → (∀ J ∈ x, ∃ p ∈ J, v ≤ p) →
        False := by
      intro u v huv hlow hhigh
      obtain ⟨J, hJ, hne⟩ := hx.no_two huv
      obtain ⟨c, d, hcd, rfl⟩ := hx.1.isIvl J hJ
      obtain ⟨p, hp, hpu⟩ := hlow _ hJ
      obtain ⟨p', hp', hvp'⟩ := hhigh _ hJ
      exact hne ⟨⟨hp.1.trans hpu, huv.le.trans (hvp'.trans hp'.2)⟩,
        ⟨hp.1.trans (hpu.trans huv.le), hvp'.trans hp'.2⟩⟩
    have hbb' : b < a' ∨ b' < a := by
      rcases hdis with (h1 | h1) | (h1 | h1)
      · exact absurd hab (not_le.2 h1)
      · exact Or.inr h1
      · exact Or.inl h1
      · exact absurd hab' (not_le.2 h1)
    rcases hbb' with h1 | h1
    · exact key b a' h1 (fun J hJ => by obtain ⟨p, hp, hpJ⟩ := h J hJ; exact ⟨p, hpJ, hp.2⟩)
        (fun J hJ => by obtain ⟨p, hp, hpJ⟩ := h' J hJ; exact ⟨p, hpJ, hp.1⟩)
    · exact key b' a h1 (fun J hJ => by obtain ⟨p, hp, hpJ⟩ := h' J hJ; exact ⟨p, hpJ, hp.2⟩)
        (fun J hJ => by obtain ⟨p, hp, hpJ⟩ := h J hJ; exact ⟨p, hpJ, hp.1⟩)
  have hsub : x ⊆ {I | IsIvl I ∧ ∀ J ∈ x, (I ∩ J).Nonempty} :=
    fun I hI => ⟨hx.1.isIvl I hI, fun J hJ => hx.1.meet hI hJ⟩
  refine ⟨⟨hx.1.nonempty.mono hsub, fun _ h => h.1, ?_, ?_⟩, ?_⟩
  · rintro I ⟨-, h⟩ J hJ hIJ
    exact ⟨hJ, fun K hK => (h K hK).mono (inter_subset_inter_left K hIJ)⟩
  · rintro I ⟨hI, h⟩ I' ⟨hI', h'⟩
    have hne := hmeet I I' hI hI' h h'
    refine ⟨hI.inter hI' hne, fun J hJ => ?_⟩
    have hJi := hx.1.isIvl J hJ
    exact helly_three hI hI' hJi hne (h' J hJ) (h J hJ)
  · intro I hI h
    exact ⟨hI, fun J hJ => h J (hsub hJ)⟩

/-- Proposition 3.4: the prime interval filters of a dense line are its relations and its side
filters. -/
theorem IsPrime.rel_or_side [DenselyOrdered Q] {x : Set (Set Q)} (hx : IsPrime x) :
    IsRel x ∨ ∃ q, x = upperSide q ∨ x = lowerSide q := by
  have hy := hx.isRel_gen
  set y : Set (Set Q) := {I | IsIvl I ∧ ∀ J ∈ x, (I ∩ J).Nonempty} with hydef
  have hsub : x ⊆ y := fun I hI => ⟨hx.1.isIvl I hI, fun J hJ => hx.1.meet hI hJ⟩
  by_cases hroot : ∃ q, {q} ∈ y
  · obtain ⟨q, hq⟩ := hroot
    have hqall : ∀ J ∈ x, q ∈ J := by
      intro J hJ
      obtain ⟨p, hp, hpJ⟩ := hq.2 J hJ
      rw [mem_singleton_iff] at hp
      exact hp ▸ hpJ
    by_cases hqx : {q} ∈ x
    · left
      rw [hx.1.eq_pointFilter hqx]
      exact isRel_pointFilter q
    · right
      refine ⟨q, ?_⟩
      obtain ⟨I, hI⟩ := hx.1.nonempty
      obtain ⟨a, b, hab, rfl⟩ := hx.1.isIvl I hI
      have hqab := hqall _ hI
      rcases hx.2 a b q hqab.1 hqab.2 hI with hside | hside
      · -- a member `a ∣ q`: the lower side
        right
        have haq : a < q := lt_of_le_of_ne hqab.1 fun h => hqx (by rw [← h, Icc_self] at hside; rwa [← h])
        ext I
        constructor
        · intro hI'
          obtain ⟨c, d, hcd, rfl⟩ := hx.1.isIvl I hI'
          have hm := hx.1.inter _ hI' _ hside
          rw [Icc_inter_Icc] at hm
          have hqcd := hqall _ hI'
          refine ⟨isIvl_Icc hcd, hqcd, max c a, ⟨le_max_left _ _, max_le hcd (haq.le.trans hqcd.2)⟩, ?_⟩
          apply lt_of_le_of_ne (max_le hqcd.1 haq.le)
          intro h
          apply hqx
          have : min d q = q := min_eq_right hqcd.2
          rw [h, this, Icc_self] at hm
          exact hm
        · rintro ⟨hI', hqI, c, hc, hcq⟩
          obtain ⟨c', hc'1, hc'2⟩ := exists_between (max_lt hcq haq)
          have hac' : a ≤ c' := (le_max_right _ _).trans hc'1.le
          rcases hx.2 a q c' hac' hc'2.le hside with h | h
          · exact absurd (hqall _ h).2 (not_le.2 hc'2)
          · apply hx.1.consistency _ h I hI'
            obtain ⟨u, v, -, rfl⟩ := hI'
            exact Icc_subset_Icc (hc.1.trans ((le_max_left _ _).trans hc'1.le)) hqI.2
      · -- a member `q ∣ b`: the upper side
        left
        have hqb : q < b := lt_of_le_of_ne hqab.2 fun h => hqx (by rw [h, Icc_self] at hside; rwa [h])
        ext I
        constructor
        · intro hI'
          obtain ⟨c, d, hcd, rfl⟩ := hx.1.isIvl I hI'
          have hm := hx.1.inter _ hI' _ hside
          rw [Icc_inter_Icc] at hm
          have hqcd := hqall _ hI'
          refine ⟨isIvl_Icc hcd, hqcd, min d b, ⟨le_min (hqcd.1.trans hqcd.2) (hqcd.1.trans hqb.le), min_le_left _ _⟩, ?_⟩
          apply lt_of_le_of_ne (le_min hqcd.2 hqb.le)
          intro h
          apply hqx
          have : max c q = q := max_eq_right hqcd.1
          rw [← h, this, Icc_self] at hm
          exact hm
        · rintro ⟨hI', hqI, c, hc, hqc⟩
          obtain ⟨c', hc'1, hc'2⟩ := exists_between (lt_min hqc hqb)
          have hc'b : c' ≤ b := hc'2.le.trans (min_le_right _ _)
          rcases hx.2 q b c' hc'1.le hc'b hside with h | h
          · apply hx.1.consistency _ h I hI'
            obtain ⟨u, v, -, rfl⟩ := hI'
            exact Icc_subset_Icc hqI.1 ((hc'2.le.trans (min_le_left _ _)).trans hc.2)
          · exact absurd (hqall _ h).1 (not_le.2 hc'1)
  · left
    push Not at hroot
    have hxy : x = y := by
      apply Subset.antisymm hsub
      rintro I hI
      obtain ⟨a, b, hab, rfl⟩ := hI.1
      have homit : ∀ p : Q, ∃ G ∈ x, p ∉ G := by
        intro p
        by_contra hall
        push Not at hall
        exact hroot p ⟨isIvl_singleton p, fun J hJ => ⟨p, rfl, hall J hJ⟩⟩
      obtain ⟨Ga, hGa, haG⟩ := homit a
      obtain ⟨Gb, hGb, hbG⟩ := homit b
      have hG := hx.1.inter _ hGa _ hGb
      obtain ⟨p, hp, hpG⟩ := hI.2 _ hG
      obtain ⟨u, v, huv, hGeq⟩ := hx.1.isIvl _ hG
      apply hx.1.consistency _ hG _ hI.1
      rw [hGeq] at hpG ⊢
      have ha : a ∉ Icc u v := fun h => haG (by rw [← hGeq] at h; exact h.1)
      have hb : b ∉ Icc u v := fun h => hbG (by rw [← hGeq] at h; exact h.2)
      apply Icc_subset_Icc
      · by_contra h
        push Not at h
        exact ha ⟨h.le, hp.1.trans hpG.2⟩
      · by_contra h
        push Not at h
        exact hb ⟨hpG.1.trans hp.2, h.le⟩
    rw [hxy]
    exact hy

end LinearStructures
