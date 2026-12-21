import MedianConvex.Median

/-!
# Bracketing families, generation and relations in a median algebra
(Sections 3 and 4 of `median_convex.tex`)
-/

namespace MedianConvex

open Set

variable {M : Type*} [MedianAlgebra M]

/-- Any two members of the family have a common point. -/
def PairwiseMeet (F : Set (Set M)) : Prop := ∀ I ∈ F, ∀ J ∈ F, (I ∩ J).Nonempty

/-- A bracketing family of a median algebra. -/
structure IsBracketing (F : Set (Set M)) : Prop where
  nonempty : F.Nonempty
  isSeg : ∀ I ∈ F, IsSeg I
  meet : PairwiseMeet F
  /-- For distinct `c`, `d`, some member's projection onto `c ∣ d` is not all of it. -/
  narrow : ∀ c d : M, c ≠ d → ∃ G ∈ F, med c d '' G ≠ seg c d

/-- `x_F`: the intervals that intersect every member of `F`. -/
def gen (F : Set (Set M)) : Set (Set M) := {I | IsSeg I ∧ ∀ G ∈ F, (I ∩ G).Nonempty}

/-- A relation: a maximal bracketing family. -/
def IsRelation (x : Set (Set M)) : Prop :=
  IsBracketing x ∧ ∀ G, IsBracketing G → x ⊆ G → G ⊆ x

variable {F G x : Set (Set M)}

theorem subset_gen (hF : IsBracketing F) : F ⊆ gen F :=
  fun I hI => ⟨hF.isSeg I hI, fun G hG => hF.meet I hI G hG⟩

/-- Theorem 1 (Generation): `x_F` contains every pairwise intersecting family of intervals
that contains `F`. -/
theorem subset_gen_of_pairwiseMeet (hG : ∀ I ∈ G, IsSeg I) (hm : PairwiseMeet G) (h : F ⊆ G) :
    G ⊆ gen F := fun I hI => ⟨hG I hI, fun J hJ => hm I hI J (h hJ)⟩

/-- If the projection of an interval onto `c ∣ d` contains `c` and `d`, it is all of
`c ∣ d`. -/
theorem image_eq_seg {c d : M} {I : Set M} (hI : IsSeg I) (hc : c ∈ med c d '' I)
    (hd : d ∈ med c d '' I) : med c d '' I = seg c d := by
  obtain ⟨u, v, rfl⟩ := hI
  apply Subset.antisymm
  · rintro _ ⟨t, _, rfl⟩; exact med_mem_seg c d t
  · rw [image_seg] at *
    exact seg_subset hc hd

/-- Theorem 1 (Generation), the main step: any two members of `x_F` intersect. -/
theorem gen_pairwiseMeet (hF : IsBracketing F) : PairwiseMeet (gen F) := by
  rintro I ⟨hI, hIF⟩ J ⟨hJ, hJF⟩
  by_contra hdis
  obtain ⟨a, b, rfl⟩ := hI
  obtain ⟨a', b', rfl⟩ := hJ
  obtain ⟨c, hc, d, hd, hcd, hdc⟩ := exists_mutual_gates a b a' b'
  have hne : c ≠ d := by
    rintro rfl
    exact hdis ⟨c, hc, hd⟩
  obtain ⟨K, hK, hKne⟩ := hF.narrow c d hne
  obtain ⟨g₁, hg₁I, hg₁K⟩ := hIF K hK
  obtain ⟨g₂, hg₂J, hg₂K⟩ := hJF K hK
  apply hKne
  apply image_eq_seg (hF.isSeg K hK)
  · refine ⟨g₁, hg₁K, ?_⟩
    have := gate_between d hg₁I
    rw [hcd, mem_seg] at this
    rw [med_comm12]; exact this
  · refine ⟨g₂, hg₂K, ?_⟩
    have := gate_between c hg₂J
    rw [hdc, mem_seg] at this
    exact this

/-- Theorem 1 (Generation): `x_F` is a bracketing family. -/
theorem gen_isBracketing (hF : IsBracketing F) : IsBracketing (gen F) where
  nonempty := hF.nonempty.mono (subset_gen hF)
  isSeg := fun _ hI => hI.1
  meet := gen_pairwiseMeet hF
  narrow := fun c d hcd => by
    obtain ⟨K, hK, hne⟩ := hF.narrow c d hcd
    exact ⟨K, subset_gen hF hK, hne⟩

/-- Theorem 1 (Generation): `x_F` is a maximal bracketing family. -/
theorem gen_isRelation (hF : IsBracketing F) : IsRelation (gen F) :=
  ⟨gen_isBracketing hF, fun _ hG h =>
    subset_gen_of_pairwiseMeet hG.isSeg hG.meet ((subset_gen hF).trans h)⟩

/-- Theorem 1 (Generation): `x_F` is the only maximal bracketing family containing `F`. -/
theorem IsRelation.eq_gen (hx : IsRelation x) (hF : IsBracketing F) (h : F ⊆ x) :
    x = gen F := by
  have h1 : x ⊆ gen F := subset_gen_of_pairwiseMeet hx.1.isSeg hx.1.meet h
  exact Subset.antisymm h1 (hx.2 _ (gen_isBracketing hF) h1)

theorem IsRelation.gen_self (hx : IsRelation x) : gen x = x :=
  (hx.eq_gen hx.1 subset_rfl).symm

/-- Proposition 4.1 (a), Closed. -/
theorem IsRelation.mem_iff (hx : IsRelation x) {I : Set M} :
    I ∈ x ↔ IsSeg I ∧ ∀ J ∈ x, (I ∩ J).Nonempty := by
  conv_lhs => rw [← hx.gen_self]
  rfl

/-- Proposition 4.1 (b), Consistency. -/
theorem IsRelation.consistency (hx : IsRelation x) {I J : Set M} (hI : I ∈ x) (hJ : IsSeg J)
    (h : I ⊆ J) : J ∈ x := by
  rw [hx.mem_iff]
  refine ⟨hJ, fun K hK => ?_⟩
  obtain ⟨p, hp⟩ := hx.1.meet I hI K hK
  exact ⟨p, h hp.1, hp.2⟩

/-- Proposition 4.1 (c), Intersection. -/
theorem IsRelation.inter (hx : IsRelation x) {I J : Set M} (hI : I ∈ x) (hJ : J ∈ x) :
    I ∩ J ∈ x := by
  have hb := hx.1
  rw [hx.mem_iff]
  refine ⟨(hb.isSeg I hI).inter (hb.isSeg J hJ) (hb.meet I hI J hJ), fun K hK => ?_⟩
  exact helly_three (hb.isSeg I hI) (hb.isSeg J hJ) (hb.isSeg K hK) (hb.meet I hI J hJ)
    (hb.meet J hJ K hK) (hb.meet I hI K hK)

/-- Proposition 4.1 (d), Separation: if an `x`-interval is the union of two intervals, one of
them is an `x`-interval. -/
theorem IsRelation.separation (hx : IsRelation x) {I I' I'' : Set M} (hI : I ∈ x)
    (hI' : IsSeg I') (hI'' : IsSeg I'') (h : I = I' ∪ I'') : I' ∈ x ∨ I'' ∈ x := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  rw [hx.mem_iff] at h1 h2
  push Not at h1 h2
  obtain ⟨G', hG', hd'⟩ := h1 hI'
  obtain ⟨G'', hG'', hd''⟩ := h2 hI''
  obtain ⟨p, ⟨hpG', hpG''⟩, hpI⟩ := (hx.1.isSeg _ (hx.inter (hx.inter hG' hG'') hI)).nonempty
  rw [h] at hpI
  rcases hpI with hp | hp
  · exact absurd (show (I' ∩ G').Nonempty from ⟨p, hp, hpG'⟩)
      (by simpa [Set.not_nonempty_iff_eq_empty] using hd')
  · exact absurd (show (I'' ∩ G'').Nonempty from ⟨p, hp, hpG''⟩)
      (by simpa [Set.not_nonempty_iff_eq_empty] using hd'')

/-- Proposition 4.1 (d): if both parts are `x`-intervals, so is their common part. -/
theorem IsRelation.separation_both (hx : IsRelation x) {I' I'' : Set M} (h' : I' ∈ x)
    (h'' : I'' ∈ x) : I' ∩ I'' ∈ x := hx.inter h' h''

/-- The single interval `{p}` is a bracketing family. -/
theorem isBracketing_singleton (p : M) : IsBracketing ({{p}} : Set (Set M)) where
  nonempty := ⟨_, rfl⟩
  isSeg := by rintro _ rfl; exact isSeg_singleton p
  meet := by rintro _ rfl _ rfl; exact ⟨p, rfl, rfl⟩
  narrow := fun c d hcd => by
    refine ⟨{p}, rfl, fun h => hcd ?_⟩
    have hc : c ∈ med c d '' {p} := h ▸ left_mem_seg c d
    have hd : d ∈ med c d '' {p} := h ▸ right_mem_seg c d
    simp only [image_singleton, mem_singleton_iff] at hc hd
    exact hc.trans hd.symm

/-- The family `p̂` of all intervals that contain `p`. -/
def point (p : M) : Set (Set M) := {I | IsSeg I ∧ p ∈ I}

theorem gen_singleton (p : M) : gen ({{p}} : Set (Set M)) = point p := by
  ext I
  simp [gen, point]

/-- Proposition 4.1 (e): `p̂` is a relation. -/
theorem isRelation_point (p : M) : IsRelation (point p) := by
  rw [← gen_singleton]
  exact gen_isRelation (isBracketing_singleton p)

/-- Proposition 4.1 (e): a relation contains `{p}` iff it is `p̂`. -/
theorem IsRelation.singleton_mem_iff (hx : IsRelation x) {p : M} : {p} ∈ x ↔ x = point p := by
  constructor
  · intro h
    rw [← gen_singleton]
    exact hx.eq_gen (isBracketing_singleton p) (by rintro _ rfl; exact h)
  · rintro rfl
    exact ⟨isSeg_singleton p, rfl⟩

/-- Proposition 4.1 (e): a relation is `p̂` iff `p` is in every member. -/
theorem IsRelation.singleton_mem_iff_forall (hx : IsRelation x) {p : M} :
    {p} ∈ x ↔ ∀ I ∈ x, p ∈ I := by
  constructor
  · intro h I hI
    obtain ⟨q, hq, hqI⟩ := hx.1.meet _ h I hI
    rw [mem_singleton_iff] at hq
    exact hq ▸ hqI
  · intro h
    rw [hx.mem_iff]
    exact ⟨isSeg_singleton p, fun J hJ => ⟨p, rfl, h J hJ⟩⟩

/-- Proposition 4.1 (e): a relation contains at most one singleton. -/
theorem IsRelation.singleton_unique (hx : IsRelation x) {p q : M} (hp : {p} ∈ x)
    (hq : {q} ∈ x) : p = q := by
  obtain ⟨r, hr1, hr2⟩ := hx.1.meet _ hp _ hq
  rw [mem_singleton_iff] at hr1 hr2
  rw [← hr1, hr2]

/-- Proposition 4.1 (f): bracketing families all of whose members intersect generate the same
relation. -/
theorem gen_eq_of_meet (hF : IsBracketing F) (hG : IsBracketing G)
    (h : ∀ I ∈ F, ∀ J ∈ G, (I ∩ J).Nonempty) : gen F = gen G := by
  have hU : IsBracketing (F ∪ G) :=
    { nonempty := hF.nonempty.mono subset_union_left
      isSeg := fun I hI => hI.elim (hF.isSeg I) (hG.isSeg I)
      meet := by
        rintro I (hI | hI) J (hJ | hJ)
        · exact hF.meet I hI J hJ
        · exact h I hI J hJ
        · rw [inter_comm]; exact h J hJ I hI
        · exact hG.meet I hI J hJ
      narrow := fun c d hcd => by
        obtain ⟨K, hK, hne⟩ := hF.narrow c d hcd
        exact ⟨K, Or.inl hK, hne⟩ }
  have h1 := (gen_isRelation hU).eq_gen hF (subset_union_left.trans (subset_gen hU))
  have h2 := (gen_isRelation hU).eq_gen hG (subset_union_right.trans (subset_gen hU))
  rw [← h1, ← h2]

end MedianConvex
