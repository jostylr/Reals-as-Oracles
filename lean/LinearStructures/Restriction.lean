import Mathlib

/-!
# Relations and restriction to a segment, order-free
(Sections 3 and 4.1 of `linear-structures.tex`)

The intervals of a line are given here by a predicate `P` on sets of points with the few
properties that the arguments use (`IvSys`): an interval is not empty, its points are
intervals, two intersecting intervals intersect in an interval, three pairwise intersecting
intervals have a common point, and two disjoint intervals have "facing ends": two distinct
points that lie in every interval meeting both.  A relation is a closed interval filter.

Nothing here mentions an order.  `Relative.lean` shows that the intervals of a linearly ordered
set have these properties.
-/

namespace LinearStructures

open Set

variable {S : Type*}

/-- The properties of the intervals of a line that the theory of relations uses. -/
structure IvSys (P : Set S → Prop) : Prop where
  nonempty : ∀ I, P I → I.Nonempty
  single : ∀ I, P I → ∀ p ∈ I, P {p}
  inter : ∀ I J, P I → P J → (I ∩ J).Nonempty → P (I ∩ J)
  helly : ∀ I J K, P I → P J → P K → (I ∩ J).Nonempty → (J ∩ K).Nonempty → (I ∩ K).Nonempty →
    (I ∩ J ∩ K).Nonempty
  facing : ∀ I J, P I → P J → I ∩ J = ∅ →
    ∃ b c, b ≠ c ∧ ∀ K, P K → (K ∩ I).Nonempty → (K ∩ J).Nonempty → b ∈ K ∧ c ∈ K

/-- A relation: a closed interval filter. -/
structure RelP (P : Set S → Prop) (x : Set (Set S)) : Prop where
  nonempty : x.Nonempty
  ivl : ∀ I ∈ x, P I
  /-- Consistency. -/
  cons : ∀ I ∈ x, ∀ J, P J → I ⊆ J → J ∈ x
  /-- Intersection. -/
  inter : ∀ I ∈ x, ∀ J ∈ x, I ∩ J ∈ x
  /-- Closed. -/
  closed : ∀ I, P I → (∀ J ∈ x, (I ∩ J).Nonempty) → I ∈ x

/-- A bracketing family: pairwise intersecting intervals with no two distinct points in every
member. -/
structure Bracketing (P : Set S → Prop) (F : Set (Set S)) : Prop where
  nonempty : F.Nonempty
  ivl : ∀ I ∈ F, P I
  meet : ∀ I ∈ F, ∀ J ∈ F, (I ∩ J).Nonempty
  narrow : ∀ u v, (∀ I ∈ F, u ∈ I ∧ v ∈ I) → u = v

/-- The intervals that intersect every member of `F`. -/
def gen (P : Set S → Prop) (F : Set (Set S)) : Set (Set S) :=
  {I | P I ∧ ∀ J ∈ F, (I ∩ J).Nonempty}

/-- `y` is between `x` and `z`: every interval of both `x` and `z` is an interval of `y`. -/
def Bet (x y z : Set (Set S)) : Prop := ∀ I, I ∈ x → I ∈ z → I ∈ y

/-- The intervals of `x` contained in `R`. -/
def restr (x : Set (Set S)) (R : Set S) : Set (Set S) := {I | I ∈ x ∧ I ⊆ R}

variable {P : Set S → Prop} {x y z F : Set (Set S)}

theorem RelP.meet (hP : IvSys P) (hx : RelP P x) {I J : Set S} (hI : I ∈ x) (hJ : J ∈ x) :
    (I ∩ J).Nonempty := hP.nonempty _ (hx.ivl _ (hx.inter I hI J hJ))

/-- A relation is a bracketing family. -/
theorem RelP.bracketing (hP : IvSys P) (hx : RelP P x) : Bracketing P x where
  nonempty := hx.nonempty
  ivl := hx.ivl
  meet := fun I hI J hJ => hx.meet hP hI hJ
  narrow := fun u v h => by
    obtain ⟨I, hI⟩ := hx.nonempty
    have hu : {u} ∈ x := hx.closed _ (hP.single I (hx.ivl I hI) u (h I hI).1) fun J hJ =>
      ⟨u, rfl, (h J hJ).1⟩
    have hv : {v} ∈ x := hx.closed _ (hP.single I (hx.ivl I hI) v (h I hI).2) fun J hJ =>
      ⟨v, rfl, (h J hJ).2⟩
    obtain ⟨w, hw, hw'⟩ := hx.meet hP hu hv
    rw [mem_singleton_iff] at hw hw'
    rw [← hw, hw']

theorem Bracketing.subset_gen (hF : Bracketing P F) : F ⊆ gen P F :=
  fun I hI => ⟨hF.ivl I hI, fun J hJ => hF.meet I hI J hJ⟩

/-- Two intervals that both meet every member of a bracketing family intersect. -/
theorem Bracketing.inter_nonempty (hP : IvSys P) (hF : Bracketing P F) {I J : Set S} (hI : P I)
    (hJ : P J) (hIF : ∀ K ∈ F, (K ∩ I).Nonempty) (hJF : ∀ K ∈ F, (K ∩ J).Nonempty) :
    (I ∩ J).Nonempty := by
  by_contra hne
  obtain ⟨b, c, hbc, h⟩ := hP.facing I J hI hJ (not_nonempty_iff_eq_empty.1 hne)
  exact hbc (hF.narrow b c fun K hK => h K (hF.ivl K hK) (hIF K hK) (hJF K hK))

/-- Generation: the intervals that intersect every member of a bracketing family form a
relation. -/
theorem gen_isRel (hP : IvSys P) (hF : Bracketing P F) : RelP P (gen P F) where
  nonempty := let ⟨I, hI⟩ := hF.nonempty; ⟨I, hF.subset_gen hI⟩
  ivl := fun I hI => hI.1
  cons := fun I hI J hJ hIJ => ⟨hJ, fun K hK => (hI.2 K hK).mono (inter_subset_inter_left _ hIJ)⟩
  inter := fun I hI J hJ => by
    have hIJ : (I ∩ J).Nonempty := hF.inter_nonempty hP hI.1 hJ.1
      (fun K hK => by rw [inter_comm]; exact hI.2 K hK)
      (fun K hK => by rw [inter_comm]; exact hJ.2 K hK)
    exact ⟨hP.inter I J hI.1 hJ.1 hIJ, fun K hK =>
      hP.helly I J K hI.1 hJ.1 (hF.ivl K hK) hIJ (hJ.2 K hK) (hI.2 K hK)⟩
  closed := fun I hI h => ⟨hI, fun J hJ => h J (hF.subset_gen hJ)⟩

/-- Generation, uniqueness: a relation that contains a bracketing family is the one it
generates. -/
theorem gen_unique (hP : IvSys P) (hF : Bracketing P F) (hz : RelP P z) (hFz : F ⊆ z) :
    z = gen P F := by
  ext I
  constructor
  · exact fun hI => ⟨hz.ivl I hI, fun J hJ => hz.meet hP hI (hFz hJ)⟩
  · intro hI
    refine hz.closed I hI.1 fun Z hZ => ?_
    exact hF.inter_nonempty hP hI.1 (hz.ivl Z hZ)
      (fun K hK => by rw [inter_comm]; exact hI.2 K hK) (fun K hK => hz.meet hP (hFz hK) hZ)

/-- A relation contained in a relation is equal to it. -/
theorem RelP.eq_of_subset (hP : IvSys P) (hx : RelP P x) (hy : RelP P y) (h : x ⊆ y) : x = y :=
  Subset.antisymm h fun J hJ => hx.closed J (hy.ivl J hJ) fun _ hK => hy.meet hP hJ (h hK)

/-- The point filter `p̂`: the intervals that contain `p`. -/
def pt (P : Set S → Prop) (p : S) : Set (Set S) := {I | P I ∧ p ∈ I}

theorem pt_isRel (hP : IvSys P) {p : S} (hp : P {p}) : RelP P (pt P p) where
  nonempty := ⟨{p}, hp, rfl⟩
  ivl := fun I hI => hI.1
  cons := fun I hI J hJ h => ⟨hJ, h hI.2⟩
  inter := fun I hI J hJ => ⟨hP.inter I J hI.1 hJ.1 ⟨p, hI.2, hJ.2⟩, hI.2, hJ.2⟩
  closed := fun I hI h => by
    obtain ⟨q, hq, hq'⟩ := h {p} ⟨hp, rfl⟩
    rw [mem_singleton_iff] at hq'
    exact ⟨hI, hq' ▸ hq⟩

/-- A relation that contains the singleton `p ∣ p` is the point filter. -/
theorem RelP.eq_pt (hP : IvSys P) (hx : RelP P x) {p : S} (hp : {p} ∈ x) : x = pt P p := by
  ext I
  constructor
  · intro hI
    obtain ⟨q, hq, hq'⟩ := hx.meet hP hI hp
    rw [mem_singleton_iff] at hq'
    exact ⟨hx.ivl I hI, hq' ▸ hq⟩
  · rintro ⟨hI, hpI⟩
    exact hx.cons _ hp I hI (singleton_subset_iff.2 hpI)

/-- A relation has at most one root. -/
theorem RelP.root_unique (hP : IvSys P) (hx : RelP P x) {p q : S} (hp : {p} ∈ x) (hq : {q} ∈ x) :
    p = q := by
  obtain ⟨w, hw, hw'⟩ := hx.meet hP hp hq
  rw [mem_singleton_iff] at hw hw'
  rw [← hw, hw']

/-! ### Restriction to a segment (Lemma 4.1) -/

/-- The intervals contained in `R`. -/
def within (P : Set S → Prop) (R : Set S) : Set S → Prop := fun I => P I ∧ I ⊆ R

theorem IvSys.within (hP : IvSys P) (R : Set S) : IvSys (within P R) where
  nonempty := fun I hI => hP.nonempty I hI.1
  single := fun I hI p hp => ⟨hP.single I hI.1 p hp, singleton_subset_iff.2 (hI.2 hp)⟩
  inter := fun I J hI hJ h => ⟨hP.inter I J hI.1 hJ.1 h, inter_subset_left.trans hI.2⟩
  helly := fun I J K hI hJ hK => hP.helly I J K hI.1 hJ.1 hK.1
  facing := fun I J hI hJ h => by
    obtain ⟨b, c, hbc, hK⟩ := hP.facing I J hI.1 hJ.1 h
    exact ⟨b, c, hbc, fun K hK' => hK K hK'.1⟩

/-- Lemma 4.1: the restriction of a relation to one of its intervals is a relation on that
interval. -/
theorem restr_isRel (hx : RelP P x) {R : Set S} (hR : R ∈ x) :
    RelP (within P R) (restr x R) where
  nonempty := ⟨R, hR, Subset.rfl⟩
  ivl := fun I hI => ⟨hx.ivl I hI.1, hI.2⟩
  cons := fun I hI J hJ h => ⟨hx.cons I hI.1 J hJ.1 h, hJ.2⟩
  inter := fun I hI J hJ => ⟨hx.inter I hI.1 J hJ.1, inter_subset_left.trans hI.2⟩
  closed := fun J hJ h => ⟨hx.closed J hJ.1 fun K hK =>
    (h (K ∩ R) ⟨hx.inter K hK R hR, inter_subset_right⟩).mono
      (inter_subset_inter_right _ inter_subset_left), hJ.2⟩

/-- A relation on the segment `R` is a bracketing family of the whole line. -/
theorem RelP.bracketing_of_within (hP : IvSys P) {R : Set S} (hy : RelP (within P R) y) :
    Bracketing P y :=
  let h := hy.bracketing (hP.within R)
  ⟨h.nonempty, fun I hI => (h.ivl I hI).1, h.meet, h.narrow⟩

theorem RelP.mem_of_within {R : Set S} (hR : P R) (hy : RelP (within P R) y) : R ∈ y := by
  obtain ⟨I, hI⟩ := hy.nonempty
  exact hy.cons I hI R ⟨hR, Subset.rfl⟩ (hy.ivl I hI).2

/-- Lemma 4.1: the relation of the line that extends a relation `y` on the segment `R` has `R`
as an interval and restricts to `y`. -/
theorem restr_gen (hP : IvSys P) {R : Set S} (hR : P R) (hy : RelP (within P R) y) :
    RelP P (gen P y) ∧ R ∈ gen P y ∧ restr (gen P y) R = y := by
  have hb := hy.bracketing_of_within hP
  have hg := gen_isRel hP hb
  have hRg : R ∈ gen P y := hb.subset_gen (hy.mem_of_within hR)
  refine ⟨hg, hRg, ?_⟩
  refine (RelP.eq_of_subset (hP.within R) hy (restr_isRel hg hRg) fun I hI => ?_).symm
  exact ⟨hb.subset_gen hI, (hy.ivl I hI).2⟩

/-- Lemma 4.1: a relation is generated by its restriction to any of its intervals. -/
theorem gen_restr (hP : IvSys P) (hx : RelP P x) {R : Set S} (hR : R ∈ x) :
    gen P (restr x R) = x :=
  (gen_unique hP ((restr_isRel hx hR).bracketing_of_within hP) hx fun _ hI => hI.1).symm

/-- Lemma 4.1: restriction is injective. -/
theorem restr_injective (hP : IvSys P) (hx : RelP P x) (hy : RelP P y) {R : Set S} (hRx : R ∈ x)
    (hRy : R ∈ y) (h : restr x R = restr y R) : x = y := by
  rw [← gen_restr hP hx hRx, ← gen_restr hP hy hRy, h]

/-- Lemma 4.1: restriction preserves betweenness in both directions. -/
theorem bet_restr_iff (hy : RelP P y) {R : Set S} (hRx : R ∈ x) (hRz : R ∈ z) (hx : RelP P x)
    (hz : RelP P z) : Bet (restr x R) (restr y R) (restr z R) ↔ Bet x y z := by
  constructor
  · intro h I hIx hIz
    have := h (I ∩ R) ⟨hx.inter I hIx R hRx, inter_subset_right⟩
      ⟨hz.inter I hIz R hRz, inter_subset_right⟩
    exact hy.cons _ this.1 I (hx.ivl I hIx) inter_subset_left
  · exact fun h I hIx hIz => ⟨h I hIx.1 hIz.1, hIx.2⟩

/-- Lemma 4.1: a relation is rooted exactly when its restriction is, at the same point. -/
theorem root_restr_iff (hP : IvSys P) (hx : RelP P x) {R : Set S} (hR : R ∈ x) {p : S} :
    {p} ∈ restr x R ↔ {p} ∈ x := by
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  obtain ⟨q, hq, hqR⟩ := hx.meet hP h hR
  rw [mem_singleton_iff] at hq
  exact singleton_subset_iff.2 (hq ▸ hqR)

theorem restr_restr {R T : Set S} (h : T ⊆ R) : restr (restr x R) T = restr x T := by
  ext I
  exact ⟨fun hI => ⟨hI.1.1, hI.2⟩, fun hI => ⟨⟨hI.1, hI.2.trans h⟩, hI.2⟩⟩

theorem within_within {R T : Set S} (h : T ⊆ R) : within (within P R) T = within P T := by
  funext I
  exact propext ⟨fun hI => ⟨hI.1.1, hI.2⟩, fun hI => ⟨⟨hI.1, hI.2.trans h⟩, hI.2⟩⟩

end LinearStructures
