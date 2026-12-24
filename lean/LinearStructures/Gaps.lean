import LinearStructures.Systems

/-!
# Gaps and the completed space (Section 4.2 of `linear-structures.tex`)

Pointed segments, their equivalence (Lemma 4.2), the completed set `S̄`, the maps `ι_λ`
(as a relation `Inc x p`: "the relation `x` is sent to the point `p`", which does not depend on
the line), their injectivity (Lemma 4.3), and the Common segment lemma (Lemma 4.4).
-/

namespace LinearStructures

open Set

variable {S : Type*}

/-- A pointed segment: a closed line `ρ` with a gap `y` of `ρ`. -/
def PSeg (Λ : Set (Set S)) : Type _ :=
  {q : Set S × Set (Set S) // IsClosedLine Λ q.1 ∧ RelP (Ivl Λ q.1) q.2 ∧ ∀ p, {p} ∉ q.2}

/-- Equivalence of pointed segments: a common closed segment that is an interval of both gaps,
on which they restrict to the same relation. -/
def PEq (Λ : Set (Set S)) (q q' : PSeg Λ) : Prop :=
  ∃ t, IsClosedLine Λ t ∧ t ⊆ q.1.1 ∧ t ⊆ q'.1.1 ∧ t ∈ q.1.2 ∧ t ∈ q'.1.2 ∧
    restr q.1.2 t = restr q'.1.2 t

/-- The completed set `S̄`: the points of `S` and the gaps of the system. -/
abbrev Comp (Λ : Set (Set S)) : Type _ := S ⊕ Quot (PEq Λ)

variable {Λ : Set (Set S)} {l m : Set S} {x y : Set (Set S)}

/-- A line is an interval of each relation on it... when it is a closed line. -/
theorem RelP.self_mem {r : Set S} (hr : IsClosedLine Λ r) (hy : RelP (Ivl Λ r) y) : r ∈ y := by
  obtain ⟨I, hI⟩ := hy.nonempty
  exact hy.cons I hI r hr.2 (hy.ivl I hI).subset

theorem RelP.restr_self {r : Set S} (hy : RelP (Ivl Λ r) y) : restr y r = y := by
  ext I; exact ⟨fun h => h.1, fun h => ⟨h, (hy.ivl I h).subset⟩⟩

/-- An interval of a gap is a closed line. -/
theorem IsLineSystem.closedLine_of_mem_gap (hΛ : IsLineSystem Λ) (hl : l ∈ Λ)
    (hx : RelP (Ivl Λ l) x) (hgap : ∀ p, {p} ∉ x) {I : Set S} (hI : I ∈ x) : IsClosedLine Λ I :=
  hΛ.closedLine_of_ivl hl (hx.ivl I hI)
    ((hx.ivl I hI).nontrivial_of_not_singleton fun p hp => hgap p (hp ▸ hI))

/-- The restriction of a relation on `l` to one of its intervals `r` that is a closed line is
a relation on `r`. -/
theorem IsLineSystem.restr_rel (hΛ : IsLineSystem Λ) (hl : l ∈ Λ) (hx : RelP (Ivl Λ l) x)
    {r : Set S} (hr : IsClosedLine Λ r) (hrx : r ∈ x) : RelP (Ivl Λ r) (restr x r) := by
  rw [hΛ.ivl_sub hl hr.1 (hx.ivl r hrx).subset]
  exact restr_isRel hx hrx

/-- The data of a pointed segment from a gap and one of its intervals. -/
theorem IsLineSystem.pseg_of (hΛ : IsLineSystem Λ) (hl : l ∈ Λ) (hx : RelP (Ivl Λ l) x)
    (hgap : ∀ p, {p} ∉ x) {r : Set S} (hr : r ∈ x) :
    IsClosedLine Λ r ∧ RelP (Ivl Λ r) (restr x r) ∧ ∀ p, {p} ∉ restr x r :=
  ⟨hΛ.closedLine_of_mem_gap hl hx hgap hr,
    hΛ.restr_rel hl hx (hΛ.closedLine_of_mem_gap hl hx hgap hr) hr, fun p hp => hgap p hp.1⟩

/-- Lemma 4.2: equivalence of pointed segments is an equivalence relation. -/
theorem IsLineSystem.pEq_equivalence (hΛ : IsLineSystem Λ) : Equivalence (PEq Λ) where
  refl := fun q => ⟨q.1.1, q.2.1, Subset.rfl, Subset.rfl, q.2.2.1.self_mem q.2.1,
    q.2.2.1.self_mem q.2.1, rfl⟩
  symm := fun ⟨t, ht, h1, h2, h3, h4, h5⟩ => ⟨t, ht, h2, h1, h4, h3, h5.symm⟩
  trans := by
    rintro ⟨⟨r, y⟩, hr, hy, hgy⟩ ⟨⟨r', y'⟩, hr', hy', hgy'⟩ ⟨⟨r'', y''⟩, hr'', hy'', hgy''⟩
      ⟨t, ht, h1, h2, h3, h4, h5⟩ ⟨t', ht', h1', h2', h3', h4', h5'⟩
    simp only at *
    have hmem : t ∩ t' ∈ y' := hy'.inter t h4 t' h3'
    have hcl : IsClosedLine Λ (t ∩ t') := hΛ.closedLine_of_mem_gap hr'.1 hy' hgy' hmem
    have e1 : t ∩ t' ∈ y := by
      have : t ∩ t' ∈ restr y' t := ⟨hmem, inter_subset_left⟩
      rw [← h5] at this; exact this.1
    have e2 : t ∩ t' ∈ y'' := by
      have : t ∩ t' ∈ restr y' t' := ⟨hmem, inter_subset_right⟩
      rw [h5'] at this; exact this.1
    refine ⟨t ∩ t', hcl, inter_subset_left.trans h1, inter_subset_right.trans h2', e1, e2, ?_⟩
    rw [← restr_restr (x := y) (inter_subset_left : t ∩ t' ⊆ t), h5,
      restr_restr (inter_subset_left : t ∩ t' ⊆ t),
      ← restr_restr (x := y') (inter_subset_right : t ∩ t' ⊆ t'), h5',
      restr_restr (inter_subset_right : t ∩ t' ⊆ t')]

theorem IsLineSystem.pEq_of_eq (hΛ : IsLineSystem Λ) {q q' : PSeg Λ}
    (h : Quot.mk (PEq Λ) q = Quot.mk (PEq Λ) q') : PEq Λ q q' :=
  hΛ.pEq_equivalence.eqvGen_iff.1 (Quot.eq.1 h)

/-- `ι`: the relation `x` is sent to the point `p` of the completed set.  A rooted relation is
sent to its root, and a gap to the class of the pointed segment it gives on any of its
intervals. -/
def Inc (Λ : Set (Set S)) (x : Set (Set S)) (p : Comp Λ) : Prop :=
  (∃ q, {q} ∈ x ∧ p = Sum.inl q) ∨
    ((∀ q, {q} ∉ x) ∧ ∃ q : PSeg Λ, q.1.1 ∈ x ∧ q.1.2 = restr x q.1.1 ∧
      p = Sum.inr (Quot.mk _ q))

theorem inc_inl_iff {q : S} : Inc Λ x (Sum.inl q) ↔ {q} ∈ x := by
  constructor
  · rintro (⟨q', hq', h⟩ | ⟨-, _, -, -, h⟩)
    · rw [Sum.inl.injEq] at h; rw [h]; exact hq'
    · exact absurd h (by simp)
  · exact fun h => Or.inl ⟨q, h, rfl⟩

/-- Every relation on a line is sent somewhere. -/
theorem IsLineSystem.inc_exists (hΛ : IsLineSystem Λ) (hl : l ∈ Λ) (hx : RelP (Ivl Λ l) x) :
    ∃ p, Inc Λ x p := by
  by_cases hroot : ∃ q, {q} ∈ x
  · obtain ⟨q, hq⟩ := hroot
    exact ⟨Sum.inl q, Or.inl ⟨q, hq, rfl⟩⟩
  · push Not at hroot
    obtain ⟨I, hI⟩ := hx.nonempty
    exact ⟨Sum.inr (Quot.mk _ ⟨(I, restr x I), hΛ.pseg_of hl hx hroot hI⟩),
      Or.inr ⟨hroot, _, hI, rfl, rfl⟩⟩

/-- A relation is sent to one point only. -/
theorem IsLineSystem.inc_unique (hΛ : IsLineSystem Λ) (hl : l ∈ Λ) (hx : RelP (Ivl Λ l) x)
    {p p' : Comp Λ} (h : Inc Λ x p) (h' : Inc Λ x p') : p = p' := by
  rcases h with ⟨q, hq, rfl⟩ | ⟨hgap, ⟨⟨r, y⟩, hq⟩, hr, hy, rfl⟩
  · rcases h' with ⟨q', hq', rfl⟩ | ⟨hgap, -⟩
    · rw [hx.root_unique (hΛ.ivSys hl) hq hq']
    · exact absurd hq (hgap q)
  · rcases h' with ⟨q', hq', rfl⟩ | ⟨-, ⟨⟨r', y'⟩, hq'⟩, hr', hy', rfl⟩
    · exact absurd hq' (hgap q')
    · simp only at hr hy hr' hy'
      subst hy hy'
      congr 1
      apply Quot.sound
      have hmem : r ∩ r' ∈ x := hx.inter r hr r' hr'
      refine ⟨r ∩ r', hΛ.closedLine_of_mem_gap hl hx hgap hmem, inter_subset_left,
        inter_subset_right, ⟨hmem, inter_subset_left⟩, ⟨hmem, inter_subset_right⟩, ?_⟩
      simp only
      rw [restr_restr inter_subset_left, restr_restr inter_subset_right]

/-- Lemma 4.3: each `ι_λ` is injective. -/
theorem IsLineSystem.inc_injective (hΛ : IsLineSystem Λ) (hl : l ∈ Λ) (hx : RelP (Ivl Λ l) x)
    (hy : RelP (Ivl Λ l) y) {p : Comp Λ} (h : Inc Λ x p) (h' : Inc Λ y p) : x = y := by
  have hP := hΛ.ivSys hl
  rcases h with ⟨q, hq, rfl⟩ | ⟨hgap, ⟨⟨r, u⟩, hq⟩, hr, hu, rfl⟩
  · rw [inc_inl_iff] at h'
    rw [hx.eq_pt hP hq, hy.eq_pt hP h']
  · rcases h' with ⟨q', hq', h⟩ | ⟨hgap', ⟨⟨r', u'⟩, hq'⟩, hr', hu', h⟩
    · exact absurd h (by simp)
    · simp only at hr hu hr' hu'
      subst hu hu'
      rw [Sum.inr.injEq] at h
      obtain ⟨t, ht, h1, h2, h3, h4, h5⟩ := hΛ.pEq_of_eq h
      simp only at h1 h2 h3 h4 h5
      rw [restr_restr h1, restr_restr h2] at h5
      exact restr_injective hP hx hy h3.1 h4.1 h5

/-- A gap is sent to the class of the pointed segment on any of its intervals. -/
theorem inc_gap (hgap : ∀ p, {p} ∉ x) (q : PSeg Λ) (h1 : q.1.1 ∈ x) (h2 : q.1.2 = restr x q.1.1) :
    Inc Λ x (Sum.inr (Quot.mk _ q)) := Or.inr ⟨hgap, q, h1, h2, rfl⟩

/-- Lemma 4.3, second statement: every point of the completed set is in the image of `ι_ρ` for
some closed line `ρ`, provided every point of `S` lies on a line. -/
theorem IsLineSystem.exists_inc_closed (hΛ : IsLineSystem Λ) (hon : ∀ q : S, ∃ l ∈ Λ, q ∈ l)
    (p : Comp Λ) : ∃ r y, IsClosedLine Λ r ∧ RelP (Ivl Λ r) y ∧ Inc Λ y p := by
  rcases p with q | g
  · obtain ⟨l, hl, hq⟩ := hon q
    obtain ⟨a, ha, b, hb, hab⟩ := hΛ.two l hl
    have : ∃ c ∈ l, c ≠ q := by
      by_cases h : a = q
      · exact ⟨b, hb, fun hbq => hab (h.trans hbq.symm)⟩
      · exact ⟨a, ha, h⟩
    obtain ⟨c, hc, hcq⟩ := this
    have hI : Ivl Λ l (between Λ l q c) := Or.inr ⟨q, hq, c, hc, hcq.symm, rfl⟩
    have hcl := hΛ.closedLine_of_ivl hl hI
      ⟨q, left_mem_between hq, c, right_mem_between hc, hcq.symm⟩
    have hqr : Ivl Λ (between Λ l q c) {q} := Or.inl ⟨q, left_mem_between hq, rfl⟩
    exact ⟨_, pt (Ivl Λ (between Λ l q c)) q, hcl, pt_isRel (hΛ.ivSys hcl.1) hqr,
      inc_inl_iff.2 ⟨hqr, rfl⟩⟩
  · induction g using Quot.ind with
    | mk q =>
      obtain ⟨⟨r, y⟩, hr, hy, hgap⟩ := q
      exact ⟨r, y, hr, hy, inc_gap hgap _ (hy.self_mem hr) hy.restr_self.symm⟩

/-- The relation on `l` with the same restriction to the common closed segment `t` as the
relation `w` on `m` is sent to the same point as `w` (second part of Lemma 4.4). -/
theorem IsLineSystem.inc_transfer (hΛ : IsLineSystem Λ) (hl : l ∈ Λ) (hm : m ∈ Λ) {t : Set S}
    (ht : IsClosedLine Λ t) (htl : t ⊆ l) {w : Set (Set S)}
    (hw : RelP (Ivl Λ m) w) (htw : t ∈ w) :
    RelP (Ivl Λ l) (gen (Ivl Λ l) (restr w t)) ∧ t ∈ gen (Ivl Λ l) (restr w t) ∧
      restr (gen (Ivl Λ l) (restr w t)) t = restr w t ∧
      ∀ p, Inc Λ w p → Inc Λ (gen (Ivl Λ l) (restr w t)) p := by
  have hPl := hΛ.ivSys hl
  have hPm := hΛ.ivSys hm
  have hrw : RelP (within (Ivl Λ l) t) (restr w t) := by
    rw [← hΛ.ivl_sub hl ht.1 htl]; exact hΛ.restr_rel hm hw ht htw
  obtain ⟨hg, htg, hres⟩ := restr_gen hPl (hΛ.ivl_of_closedLine hl ht htl) hrw
  refine ⟨hg, htg, hres, fun p hp => ?_⟩
  set w' := gen (Ivl Λ l) (restr w t) with hw'
  -- it is enough to find one point to which both are sent
  suffices h : ∃ p', Inc Λ w p' ∧ Inc Λ w' p' by
    obtain ⟨p', h1, h2⟩ := h
    rw [hΛ.inc_unique hm hw hp h1]; exact h2
  by_cases hroot : ∃ q, {q} ∈ w
  · obtain ⟨q, hq⟩ := hroot
    refine ⟨Sum.inl q, inc_inl_iff.2 hq, inc_inl_iff.2 ?_⟩
    have : {q} ∈ restr w t := (root_restr_iff hPm hw htw).2 hq
    rw [← hres] at this
    exact this.1
  · push Not at hroot
    have hroot' : ∀ q, {q} ∉ w' := fun q hq => by
      have : {q} ∈ restr w' t := (root_restr_iff hPl hg htg).2 hq
      rw [hres] at this
      exact hroot q this.1
    exact ⟨Sum.inr (Quot.mk _ ⟨(t, restr w t), hΛ.pseg_of hm hw hroot htw⟩),
      inc_gap hroot _ htw rfl, inc_gap hroot' _ htg hres.symm⟩

end LinearStructures
