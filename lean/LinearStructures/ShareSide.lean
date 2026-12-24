import LinearStructures.Hulls
import LinearStructures.Common
import LinearStructures.Completion

/-!
# Gaps that share a side (Section 6.3 of `linear-structures.tex`)

Proposition 6.3: the intervals of two gaps lie in a common hull relation exactly when the gaps
share a side.
-/

namespace LinearStructures

open Set

variable {S : Type*} {Λ : Set (Set S)} {l m : Set S} {x y : Set (Set S)}

/-- The points of the line `l` between `p` and the gap `x`. -/
def side (l : Set S) (p : S) (x : Set (Set S)) : Set S := {q | q ∈ l ∧ ∀ I ∈ x, p ∈ I → q ∈ I}

/-- A gap of the line `l`. -/
def IsGapOf (Λ : Set (Set S)) (l : Set S) (x : Set (Set S)) : Prop :=
  RelP (Ivl Λ l) x ∧ ∀ p, {p} ∉ x

/-- The gaps `x` of `l` and `y` of `m` share a side. -/
def ShareSide (l m : Set S) (x y : Set (Set S)) : Prop := ∃ p ∈ l, p ∈ m ∧ side l p x = side m p y

section Ordered

variable [LinearOrder S]

/-- `p` lies strictly below the relation `x`. -/
def Low (x : Set (Set S)) (p : S) : Prop := ∃ I ∈ x, ∀ q ∈ I, p < q

/-- `p` lies strictly above the relation `x`. -/
def High (x : Set (Set S)) (p : S) : Prop := ∃ I ∈ x, ∀ q ∈ I, q < p

theorem Low.mono {p q : S} (h : Low x p) (hq : q ≤ p) : Low x q :=
  let ⟨I, hI, h⟩ := h; ⟨I, hI, fun r hr => hq.trans_lt (h r hr)⟩

/-- A member with a low point contains everything of the line from there up to the relation. -/
theorem Low.exists_above {p : S} (h : Low x p) (hx : RelP (Iv l) x) {I : Set S} (hI : I ∈ x) :
    ∃ t ∈ I, p < t := by
  obtain ⟨J, hJ, h⟩ := h
  obtain ⟨t, ht, ht'⟩ := hx.meet (ivSys l) hI hJ
  exact ⟨t, ht, h t ht'⟩

theorem Iv.conv {I : Set S} (h : Iv l I) {a b c : S} (ha : a ∈ I) (hb : b ∈ I) (hc : c ∈ l)
    (h1 : a ≤ c) (h2 : c ≤ b) : c ∈ I := by
  obtain ⟨u, _, v, _, _, rfl⟩ := h
  exact ⟨⟨ha.1.1.trans h1, h2.trans hb.1.2⟩, hc⟩

theorem low_or_high (hx : RelP (Iv l) x) (hg : ∀ p, {p} ∉ x) {p : S} (hp : p ∈ l) :
    Low x p ∨ High x p := by
  by_contra hcon
  rw [not_or] at hcon
  refine hg p (hx.closed _ (iv_singleton hp) fun I hI => ⟨p, rfl, ?_⟩)
  have h1 : ∃ q ∈ I, q ≤ p := by
    by_contra h; push Not at h; exact hcon.1 ⟨I, hI, h⟩
  have h2 : ∃ q ∈ I, p ≤ q := by
    by_contra h; push Not at h; exact hcon.2 ⟨I, hI, h⟩
  obtain ⟨a, ha, h1⟩ := h1
  obtain ⟨b, hb, h2⟩ := h2
  exact (hx.ivl I hI).conv ha hb hp h1 h2

theorem not_low_high (hx : RelP (Iv l) x) {p : S} (h : Low x p) (h' : High x p) : False := by
  obtain ⟨J, hJ, h'⟩ := h'
  obtain ⟨t, ht, h1⟩ := h.exists_above hx hJ
  exact (h' t ht).asymm h1

/-- A member cut down to start at a low point. -/
theorem Low.exists_cut {p : S} (h : Low x p) (hx : RelP (Iv l) x) (hp : p ∈ l) {I : Set S}
    (hI : I ∈ x) : ∃ K ∈ x, p ∈ K ∧ (∀ q ∈ K, p ≤ q) ∧ ∀ q ∈ K, ∃ t ∈ I, q ≤ t := by
  obtain ⟨a, ha, b, hb, hab, rfl⟩ := hx.ivl I hI
  obtain ⟨t, ht, hpt⟩ := h.exists_above hx hI
  have hpb : p ≤ b := hpt.le.trans ht.1.2
  refine ⟨Icc p b ∩ l, hx.closed _ (iv_Icc hp hb hpb) fun J hJ => ?_, ⟨⟨le_rfl, hpb⟩, hp⟩,
    fun q hq => hq.1.1, fun q hq => ⟨b, ⟨⟨hab, le_rfl⟩, hb⟩, hq.1.2⟩⟩
  obtain ⟨r, hr, hpr⟩ := h.exists_above hx (hx.inter _ hI _ hJ)
  exact ⟨r, ⟨⟨hpr.le, hr.1.1.2⟩, hr.1.2⟩, hr.2⟩

theorem mem_side_iff (hx : RelP (Iv l) x) (hg : ∀ p, {p} ∉ x) {p : S} (hp : p ∈ l) (h : Low x p)
    {q : S} : q ∈ side l p x ↔ q ∈ l ∧ p ≤ q ∧ Low x q := by
  constructor
  · rintro ⟨hq, hs⟩
    obtain ⟨I, hI⟩ := hx.nonempty
    obtain ⟨K, hK, h1, h2, -⟩ := h.exists_cut hx hp hI
    refine ⟨hq, h2 q (hs K hK h1), (low_or_high hx hg hq).resolve_right ?_⟩
    rintro ⟨J, hJ, h3⟩
    obtain ⟨K, hK, h1, -, h4⟩ := h.exists_cut hx hp hJ
    obtain ⟨t, ht, h5⟩ := h4 q (hs K hK h1)
    exact (h3 t ht).not_ge h5
  · rintro ⟨hq, hpq, h1⟩
    refine ⟨hq, fun I hI hpI => ?_⟩
    obtain ⟨t, ht, h2⟩ := h1.exists_above hx hI
    exact (hx.ivl I hI).conv hpI ht hq hpq h2.le

end Ordered

/-- The reversed order realizes the same line. -/
theorem OrdLine.dual [LinearOrder S] (h : OrdLine Λ l) : OrdLine (S := Sᵒᵈ) Λ l := by
  intro n hn hn2
  refine (h n hn hn2).trans ?_
  exact ⟨fun h a ha b hb c hc h1 h2 => h b hb a ha c hc h2 h1,
    fun h a ha b hb c hc h1 h2 => h b hb a ha c hc h2 h1⟩

theorem mem_side_iff_high [LinearOrder S] (ho : OrdLine Λ l) (hx : IsGapOf Λ l x) {p : S}
    (hp : p ∈ l) (h : High x p) {q : S} : q ∈ side l p x ↔ q ∈ l ∧ q ≤ p ∧ High x q :=
  mem_side_iff (S := Sᵒᵈ) (l := l) (x := x) (p := p) (q := q)
    (by have := ho.dual.ivl_eq; exact this ▸ hx.1) hx.2 hp h

/-- An order of the line in which a given point is below a given gap. -/
theorem IsLineSystem.exists_ord_low (hΛ : IsLineSystem Λ) (hl : l ∈ Λ) (hx : IsGapOf Λ l x) {p : S}
    (hp : p ∈ l) : ∃ o : LinearOrder S, @OrdLine S o Λ l ∧ @Low S o x p := by
  obtain ⟨o, ho⟩ := hΛ.exists_ord hl
  have hx' : RelP (Iv l) x := ho.ivl_eq ▸ hx.1
  rcases low_or_high hx' hx.2 hp with h | h
  · exact ⟨o, ho, h⟩
  · exact ⟨inferInstanceAs (LinearOrder Sᵒᵈ), ho.dual, h⟩

/-- Every interval of a gap meets the side of `p`. -/
theorem IsLineSystem.side_meets (hΛ : IsLineSystem Λ) (hl : l ∈ Λ) (hx : IsGapOf Λ l x) {p : S}
    (hp : p ∈ l) {I : Set S} (hI : I ∈ x) : ∃ q ∈ side l p x, q ∈ I := by
  obtain ⟨o, ho, h⟩ := hΛ.exists_ord_low hl hx hp
  have hx' : RelP (Iv l) x := ho.ivl_eq ▸ hx.1
  by_cases hpI : p ∈ I
  · exact ⟨p, ⟨hp, fun _ _ h => h⟩, hpI⟩
  obtain ⟨a, ha, b, hb, hab, rfl⟩ := hx'.ivl I hI
  obtain ⟨t, ht, hpt⟩ := h.exists_above hx' hI
  have hpa : p < a := by
    by_contra hcon
    exact hpI ⟨⟨not_lt.1 hcon, hpt.le.trans ht.1.2⟩, hp⟩
  refine ⟨a, (mem_side_iff hx' hx.2 hp h).2 ⟨ha, hpa.le, ?_⟩, ⟨⟨le_rfl, hab⟩, ha⟩⟩
  refine (low_or_high hx' hx.2 ha).resolve_right ?_
  rintro ⟨J, hJ, h1⟩
  obtain ⟨r, hr, hr'⟩ := hx'.meet (LinearStructures.ivSys l) hI hJ
  exact (h1 r hr').not_ge hr.1.1

/-- The side of a point further in is determined by the side of `p`. -/
theorem IsLineSystem.side_tail (hΛ : IsLineSystem Λ) (hl : l ∈ Λ) (hx : IsGapOf Λ l x) {p q : S}
    (hp : p ∈ l) (hq : q ∈ side l p x) (hne : q ≠ p) :
    side l q x = {r | r ∈ side l p x ∧ r ≠ p ∧ q ∈ between Λ l p r} := by
  obtain ⟨o, ho, h⟩ := hΛ.exists_ord_low hl hx hp
  have hx' : RelP (Iv l) x := ho.ivl_eq ▸ hx.1
  have hq' := (mem_side_iff hx' hx.2 hp h).1 hq
  have hpq : p < q := lt_of_le_of_ne hq'.2.1 hne.symm
  ext r
  refine (mem_side_iff hx' hx.2 hq'.1 hq'.2.2).trans (Iff.trans ?_ (and_congr_left' (mem_side_iff hx' hx.2 hp h)).symm)
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, hpq.le.trans h2, h3⟩, (hpq.trans_le h2).ne', ?_⟩
    rw [ho.between_eq hp h1 (hpq.trans_le h2)]
    exact ⟨⟨hpq.le, h2⟩, hq'.1⟩
  · rintro ⟨⟨h1, h2, h3⟩, h4, h5⟩
    rw [ho.between_eq hp h1 (lt_of_le_of_ne h2 h4.symm)] at h5
    exact ⟨h1, h5.1.2, h3⟩

/-- Of two tails one contains the other. -/
theorem IsLineSystem.side_total (hΛ : IsLineSystem Λ) (hl : l ∈ Λ) (hx : IsGapOf Λ l x) {p q r : S}
    (hp : p ∈ l) (hq : q ∈ side l p x) (hr : r ∈ side l p x) : q ∈ side l r x ∨ r ∈ side l q x := by
  obtain ⟨o, ho, h⟩ := hΛ.exists_ord_low hl hx hp
  have hx' : RelP (Iv l) x := ho.ivl_eq ▸ hx.1
  have hq' := (mem_side_iff hx' hx.2 hp h).1 hq
  have hr' := (mem_side_iff hx' hx.2 hp h).1 hr
  rcases le_total q r with h1 | h1
  · exact Or.inr ((mem_side_iff hx' hx.2 hq'.1 hq'.2.2).2 ⟨hr'.1, h1, hr'.2.2⟩)
  · exact Or.inl ((mem_side_iff hx' hx.2 hr'.1 hr'.2.2).2 ⟨hq'.1, h1, hq'.2.2⟩)

/-- Shared sides have shared tails. -/
theorem IsLineSystem.side_tail_eq (hΛ : IsLineSystem Λ) (hs : Straight Λ) (hl : l ∈ Λ) (hm : m ∈ Λ)
    (hx : IsGapOf Λ l x) (hy : IsGapOf Λ m y) {p q : S} (hp : p ∈ l) (hp' : p ∈ m)
    (h : side l p x = side m p y) (hq : q ∈ side l p x) : side l q x = side m q y := by
  by_cases hne : q = p
  · rw [hne, h]
  rw [hΛ.side_tail hl hx hp hq hne, hΛ.side_tail hm hy hp' (h ▸ hq) hne, h]
  ext r
  refine and_congr_right fun hr => and_congr_right fun hrp => ?_
  have hr' : r ∈ side l p x := h ▸ hr
  rw [hΛ.between_eq_of_straight hs hl hm hp hr'.1 hp' hr.1 hrp.symm]

/-- Some interval of the gap has all its points on the side of `p` inside that side. -/
theorem IsLineSystem.exists_side_member (hΛ : IsLineSystem Λ) (hl : l ∈ Λ) (hx : IsGapOf Λ l x)
    {p : S} (hp : p ∈ l) :
    ∃ J ∈ x, ∀ t ∈ J, (t ∈ side l p x ∨ p ∈ side l t x) → t ∈ side l p x := by
  obtain ⟨o, ho, hlow⟩ := hΛ.exists_ord_low hl hx hp
  have hx' : RelP (Iv l) x := ho.ivl_eq ▸ hx.1
  obtain ⟨J₀, hJ₀⟩ := hx'.nonempty
  obtain ⟨J, hJ, _, hJ', -⟩ := hlow.exists_cut hx' hp hJ₀
  refine ⟨J, hJ, fun t ht h => h.elim id fun h => ?_⟩
  have htm : t ∈ l := (hx'.ivl J hJ).subset ht
  rcases low_or_high hx' hx.2 htm with h1 | h1
  · exact (mem_side_iff hx' hx.2 hp hlow).2 ⟨htm, hJ' t ht, h1⟩
  · exact (not_low_high hx' hlow ((mem_side_iff_high ho hx htm h1).1 h).2.2).elim

/-- An interval contains everything between two of its points. -/
theorem IsLineSystem.between_sub_ivl (hΛ : IsLineSystem Λ) (hl : l ∈ Λ) {I : Set S}
    (hI : Ivl Λ l I) {p t : S} (hp : p ∈ I) (ht : t ∈ I) (hne : p ≠ t) : between Λ l p t ⊆ I := by
  obtain ⟨o, ho⟩ := hΛ.exists_ord hl
  rw [ho.ivl_iff] at hI
  intro q hq
  rcases lt_or_gt_of_ne hne with h | h
  · rw [ho.between_eq (hI.subset hp) (hI.subset ht) h] at hq
    exact hI.conv hp ht hq.2 hq.1.1 hq.1.2
  · rw [between_comm, ho.between_eq (hI.subset ht) (hI.subset hp) h] at hq
    exact hI.conv ht hp hq.2 hq.1.1 hq.1.2

/-- One inclusion of the converse: if the intervals of the two gaps keep meeting on the sides of
`p`, the side of `p` in one line is contained in that in the other. -/
theorem IsLineSystem.side_sub (hΛ : IsLineSystem Λ) (hs : Straight Λ) (hl : l ∈ Λ) (hm : m ∈ Λ)
    (hx : IsGapOf Λ l x) (hy : IsGapOf Λ m y) {p : S} (hp : p ∈ l) (hp' : p ∈ m)
    (h : ∀ I ∈ x, ∀ J ∈ y, ∃ t ∈ I ∩ J, (t ∈ side l p x ∨ p ∈ side l t x) ∧
      (t ∈ side m p y ∨ p ∈ side m t y)) : side l p x ⊆ side m p y := by
  obtain ⟨o, ho, hlow⟩ := hΛ.exists_ord_low hl hx hp
  have hx' : RelP (Iv l) x := ho.ivl_eq ▸ hx.1
  intro q hq
  by_cases hne : q = p
  · rw [hne]; exact ⟨hp', fun _ _ h => h⟩
  have hq' := (mem_side_iff hx' hx.2 hp hlow).1 hq
  have hpq : p < q := lt_of_le_of_ne hq'.2.1 (Ne.symm hne)
  obtain ⟨I₀, hI₀⟩ := hx'.nonempty
  obtain ⟨I, hI, hqI, hI', -⟩ := hq'.2.2.exists_cut hx' hq'.1 hI₀
  obtain ⟨J, hJ, hJ'⟩ := hΛ.exists_side_member hm hy hp'
  obtain ⟨t, ⟨htI, htJ⟩, -, ht⟩ := h I hI J hJ
  have ht' := hJ' t htJ ht
  have htl : t ∈ l := (hx'.ivl I hI).subset htI
  have hpt : p < t := hpq.trans_le (hI' t htI)
  have hqb : q ∈ between Λ l p t := by
    rw [ho.between_eq hp htl hpt]; exact ⟨⟨hpq.le, hI' t htI⟩, hq'.1⟩
  rw [hΛ.between_eq_of_straight hs hl hm hp htl hp' ht'.1 hpt.ne] at hqb
  refine ⟨hqb.1, fun K hK hpK => ?_⟩
  exact hΛ.between_sub_ivl hm (hy.1.ivl K hK) hpK (ht'.2 K hK hpK) hpt.ne hqb

/-- If every interval of `x` meets every interval of `y`, they do so on one side of each. -/
theorem IsLineSystem.exists_type (hΛ : IsLineSystem Λ) (hl : l ∈ Λ) (hm : m ∈ Λ)
    (hx : IsGapOf Λ l x) (hy : IsGapOf Λ m y) (h : ∀ I ∈ x, ∀ J ∈ y, (I ∩ J).Nonempty) :
    ∃ p ∈ l, p ∈ m ∧ ∀ I ∈ x, ∀ J ∈ y, ∃ t ∈ I ∩ J, (t ∈ side l p x ∨ p ∈ side l t x) ∧
      (t ∈ side m p y ∨ p ∈ side m t y) := by
  -- the two classes of points of a line at a gap
  have key : ∀ {l : Set S} {x : Set (Set S)}, l ∈ Λ → IsGapOf Λ l x → ∃ f : S → Prop,
      ∀ s ∈ l, ∀ t ∈ l, (f s ↔ f t) → s ∈ side l t x ∨ t ∈ side l s x := by
    intro l x hl hx
    obtain ⟨o, ho⟩ := hΛ.exists_ord hl
    have hx' : RelP (Iv l) x := ho.ivl_eq ▸ hx.1
    refine ⟨fun s => Low x s, fun s hs t ht hst => ?_⟩
    by_cases h1 : Low x s
    · have h2 := hst.1 h1
      rcases le_total s t with h3 | h3
      · exact Or.inr ((mem_side_iff hx' hx.2 hs h1).2 ⟨ht, h3, h2⟩)
      · exact Or.inl ((mem_side_iff hx' hx.2 ht h2).2 ⟨hs, h3, h1⟩)
    · have h2 : ¬ Low x t := fun h => h1 (hst.2 h)
      have h1' := (low_or_high hx' hx.2 hs).resolve_left h1
      have h2' := (low_or_high hx' hx.2 ht).resolve_left h2
      rcases le_total s t with h3 | h3
      · exact Or.inl ((mem_side_iff_high ho hx ht h2').2 ⟨hs, h3, h1'⟩)
      · exact Or.inr ((mem_side_iff_high ho hx hs h1').2 ⟨ht, h3, h2'⟩)
  obtain ⟨f, hf⟩ := key hl hx
  obtain ⟨g, hg⟩ := key hm hy
  have : ∃ a b : Prop, ∀ I ∈ x, ∀ J ∈ y, ∃ t ∈ I ∩ J, (f t ↔ a) ∧ (g t ↔ b) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨I1, h1, J1, k1, e1⟩ := hcon True True
    obtain ⟨I2, h2, J2, k2, e2⟩ := hcon True False
    obtain ⟨I3, h3, J3, k3, e3⟩ := hcon False True
    obtain ⟨I4, h4, J4, k4, e4⟩ := hcon False False
    obtain ⟨t, ⟨⟨a1, a2⟩, a3, a4⟩, ⟨b1, b2⟩, b3, b4⟩ := h _
      (hx.1.inter _ (hx.1.inter _ h1 _ h2) _ (hx.1.inter _ h3 _ h4)) _
      (hy.1.inter _ (hy.1.inter _ k1 _ k2) _ (hy.1.inter _ k3 _ k4))
    have e1 := e1 t ⟨a1, b1⟩
    have e2 := e2 t ⟨a2, b2⟩
    have e3 := e3 t ⟨a3, b3⟩
    have e4 := e4 t ⟨a4, b4⟩
    by_cases hft : f t <;> by_cases hgt : g t <;> simp_all
  obtain ⟨a, b, hab⟩ := this
  obtain ⟨I, hI⟩ := hx.1.nonempty
  obtain ⟨J, hJ⟩ := hy.1.nonempty
  obtain ⟨p, ⟨hpI, hpJ⟩, ha, hb⟩ := hab I hI J hJ
  have hp := (hx.1.ivl I hI).subset hpI
  have hp' := (hy.1.ivl J hJ).subset hpJ
  refine ⟨p, hp, hp', fun I hI J hJ => ?_⟩
  obtain ⟨t, ht, ha', hb'⟩ := hab I hI J hJ
  exact ⟨t, ht, hf t ((hx.1.ivl I hI).subset ht.1) p hp (ha'.trans ha.symm),
    hg t ((hy.1.ivl J hJ).subset ht.2) p hp' (hb'.trans hb.symm)⟩

/-- Every interval of a gap in a straight system is a hull. -/
theorem IsLineSystem.isHull_of_mem_gap (hΛ : IsLineSystem Λ) (hs : Straight Λ) (hl : l ∈ Λ)
    (hx : IsGapOf Λ l x) {I : Set S} (hI : I ∈ x) : IsHull Λ I := by
  rcases hx.1.ivl I hI with ⟨p, _, rfl⟩ | ⟨a, ha, b, hb, hab, rfl⟩
  · exact isHull_singleton p
  · exact ⟨{a, b}, by simp, by simp, (hΛ.closed_convex hs (hΛ.joins_between hl ha hb hab)).2⟩

/-- Finite intersections of members of a relation. -/
theorem RelP.sInter_mem {P : Set S → Prop} (hx : RelP P x) {G : Set (Set S)} (hf : G.Finite)
    (hG : G ⊆ x) (hne : G.Nonempty) : ⋂₀ G ∈ x := by
  induction G, hf using Set.Finite.induction_on with
  | empty => exact (not_nonempty_empty hne).elim
  | @insert I G _ _ ih =>
    rcases G.eq_empty_or_nonempty with rfl | h
    · simpa using hG (mem_insert I ∅)
    · rw [sInter_insert]
      exact hx.inter _ (hG (mem_insert I G)) _ (ih ((subset_insert I G).trans hG) h)

/-- Proposition 6.3 (a): the intervals of a gap are centered, and no point is in all of them. -/
theorem IsLineSystem.gap_centered (hΛ : IsLineSystem Λ) (hl : l ∈ Λ) (hx : IsGapOf Λ l x) :
    Centered x ∧ ∀ z, HullRel Λ z → x ⊆ z → ∀ p, z ≠ hpt Λ p := by
  constructor
  · intro G hG hf
    rcases G.eq_empty_or_nonempty with rfl | h
    · obtain ⟨I, hI⟩ := hx.1.nonempty
      exact ((hΛ.ivSys hl).nonempty I (hx.1.ivl I hI)).mono (by simp)
    · exact (hΛ.ivSys hl).nonempty _ (hx.1.ivl _ (hx.1.sInter_mem hf hG h))
  · rintro _ _ h p rfl
    obtain ⟨I, hI⟩ := hx.1.nonempty
    refine hx.2 p (hx.1.closed _ (Or.inl ⟨p, (hx.1.ivl I hI).subset (h hI).2, rfl⟩) fun J hJ =>
      ⟨p, rfl, (h hJ).2⟩)

/-- Proposition 6.3 (b): some hull relation contains the intervals of both gaps exactly when the
gaps share a side.  Density is not needed. -/
theorem IsLineSystem.share_side_iff (hΛ : IsLineSystem Λ) (hs : Straight Λ) (hl : l ∈ Λ)
    (hm : m ∈ Λ) (hx : IsGapOf Λ l x) (hy : IsGapOf Λ m y) :
    (∃ z, HullRel Λ z ∧ x ⊆ z ∧ y ⊆ z) ↔ ShareSide l m x y := by
  constructor
  · rintro ⟨z, hz, h1, h2⟩
    have h : ∀ I ∈ x, ∀ J ∈ y, (I ∩ J).Nonempty := fun I hI J hJ => by
      simpa using hz.prop.2 {I, J} (pair_subset (h1 hI) (h2 hJ)) (by simp)
    obtain ⟨p, hp, hp', h⟩ := hΛ.exists_type hl hm hx hy h
    refine ⟨p, hp, hp', (hΛ.side_sub hs hl hm hx hy hp hp' h).antisymm
      (hΛ.side_sub hs hm hl hy hx hp' hp fun J hJ I hI => ?_)⟩
    obtain ⟨t, ht, h3, h4⟩ := h I hI J hJ
    exact ⟨t, ht.symm, h4, h3⟩
  · rintro ⟨p, hp, hp', h⟩
    have hmeet : ∀ I ∈ x, ∀ J ∈ y, (I ∩ J).Nonempty := by
      intro I hI J hJ
      obtain ⟨q, hq, hqI⟩ := hΛ.side_meets hl hx hp hI
      obtain ⟨r, hr, hrJ⟩ := hΛ.side_meets hm hy hp' hJ
      have hr' : r ∈ side l p x := h ▸ hr
      rcases hΛ.side_total hl hx hp hq hr' with h1 | h1
      · rw [hΛ.side_tail_eq hs hl hm hx hy hp hp' h hr'] at h1
        exact ⟨q, hqI, h1.2 J hJ hrJ⟩
      · exact ⟨r, h1.2 I hI hqI, hrJ⟩
    obtain ⟨z, h1, h2⟩ := exists_hullRel (Λ := Λ) (F := x ∪ y) (by
      rintro H (hH | hH)
      exacts [hΛ.isHull_of_mem_gap hs hl hx hH, hΛ.isHull_of_mem_gap hs hm hy hH]) (by
      intro G hG hf
      obtain ⟨I₀, hI₀⟩ := hx.1.nonempty
      obtain ⟨J₀, hJ₀⟩ := hy.1.nonempty
      have hI := hx.1.sInter_mem (G := insert I₀ (G ∩ x)) ((hf.inter_of_left x).insert I₀)
        (insert_subset hI₀ inter_subset_right) (insert_nonempty _ _)
      have hJ := hy.1.sInter_mem (G := insert J₀ (G ∩ y)) ((hf.inter_of_left y).insert J₀)
        (insert_subset hJ₀ inter_subset_right) (insert_nonempty _ _)
      obtain ⟨t, ht1, ht2⟩ := hmeet _ hI _ hJ
      refine ⟨t, fun K hK => ?_⟩
      rcases hG hK with h | h
      · exact ht1 K (Or.inr ⟨hK, h⟩)
      · exact ht2 K (Or.inr ⟨hK, h⟩))
    exact ⟨z, h2, subset_union_left.trans h1, subset_union_right.trans h1⟩

end LinearStructures
