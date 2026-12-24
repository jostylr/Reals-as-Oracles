import LinearStructures.Restriction

/-!
# Relations on a linearly ordered line
(the facts quoted at the start of Section 4 of `linear-structures.tex`)

A line is a set `L` of points of a linearly ordered type.  Its intervals are the sets
`Icc a b ∩ L` with ends in `L`.  They have the properties `IvSys`, so the order-free theory of
`Restriction.lean` applies.  The relations on `L` are linearly ordered, betweenness of relations
is betweenness in that order, a rooted relation lies between two distinct relations of a dense
line, and families of relations that lie below one another have a relation between them (the
least upper bound property).
-/

namespace LinearStructures

open Set

variable {S : Type*} [LinearOrder S] {L : Set S}

/-- An interval of the line `L`. -/
def Iv (L : Set S) (I : Set S) : Prop := ∃ a ∈ L, ∃ b ∈ L, a ≤ b ∧ I = Icc a b ∩ L

theorem iv_Icc {a b : S} (ha : a ∈ L) (hb : b ∈ L) (h : a ≤ b) : Iv L (Icc a b ∩ L) :=
  ⟨a, ha, b, hb, h, rfl⟩

theorem Iv.subset {I : Set S} (h : Iv L I) : I ⊆ L := by
  obtain ⟨a, -, b, -, -, rfl⟩ := h; exact inter_subset_right

theorem iv_singleton {p : S} (hp : p ∈ L) : Iv L {p} :=
  ⟨p, hp, p, hp, le_rfl, by ext q; simp only [mem_singleton_iff, mem_inter_iff, mem_Icc]; grind⟩

/-- Two disjoint intervals lie one entirely below the other. -/
theorem Iv.disjoint_cases {I J : Set S} (hI : Iv L I) (hJ : Iv L J) (h : I ∩ J = ∅) :
    (∀ p ∈ I, ∀ q ∈ J, p < q) ∨ (∀ p ∈ I, ∀ q ∈ J, q < p) := by
  obtain ⟨a, ha, b, hb, hab, rfl⟩ := hI
  obtain ⟨c, hc, d, hd, hcd, rfl⟩ := hJ
  by_cases h1 : b < c
  · left; intro p hp q hq; exact lt_of_le_of_lt hp.1.2 (lt_of_lt_of_le h1 hq.1.1)
  by_cases h2 : d < a
  · right; intro p hp q hq; exact lt_of_le_of_lt hq.1.2 (lt_of_lt_of_le h2 hp.1.1)
  exfalso
  push Not at h1 h2
  have hm : max a c ∈ (Icc a b ∩ L) ∩ (Icc c d ∩ L) := by
    refine ⟨⟨⟨le_max_left _ _, max_le hab h1⟩, ?_⟩, ⟨⟨le_max_right _ _, max_le h2 hcd⟩, ?_⟩⟩ <;>
    · rcases max_choice a c with h | h <;> rw [h] <;> assumption
  rw [h] at hm
  exact hm

/-- The intervals of a linearly ordered line have the properties used by the theory of
relations. -/
theorem ivSys (L : Set S) : IvSys (Iv L) where
  nonempty := by
    rintro _ ⟨a, ha, b, hb, hab, rfl⟩
    exact ⟨a, ⟨le_rfl, hab⟩, ha⟩
  single := fun I hI p hp => iv_singleton (hI.subset hp)
  inter := by
    rintro _ _ ⟨a, ha, b, hb, hab, rfl⟩ ⟨c, hc, d, hd, hcd, rfl⟩ ⟨p, hp1, hp2⟩
    refine ⟨max a c, ?_, min b d, ?_, ?_, ?_⟩
    · rcases max_choice a c with h | h <;> rw [h] <;> assumption
    · rcases min_choice b d with h | h <;> rw [h] <;> assumption
    · exact le_trans (max_le hp1.1.1 hp2.1.1) (le_min hp1.1.2 hp2.1.2)
    · ext q; simp only [mem_inter_iff, mem_Icc, max_le_iff, le_min_iff]; tauto
  helly := by
    rintro _ _ _ ⟨a, ha, b, hb, hab, rfl⟩ ⟨c, hc, d, hd, hcd, rfl⟩ ⟨e, he, f, hf, hef, rfl⟩
      ⟨p, hp1, hp2⟩ ⟨q, hq1, hq2⟩ ⟨r, hr1, hr2⟩
    have hmL : max a (max c e) ∈ L := by
      rcases max_choice a (max c e) with h | h <;> rw [h]
      · exact ha
      · rcases max_choice c e with h | h <;> rw [h] <;> assumption
    refine ⟨max a (max c e), ⟨⟨⟨le_max_left _ _, ?_⟩, hmL⟩, ⟨⟨?_, ?_⟩, hmL⟩⟩, ⟨⟨?_, ?_⟩, hmL⟩⟩
    · exact max_le hab (max_le (hp2.1.1.trans hp1.1.2) (hr2.1.1.trans hr1.1.2))
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact max_le (hp1.1.1.trans hp2.1.2) (max_le hcd (hq2.1.1.trans hq1.1.2))
    · exact (le_max_right _ _).trans (le_max_right _ _)
    · exact max_le (hr1.1.1.trans hr2.1.2) (max_le (hq1.1.1.trans hq2.1.2) hef)
  facing := by
    rintro _ _ ⟨a, ha, b, hb, hab, rfl⟩ ⟨c, hc, d, hd, hcd, rfl⟩ h
    rcases (iv_Icc ha hb hab).disjoint_cases (iv_Icc hc hd hcd) h with h1 | h1
    · have hbc : b < c := h1 b ⟨⟨hab, le_rfl⟩, hb⟩ c ⟨⟨le_rfl, hcd⟩, hc⟩
      refine ⟨b, c, hbc.ne, ?_⟩
      rintro _ ⟨e, he, f, hf, hef, rfl⟩ ⟨p, hp1, hp2⟩ ⟨q, hq1, hq2⟩
      exact ⟨⟨⟨hp1.1.1.trans hp2.1.2, hbc.le.trans (hq2.1.1.trans hq1.1.2)⟩, hb⟩,
        ⟨(hp1.1.1.trans hp2.1.2).trans hbc.le, hq2.1.1.trans hq1.1.2⟩, hc⟩
    · have hda : d < a := h1 a ⟨⟨le_rfl, hab⟩, ha⟩ d ⟨⟨hcd, le_rfl⟩, hd⟩
      refine ⟨d, a, hda.ne, ?_⟩
      rintro _ ⟨e, he, f, hf, hef, rfl⟩ ⟨p, hp1, hp2⟩ ⟨q, hq1, hq2⟩
      exact ⟨⟨⟨hq1.1.1.trans hq2.1.2, hda.le.trans (hp2.1.1.trans hp1.1.2)⟩, hd⟩,
        ⟨(hq1.1.1.trans hq2.1.2).trans hda.le, hp2.1.1.trans hp1.1.2⟩, ha⟩

/-! ### The order of the relations -/

/-- `x` lies strictly below `y`: some interval of `x` lies entirely below some interval of
`y`. -/
def RLt (x y : Set (Set S)) : Prop := ∃ I ∈ x, ∃ J ∈ y, ∀ p ∈ I, ∀ q ∈ J, p < q

variable {x y z : Set (Set S)}

theorem rlt_asymm (hx : RelP (Iv L) x) (hy : RelP (Iv L) y) (h : RLt x y) : ¬ RLt y x := by
  rintro ⟨J', hJ', I', hI', h'⟩
  obtain ⟨I, hI, J, hJ, h⟩ := h
  obtain ⟨p, hp, hp'⟩ := hx.meet (ivSys L) hI hI'
  obtain ⟨q, hq, hq'⟩ := hy.meet (ivSys L) hJ hJ'
  exact lt_asymm (h p hp q hq) (h' q hq' p hp')

theorem rlt_irrefl (hx : RelP (Iv L) x) : ¬ RLt x x := fun h => rlt_asymm hx hx h h

theorem rlt_trans (hy : RelP (Iv L) y) (h : RLt x y) (h' : RLt y z) : RLt x z := by
  obtain ⟨I, hI, J, hJ, h⟩ := h
  obtain ⟨J', hJ', K, hK, h'⟩ := h'
  obtain ⟨q, hq, hq'⟩ := hy.meet (ivSys L) hJ hJ'
  exact ⟨I, hI, K, hK, fun p hp r hr => (h p hp q hq).trans (h' q hq' r hr)⟩

theorem rlt_trichotomy (hx : RelP (Iv L) x) (hy : RelP (Iv L) y) (hne : x ≠ y) :
    RLt x y ∨ RLt y x := by
  by_contra hcon
  push Not at hcon
  apply hne
  refine RelP.eq_of_subset (ivSys L) hx hy fun I hI => hy.closed I (hx.ivl I hI) fun J hJ => ?_
  by_contra hemp
  rcases (hx.ivl I hI).disjoint_cases (hy.ivl J hJ) (not_nonempty_iff_eq_empty.1 hemp) with h | h
  · exact hcon.1 ⟨I, hI, J, hJ, h⟩
  · exact hcon.2 ⟨J, hJ, I, hI, fun q hq p hp => h p hp q hq⟩

/-- `x ≤ y` and `y < z` give `x < z`. -/
theorem rlt_of_not_rlt_of_rlt (hx : RelP (Iv L) x) (hy : RelP (Iv L) y) (h : ¬ RLt y x)
    (h' : RLt y z) : RLt x z := by
  by_cases hxy : x = y
  · rw [hxy]; exact h'
  · rcases rlt_trichotomy hx hy hxy with h1 | h1
    · exact rlt_trans hy h1 h'
    · exact absurd h1 h

/-- `x < y` and `y ≤ z` give `x < z`. -/
theorem rlt_of_rlt_of_not_rlt (hy : RelP (Iv L) y) (hz : RelP (Iv L) z) (h : RLt x y)
    (h' : ¬ RLt z y) : RLt x z := by
  by_cases hyz : y = z
  · rw [← hyz]; exact h
  · rcases rlt_trichotomy hy hz hyz with h1 | h1
    · exact rlt_trans hy h h1
    · exact absurd h1 h'

/-- `≤` is transitive. -/
theorem not_rlt_trans (hx : RelP (Iv L) x) (hy : RelP (Iv L) y)
    (h : ¬ RLt y x) (h' : ¬ RLt z y) : ¬ RLt z x := fun hzx =>
  h' (rlt_of_rlt_of_not_rlt hx hy hzx h)

/-- Betweenness of relations is betweenness in their order. -/
theorem bet_iff (hx : RelP (Iv L) x) (hy : RelP (Iv L) y) (hz : RelP (Iv L) z) :
    Bet x y z ↔ (¬ RLt y x ∧ ¬ RLt z y) ∨ (¬ RLt y z ∧ ¬ RLt x y) := by
  constructor
  · intro hb
    by_contra hcon
    push Not at hcon
    -- `y` is strictly below both, or strictly above both
    have key : ∀ {x z : Set (Set S)}, RelP (Iv L) x → RelP (Iv L) z → Bet x y z →
        ¬ (RLt y x ∧ RLt y z) ∧ ¬ (RLt x y ∧ RLt z y) := by
      intro x z hx hz hb
      constructor
      · rintro ⟨⟨J1, hJ1, I, hI, h1⟩, ⟨J2, hJ2, K, hK, h2⟩⟩
        obtain ⟨a, ha, b, hb', hab, rfl⟩ := hx.ivl I hI
        obtain ⟨c, hc, d, hd, hcd, rfl⟩ := hz.ivl K hK
        have hmin : min a c ∈ L := by rcases min_choice a c with h | h <;> rw [h] <;> assumption
        have hmax : max b d ∈ L := by rcases max_choice b d with h | h <;> rw [h] <;> assumption
        have hle : min a c ≤ max b d := (min_le_left _ _).trans (hab.trans (le_max_left _ _))
        have hH := iv_Icc hmin hmax hle
        have hHx : Icc (min a c) (max b d) ∩ L ∈ x := hx.cons _ hI _ hH fun p hp =>
          ⟨⟨(min_le_left _ _).trans hp.1.1, hp.1.2.trans (le_max_left _ _)⟩, hp.2⟩
        have hHz : Icc (min a c) (max b d) ∩ L ∈ z := hz.cons _ hK _ hH fun p hp =>
          ⟨⟨(min_le_right _ _).trans hp.1.1, hp.1.2.trans (le_max_right _ _)⟩, hp.2⟩
        obtain ⟨p, hp, hp'⟩ := hy.meet (ivSys L) (hy.inter J1 hJ1 J2 hJ2) (hb _ hHx hHz)
        have h1' := h1 p hp.1 a ⟨⟨le_rfl, hab⟩, ha⟩
        have h2' := h2 p hp.2 c ⟨⟨le_rfl, hcd⟩, hc⟩
        have : min a c ≤ p := hp'.1.1
        rcases min_choice a c with h | h <;> rw [h] at this <;> order
      · rintro ⟨⟨I, hI, J1, hJ1, h1⟩, ⟨K, hK, J2, hJ2, h2⟩⟩
        obtain ⟨a, ha, b, hb', hab, rfl⟩ := hx.ivl I hI
        obtain ⟨c, hc, d, hd, hcd, rfl⟩ := hz.ivl K hK
        have hmin : min a c ∈ L := by rcases min_choice a c with h | h <;> rw [h] <;> assumption
        have hmax : max b d ∈ L := by rcases max_choice b d with h | h <;> rw [h] <;> assumption
        have hle : min a c ≤ max b d := (min_le_left _ _).trans (hab.trans (le_max_left _ _))
        have hH := iv_Icc hmin hmax hle
        have hHx : Icc (min a c) (max b d) ∩ L ∈ x := hx.cons _ hI _ hH fun p hp =>
          ⟨⟨(min_le_left _ _).trans hp.1.1, hp.1.2.trans (le_max_left _ _)⟩, hp.2⟩
        have hHz : Icc (min a c) (max b d) ∩ L ∈ z := hz.cons _ hK _ hH fun p hp =>
          ⟨⟨(min_le_right _ _).trans hp.1.1, hp.1.2.trans (le_max_right _ _)⟩, hp.2⟩
        obtain ⟨p, hp, hp'⟩ := hy.meet (ivSys L) (hy.inter J1 hJ1 J2 hJ2) (hb _ hHx hHz)
        have h1' := h1 b ⟨⟨hab, le_rfl⟩, hb'⟩ p hp.1
        have h2' := h2 d ⟨⟨hcd, le_rfl⟩, hd⟩ p hp.2
        have : p ≤ max b d := hp'.1.2
        rcases max_choice b d with h | h <;> rw [h] at this <;> order
    obtain ⟨k1, k2⟩ := key hx hz hb
    by_cases h1 : RLt y x
    · have h2 : ¬ RLt y z := fun h => k1 ⟨h1, h⟩
      have h3 : RLt x y := hcon.2 h2
      exact rlt_asymm hy hx h1 h3
    · have h2 : RLt z y := hcon.1 h1
      have h3 : ¬ RLt x y := fun h => k2 ⟨h, h2⟩
      by_cases hxy : x = y
      · subst hxy
        by_cases h4 : RLt x z
        · exact rlt_asymm hx hz h4 h2
        · exact absurd h2 (by
            have := hcon.2 h4
            exact absurd this (rlt_irrefl hx))
      · rcases rlt_trichotomy hx hy hxy with h | h
        · exact h3 h
        · exact h1 h
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) I hIx hIz
    · refine hy.closed I (hx.ivl I hIx) fun J hJ => ?_
      by_contra hemp
      rcases (hx.ivl I hIx).disjoint_cases (hy.ivl J hJ) (not_nonempty_iff_eq_empty.1 hemp) with h | h
      · exact h2 ⟨I, hIz, J, hJ, h⟩
      · exact h1 ⟨J, hJ, I, hIx, fun q hq p hp => h p hp q hq⟩
    · refine hy.closed I (hx.ivl I hIx) fun J hJ => ?_
      by_contra hemp
      rcases (hx.ivl I hIx).disjoint_cases (hy.ivl J hJ) (not_nonempty_iff_eq_empty.1 hemp) with h | h
      · exact h2 ⟨I, hIx, J, hJ, h⟩
      · exact h1 ⟨J, hJ, I, hIz, fun q hq p hp => h p hp q hq⟩

/-! ### Points among the relations -/

theorem pt_rel {p : S} (hp : p ∈ L) : RelP (Iv L) (pt (Iv L) p) :=
  pt_isRel (ivSys L) (iv_singleton hp)

theorem singleton_mem_pt {p : S} (hp : p ∈ L) : {p} ∈ pt (Iv L) p := ⟨iv_singleton hp, rfl⟩

theorem rlt_pt_iff {p q : S} (hp : p ∈ L) (hq : q ∈ L) :
    RLt (pt (Iv L) p) (pt (Iv L) q) ↔ p < q :=
  ⟨fun ⟨I, hI, J, hJ, h⟩ => h p hI.2 q hJ.2, fun h =>
    ⟨{p}, singleton_mem_pt hp, {q}, singleton_mem_pt hq, fun a ha b hb => by
      rw [mem_singleton_iff] at ha hb; rw [ha, hb]; exact h⟩⟩

/-- `a ∣ b` is an `x`-interval exactly when `x` lies between `â` and `b̂`. -/
theorem mem_iff_between (hx : RelP (Iv L) x) {a b : S} (ha : a ∈ L) (hb : b ∈ L) (hab : a ≤ b) :
    Icc a b ∩ L ∈ x ↔ ¬ RLt x (pt (Iv L) a) ∧ ¬ RLt (pt (Iv L) b) x := by
  constructor
  · intro h
    constructor
    · rintro ⟨I, hI, K, hK, h'⟩
      obtain ⟨p, hp, hp'⟩ := hx.meet (ivSys L) hI h
      exact absurd (h' p hp a hK.2) (not_lt.2 hp'.1.1)
    · rintro ⟨K, hK, I, hI, h'⟩
      obtain ⟨p, hp, hp'⟩ := hx.meet (ivSys L) hI h
      exact absurd (h' b hK.2 p hp) (not_lt.2 hp'.1.2)
  · rintro ⟨h1, h2⟩
    refine hx.closed _ (iv_Icc ha hb hab) fun J hJ => ?_
    by_contra hemp
    rcases (iv_Icc ha hb hab).disjoint_cases (hx.ivl J hJ)
      (not_nonempty_iff_eq_empty.1 hemp) with h | h
    · exact h2 ⟨{b}, singleton_mem_pt hb, J, hJ, fun p hp q hq => by
        rw [mem_singleton_iff] at hp; rw [hp]; exact h b ⟨⟨hab, le_rfl⟩, hb⟩ q hq⟩
    · exact h1 ⟨J, hJ, {a}, singleton_mem_pt ha, fun q hq p hp => by
        rw [mem_singleton_iff] at hp; rw [hp]; exact h a ⟨⟨le_rfl, hab⟩, ha⟩ q hq⟩

/-- On a dense line there is a rooted relation strictly between two relations. -/
theorem exists_pt_between (hd : ∀ a ∈ L, ∀ b ∈ L, a < b → ∃ c ∈ L, a < c ∧ c < b)
    (hx : RelP (Iv L) x) (hy : RelP (Iv L) y) (h : RLt x y) :
    ∃ p ∈ L, RLt x (pt (Iv L) p) ∧ RLt (pt (Iv L) p) y := by
  obtain ⟨I, hI, J, hJ, h⟩ := h
  obtain ⟨a, ha, b, hb, hab, rfl⟩ := hx.ivl I hI
  obtain ⟨c, hc, d, hd', hcd, rfl⟩ := hy.ivl J hJ
  obtain ⟨p, hp, hbp, hpc⟩ := hd b hb c hc (h b ⟨⟨hab, le_rfl⟩, hb⟩ c ⟨⟨le_rfl, hcd⟩, hc⟩)
  exact ⟨p, hp, ⟨_, hI, {p}, singleton_mem_pt hp, fun q hq r hr => by
      rw [mem_singleton_iff] at hr; rw [hr]; exact lt_of_le_of_lt hq.1.2 hbp⟩,
    ⟨{p}, singleton_mem_pt hp, _, hJ, fun r hr q hq => by
      rw [mem_singleton_iff] at hr; rw [hr]; exact lt_of_lt_of_le hpc hq.1.1⟩⟩

/-- The least upper bound property, in the form used below: if every relation of `A` lies
below or at every relation of `B`, some relation lies between the two sets. -/
theorem exists_between_sets {A B : Set (Set (Set S))} (hA : ∀ u ∈ A, RelP (Iv L) u)
    (hB : ∀ v ∈ B, RelP (Iv L) v) (hAne : A.Nonempty) (hBne : B.Nonempty)
    (h : ∀ u ∈ A, ∀ v ∈ B, ¬ RLt v u) :
    ∃ w, RelP (Iv L) w ∧ (∀ u ∈ A, ¬ RLt w u) ∧ ∀ v ∈ B, ¬ RLt v w := by
  -- the intervals from a point at or below some member of `A` to one at or above some member of `B`
  let W : Set (Set S) := {I | ∃ a ∈ L, ∃ b ∈ L, a ≤ b ∧ I = Icc a b ∩ L ∧
    (∃ u ∈ A, ¬ RLt u (pt (Iv L) a)) ∧ ∃ v ∈ B, ¬ RLt (pt (Iv L) b) v}
  have h1 : ∀ u ∈ A, ∀ I ∈ u, ∃ a ∈ L, a ∈ I ∧ (∀ p ∈ I, a ≤ p) ∧ ¬ RLt u (pt (Iv L) a) := by
    intro u hu I hI
    obtain ⟨a, ha, b, hb, hab, rfl⟩ := (hA u hu).ivl I hI
    exact ⟨a, ha, ⟨⟨le_rfl, hab⟩, ha⟩, fun p hp => hp.1.1,
      ((mem_iff_between (hA u hu) ha hb hab).1 hI).1⟩
  have h2 : ∀ v ∈ B, ∀ I ∈ v, ∃ d ∈ L, d ∈ I ∧ (∀ p ∈ I, p ≤ d) ∧ ¬ RLt (pt (Iv L) d) v := by
    intro v hv I hI
    obtain ⟨a, ha, b, hb, hab, rfl⟩ := (hB v hv).ivl I hI
    exact ⟨b, hb, ⟨⟨hab, le_rfl⟩, hb⟩, fun p hp => hp.1.2,
      ((mem_iff_between (hB v hv) ha hb hab).1 hI).2⟩
  have h3 : ∀ a ∈ L, ∀ d ∈ L, (∃ u ∈ A, ¬ RLt u (pt (Iv L) a)) →
      (∃ v ∈ B, ¬ RLt (pt (Iv L) d) v) → a ≤ d := by
    rintro a ha d hd ⟨u, hu, hua⟩ ⟨v, hv, hvd⟩
    have k1 : ¬ RLt v (pt (Iv L) a) := not_rlt_trans (pt_rel ha) (hA u hu) hua (h u hu v hv)
    have k2 : ¬ RLt (pt (Iv L) d) (pt (Iv L) a) := not_rlt_trans (pt_rel ha) (hB v hv) k1 hvd
    rw [rlt_pt_iff hd ha] at k2
    exact not_lt.1 k2
  have hWiv : ∀ I ∈ W, Iv L I := by
    rintro _ ⟨a, ha, b, hb, hab, rfl, -, -⟩; exact iv_Icc ha hb hab
  -- any relation containing `W` will do
  have main : ∀ w, RelP (Iv L) w → W ⊆ w → (∀ u ∈ A, ¬ RLt w u) ∧ ∀ v ∈ B, ¬ RLt v w := by
    intro w hw hWw
    constructor
    · rintro u hu ⟨K, hK, I, hI, hKI⟩
      obtain ⟨a, ha, haI, -, hua⟩ := h1 u hu I hI
      obtain ⟨v, hv⟩ := hBne
      obtain ⟨J, hJ⟩ := (hB v hv).nonempty
      obtain ⟨d, hd, -, -, hvd⟩ := h2 v hv J hJ
      have had := h3 a ha d hd ⟨u, hu, hua⟩ ⟨v, hv, hvd⟩
      have hmem : Icc a d ∩ L ∈ w := hWw ⟨a, ha, d, hd, had, rfl, ⟨u, hu, hua⟩, ⟨v, hv, hvd⟩⟩
      obtain ⟨p, hp, hp'⟩ := hw.meet (ivSys L) hK hmem
      exact absurd (hKI p hp a haI) (not_lt.2 hp'.1.1)
    · rintro v hv ⟨J, hJ, K, hK, hJK⟩
      obtain ⟨d, hd, hdJ, -, hvd⟩ := h2 v hv J hJ
      obtain ⟨u, hu⟩ := hAne
      obtain ⟨I, hI⟩ := (hA u hu).nonempty
      obtain ⟨a, ha, -, -, hua⟩ := h1 u hu I hI
      have had := h3 a ha d hd ⟨u, hu, hua⟩ ⟨v, hv, hvd⟩
      have hmem : Icc a d ∩ L ∈ w := hWw ⟨a, ha, d, hd, had, rfl, ⟨u, hu, hua⟩, ⟨v, hv, hvd⟩⟩
      obtain ⟨p, hp, hp'⟩ := hw.meet (ivSys L) hK hmem
      exact absurd (hJK d hdJ p hp) (not_lt.2 hp'.1.2)
  have hWne : W.Nonempty := by
    obtain ⟨u, hu⟩ := hAne
    obtain ⟨I, hI⟩ := (hA u hu).nonempty
    obtain ⟨a, ha, -, -, hua⟩ := h1 u hu I hI
    obtain ⟨v, hv⟩ := hBne
    obtain ⟨J, hJ⟩ := (hB v hv).nonempty
    obtain ⟨d, hd, -, -, hvd⟩ := h2 v hv J hJ
    exact ⟨_, a, ha, d, hd, h3 a ha d hd ⟨u, hu, hua⟩ ⟨v, hv, hvd⟩, rfl, ⟨u, hu, hua⟩,
      ⟨v, hv, hvd⟩⟩
  by_cases htwo : ∃ p q, p ≠ q ∧ ∀ I ∈ W, p ∈ I ∧ q ∈ I
  · obtain ⟨p, q, -, hpq⟩ := htwo
    obtain ⟨I0, hI0⟩ := hWne
    have hpL : p ∈ L := (hWiv I0 hI0).subset (hpq I0 hI0).1
    exact ⟨pt (Iv L) p, pt_rel hpL, main _ (pt_rel hpL) fun I hI => ⟨hWiv I hI, (hpq I hI).1⟩⟩
  · push Not at htwo
    have hbr : Bracketing (Iv L) W := by
      refine ⟨hWne, hWiv, ?_, fun u v huv => ?_⟩
      · rintro _ ⟨a, ha, b, hb, hab, rfl, hua, hvb⟩ _ ⟨a', ha', b', hb', hab', rfl, hua', hvb'⟩
        have k1 := h3 a ha b' hb' hua hvb'
        have k2 := h3 a' ha' b hb hua' hvb
        have hm : max a a' ∈ L := by
          rcases max_choice a a' with h | h <;> rw [h] <;> assumption
        exact ⟨max a a', ⟨⟨le_max_left _ _, max_le hab k2⟩, hm⟩,
          ⟨⟨le_max_right _ _, max_le k1 hab'⟩, hm⟩⟩
      · by_contra hne
        obtain ⟨I, hI, hI'⟩ := htwo u v hne
        exact hI' (huv I hI).1 (huv I hI).2
    exact ⟨gen (Iv L) W, gen_isRel (ivSys L) hbr, main _ (gen_isRel (ivSys L) hbr) hbr.subset_gen⟩

end LinearStructures
