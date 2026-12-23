import LinearStructures.OneLine
import LinearStructures.WallDensity
import LinearStructures.WallCauchy

/-!
# Maudlin's locations (Section 11.1)

A location is a nested sequence of sets that meets some point or line throughout and never meets
two separated ones.  On one line these are the prime interval filters.  With walls in place of
points and lines they are the locating families.
-/

namespace LinearStructures.Locations

open Set

variable {S : Type*}

/-- `T` intersects `A`: no member of the sequence misses `A`. -/
def Hits (T : ℕ → Set S) (A : Set S) : Prop := ∀ n, (T n ∩ A).Nonempty

/-- A point or a line of the system `Λ`. -/
def PL (Λ : Set (Set S)) (A : Set S) : Prop := (∃ p, A = {p}) ∨ A ∈ Λ

/-- Two points or lines are separated: disjoint, with no line in the union that meets both. -/
def Separated (Λ : Set (Set S)) (A B : Set S) : Prop :=
  PL Λ A ∧ PL Λ B ∧ Disjoint A B ∧
    ∀ l ∈ Λ, l ⊆ A ∪ B → ¬ ((l ∩ A).Nonempty ∧ (l ∩ B).Nonempty)

/-- A location. -/
structure IsLocation (Λ : Set (Set S)) (T : ℕ → Set S) : Prop where
  nested : Antitone T
  some : ∃ A, PL Λ A ∧ Hits T A
  sep : ∀ A B, Separated Λ A B → ¬ (Hits T A ∧ Hits T B)

theorem Hits.mono {T : ℕ → Set S} {A B : Set S} (h : Hits T A) (hAB : A ⊆ B) : Hits T B :=
  fun n => (h n).mono (inter_subset_inter_right _ hAB)

/-- A nested sequence that intersects a union intersects one of the parts. -/
theorem Hits.or {T : ℕ → Set S} (hT : Antitone T) {A B : Set S} (h : Hits T (A ∪ B)) :
    Hits T A ∨ Hits T B := by
  by_contra hc
  simp only [Hits, not_or, not_forall] at hc
  obtain ⟨⟨n, hn⟩, m, hm⟩ := hc
  obtain ⟨p, hp, hA | hB⟩ := h (max n m)
  · exact hn ⟨p, hT (le_max_left _ _) hp, hA⟩
  · exact hm ⟨p, hT (le_max_right _ _) hp, hB⟩

theorem Hits.union_iff {T : ℕ → Set S} (hT : Antitone T) {A B : Set S} :
    Hits T (A ∪ B) ↔ Hits T A ∨ Hits T B :=
  ⟨Hits.or hT, fun h => h.elim (·.mono subset_union_left) (·.mono subset_union_right)⟩

theorem Separated.symm {Λ : Set (Set S)} {A B : Set S} (h : Separated Λ A B) :
    Separated Λ B A :=
  ⟨h.2.1, h.1, h.2.2.1.symm, fun l hl hs hm => h.2.2.2 l hl (by rwa [union_comm]) hm.symm⟩

/-! ### One line (Proposition 11.1) -/

section Line

variable {Q : Type*} [LinearOrder Q]

/-- The lines of one line: the convex sets with at least two points. -/
def Lin (Q : Type*) [LinearOrder Q] : Set (Set Q) := {l | l.OrdConnected ∧ l.Nontrivial}

theorem pl_iff {A : Set Q} : PL (Lin Q) A ↔ A.OrdConnected ∧ A.Nonempty := by
  constructor
  · rintro (⟨p, rfl⟩ | h)
    · exact ⟨ordConnected_singleton, singleton_nonempty p⟩
    · exact ⟨h.1, h.2.nonempty⟩
  · rintro ⟨h, h'⟩
    rcases h'.exists_eq_singleton_or_nontrivial with h1 | h1
    · exact Or.inl h1
    · exact Or.inr ⟨h, h1⟩

/-- Convex sets on the two sides of a point outside both are separated. -/
theorem separated_of_lt {A B : Set Q} (hA : A.OrdConnected) (hB : B.OrdConnected)
    (hA' : A.Nonempty) (hB' : B.Nonempty) (h : ∀ a ∈ A, ∀ b ∈ B, ∃ c, a < c ∧ c < b ∧
      c ∉ A ∧ c ∉ B) : Separated (Lin Q) A B := by
  refine ⟨pl_iff.2 ⟨hA, hA'⟩, pl_iff.2 ⟨hB, hB'⟩, disjoint_left.2 fun p hp hp' => ?_, ?_⟩
  · obtain ⟨c, h1, h2, _⟩ := h p hp p hp'
    exact (h1.trans h2).false
  · rintro l ⟨hl, _⟩ hs ⟨⟨a, hal, ha⟩, b, hbl, hb⟩
    obtain ⟨c, h1, h2, h3, h4⟩ := h a ha b hb
    exact (hs (hl.out hal hbl ⟨h1.le, h2.le⟩)).elim h3 h4

/-- Proposition 11.1, first part: on a discrete line a location is constant from some term on,
and the constant value is a point or a link. -/
theorem discrete (hfin : ∀ a b : Q, (Icc a b).Finite) {T : ℕ → Set Q}
    (hT : IsLocation (Lin Q) T) {I : Set Q} (hI : IsIvl I) (hTI : Hits T I) :
    ∃ N V, (∀ n ≥ N, T n = V) ∧ ((∃ p, V = {p}) ∨ ∃ p q, p ⋖ q ∧ V = {p, q}) := by
  obtain ⟨a, b, _, rfl⟩ := hI
  -- some point lies in every member
  obtain ⟨p, hp⟩ : ∃ p, ∀ n, p ∈ T n := by
    by_contra hc
    push Not at hc
    choose k hk using hc
    obtain ⟨p, hp, hpI⟩ := hTI ((hfin a b).toFinset.sup k)
    exact hk p (hT.nested (Finset.le_sup ((hfin a b).mem_toFinset.2 hpI)) hp)
  have hhit : Hits T {p} := fun n => ⟨p, hp n, rfl⟩
  -- the points beyond the neighbors are missed
  have hup : ∃ n, ∀ q ∈ T n, ¬ ∃ r, p < r ∧ r < q := by
    by_contra hc
    push Not at hc
    have h1 : Hits T {q | ∃ r, p < r ∧ r < q} := fun n => by
      obtain ⟨q, hq, h⟩ := hc n; exact ⟨q, hq, h⟩
    refine hT.sep _ _ (separated_of_lt ordConnected_singleton ⟨?_⟩ (singleton_nonempty p)
      ((h1 0).mono inter_subset_right) ?_) ⟨hhit, h1⟩
    · rintro x ⟨r, hr, hrx⟩ y _ z hz; exact ⟨r, hr, hrx.trans_le hz.1⟩
    · rintro p' hp' q ⟨r, hr, hrq⟩
      obtain rfl : p' = p := hp'
      obtain ⟨c, hc1, hc2⟩ := ((hfin p' r).subset Ioc_subset_Icc_self).exists_minimal
        (s := Ioc p' r) ⟨r, hr, le_rfl⟩
      refine ⟨c, hc1.1, hc1.2.trans_lt hrq, hc1.1.ne', ?_⟩
      rintro ⟨r', h2, h3⟩
      exact (hc2 ⟨h2, h3.le.trans hc1.2⟩ h3.le).not_gt h3
  have hlo : ∃ n, ∀ q ∈ T n, ¬ ∃ r, q < r ∧ r < p := by
    by_contra hc
    push Not at hc
    have h1 : Hits T {q | ∃ r, q < r ∧ r < p} := fun n => by
      obtain ⟨q, hq, h⟩ := hc n; exact ⟨q, hq, h⟩
    refine hT.sep _ _ (separated_of_lt ⟨?_⟩ ordConnected_singleton
      ((h1 0).mono inter_subset_right) (singleton_nonempty p) ?_) ⟨h1, hhit⟩
    · rintro x _ y ⟨r, hr, hrx⟩ z hz; exact ⟨r, hz.2.trans_lt hr, hrx⟩
    · rintro q ⟨r, hrq, hr⟩ p' hp'
      obtain rfl : p' = p := hp'
      obtain ⟨c, hc1, hc2⟩ := ((hfin r p').subset Ico_subset_Icc_self).exists_maximal
        (s := Ico r p') ⟨r, le_rfl, hr⟩
      refine ⟨c, hrq.trans_le hc1.1, hc1.2, ?_, hc1.2.ne⟩
      rintro ⟨r', h2, h3⟩
      exact (hc2 ⟨hc1.1.trans h2.le, h3⟩ h2.le).not_gt h2
  obtain ⟨n, hn⟩ := hup
  obtain ⟨m, hm⟩ := hlo
  have hnb : ∀ q, (∀ k, q ∈ T k) → q = p ∨ p ⋖ q ∨ q ⋖ p := by
    intro q hq
    rcases lt_trichotomy q p with h | h | h
    · exact Or.inr (Or.inr ⟨h, fun r h1 h2 => hm q (hq m) ⟨r, h1, h2⟩⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨h, fun r h1 h2 => hn q (hq n) ⟨r, h1, h2⟩⟩)
  -- a member is finite, so the sequence is constant from some term on
  have hTfin : (T (max n m)).Finite := by
    have hsub : T (max n m) ⊆ {p} ∪ {q | p ⋖ q} ∪ {q | q ⋖ p} := by
      intro q hq
      have h1 := hn q (hT.nested (le_max_left _ _) hq)
      have h2 := hm q (hT.nested (le_max_right _ _) hq)
      rcases lt_trichotomy q p with h | h | h
      · exact Or.inr ⟨h, fun r h3 h4 => h2 ⟨r, h3, h4⟩⟩
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr ⟨h, fun r h3 h4 => h1 ⟨r, h3, h4⟩⟩)
    refine Finite.subset (((finite_singleton p).union (Subsingleton.finite ?_)).union
      (Subsingleton.finite ?_)) hsub
    · exact fun x hx y hy => hx.unique_right hy
    · exact fun x hx y hy => hx.unique_left hy
  obtain ⟨N, hN⟩ : ∃ N, ∀ k ≥ N, T k = ⋂ j, T j := by
    have : ∀ q, ∃ k, (∀ j, q ∈ T j) ∨ q ∉ T k := fun q => by
      by_cases h : ∀ j, q ∈ T j
      · exact ⟨0, Or.inl h⟩
      · push Not at h; obtain ⟨k, hk⟩ := h; exact ⟨k, Or.inr hk⟩
    choose k hk using this
    refine ⟨max (max n m) (hTfin.toFinset.sup k), fun j hj => subset_antisymm ?_
      (iInter_subset _ _)⟩
    intro q hq
    have h1 : q ∈ T (max n m) := hT.nested ((le_max_left _ _).trans hj) hq
    refine mem_iInter.2 ((hk q).resolve_right fun h => h (hT.nested ?_ hq))
    exact ((Finset.le_sup (hTfin.mem_toFinset.2 h1)).trans (le_max_right _ _)).trans hj
  refine ⟨N, _, hN, ?_⟩
  by_cases h1 : ∃ q, p ⋖ q ∧ ∀ j, q ∈ T j
  · obtain ⟨q, hpq, hq⟩ := h1
    refine Or.inr ⟨p, q, hpq, Subset.antisymm (fun r hr => ?_) ?_⟩
    · rcases hnb r (mem_iInter.1 hr) with h | h | h
      · exact Or.inl h
      · exact Or.inr (h.unique_right hpq)
      · refine (hT.sep {r} {q} (separated_of_lt ordConnected_singleton ordConnected_singleton
          (singleton_nonempty _) (singleton_nonempty _) ?_)
          ⟨fun n => ⟨r, mem_iInter.1 hr n, rfl⟩, fun n => ⟨q, hq n, rfl⟩⟩).elim
        rintro _ rfl _ rfl
        exact ⟨p, h.lt, hpq.lt, h.lt.ne', hpq.lt.ne⟩
    · rintro r (rfl | rfl)
      · exact mem_iInter.2 hp
      · exact mem_iInter.2 hq
  by_cases h2 : ∃ q, q ⋖ p ∧ ∀ j, q ∈ T j
  · obtain ⟨q, hqp, hq⟩ := h2
    refine Or.inr ⟨q, p, hqp, Subset.antisymm (fun r hr => ?_) ?_⟩
    · rcases hnb r (mem_iInter.1 hr) with h | h | h
      · exact Or.inr h
      · exact (h1 ⟨r, h, mem_iInter.1 hr⟩).elim
      · exact Or.inl (h.unique_left hqp)
    · rintro r (rfl | rfl)
      · exact mem_iInter.2 hq
      · exact mem_iInter.2 hp
  · refine Or.inl ⟨p, Subset.antisymm (fun r hr => ?_) ?_⟩
    · rcases hnb r (mem_iInter.1 hr) with h | h | h
      · exact h
      · exact (h1 ⟨r, h, mem_iInter.1 hr⟩).elim
      · exact (h2 ⟨r, h, mem_iInter.1 hr⟩).elim
    · rintro _ rfl; exact mem_iInter.2 hp

/-- The intervals that a sequence intersects. -/
def ivls (T : ℕ → Set Q) : Set (Set Q) := {I | IsIvl I ∧ Hits T I}

/-- Proposition 11.1, second part: on a dense line the intervals that a location intersects form
a prime interval filter, if there are any. -/
theorem dense [DenselyOrdered Q] {T : ℕ → Set Q} (hT : IsLocation (Lin Q) T)
    (hne : (ivls T).Nonempty) : IsPrime (ivls T) := by
  have key : ∀ a b c d : Q, a ≤ c → Hits T (Icc a b) → Hits T (Icc c d) →
      Hits T (Icc a b ∩ Icc c d) := by
    intro a b c d hac h1 h2
    by_contra hn
    simp only [Hits, not_forall] at hn
    obtain ⟨n, hn⟩ := hn
    have hA : Hits T (Ico a c ∩ Iic b) := by
      refine (Hits.or hT.nested (h1.mono (B := (Ico a c ∩ Iic b) ∪ (Icc a b ∩ Ici c))
        fun q hq => ?_)).resolve_right fun h => ?_
      · rcases lt_or_ge q c with h | h
        · exact Or.inl ⟨⟨hq.1, h⟩, hq.2⟩
        · exact Or.inr ⟨hq, h⟩
      · -- then `b ≤ d` or `T` intersects the common part
        rcases le_total b d with hbd | hdb
        · obtain ⟨q, hq, hq'⟩ := h n
          exact hn ⟨q, hq, hq'.1, hq'.2, hq'.1.2.trans hbd⟩
        · obtain ⟨q, hq, hq'⟩ := h2 n
          exact hn ⟨q, hq, ⟨hac.trans hq'.1, hq'.2.trans hdb⟩, hq'⟩
    have hB : Hits T (Icc c d ∩ Ioi b) := by
      refine (Hits.or hT.nested (h2.mono (B := (Icc c d ∩ Ioi b) ∪ (Icc a b ∩ Icc c d))
        fun q hq => ?_)).resolve_right fun h => hn (h n)
      rcases lt_or_ge b q with h | h
      · exact Or.inl ⟨hq, h⟩
      · exact Or.inr ⟨⟨hac.trans hq.1, h⟩, hq⟩
    refine hT.sep _ _ (separated_of_lt (ordConnected_Ico.inter ordConnected_Iic)
      (ordConnected_Icc.inter ordConnected_Ioi) ((hA 0).mono inter_subset_right)
      ((hB 0).mono inter_subset_right) ?_) ⟨hA, hB⟩
    rintro x ⟨hx, hxb⟩ y ⟨hy, hyb⟩
    rcases le_or_gt c b with h | h
    · rcases (h.trans_lt hyb).le.eq_or_lt with e | h'
      · exact (e ▸ hyb).not_ge h |>.elim
      · -- a point of the common part, beyond `x`
        exact ⟨c, hx.2, h', fun h3 => h3.1.2.false, fun h3 => h3.2.not_ge h⟩
    · -- disjoint intervals: density gives a point between them
      obtain ⟨z, hz1, hz2⟩ := exists_between h
      exact ⟨z, hxb.trans_lt hz1, hz2.trans_le hy.1, fun h3 => h3.2.not_gt hz1,
        fun h3 => h3.1.1.not_gt hz2⟩
  refine ⟨⟨hne, fun I hI => hI.1, fun I hI J hJ h => ⟨hJ, hI.2.mono h⟩, ?_⟩, ?_⟩
  · rintro _ ⟨⟨a, b, hab, rfl⟩, h1⟩ _ ⟨⟨c, d, hcd, rfl⟩, h2⟩
    have h3 : Hits T (Icc a b ∩ Icc c d) := by
      rcases le_total a c with h | h
      · exact key a b c d h h1 h2
      · rw [inter_comm]; exact key c d a b h h2 h1
    exact ⟨(isIvl_Icc hab).inter (isIvl_Icc hcd) ((h3 0).mono inter_subset_right), h3⟩
  · rintro a b c hac hcb ⟨_, h⟩
    rcases Hits.or hT.nested (h.mono (Icc_union_Icc_eq_Icc hac hcb).ge) with h | h
    · exact Or.inl ⟨isIvl_Icc hac, h⟩
    · exact Or.inr ⟨isIvl_Icc hcb, h⟩

/-- So a location determines a relation, which is a point or a gap, or a side of a point. -/
theorem dense_cases [DenselyOrdered Q] {T : ℕ → Set Q} (hT : IsLocation (Lin Q) T)
    (hne : (ivls T).Nonempty) :
    IsRel (ivls T) ∨ ∃ q, ivls T = upperSide q ∨ ivls T = lowerSide q :=
  (dense hT hne).rel_or_side

/-- A nested sequence of nonempty sets that ends up inside each member of a prime interval filter
is a location. -/
theorem location_of {x : Set (Set Q)} (hx : IsPrime x) {T : ℕ → Set Q} (hT : Antitone T)
    (hne : ∀ n, (T n).Nonempty) (h : ∀ I ∈ x, ∃ n, T n ⊆ I) : IsLocation (Lin Q) T ∧
      ∀ I ∈ x, Hits T I := by
  have hhit : ∀ I ∈ x, Hits T I := fun I hI n => by
    obtain ⟨m, hm⟩ := h I hI
    obtain ⟨p, hp⟩ := hne (max n m)
    exact ⟨p, hT (le_max_left _ _) hp, hm (hT (le_max_right _ _) hp)⟩
  refine ⟨⟨hT, ?_, ?_⟩, hhit⟩
  · obtain ⟨I, hI⟩ := hx.1.nonempty
    obtain ⟨a, b, hab, rfl⟩ := hx.1.isIvl I hI
    exact ⟨_, pl_iff.2 ⟨ordConnected_Icc, nonempty_Icc.2 hab⟩, hhit _ hI⟩
  -- a point outside both sets and between them is on one side of a member
  have cut : ∀ c, ∃ n, T n ⊆ Iic c ∨ T n ⊆ Ici c := by
    intro c
    obtain ⟨I, hI⟩ := hx.1.nonempty
    obtain ⟨a, b, hab, rfl⟩ := hx.1.isIvl I hI
    rcases lt_or_ge c a with h1 | h1
    · obtain ⟨n, hn⟩ := h _ hI
      exact ⟨n, Or.inr fun q hq => h1.le.trans (hn hq).1⟩
    rcases lt_or_ge b c with h2 | h2
    · obtain ⟨n, hn⟩ := h _ hI
      exact ⟨n, Or.inl fun q hq => (hn hq).2.trans h2.le⟩
    rcases hx.2 a b c h1 h2 hI with h3 | h3
    · obtain ⟨n, hn⟩ := h _ h3; exact ⟨n, Or.inl fun q hq => (hn hq).2⟩
    · obtain ⟨n, hn⟩ := h _ h3; exact ⟨n, Or.inr fun q hq => (hn hq).1⟩
  have key : ∀ A B : Set Q, A.OrdConnected → B.OrdConnected → Disjoint A B →
      (∀ l ∈ Lin Q, l ⊆ A ∪ B → ¬ ((l ∩ A).Nonempty ∧ (l ∩ B).Nonempty)) → Hits T A →
      Hits T B → ∀ a ∈ A, ∀ b ∈ B, a < b → False := by
    intro A B hA hB hd hl h1 h2 a ha b hb hab
    obtain ⟨c, hc, hcA, hcB⟩ : ∃ c ∈ Icc a b, c ∉ A ∧ c ∉ B := by
      by_contra hcon
      push Not at hcon
      refine hl (Icc a b) ⟨ordConnected_Icc, a, ⟨le_rfl, hab.le⟩, b, ⟨hab.le, le_rfl⟩, hab.ne⟩
        (fun c hc => ?_) ⟨⟨a, ⟨le_rfl, hab.le⟩, ha⟩, b, ⟨hab.le, le_rfl⟩, hb⟩
      by_cases h : c ∈ A
      · exact Or.inl h
      · exact Or.inr (hcon c hc h)
    have hAc : ∀ q ∈ A, q < c := fun q hq => by
      by_contra h; exact hcA (hA.out ha hq ⟨hc.1, not_lt.1 h⟩)
    have hBc : ∀ q ∈ B, c < q := fun q hq => by
      by_contra h; exact hcB (hB.out hq hb ⟨not_lt.1 h, hc.2⟩)
    obtain ⟨n, hn | hn⟩ := cut c
    · obtain ⟨q, hq, hq'⟩ := h2 n; exact (hBc q hq').not_ge (hn hq)
    · obtain ⟨q, hq, hq'⟩ := h1 n; exact (hAc q hq').not_ge (hn hq)
  rintro A B hAB ⟨h1, h2⟩
  have h3 := pl_iff.1 hAB.1
  have h4 := pl_iff.1 hAB.2.1
  obtain ⟨a, ha⟩ := h3.2
  obtain ⟨b, hb⟩ := h4.2
  rcases lt_trichotomy a b with h | h | h
  · exact key A B h3.1 h4.1 hAB.2.2.1 hAB.2.2.2 h1 h2 a ha b hb h
  · exact disjoint_left.1 hAB.2.2.1 ha (h ▸ hb)
  · exact key B A h4.1 h3.1 hAB.symm.2.2.1 hAB.symm.2.2.2 h2 h1 b hb a ha h

/-- The intersections of the first members of a countable filter. -/
theorem exists_chain [Countable Q] {x : Set (Set Q)} (hx : IsFilter x) :
    ∃ I : ℕ → Set Q, Antitone I ∧ (∀ n, I n ∈ x) ∧ ∀ J ∈ x, ∃ n, I n ⊆ J := by
  have hc : x.Countable := by
    refine Countable.mono (s₂ := range fun z : Q × Q => Icc z.1 z.2) (fun J hJ => ?_)
      (countable_range _)
    obtain ⟨a, b, _, rfl⟩ := hx.isIvl J hJ
    exact ⟨(a, b), rfl⟩
  obtain ⟨f, hf⟩ := hc.exists_eq_range hx.nonempty
  have hfx : ∀ n, f n ∈ x := fun n => hf ▸ mem_range_self n
  let I : ℕ → Set Q := fun n => Nat.rec (f 0) (fun k J => J ∩ f (k + 1)) n
  have hI : ∀ n, I (n + 1) = I n ∩ f (n + 1) := fun n => rfl
  refine ⟨I, antitone_nat_of_succ_le fun n => by rw [hI]; exact inter_subset_left, fun n => ?_,
    fun J hJ => ?_⟩
  · induction n with
    | zero => exact hfx 0
    | succ n ih => rw [hI]; exact hx.inter _ ih _ (hfx _)
  · obtain ⟨n, rfl⟩ : J ∈ range f := hf ▸ hJ
    cases n with
    | zero => exact ⟨0, le_rfl⟩
    | succ n => exact ⟨n + 1, by rw [hI]; exact inter_subset_right⟩

/-- Proposition 11.1, last statement: on a countable dense line without endpoints, such as `ℚ`,
every prime interval filter comes from a location. -/
theorem exists_location [Countable Q] [DenselyOrdered Q] {x : Set (Set Q)} (hx : IsPrime x) :
    ∃ T, IsLocation (Lin Q) T ∧ ivls T = x := by
  obtain ⟨I, hI, hIx, h⟩ := exists_chain hx.1
  rcases hx.rel_or_side with hr | ⟨q, rfl | rfl⟩
  · obtain ⟨h1, h2⟩ := location_of hx hI (fun n => (hx.1.isIvl _ (hIx n)).nonempty) h
    refine ⟨I, h1, Subset.antisymm (fun J hJ => hr.2 J hJ.1 fun K hK => ?_)
      fun J hJ => ⟨hx.1.isIvl J hJ, h2 J hJ⟩⟩
    obtain ⟨n, hn⟩ := h K hK
    obtain ⟨p, hp, hp'⟩ := hJ.2 n
    exact ⟨p, hp', hn hp⟩
  · have hT : Antitone fun n => I n ∩ Ioi q := fun n m hnm => inter_subset_inter_left _ (hI hnm)
    obtain ⟨h1, h2⟩ := location_of hx hT (fun n => by
      obtain ⟨_, _, c, hc, hqc⟩ := hIx n; exact ⟨c, hc, hqc⟩) fun J hJ => by
        obtain ⟨n, hn⟩ := h J hJ; exact ⟨n, inter_subset_left.trans hn⟩
    refine ⟨_, h1, Subset.antisymm ?_ fun J hJ => ⟨hJ.1, h2 J hJ⟩⟩
    rintro _ ⟨⟨c, d, hcd, rfl⟩, hJ⟩
    obtain ⟨p, ⟨_, hqp⟩, hp⟩ := hJ 0
    refine ⟨isIvl_Icc hcd, ⟨?_, (le_of_lt hqp).trans hp.2⟩, p, hp, hqp⟩
    by_contra hqc
    push Not at hqc
    obtain ⟨e, he1, he2⟩ := exists_between hqc
    obtain ⟨n, hn⟩ := h (Icc q e) ⟨isIvl_Icc he1.le, ⟨le_rfl, he1.le⟩, e, ⟨he1.le, le_rfl⟩, he1⟩
    obtain ⟨r, ⟨hr, _⟩, hr'⟩ := hJ n
    exact ((hn hr).2.trans_lt he2).not_ge hr'.1
  · have hT : Antitone fun n => I n ∩ Iio q := fun n m hnm => inter_subset_inter_left _ (hI hnm)
    obtain ⟨h1, h2⟩ := location_of hx hT (fun n => by
      obtain ⟨_, _, c, hc, hqc⟩ := hIx n; exact ⟨c, hc, hqc⟩) fun J hJ => by
        obtain ⟨n, hn⟩ := h J hJ; exact ⟨n, inter_subset_left.trans hn⟩
    refine ⟨_, h1, Subset.antisymm ?_ fun J hJ => ⟨hJ.1, h2 J hJ⟩⟩
    rintro _ ⟨⟨c, d, hcd, rfl⟩, hJ⟩
    obtain ⟨p, ⟨_, hqp⟩, hp⟩ := hJ 0
    refine ⟨isIvl_Icc hcd, ⟨hp.1.trans (le_of_lt hqp), ?_⟩, p, hp, hqp⟩
    by_contra hqc
    push Not at hqc
    obtain ⟨e, he1, he2⟩ := exists_between hqc
    obtain ⟨n, hn⟩ := h (Icc e q) ⟨isIvl_Icc he2.le, ⟨he2.le, le_rfl⟩, e, ⟨le_rfl, he2.le⟩, he2⟩
    obtain ⟨r, ⟨hr, _⟩, hr'⟩ := hJ n
    exact (he1.trans_le (hn hr).1).not_ge hr'.2

/-- The rays `q > n` form a location of `ℚ` that intersects no interval. -/
theorem rays : IsLocation (Lin ℚ) (fun n : ℕ => Ioi (n : ℚ)) ∧
    ivls (fun n : ℕ => Ioi (n : ℚ)) = ∅ := by
  have far : ∀ c : ℚ, ∃ n : ℕ, ∀ q ∈ Ioi (n : ℚ), c < q := fun c => by
    obtain ⟨n, hn⟩ := exists_nat_gt c; exact ⟨n, fun q hq => hn.trans hq⟩
  refine ⟨⟨fun n m h q (hq : (m : ℚ) < q) => ?_, ⟨univ, pl_iff.2 ⟨ordConnected_univ, univ_nonempty⟩,
    fun n => ⟨n + 1, by simp, trivial⟩⟩, ?_⟩, ?_⟩
  · have : (n : ℚ) ≤ m := by exact_mod_cast h
    exact this.trans_lt hq
  · have key : ∀ A B : Set ℚ, A.OrdConnected → Disjoint A B → Hits (fun n : ℕ => Ioi (n : ℚ)) A →
        ∀ a ∈ A, ∀ b ∈ B, a < b → False := by
      intro A B hA hd h1 a ha b hb hab
      obtain ⟨n, hn⟩ := far b
      obtain ⟨q, hq, hqA⟩ := h1 n
      exact disjoint_left.1 hd (hA.out ha hqA ⟨hab.le, (hn q hq).le⟩) hb
    rintro A B hAB ⟨h1, h2⟩
    have h3 := pl_iff.1 hAB.1
    have h4 := pl_iff.1 hAB.2.1
    obtain ⟨a, ha⟩ := h3.2
    obtain ⟨b, hb⟩ := h4.2
    rcases lt_trichotomy a b with h | h | h
    · exact key A B h3.1 hAB.2.2.1 h1 a ha b hb h
    · exact disjoint_left.1 hAB.2.2.1 ha (h ▸ hb)
    · exact key B A h4.1 hAB.2.2.1.symm h2 b hb a ha h
  · rw [eq_empty_iff_forall_notMem]
    rintro _ ⟨⟨a, b, _, rfl⟩, h⟩
    obtain ⟨n, hn⟩ := far b
    obtain ⟨q, hq, hq'⟩ := h n
    exact (hn q hq).not_ge hq'.2

end Line

/-! ### Locations tested by walls (Proposition 11.2) -/

section Walls

open Walls Topology Filter

variable {𝒮 : Space S}

/-- A wall location: nested, nonempty, eventually in a box, and never on the two outer sides of a
guard. -/
structure WallLocation (𝒮 : Space S) (T : ℕ → Set S) : Prop where
  nested : Antitone T
  nonempty : ∀ n, (T n).Nonempty
  bounded : ∃ n, ∃ K ∈ 𝒮.Box, T n ⊆ K
  guard : ∀ D C, Prec 𝒮.W D C → ¬ (Hits T D.side ∧ Hits T C.opp)

/-- The sequence closes in on `x`. -/
def ClosesIn (h𝒮 : Good 𝒮) (T : ℕ → Set S) (x : Fam 𝒮) : Prop :=
  ∀ N ∈ 𝓝 x, ∃ n, ∀ p ∈ T n, h𝒮.old p ∈ N

theorem closesIn_iff (h𝒮 : Good 𝒮) {T : ℕ → Set S} (hT : Antitone T) {x : Fam 𝒮} :
    ClosesIn h𝒮 T x ↔ Tendsto h𝒮.old (⨅ n, 𝓟 (T n)) (𝓝 x) := by
  have hb := hasBasis_iInf_principal (s := T)
    (directed_of_isDirected_le fun _ _ h => hT h)
  refine forall₂_congr fun N _ => ?_
  rw [mem_map, hb.mem_iff]
  simp only [true_and]; rfl

/-- A nested sequence of nonempty sets that closes in on a family is a wall location. -/
theorem ClosesIn.wallLocation (h𝒮 : Good 𝒮) {T : ℕ → Set S} (hT : Antitone T)
    (hne : ∀ n, (T n).Nonempty) {x : Fam 𝒮} (h : ClosesIn h𝒮 T x) : WallLocation 𝒮 T := by
  refine ⟨hT, hne, ?_, ?_⟩
  · obtain ⟨K, hK, hx⟩ := h𝒮.exists_nhd x
    obtain ⟨n, hn⟩ := h _ hx
    exact ⟨n, K, hK, fun p hp => (h𝒮.old_mem_hat hK).1 (hn p hp)⟩
  · rintro D C hDC ⟨h1, h2⟩
    by_cases hx : x ∈ V 𝒮 D
    · obtain ⟨n, hn⟩ := h _ ((h𝒮.isClosed_V (𝒮.flip _ hDC.outer_mem)).isOpen_compl.mem_nhds
        fun h' => disjoint_left.1 (V_disjoint hDC) hx h')
      obtain ⟨p, hp, hpC⟩ := h2 n
      exact hn p hp ((h𝒮.old_mem_V (𝒮.flip _ hDC.outer_mem)).2 hpC)
    · obtain ⟨n, hn⟩ := h _ ((h𝒮.isClosed_V hDC.inner_mem).isOpen_compl.mem_nhds hx)
      obtain ⟨p, hp, hpD⟩ := h1 n
      exact hn p hp ((h𝒮.old_mem_V hDC.inner_mem).2 hpD)

/-- Proposition 11.2, first statement: a wall location closes in on exactly one family. -/
theorem WallLocation.existsUnique (h𝒮 : Good 𝒮) {T : ℕ → Set S} (hT : WallLocation 𝒮 T) :
    ∃! x, ClosesIn h𝒮 T x := by
  have := h𝒮.t2
  have hb := hasBasis_iInf_principal (s := T)
    (directed_of_isDirected_le fun _ _ h => hT.nested h)
  set F := ⨅ n, 𝓟 (T n) with hF
  have hFn : F.NeBot := hb.neBot_iff.2 fun {n} _ => hT.nonempty n
  obtain ⟨n, K, hK, hn⟩ := hT.bounded
  have hev : ∀ᶠ p in F, h𝒮.old p ∈ hat 𝒮 K :=
    hb.mem_iff.2 ⟨n, trivial, fun p hp => (h𝒮.old_mem_hat hK).2 (hn hp)⟩
  have hhit : ∀ D : Set S, (∃ᶠ p in F, p ∈ D) → Hits T D := fun D h n => by
    obtain ⟨p, hp, hp'⟩ := (h.and_eventually (hb.mem_of_mem (i := n) trivial)).exists
    exact ⟨p, hp', hp⟩
  obtain ⟨x, _, hcl⟩ := (h𝒮.isCompact_hat K).exists_mapClusterPt (tendsto_principal.2 hev)
  have hlim : Tendsto h𝒮.old F (𝓝 x) := by
    refine (h𝒮.isCompact_hat K).tendsto_nhds_of_unique_mapClusterPt hev fun y _ hy => ?_
    by_contra hne
    obtain ⟨D, C, hDC, A, hA, B, hB, h1, h2⟩ := h𝒮.sep_nhds hne
    exact hT.guard D C hDC ⟨hhit _ ((hy.frequently hA).mono fun p hp =>
        (h𝒮.old_mem_V hDC.inner_mem).1 (h1 hp)), hhit _ ((hcl.frequently hB).mono fun p hp =>
        (h𝒮.old_mem_V (𝒮.flip _ hDC.outer_mem)).1 (h2 hp))⟩
  exact ⟨x, (closesIn_iff h𝒮 hT.nested).2 hlim, fun y hy =>
    tendsto_nhds_unique ((closesIn_iff h𝒮 hT.nested).1 hy) hlim⟩

/-- Proposition 11.2, second statement: a family with a countable base of neighborhoods comes
from a wall location. -/
theorem exists_wallLocation (h𝒮 : Good 𝒮) (x : Fam 𝒮) [(𝓝 x).IsCountablyGenerated] :
    ∃ T, WallLocation 𝒮 T ∧ ClosesIn h𝒮 T x := by
  obtain ⟨N, hN⟩ := (𝓝 x).exists_antitone_basis
  let T : ℕ → Set S := fun n => h𝒮.old ⁻¹' N n
  have h1 : Antitone T := fun n m h => preimage_mono (hN.antitone h)
  have h2 : ClosesIn h𝒮 T x := fun M hM => by
    obtain ⟨n, hn⟩ := hN.mem_iff.1 hM; exact ⟨n, fun p hp => hn hp⟩
  refine ⟨T, h2.wallLocation h𝒮 h1 fun n => ?_, h2⟩
  obtain ⟨_, h, p, rfl⟩ := mem_closure_iff_nhds.1 (h𝒮.denseRange_old x) _ (hN.mem n)
  exact ⟨p, h⟩

/-- Proposition 11.2, last statement. -/
theorem exists_wallLocation_of_countable (h𝒮 : Good 𝒮) (hc : 𝒮.W.Countable) (x : Fam 𝒮) :
    ∃ T, WallLocation 𝒮 T ∧ ClosesIn h𝒮 T x := by
  have := Good.secondCountable hc
  exact exists_wallLocation h𝒮 x

/-- With the rational affine walls the old points near any point of the closure form a wall
location. -/
theorem affine_wallLocation {ι : Type*} [Fintype ι] [Nontrivial ι] {S : Set (ι → ℝ)}
    (hS : Tails S) {u : ι → ℝ} (hu : u ∈ closure S) :
    WallLocation (affSpace S) fun n : ℕ => {p | dist p.1 u < 1 / ((n : ℝ) + 1)} := by
  classical
  have hT : Antitone fun n : ℕ => {p : S | dist p.1 u < 1 / ((n : ℝ) + 1)} := by
    intro n m h p hp
    have : (n : ℝ) ≤ m := by exact_mod_cast h
    have h2 : dist p.1 u < 1 / ((m : ℝ) + 1) := hp
    have h3 : 1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    exact h2.trans_le h3
  refine ClosesIn.wallLocation (x := hS.homeo ⟨u, hu⟩) hS.good hT (fun n => ?_) fun N hN => ?_
  · obtain ⟨p, hp, h⟩ := Metric.mem_closure_iff.1 hu (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨⟨p, hp⟩, by rw [dist_comm] at h; exact h⟩
  · have h1 := hS.homeo.continuous.continuousAt hN
    obtain ⟨ε, hε, h2⟩ := Metric.mem_nhds_iff.1 h1
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    refine ⟨n, fun p hp => ?_⟩
    have h3 : hS.homeo ⟨p.1, subset_closure p.2⟩ ∈ N :=
      h2 (show dist (⟨p.1, subset_closure p.2⟩ : closure S) ⟨u, hu⟩ < ε from hp.trans hn)
    have e : hS.homeo ⟨p.1, subset_closure p.2⟩ = hS.good.old p := Subtype.ext (F_old p)
    rwa [e] at h3

end Walls

/-! ### The rational plane without its origin -/

section Plane

open Walls

/-- The nonzero rational points of the plane. -/
def Pl : Set (Fin 2 → ℝ) := {z | ∃ q : Fin 2 → ℚ, q ≠ 0 ∧ z = rat q}

/-- The lines: the convex parts, with at least two points, of the straight rational lines. -/
def Str : Set (Set Pl) := {l | l.Nontrivial ∧
  (∃ a : Fin 2 → ℚ, a ≠ 0 ∧ ∃ c : ℚ, ∀ p ∈ l, lin a p.1 = c) ∧
  ∀ p ∈ l, ∀ q ∈ l, ∀ r : Pl, r.1 ∈ segment ℝ p.1 q.1 → r ∈ l}

/-- The points within `1/(n+1)` of `u`. -/
def near (u : Fin 2 → ℝ) (n : ℕ) : Set Pl := {p | dist p.1 u < 1 / ((n : ℝ) + 1)}

theorem near_antitone (u) : Antitone (near u) := by
  intro n m h p hp
  have : (n : ℝ) ≤ m := by exact_mod_cast h
  have h2 : dist p.1 u < 1 / ((m : ℝ) + 1) := hp
  have h3 : 1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  exact h2.trans_le h3

/-- At a point on no rational line there is no location: a sequence closing in on it misses every
point and every line. -/
theorem no_location {u : Fin 2 → ℝ} (hu : ∀ a : Fin 2 → ℚ, a ≠ 0 → ∀ c : ℚ, lin a u ≠ c)
    {T : ℕ → Set Pl} (hT : ∀ ε > 0, ∃ n, ∀ p ∈ T n, dist p.1 u < ε) : ¬ IsLocation Str T := by
  have key : ∀ a : Fin 2 → ℚ, a ≠ 0 → ∀ c : ℚ, ¬ Hits T {p | lin a p.1 = c} := by
    intro a ha c h
    have h1 : ∀ᶠ z in nhds u, lin a z ≠ c :=
      (continuous_lin a).continuousAt.eventually_ne (hu a ha c)
    obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 h1
    obtain ⟨n, hn⟩ := hT ε hε
    obtain ⟨p, hp, hp'⟩ := h n
    exact h2 (hn p hp) hp'
  rintro ⟨_, ⟨A, hA, h⟩, _⟩
  rcases hA with ⟨p, rfl⟩ | hA
  · obtain ⟨q, _, hq⟩ := p.2
    refine key (Pi.single 0 1) (by simp) (q 0) (h.mono ?_)
    rintro _ rfl
    change lin (Pi.single 0 1) _ = _
    rw [lin_single, hq]; simp [rat]
  · obtain ⟨_, ⟨a, ha, c, hc⟩, _⟩ := hA
    exact key a ha c (h.mono hc)

/-- The points within `1/(n+1)` of the missing origin do not form a location. -/
theorem origin_not_location : ¬ IsLocation Str (near 0) := by
  intro h
  let P : ℚ → ℚ → Fin 2 → ℚ := fun a b => ![a, b]
  have hP : ∀ a b, a ≠ 0 ∨ b ≠ 0 → rat (P a b) ∈ Pl := fun a b hab =>
    ⟨P a b, fun e => by
      have h0 := congrFun e 0
      have h1 := congrFun e 1
      simp [P] at h0 h1; tauto, rfl⟩
  let A : Set Pl := {p | p.1 1 = 0 ∧ 0 < p.1 0}
  let B : Set Pl := {p | p.1 0 = 0 ∧ 0 < p.1 1}
  have seg : ∀ p q r : Pl, r.1 ∈ segment ℝ p.1 q.1 → ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s + t = 1 ∧
      ∀ i, r.1 i = s * p.1 i + t * q.1 i := by
    rintro p q r ⟨s, t, hs, ht, hst, e⟩
    exact ⟨s, t, hs, ht, hst, fun i => by rw [← e]; simp⟩
  have pos : ∀ {s t x y : ℝ}, 0 ≤ s → 0 ≤ t → s + t = 1 → 0 < x → 0 < y → 0 < s * x + t * y := by
    intro s t x y hs ht hst hx hy
    rcases hs.eq_or_lt with rfl | hs
    · obtain rfl : t = 1 := by linarith
      simpa using hy
    · have := mul_pos hs hx; have := mul_nonneg ht hy.le; linarith
  have hA : A ∈ Str := by
    refine ⟨⟨⟨_, hP 1 0 (by simp)⟩, by simp [A, P, rat], ⟨_, hP 2 0 (by simp)⟩,
      by simp [A, P, rat], fun e => ?_⟩, ⟨Pi.single 1 1, by simp, 0, fun p hp => ?_⟩, ?_⟩
    · have := congrFun (congrArg Subtype.val e) 0; simp [P, rat] at this
    · rw [lin_single]; simp [hp.1]
    · intro p hp q hq r hr
      obtain ⟨s, t, hs, ht, hst, e⟩ := seg p q r hr
      exact ⟨by rw [e, hp.1, hq.1]; ring, by rw [e]; exact pos hs ht hst hp.2 hq.2⟩
  have hB : B ∈ Str := by
    refine ⟨⟨⟨_, hP 0 1 (by simp)⟩, by simp [B, P, rat], ⟨_, hP 0 2 (by simp)⟩,
      by simp [B, P, rat], fun e => ?_⟩, ⟨Pi.single 0 1, by simp, 0, fun p hp => ?_⟩, ?_⟩
    · have := congrFun (congrArg Subtype.val e) 1; simp [P, rat] at this
    · rw [lin_single]; simp [hp.1]
    · intro p hp q hq r hr
      obtain ⟨s, t, hs, ht, hst, e⟩ := seg p q r hr
      exact ⟨by rw [e, hp.1, hq.1]; ring, by rw [e]; exact pos hs ht hst hp.2 hq.2⟩
  refine h.sep A B ⟨Or.inr hA, Or.inr hB, disjoint_left.2 fun p hp hp' => ?_, ?_⟩ ⟨?_, ?_⟩
  · exact hp.2.ne' hp'.1
  · rintro l hl hs ⟨⟨p, hpl, hp⟩, q, hql, hq⟩
    -- the midpoint is a rational point on the line and on neither axis
    obtain ⟨a, _, ha⟩ := p.2
    obtain ⟨b, _, hb⟩ := q.2
    have hm : rat (P (a 0 / 2) (b 1 / 2)) ∈ Pl := hP _ _ (Or.inl (by
      have : (0 : ℝ) < a 0 := by have := hp.2; rw [ha] at this; exact this
      have : (0 : ℚ) < a 0 := by exact_mod_cast this
      positivity))
    have h1 : (⟨_, hm⟩ : Pl) ∈ l := by
      refine hl.2.2 p hpl q hql _ ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      ext i
      have e1 := hp.1; have e2 := hq.1
      rw [ha] at e1; rw [hb] at e2
      simp only [rat] at e1 e2
      fin_cases i <;> simp [P, rat, ha, hb, e1, e2] <;> ring
    have h2 := hp.2; have h3 := hq.2
    rw [ha] at h2; rw [hb] at h3
    simp only [rat] at h2 h3
    rcases hs h1 with h4 | h4
    · have := h4.1; simp [P, rat] at this; rw [this] at h3; simp at h3
    · have := h4.1; simp [P, rat] at this; rw [this] at h2; simp at h2
  · intro n
    refine ⟨⟨_, hP (1 / (n + 2)) 0 (Or.inl (by positivity))⟩, ?_, by simp [P, rat], by
      simp [P, rat]; positivity⟩
    change dist (rat (P (1 / (n + 2)) 0)) 0 < 1 / ((n : ℝ) + 1)
    rw [dist_pi_lt_iff (by positivity)]
    have : (0 : ℝ) < n + 2 := by positivity
    intro i
    fin_cases i
    · simp [P, rat, abs_of_pos this]
      exact inv_strictAnti₀ (by positivity) (by linarith)
    · simp [P, rat]; positivity
  · intro n
    refine ⟨⟨_, hP 0 (1 / (n + 2)) (Or.inr (by positivity))⟩, ?_, by simp [P, rat], by
      simp [P, rat]; positivity⟩
    change dist (rat (P 0 (1 / (n + 2)))) 0 < 1 / ((n : ℝ) + 1)
    rw [dist_pi_lt_iff (by positivity)]
    have : (0 : ℝ) < n + 2 := by positivity
    intro i
    fin_cases i
    · simp [P, rat]; positivity
    · simp [P, rat, abs_of_pos this]
      exact inv_strictAnti₀ (by positivity) (by linarith)

/-- The same points on one rational line through the origin do form a location, so there is one
for each rational direction. -/
theorem axis_location {d : Fin 2 → ℚ} (hd : d ≠ 0) : IsLocation Str
    fun n => near 0 n ∩ {p | ∃ r : ℚ, p.1 = rat (r • d)} := by
  let T : ℕ → Set Pl := fun n => near 0 n ∩ {p | ∃ r : ℚ, p.1 = rat (r • d)}
  have hmem : ∀ r : ℚ, r ≠ 0 → rat (r • d) ∈ Pl := fun r hr => ⟨_, smul_ne_zero hr hd, rfl⟩
  have hinj : ∀ {r s : ℚ}, rat (r • d) = rat (s • d) → r = s := by
    intro r s h
    obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
      by_contra h; push Not at h; exact hd (funext h)
    have := congrFun h i
    simp only [rat, Pi.smul_apply, smul_eq_mul, Rat.cast_inj] at this
    exact mul_right_cancel₀ hi this
  have hnz : ∀ {p : Pl} {r : ℚ}, p.1 = rat (r • d) → r ≠ 0 := by
    rintro p r h rfl
    obtain ⟨q, hq, e⟩ := p.2
    rw [h] at e
    refine hq (funext fun i => ?_)
    have := congrFun e i
    simp [rat] at this
    exact_mod_cast this.symm
  have e0 : ∀ r : ℚ, rat (r • d) = (r : ℝ) • rat d := fun r => by ext i; simp [rat]
  have hd0 : 0 < ‖rat d‖ := norm_pos_iff.2 fun e => hd (funext fun i => by
    have := congrFun e i; simp [rat] at this; exact_mod_cast this)
  -- members have points with small parameter
  have small : ∀ ε : ℚ, 0 < ε → ∃ n, ∀ p ∈ T n, ∀ r : ℚ, p.1 = rat (r • d) → |r| < ε := by
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0 : ℝ) < ε * ‖rat d‖ from by positivity)
    refine ⟨n, fun p hp r hr => ?_⟩
    have h1 : dist p.1 0 < 1 / ((n : ℝ) + 1) := hp.1
    rw [dist_zero_right, hr, e0, norm_smul, Real.norm_eq_abs] at h1
    have := lt_of_mul_lt_mul_right (h1.trans hn) hd0.le
    exact_mod_cast this
  have between : ∀ {a b c : ℚ}, a ≤ b → b ≤ c →
      rat (b • d) ∈ segment ℝ (rat (a • d)) (rat (c • d)) := by
    intro a b c h1 h2
    rcases h1.eq_or_lt with rfl | h3
    · exact left_mem_segment _ _ _
    have h4 : (0 : ℝ) < c - a := by
      have : a < c := h3.trans_le h2
      have : (a : ℝ) < c := by exact_mod_cast this
      linarith
    have h1' : (a : ℝ) ≤ b := by exact_mod_cast h1
    have h2' : (b : ℝ) ≤ c := by exact_mod_cast h2
    refine ⟨(c - b) / (c - a), (b - a) / (c - a), div_nonneg (by linarith) h4.le,
      div_nonneg (by linarith) h4.le, by field_simp; ring, ?_⟩
    rw [e0, e0, e0, smul_smul, smul_smul, ← add_smul]
    congr 1; field_simp; ring
  let axis : Set Pl := {p | ∃ r : ℚ, p.1 = rat (r • d)}
  have hperp : (![-d 1, d 0] : Fin 2 → ℚ) ≠ 0 := fun e => hd (by
    have h0 := congrFun e 0; have h1 := congrFun e 1
    simp at h0 h1
    ext i; fin_cases i <;> simp [h0, h1])
  have hline : ∀ r : ℚ, lin (![-d 1, d 0] : Fin 2 → ℚ) (rat (r • d)) = ((0 : ℚ) : ℝ) := by
    intro r; simp [lin, rat, Fin.sum_univ_two]; ring
  -- the parts of the line between two parameters are lines
  have hstr : ∀ a b : ℚ, a < b → (∃ p : Pl, p.1 = rat (a • d)) → (∃ p : Pl, p.1 = rat (b • d)) →
      {p : Pl | ∃ r : ℚ, a ≤ r ∧ r ≤ b ∧ p.1 = rat (r • d)} ∈ Str := by
    rintro a b hab ⟨p, hp⟩ ⟨q, hq⟩
    refine ⟨⟨p, ⟨a, le_rfl, hab.le, hp⟩, q, ⟨b, hab.le, le_rfl, hq⟩, fun e => ?_⟩,
      ⟨_, hperp, 0, ?_⟩, ?_⟩
    · subst e; exact hab.ne (hinj (hp.symm.trans hq))
    · rintro z ⟨r, _, _, hr⟩; rw [hr]; exact hline r
    · rintro x ⟨r, h1, h2, hr⟩ y ⟨s, h3, h4, hs⟩ z ⟨m, k, hm, hk, hmk, e⟩
      -- the point is rational and on the line, so its parameter is rational
      obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
        by_contra h; push Not at h; exact hd (funext h)
      obtain ⟨w, _, hw⟩ := z.2
      have hi' : (d i : ℝ) ≠ 0 := by exact_mod_cast hi
      have e1 : z.1 = (m * r + k * s) • rat d := by
        rw [← e, hr, hs, e0, e0, smul_smul, smul_smul, add_smul]
      have e2 : (w i / d i : ℚ) = m * r + k * s := by
        have := congrFun e1 i
        rw [hw] at this
        simp only [rat, Pi.smul_apply, smul_eq_mul] at this
        push_cast; rw [this]; field_simp
      have e3 : z.1 = rat ((w i / d i) • d) := by rw [e0, e2, e1]
      have g1 : (a : ℝ) ≤ r := by exact_mod_cast h1
      have g2 : (r : ℝ) ≤ b := by exact_mod_cast h2
      have g3 : (a : ℝ) ≤ s := by exact_mod_cast h3
      have g4 : (s : ℝ) ≤ b := by exact_mod_cast h4
      refine ⟨_, ?_, ?_, e3⟩
      · have : (a : ℝ) ≤ (w i / d i : ℚ) := by
          have g : (a : ℝ) = m * a + k * a := by rw [← add_mul, hmk, one_mul]
          rw [e2, g]; gcongr
        exact_mod_cast this
      · have : ((w i / d i : ℚ) : ℝ) ≤ b := by
          have g : (b : ℝ) = m * b + k * b := by rw [← add_mul, hmk, one_mul]
          rw [e2, g]; gcongr
        exact_mod_cast this
  have pts : ∀ n, ∃ N : ℕ, ∀ r : ℚ, r ≠ 0 → |r| ≤ 1 / (N + 1) →
      ∀ h : rat (r • d) ∈ Pl, (⟨_, h⟩ : Pl) ∈ T n := by
    intro n
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show (0 : ℝ) < 1 / ((n : ℝ) + 1) / ‖rat d‖ by positivity)
    refine ⟨N, fun r _ hr h => ⟨?_, r, rfl⟩⟩
    change dist (rat (r • d)) 0 < 1 / ((n : ℝ) + 1)
    rw [dist_zero_right, e0, norm_smul, Real.norm_eq_abs]
    have h1 : |(r : ℝ)| ≤ 1 / ((N : ℝ) + 1) := by
      have : ((|r| : ℚ) : ℝ) ≤ ((1 / (N + 1) : ℚ) : ℝ) := by exact_mod_cast hr
      push_cast at this; exact this
    exact (lt_div_iff₀ hd0).1 (h1.trans_lt hN)
  refine ⟨fun n m h p hp => ⟨near_antitone 0 h hp.1, hp.2⟩, ⟨axis, Or.inr ?_, fun n => ?_⟩, ?_⟩
  · refine ⟨⟨⟨_, hmem 1 one_ne_zero⟩, ⟨1, rfl⟩, ⟨_, hmem 2 two_ne_zero⟩, ⟨2, rfl⟩, fun e => ?_⟩,
      ⟨_, hperp, 0, ?_⟩, ?_⟩
    · have := hinj (congrArg Subtype.val e); norm_num at this
    · rintro z ⟨r, hr⟩; rw [hr]; exact hline r
    · rintro x ⟨r, hr⟩ y ⟨s, hs⟩ z hz
      rcases lt_trichotomy r s with h | h | h
      · obtain ⟨t, _, _, ht⟩ := (hstr r s h ⟨x, hr⟩ ⟨y, hs⟩).2.2 x ⟨r, le_rfl, h.le, hr⟩ y
          ⟨s, h.le, le_rfl, hs⟩ z hz
        exact ⟨t, ht⟩
      · subst h
        rw [hr, hs, segment_same] at hz; exact ⟨r, hz⟩
      · obtain ⟨t, _, _, ht⟩ := (hstr s r h ⟨y, hs⟩ ⟨x, hr⟩).2.2 x ⟨r, h.le, le_rfl, hr⟩ y
          ⟨s, le_rfl, h.le, hs⟩ z hz
        exact ⟨t, ht⟩
  · obtain ⟨N, hN⟩ := pts n
    have h0 : (1 : ℚ) / (N + 1) ≠ 0 := by positivity
    exact ⟨⟨_, hmem _ h0⟩, hN _ h0 (by rw [abs_of_pos (by positivity)]) _, _, rfl⟩
  rintro A B hAB ⟨h1, h2⟩
  have hT : Antitone T := fun n m h p hp => ⟨near_antitone 0 h hp.1, hp.2⟩
  let Pos : Set Pl := {p | ∃ r : ℚ, 0 < r ∧ p.1 = rat (r • d)}
  let Neg : Set Pl := {p | ∃ r : ℚ, r < 0 ∧ p.1 = rat (r • d)}
  have side : ∀ A : Set Pl, Hits T A → Hits T (A ∩ Pos) ∨ Hits T (A ∩ Neg) := by
    intro A h
    refine Hits.or hT fun n => ?_
    obtain ⟨p, hp, hpA⟩ := h n
    obtain ⟨r, hr⟩ := hp.2
    rcases (hnz hr).lt_or_gt with h | h
    · exact ⟨p, hp, Or.inr ⟨hpA, r, h, hr⟩⟩
    · exact ⟨p, hp, Or.inl ⟨hpA, r, h, hr⟩⟩
  -- a point or line that is hit on one side contains everything near the origin on that side
  have fill : ∀ A : Set Pl, PL Str A → (Hits T (A ∩ Pos) → ∃ p ∈ A, ∃ r : ℚ, 0 < r ∧
      p.1 = rat (r • d) ∧ ∀ s : ℚ, 0 < s → s ≤ r → ∀ q : Pl, q.1 = rat (s • d) → q ∈ A) ∧
      (Hits T (A ∩ Neg) → ∃ p ∈ A, ∃ r : ℚ, r < 0 ∧
      p.1 = rat (r • d) ∧ ∀ s : ℚ, s < 0 → r ≤ s → ∀ q : Pl, q.1 = rat (s • d) → q ∈ A) := by
    intro A hA
    have conv : ∀ {p q : Pl} {r s : ℚ}, p ∈ A → q ∈ A → p.1 = rat (r • d) → q.1 = rat (s • d) →
        ∀ t, r ≤ t → t ≤ s → ∀ z : Pl, z.1 = rat (t • d) → z ∈ A := by
      intro p q r s hp hq hr hs t h1 h2 z hz
      rcases hA with ⟨w, rfl⟩ | hA
      · obtain rfl : p = w := hp
        obtain rfl : q = p := hq
        obtain rfl := hinj (hr.symm.trans hs)
        obtain rfl := le_antisymm h1 h2
        exact Subtype.ext (hz.trans hr.symm)
      · exact hA.2.2 p hp q hq z (by rw [hz, hr, hs]; exact between h1 h2)
    constructor
    · intro h
      obtain ⟨p, _, hpA, r, hr0, hr⟩ := h 0
      refine ⟨p, hpA, r, hr0, hr, fun s hs0 hsr q hq => ?_⟩
      obtain ⟨n, hn⟩ := small s hs0
      obtain ⟨p', hp', hpA', r', hr0', hr'⟩ := h n
      have := hn p' hp' r' hr'
      rw [abs_of_pos hr0'] at this
      exact conv hpA' hpA hr' hr s this.le hsr q hq
    · intro h
      obtain ⟨p, _, hpA, r, hr0, hr⟩ := h 0
      refine ⟨p, hpA, r, hr0, hr, fun s hs0 hsr q hq => ?_⟩
      obtain ⟨n, hn⟩ := small (-s) (by linarith)
      obtain ⟨p', hp', hpA', r', hr0', hr'⟩ := h n
      have := hn p' hp' r' hr'
      rw [abs_of_neg hr0'] at this
      exact conv hpA hpA' hr hr' s hsr (by linarith) q hq
  have cross : ∀ A B : Set Pl, Separated Str A B → Hits T (A ∩ Neg) → Hits T (B ∩ Pos) → False := by
    intro A B hAB h1 h2
    obtain ⟨p, hp, r, hr0, hr, h3⟩ := (fill A hAB.1).2 h1
    obtain ⟨q, hq, s, hs0, hs, h4⟩ := (fill B hAB.2.1).1 h2
    refine hAB.2.2.2 _ (hstr r s (hr0.trans hs0) ⟨p, hr⟩ ⟨q, hs⟩) ?_
      ⟨⟨p, ⟨r, le_rfl, (hr0.trans hs0).le, hr⟩, hp⟩, q, ⟨s, (hr0.trans hs0).le, le_rfl, hs⟩, hq⟩
    rintro z ⟨t, ht1, ht2, ht⟩
    rcases (hnz ht).lt_or_gt with h | h
    · exact Or.inl (h3 t h ht1 z ht)
    · exact Or.inr (h4 t h ht2 z ht)
  rcases side A h1 with h3 | h3 <;> rcases side B h2 with h4 | h4
  · obtain ⟨p, hp, r, hr0, hr, h5⟩ := (fill A hAB.1).1 h3
    obtain ⟨q, hq, s, hs0, hs, h6⟩ := (fill B hAB.2.1).1 h4
    have hm : min r s ≠ 0 := (lt_min hr0 hs0).ne'
    exact disjoint_left.1 hAB.2.2.1
      (h5 _ (lt_min hr0 hs0) (min_le_left _ _) ⟨_, hmem _ hm⟩ rfl)
      (h6 _ (lt_min hr0 hs0) (min_le_right _ _) ⟨_, hmem _ hm⟩ rfl)
  · exact cross B A hAB.symm h4 h3
  · exact cross A B hAB h3 h4
  · obtain ⟨p, hp, r, hr0, hr, h5⟩ := (fill A hAB.1).2 h3
    obtain ⟨q, hq, s, hs0, hs, h6⟩ := (fill B hAB.2.1).2 h4
    have hm : max r s ≠ 0 := (max_lt hr0 hs0).ne
    exact disjoint_left.1 hAB.2.2.1
      (h5 _ (max_lt hr0 hs0) (le_max_left _ _) ⟨_, hmem _ hm⟩ rfl)
      (h6 _ (max_lt hr0 hs0) (le_max_right _ _) ⟨_, hmem _ hm⟩ rfl)

end Plane

/-! ### The integer lattice -/

/-- Neighbors in the lattice: one coordinate differs by one. -/
def Adj {ι : Type*} (p q : ι → ℤ) : Prop :=
  ∃ i, (q i = p i + 1 ∨ p i = q i + 1) ∧ ∀ j, j ≠ i → q j = p j

/-- No three points of the lattice are mutually adjacent (Section 11.2). -/
theorem no_triangle {ι : Type*} [Fintype ι] {p q r : ι → ℤ} (h1 : Adj p q) (h2 : Adj q r) :
    ¬ Adj p r := by
  classical
  have key : ∀ {p q : ι → ℤ}, Adj p q → ∑ j, q j = ∑ j, p j + 1 ∨ ∑ j, p j = ∑ j, q j + 1 := by
    rintro p q ⟨i, h, h'⟩
    have e : ∑ j ∈ Finset.univ.erase i, q j = ∑ j ∈ Finset.univ.erase i, p j :=
      Finset.sum_congr rfl fun j hj => h' j (Finset.ne_of_mem_erase hj)
    have hq := Finset.add_sum_erase Finset.univ q (Finset.mem_univ i)
    have hp := Finset.add_sum_erase Finset.univ p (Finset.mem_univ i)
    exact h.imp (fun h => by linarith) fun h => by linarith
  intro h3
  rcases key h1 with h1 | h1 <;> rcases key h2 with h2 | h2 <;> rcases key h3 with h3 | h3 <;>
    omega

end LinearStructures.Locations
