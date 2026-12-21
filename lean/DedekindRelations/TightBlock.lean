import DedekindRelations.Completion

/-!
# Tight blocks: the completeness of `Q̄` (Section 6.2 of the paper)

The Tight Block theorem is proved through least upper bounds for an orientation; the
bracketing family used is the one in the paper, written with the order.
-/

namespace DedekindRelations

open Classical

set_option linter.unusedSectionVars false

variable {Q : Type*} [LinearBetweenness Q]

/-! ## Lemmas 6.1 and 6.2 -/

theorem disjoint_interval_iff [LinearOrder Q] [Oriented Q] {a b c d : Q} :
    Disjoint (interval a b) (interval c d) ↔
      (a < c ∧ a < d ∧ b < c ∧ b < d) ∨ (c < a ∧ c < b ∧ d < a ∧ d < b) := by
  rcases le_total a b with h1 | h1 <;> rcases le_total c d with h2 | h2
  · rw [disjoint_interval_iff_of_le h1 h2]; grind
  · rw [interval_comm c d, disjoint_interval_iff_of_le h1 h2]; grind
  · rw [interval_comm a b, disjoint_interval_iff_of_le h1 h2]; grind
  · rw [interval_comm a b, interval_comm c d, disjoint_interval_iff_of_le h1 h2]; grind

/-- Lemma 6.2: for pairwise disjoint intervals `I`, `J`, `K`, if `p ∤ q ∤ r` for some
`p ∈ I`, `q ∈ J`, `r ∈ K`, then it holds for all such points.  (The hypothesis that `I` and
`K` are disjoint is not needed: it follows from the others.) -/
theorem line_up {I J K : Q × Q} (hIJ : Disjoint (interval I.1 I.2) (interval J.1 J.2))
    (hJK : Disjoint (interval J.1 J.2) (interval K.1 K.2))
    {p q r : Q} (hp : Bet I.1 p I.2) (hq : Bet J.1 q J.2) (hr : Bet K.1 r K.2)
    (h : SBet p q r) {p' q' r' : Q} (hp' : Bet I.1 p' I.2) (hq' : Bet J.1 q' J.2)
    (hr' : Bet K.1 r' K.2) : SBet p' q' r' := by
  obtain ⟨_, _⟩ := exists_oriented Q
  rw [disjoint_interval_iff] at hIJ hJK
  simp only [bet_iff_le, sbet_iff_lt] at *
  grind

variable [DenseBetweenness Q]

/-- Finitely many `x`-intervals contain a common `x`-interval. -/
theorem Relation.exists_rel_subset_finset (x : Relation Q) (T : Finset (Q × Q))
    (hT : ∀ p ∈ T, x.rel p.1 p.2) :
    ∃ e f, x.rel e f ∧ ∀ p ∈ T, interval e f ⊆ interval p.1 p.2 := by
  induction T using Finset.induction_on with
  | empty =>
    obtain ⟨a, b, h⟩ := x.isBetRel.existence
    exact ⟨a, b, h, by simp⟩
  | insert p T _ ih =>
    obtain ⟨e, f, hef, hsub⟩ := ih (fun q hq => hT q (Finset.mem_insert_of_mem hq))
    obtain ⟨e', f', hef', heq⟩ := x.intersection hef (hT p (Finset.mem_insert_self p T))
    refine ⟨e', f', hef', ?_⟩
    intro q hq
    rcases Finset.mem_insert.1 hq with rfl | hq
    · rw [heq]; exact Set.inter_subset_right
    · rw [heq]; exact Set.inter_subset_left.trans (hsub q hq)

/-- Lemma 6.1: finitely many distinct relations have pairwise disjoint intervals. -/
theorem Relation.exists_pairwise_disjoint (s : Finset (Relation Q)) :
    ∃ I : Relation Q → Q × Q, (∀ x ∈ s, x.rel (I x).1 (I x).2) ∧
      ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
        Disjoint (interval (I x).1 (I x).2) (interval (I y).1 (I y).2) := by
  have : Nonempty Q := by
    obtain ⟨u, -⟩ := LinearBetweenness.exists_pair (Q := Q)
    exact ⟨u⟩
  have h : ∀ x y : Relation Q, ∃ p q : Q × Q, x ≠ y →
      (x.rel p.1 p.2 ∧ y.rel q.1 q.2 ∧ Disjoint (interval p.1 p.2) (interval q.1 q.2)) := by
    intro x y
    by_cases hxy : x = y
    · exact ⟨(Classical.arbitrary Q, Classical.arbitrary Q),
        (Classical.arbitrary Q, Classical.arbitrary Q), fun h => absurd hxy h⟩
    · obtain ⟨a, b, c, d, hdis, hx, -, hy, -⟩ := Relation.exists_disjoint_of_ne hxy
      exact ⟨(a, b), (c, d), fun _ => ⟨hx, hy, hdis⟩⟩
  choose P R hPR using h
  have hI : ∀ x : Relation Q, x ∈ s → ∃ I : Q × Q, x.rel I.1 I.2 ∧
      (∀ y ∈ s, y ≠ x → interval I.1 I.2 ⊆ interval (P x y).1 (P x y).2 ∧
        interval I.1 I.2 ⊆ interval (R y x).1 (R y x).2) := by
    intro x _
    obtain ⟨e, f, hef, hsub⟩ := x.exists_rel_subset_finset
      ((s.erase x).image (fun y => P x y) ∪ (s.erase x).image (fun y => R y x)) (by
        intro p hp
        rcases Finset.mem_union.1 hp with hp | hp
        · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hp
          exact (hPR x y (Finset.ne_of_mem_erase hy).symm).1
        · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hp
          exact (hPR y x (Finset.ne_of_mem_erase hy)).2.1)
    refine ⟨(e, f), hef, ?_⟩
    intro y hy hyx
    exact ⟨hsub _ (Finset.mem_union_left _ (Finset.mem_image.2
        ⟨y, Finset.mem_erase.2 ⟨hyx, hy⟩, rfl⟩)),
      hsub _ (Finset.mem_union_right _ (Finset.mem_image.2
        ⟨y, Finset.mem_erase.2 ⟨hyx, hy⟩, rfl⟩))⟩
  have hI' : ∀ x : Relation Q, ∃ I : Q × Q, x ∈ s → (x.rel I.1 I.2 ∧
      (∀ y ∈ s, y ≠ x → interval I.1 I.2 ⊆ interval (P x y).1 (P x y).2 ∧
        interval I.1 I.2 ⊆ interval (R y x).1 (R y x).2)) := by
    intro x
    by_cases hx : x ∈ s
    · obtain ⟨I, hI⟩ := hI x hx
      exact ⟨I, fun _ => hI⟩
    · exact ⟨(Classical.arbitrary Q, Classical.arbitrary Q), fun h => absurd h hx⟩
  choose I hIs using hI'
  refine ⟨I, fun x hx => (hIs x hx).1, ?_⟩
  intro x hx y hy hxy
  have h1 := ((hIs x hx).2 y hy hxy.symm).1
  have h2 := ((hIs y hy).2 x hx hxy).2
  exact Set.disjoint_of_subset h1 h2 (hPR x y hxy).2.2

/-! ## Least upper bounds, for an orientation -/

/-- For an orientation of `Q`, a nonempty set of relations that is bounded above has a least
upper bound. -/
theorem Relation.exists_isLUB [LinearOrder Q] [Oriented Q] (S : Set (Relation Q))
    (hne : S.Nonempty) (hbdd : BddAbove S) : ∃ t, IsLUB S t := by
  obtain ⟨y, hy⟩ := hbdd
  obtain ⟨u, hu⟩ := Relation.exists_upper y
  have hSu : ∀ s ∈ S, s.Upper u := fun s hs => Relation.le_iff_upper.1 (hy hs) u hu
  obtain ⟨s0, hs0⟩ := hne
  obtain ⟨l, hl⟩ := Relation.exists_lower s0
  let F : Set (Q × Q) := {p | p.1 ≤ p.2 ∧ (∃ s ∈ S, s.Lower p.1) ∧ ∀ s ∈ S, s.Upper p.2}
  have hmem : ∀ a b, (∃ s ∈ S, s.Lower a) → (∀ s ∈ S, s.Upper b) → (a, b) ∈ F := by
    rintro a b ⟨s, hs, hsa⟩ hb
    exact ⟨Relation.Lower.le_upper hsa (hb s hs), ⟨s, hs, hsa⟩, hb⟩
  have hF : IsBracketing F := by
    refine ⟨⟨(l, u), hmem l u ⟨s0, hs0, hl⟩ hSu⟩, ?_, ?_⟩
    · rintro p ⟨hp1, ⟨s, hs, hsp⟩, hp2⟩ q ⟨hq1, ⟨s', hs', hsq⟩, hq2⟩
      have h1 : p.1 ≤ q.2 := Relation.Lower.le_upper hsp (hq2 s hs)
      have h2 : q.1 ≤ p.2 := Relation.Lower.le_upper hsq (hp2 s' hs')
      refine ⟨max p.1 q.1, ?_, ?_⟩
      · rw [bet_iff_le]; exact Or.inl ⟨le_max_left _ _, max_le hp1 h2⟩
      · rw [bet_iff_le]; exact Or.inl ⟨le_max_right _ _, max_le h1 hq1⟩
    · intro c d hcd
      have key : ∀ lo hi : Q, lo < hi → ∃ p ∈ F, ¬ (p.1 ≤ lo ∧ hi ≤ p.2) := by
        intro lo hi hlt
        obtain ⟨e, he1, he2⟩ := exists_between hlt
        by_cases hall : ∀ s ∈ S, s.Upper e
        · refine ⟨(min l e, e), hmem _ _ ⟨s0, hs0, hl.anti (min_le_left _ _)⟩ hall, ?_⟩
          simp only [not_and, not_le]
          intro _; exact he2
        · push Not at hall
          obtain ⟨s, hs, hse⟩ := hall
          have hlow : s.Lower e := (Relation.lower_or_upper s e).resolve_right hse
          refine ⟨(e, max u e), hmem _ _ ⟨s, hs, hlow⟩
            (fun s' hs' => (hSu s' hs').mono (le_max_left _ _)), ?_⟩
          simp only [not_and, not_le]
          intro h; exact absurd h (not_le.2 he1)
      rcases lt_or_gt_of_ne hcd with h | h
      · obtain ⟨p, hp, hn⟩ := key c d h
        refine ⟨p, hp, ?_⟩
        have := hp.1
        simp only [bet_iff_le]
        grind
      · obtain ⟨p, hp, hn⟩ := key d c h
        refine ⟨p, hp, ?_⟩
        have := hp.1
        simp only [bet_iff_le]
        grind
  refine ⟨generate F hF, ?_, ?_⟩
  · intro s hs
    rw [Relation.le_iff_upper]
    intro b hb
    by_contra hsb
    obtain ⟨c, hbc, hsc⟩ := Relation.exists_gt_lower_of_not_upper hsb
    have hm : (c, max u c) ∈ F :=
      hmem _ _ ⟨s, hs, hsc⟩ (fun s' hs' => (hSu s' hs').mono (le_max_left _ _))
    obtain ⟨a, hab, hr⟩ := hb
    obtain ⟨m, hm1, hm2⟩ := hr _ hm
    have := le_max_right u c
    simp only [bet_iff_le] at hm1 hm2
    grind
  · intro y' hy'
    rw [Relation.le_iff_upper]
    intro b hb
    have hSb : ∀ s ∈ S, s.Upper b := fun s hs => Relation.le_iff_upper.1 (hy' hs) b hb
    refine ⟨min l b, min_le_right _ _, ?_⟩
    rintro p ⟨hp1, ⟨s, hs, hsp⟩, hp2⟩
    have h1 : p.1 ≤ b := Relation.Lower.le_upper hsp (hSb s hs)
    have h2 : l ≤ p.2 := Relation.Lower.le_upper hl (hp2 s0 hs0)
    refine ⟨max (min l b) p.1, ?_, ?_⟩
    · rw [bet_iff_le]; exact Or.inl ⟨le_max_left _ _, max_le (min_le_right _ _) h1⟩
    · rw [bet_iff_le]; exact Or.inl ⟨le_max_right _ _, max_le ((min_le_left _ _).trans h2) hp1⟩

/-! ## The Tight Block theorem -/

/-- Theorem 3 (Tight Block): `Q̄` has the Tight Block property. -/
theorem Relation.tightBlockProperty : TightBlockProperty (Relation Q) := by
  intro S hne y hy
  by_cases hS : ∀ s ∈ S, s = y
  · refine ⟨y, ⟨hy, ?_⟩, hy, hy, ?_⟩
    · intro a ha m _
      rw [hS a ha]; exact bet_left y m
    · rw [Set.pair_eq_singleton, setBet_singleton]; exact hy
  push Not at hS
  obtain ⟨s0, hs0, hs0y⟩ := hS
  obtain ⟨a, b, c, d, hdis, hx, -, hyr, -⟩ := Relation.exists_disjoint_of_ne hs0y
  have hac : a ≠ c := fun h =>
    Set.disjoint_left.1 hdis (left_mem_interval a b) (h ▸ left_mem_interval c d)
  obtain ⟨_, _, hlt⟩ := exists_oriented_of_ne hac
  have hs0lt : s0 < y :=
    (Relation.lt_iff_of_disjoint (I := (a, b)) (J := (c, d)) hx hyr hdis (bet_left a b)
      (bet_left c d)).1.2 hlt
  have hyub : y ∈ upperBounds S := by
    intro s hs
    by_contra h
    rw [not_le] at h
    exact hy s0 hs0 s hs (sbet_iff_lt.2 (Or.inl ⟨hs0lt, h⟩))
  obtain ⟨t, ht⟩ := Relation.exists_isLUB S ⟨s0, hs0⟩ ⟨y, hyub⟩
  have hub : ∀ s ∈ S, s ≤ t := fun s hs => ht.1 hs
  have hty : t ≤ y := ht.2 hyub
  have htb : IsBlock S t := by
    intro p hp q hq h
    rw [sbet_iff_lt] at h
    have := hub p hp
    have := hub q hq
    grind
  refine ⟨t, ⟨htb, ?_⟩, hy, htb, ?_, ?_, ?_⟩
  · -- tightness
    intro e he m hm
    obtain ⟨hmb, -, hm1, -, hm3⟩ := hm
    rw [bet_iff_le]
    by_cases hmu : m ∈ upperBounds S
    · exact Or.inl ⟨hub e he, ht.2 hmu⟩
    have hml : ∀ s ∈ S, m ≤ s := by
      intro s hs
      by_contra h
      rw [not_le] at h
      apply hmu
      intro s' hs'
      by_contra h'
      rw [not_le] at h'
      exact hmb s hs s' hs' (sbet_iff_lt.2 (Or.inl ⟨h, h'⟩))
    have hcase : ∀ s ∈ S, s = m ∨ s = t := by
      intro s hs
      have h1 := hm1 s hs m (by simp) t (by simp)
      rw [sbet_iff_lt] at h1
      have := hml s hs
      have := hub s hs
      grind
    rcases hcase e he with h | h
    · left
      refine ⟨hub e he, ht.2 ?_⟩
      intro s hs
      rcases hcase s hs with h' | h'
      · exact h'.le
      · have : s = e := hm3 ⟨hs, by simp [h']⟩ ⟨he, by simp [h]⟩
        rw [this, h]
    · right
      rw [h]
      exact ⟨hml t (h ▸ he), le_rfl⟩
  · intro e he p hp q hq h
    rw [sbet_iff_lt] at h
    have := hub e he
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
    grind
  · intro f hf
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl
    · exact hy
    · exact htb
  · intro p hp q hq
    have h1 := hub p hp.1
    have h2 := hub q hq.1
    have h3 := hp.2
    have h4 := hq.2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h3 h4
    grind

end DedekindRelations
