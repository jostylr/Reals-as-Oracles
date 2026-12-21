import DedekindRelations.TightBlock

/-!
# Symmetric Dedekind cuts (Section 7 of the paper)
-/

namespace DedekindRelations

open Classical

set_option linter.unusedSectionVars false

variable {Q : Type*} [LinearBetweenness Q]

/-- A symmetric Dedekind cut `(A, B, C)`. -/
structure IsSymCut (A B C : Set Q) : Prop where
  /-- Nonempty. -/
  nonempty : A.Nonempty ∧ C.Nonempty
  /-- Separated. -/
  separated : SetSBet A C ∧ ∀ b ∈ B, ∀ a ∈ A, ∀ c ∈ C, SBet a b c
  /-- Comprehensive. -/
  comprehensive : A ∪ B ∪ C = Set.univ
  /-- Singular. -/
  singular : B.Subsingleton
  /-- Open. -/
  isOpen : ∀ a ∈ A, ∀ c ∈ C, (∃ a' ∈ A, SBet a a' c) ∧ (∃ c' ∈ C, SBet a c' c)

/-- `(A, B, C)` and `(C, B, A)` are the same cut. -/
theorem IsSymCut.swap {A B C : Set Q} (h : IsSymCut A B C) : IsSymCut C B A := by
  refine ⟨⟨h.nonempty.2, h.nonempty.1⟩, ⟨⟨⟨h.separated.1.1.2.1, h.separated.1.1.1, ?_⟩,
    h.separated.1.2.symm⟩, ?_⟩, ?_, h.singular, ?_⟩
  · rw [Set.inter_comm]; exact h.separated.1.1.2.2
  · intro b hb c hc a ha; exact (h.separated.2 b hb a ha c hc).symm
  · rw [← h.comprehensive]; ext q; simp only [Set.mem_union]; tauto
  · intro c hc a ha
    obtain ⟨⟨a', ha', h1⟩, ⟨c', hc', h2⟩⟩ := h.isOpen a ha c hc
    exact ⟨⟨c', hc', h2.symm⟩, ⟨a', ha', h1.symm⟩⟩

theorem IsSymCut.mem_or {A B C : Set Q} (h : IsSymCut A B C) (q : Q) : q ∈ A ∨ q ∈ B ∨ q ∈ C := by
  have : q ∈ A ∪ B ∪ C := h.comprehensive ▸ Set.mem_univ q
  simpa [or_assoc] using this

/-- A cut can be oriented so that `A` lies below `B`, which lies below `C`. -/
theorem IsSymCut.exists_oriented {A B C : Set Q} (h : IsSymCut A B C) :
    ∃ _ : LinearOrder Q, Oriented Q ∧ (∀ a ∈ A, ∀ c ∈ C, a < c) ∧ (∀ b ∈ B, ∀ a ∈ A, a < b) ∧
      (∀ b ∈ B, ∀ c ∈ C, b < c) := by
  obtain ⟨a0, ha0⟩ := h.nonempty.1
  obtain ⟨c0, hc0⟩ := h.nonempty.2
  have hdisj : ∀ a ∈ A, ∀ c ∈ C, a ≠ c := fun a ha c hc hac =>
    Set.disjoint_left.1 h.separated.1.2 ha (hac ▸ hc)
  obtain ⟨_, _, hlt⟩ := exists_oriented_of_ne (hdisj a0 ha0 c0 hc0)
  have h1 : ∀ a ∈ A, a < c0 := by
    intro a ha
    by_contra hn
    have := hdisj a ha c0 hc0
    have hb := h.separated.1.1.2.1 c0 hc0 a0 ha0 a ha
    rw [sbet_iff_lt] at hb
    grind
  have hAC : ∀ a ∈ A, ∀ c ∈ C, a < c := by
    intro a ha c hc
    by_contra hn
    have := hdisj a ha c hc
    have := h1 a ha
    have hb := h.separated.1.1.1 a ha c hc c0 hc0
    rw [sbet_iff_lt] at hb
    grind
  refine ⟨inferInstance, inferInstance, hAC, ?_, ?_⟩
  · intro b hb a ha
    have := h.separated.2 b hb a ha c0 hc0
    have := hAC a ha c0 hc0
    rw [sbet_iff_lt] at *
    grind
  · intro b hb c hc
    have := h.separated.2 b hb a0 ha0 c hc
    have := hAC a0 ha0 c hc
    rw [sbet_iff_lt] at *
    grind

/-- Lemma 7.1: no element of `A` lies strictly between two elements of `B ∪ C`, and no element
of `B` lies strictly between two elements of `A`.  (Apply to `h.swap` for the other half.) -/
theorem IsSymCut.convex {A B C : Set Q} (h : IsSymCut A B C) :
    (∀ a ∈ A, ∀ p ∈ B ∪ C, ∀ q ∈ B ∪ C, ¬ SBet p a q) ∧
    (∀ b ∈ B, ∀ a ∈ A, ∀ a' ∈ A, ¬ SBet a b a') := by
  obtain ⟨_, _, hAC, hBA, hBC⟩ := h.exists_oriented
  constructor
  · intro a ha p hp q hq
    have h1 : a < p := by rcases hp with hp | hp; exact hBA p hp a ha; exact hAC a ha p hp
    have h2 : a < q := by rcases hq with hq | hq; exact hBA q hq a ha; exact hAC a ha q hq
    rw [sbet_iff_lt]; grind
  · intro b hb a ha a' ha'
    have h1 := hBA b hb a ha
    have h2 := hBA b hb a' ha'
    rw [sbet_iff_lt]; grind

/-! ## From cuts to relations -/

/-- The relation of a cut: `a ∣ b` meets both `A ∪ B` and `C ∪ B`. -/
def cutRel (A B C : Set Q) (a b : Q) : Prop :=
  (∃ m, Bet a m b ∧ (m ∈ A ∨ m ∈ B)) ∧ (∃ m, Bet a m b ∧ (m ∈ C ∨ m ∈ B))

theorem cutRel_symm {A B C : Set Q} {a b : Q} (h : cutRel A B C a b) : cutRel A B C b a := by
  obtain ⟨⟨m, hm, h1⟩, ⟨n, hn, h2⟩⟩ := h
  exact ⟨⟨m, hm.symm, h1⟩, ⟨n, hn.symm, h2⟩⟩

/-- For an orientation with `A` below `C`, the relation of the cut in sorted form. -/
theorem cutRel_iff_of_le [LinearOrder Q] [Oriented Q] {A B C : Set Q} (h : IsSymCut A B C)
    (hAC : ∀ a ∈ A, ∀ c ∈ C, a < c) (hBA : ∀ b ∈ B, ∀ a ∈ A, a < b)
    (hBC : ∀ b ∈ B, ∀ c ∈ C, b < c) {a b : Q} (hab : a ≤ b) :
    cutRel A B C a b ↔ (a ∈ A ∨ a ∈ B) ∧ (b ∈ C ∨ b ∈ B) := by
  constructor
  · rintro ⟨⟨m, hm, h1⟩, ⟨n, hn, h2⟩⟩
    rw [bet_iff_le] at hm hn
    constructor
    · rcases h.mem_or a with ha | ha | ha
      · exact Or.inl ha
      · exact Or.inr ha
      · rcases h1 with h1 | h1
        · have := hAC m h1 a ha; grind
        · have := hBC m h1 a ha; grind
    · rcases h.mem_or b with hb | hb | hb
      · rcases h2 with h2 | h2
        · have := hAC b hb n h2; grind
        · have := hBA n h2 b hb; grind
      · exact Or.inr hb
      · exact Or.inl hb
  · rintro ⟨h1, h2⟩
    exact ⟨⟨a, bet_left a b, h1⟩, ⟨b, bet_right a b, h2⟩⟩

/-- Proposition 7.1: the relation of a cut is a betweenness relation whose roots are exactly
the elements of `B`. -/
theorem cutRel_isBetRel [DenseBetweenness Q] {A B C : Set Q} (h : IsSymCut A B C) :
    IsBetRel (cutRel A B C) ∧ ∀ q, cutRel A B C q q ↔ q ∈ B := by
  obtain ⟨_, _, hAC, hBA, hBC⟩ := h.exists_oriented
  have hchar := fun a b (hab : a ≤ b) => cutRel_iff_of_le h hAC hBA hBC hab
  have hsymm : ∀ p q, cutRel A B C p q ↔ cutRel A B C q p := fun p q => ⟨cutRel_symm, cutRel_symm⟩
  have hA : ∀ q, q ∈ A → q ∉ B ∧ q ∉ C := fun q hq =>
    ⟨fun hb => lt_irrefl q (hBA q hb q hq), fun hc => lt_irrefl q (hAC q hq q hc)⟩
  have hC : ∀ q, q ∈ C → q ∉ B := fun q hq hb => lt_irrefl q (hBC q hb q hq)
  have hroot : ∀ q, cutRel A B C q q ↔ q ∈ B := by
    intro q
    rw [hchar q q le_rfl]
    have := hA q; have := hC q
    tauto
  have hsym : Rel.Symm (cutRel A B C) := fun _ _ => cutRel_symm
  have hcons : Rel.Consistency (cutRel A B C) := by
    intro a b c d hch hab
    rw [betChain_four] at hch
    obtain ⟨⟨m, hm, h1⟩, ⟨n, hn, h2⟩⟩ := hab
    have hsub : interval a b ⊆ interval c d := interval_subset_interval hch.2.1 hch.2.2.1
    exact ⟨⟨m, hsub hm, h1⟩, ⟨n, hsub hn, h2⟩⟩
  have hsing : Rel.Singular (cutRel A B C) := fun c d hc hd =>
    h.singular ((hroot c).1 hc) ((hroot d).1 hd)
  have hsep : Rel.Separation (cutRel A B C) := by
    intro a b m hab hs
    rw [sbet_iff_lt] at hs
    have hm := h.mem_or m
    have hAm := hA m
    have hCm := hC m
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hchar a b (by order)] at hab
      rw [hchar a m h1.le, hchar m b h2.le, hroot m]
      unfold ExactlyOne; grind
    · rw [hsymm a b, hchar b a (by order)] at hab
      rw [hsymm a m, hsymm m b, hchar m a h2.le, hchar b m h1.le, hroot m]
      unfold ExactlyOne; grind
  have hcl : Rel.Closed (cutRel A B C) := by
    intro c hc
    rw [hroot] at hc
    obtain ⟨a0, ha0⟩ := h.nonempty.1
    obtain ⟨c0, hc0⟩ := h.nonempty.2
    rcases h.mem_or c with hcA | hcB | hcC
    · obtain ⟨⟨a', ha', hs⟩, -⟩ := h.isOpen c hcA c0 hc0
      have := hAC a' ha' c0 hc0
      refine ⟨a', c0, (hchar a' c0 this.le).2 ⟨Or.inl ha', Or.inl hc0⟩, ?_⟩
      rw [sbet_iff_lt] at hs
      rw [mem_interval, bet_iff_le]; grind
    · exact absurd hcB hc
    · obtain ⟨-, ⟨c', hc', hs⟩⟩ := h.isOpen a0 ha0 c hcC
      have := hAC a0 ha0 c' hc'
      refine ⟨a0, c', (hchar a0 c' this.le).2 ⟨Or.inl ha0, Or.inl hc'⟩, ?_⟩
      rw [sbet_iff_lt] at hs
      rw [mem_interval, bet_iff_le]; grind
  refine ⟨⟨hsym, ?_, hsep, hcons, hsing, Rel.inward_of_closed hsym hsep hcons hsing hcl⟩, hroot⟩
  obtain ⟨a0, ha0⟩ := h.nonempty.1
  obtain ⟨c0, hc0⟩ := h.nonempty.2
  exact ⟨a0, c0, ⟨a0, bet_left _ _, Or.inl ha0⟩, ⟨c0, bet_right _ _, Or.inl hc0⟩⟩

/-- The relation of a symmetric Dedekind cut. -/
def cutRelation [DenseBetweenness Q] (A B C : Set Q) (h : IsSymCut A B C) : Relation Q :=
  ⟨cutRel A B C, (cutRel_isBetRel h).1⟩

theorem cutRelation_isRoot [DenseBetweenness Q] {A B C : Set Q} (h : IsSymCut A B C) (q : Q) :
    (cutRelation A B C h).IsRoot q ↔ q ∈ B := (cutRel_isBetRel h).2 q

/-! ## From relations to cuts -/

/-- Two non-roots are on the same side of `x` if some `x`-interval is disjoint from the
interval between them. -/
def Relation.SameSideOf (x : Relation Q) (p q : Q) : Prop :=
  ¬ x.IsRoot p ∧ ¬ x.IsRoot q ∧ ∃ a b, x.rel a b ∧ Disjoint (interval a b) (interval p q)

/-- `(A, B, C)` is the cut of `x`: `B` is the set of roots and `A`, `C` are the two sides. -/
def Relation.IsCutOf (x : Relation Q) (A B C : Set Q) : Prop :=
  B = {q | x.IsRoot q} ∧ A.Nonempty ∧ C.Nonempty ∧ (∀ p, p ∈ A ∪ C ↔ ¬ x.IsRoot p) ∧
  (∀ p ∈ A, ∀ q ∈ A, x.SameSideOf p q) ∧ (∀ p ∈ C, ∀ q ∈ C, x.SameSideOf p q) ∧
  (∀ p ∈ A, ∀ q ∈ C, ¬ x.SameSideOf p q)

variable [DenseBetweenness Q]

section OrientedSides

variable [LinearOrder Q] [Oriented Q] (x : Relation Q)

/-- The non-roots below `x`. -/
def Relation.LSide : Set Q := {p | x.Lower p ∧ ¬ x.Upper p}

/-- The non-roots above `x`. -/
def Relation.USide : Set Q := {p | x.Upper p ∧ ¬ x.Lower p}

variable {x}

theorem Relation.sameSideOf_iff {p q : Q} :
    x.SameSideOf p q ↔ (p ∈ x.LSide ∧ q ∈ x.LSide) ∨ (p ∈ x.USide ∧ q ∈ x.USide) := by
  have hl := x.lower_or_upper
  simp only [Relation.SameSideOf, Relation.LSide, Relation.USide, Set.mem_ofPred_eq,
    Relation.isRoot_iff]
  constructor
  · rintro ⟨hp, hq, a, b, hab, hdis⟩
    obtain ⟨a, b, hab, hle, hdis⟩ : ∃ a b, x.rel a b ∧ a ≤ b ∧
        Disjoint (interval a b) (interval p q) := by
      rcases le_total a b with h | h
      · exact ⟨a, b, hab, h, hdis⟩
      · exact ⟨b, a, x.symm hab, h, by rw [interval_comm b a]; exact hdis⟩
    rw [disjoint_interval_iff] at hdis
    have hU : x.Upper b := ⟨a, hle, hab⟩
    have hL : x.Lower a := ⟨b, hle, hab⟩
    rcases hdis with hd | hd
    · have := hU.mono hd.2.2.1.le
      have := hU.mono hd.2.2.2.le
      have := hl p; have := hl q
      tauto
    · have := hL.anti hd.1.le
      have := hL.anti hd.2.2.1.le
      have := hl p; have := hl q
      tauto
  · rintro (⟨⟨hp1, hp2⟩, ⟨hq1, hq2⟩⟩ | ⟨⟨hp1, hp2⟩, ⟨hq1, hq2⟩⟩)
    · refine ⟨by tauto, by tauto, ?_⟩
      obtain ⟨c, hc, hcl⟩ := Relation.exists_gt_lower_of_not_upper hp2
      obtain ⟨c', hc', hcl'⟩ := Relation.exists_gt_lower_of_not_upper hq2
      obtain ⟨u, hu⟩ := x.exists_upper
      obtain ⟨m, hm, hpm, hqm⟩ : ∃ m, x.Lower m ∧ p < m ∧ q < m := by
        rcases le_total p q with h | h
        · exact ⟨c', hcl', lt_of_le_of_lt h hc', hc'⟩
        · exact ⟨c, hcl, hc, lt_of_le_of_lt h hc⟩
      have hmu := Relation.Lower.le_upper hm hu
      refine ⟨m, u, Relation.rel_of_lower_upper hm hu, ?_⟩
      rw [disjoint_interval_iff]
      right; exact ⟨hpm, by order, hqm, by order⟩
    · refine ⟨by tauto, by tauto, ?_⟩
      obtain ⟨c, hc, hcu⟩ := Relation.exists_lt_upper_of_not_lower hp2
      obtain ⟨c', hc', hcu'⟩ := Relation.exists_lt_upper_of_not_lower hq2
      obtain ⟨l, hl'⟩ := x.exists_lower
      obtain ⟨m, hm, hpm, hqm⟩ : ∃ m, x.Upper m ∧ m < p ∧ m < q := by
        rcases le_total p q with h | h
        · exact ⟨c, hcu, hc, lt_of_lt_of_le hc h⟩
        · exact ⟨c', hcu', lt_of_lt_of_le hc' h, hc'⟩
      have hlm := Relation.Lower.le_upper hl' hm
      refine ⟨l, m, Relation.rel_of_lower_upper hl' hm, ?_⟩
      rw [disjoint_interval_iff]
      left; exact ⟨by order, by order, hpm, hqm⟩

theorem Relation.not_mem_lSide_and_uSide (q : Q) : ¬ (q ∈ x.LSide ∧ q ∈ x.USide) :=
  fun h => h.1.2 h.2.1

theorem Relation.mem_sides_iff (q : Q) : (q ∈ x.LSide ∨ q ∈ x.USide) ↔ ¬ x.IsRoot q := by
  have := x.lower_or_upper q
  simp only [Relation.LSide, Relation.USide, Set.mem_ofPred_eq, Relation.isRoot_iff]
  tauto

theorem Relation.lSide_lt_uSide {p q : Q} (hp : p ∈ x.LSide) (hq : q ∈ x.USide) : p < q := by
  have := Relation.Lower.le_upper hp.1 hq.1
  rcases eq_or_lt_of_le this with rfl | h
  · exact absurd hp.1 hq.2
  · exact h

theorem Relation.lSide_nonempty [Unblocked Q] (x : Relation Q) : x.LSide.Nonempty := by
  obtain ⟨u, hu⟩ := x.exists_lower
  obtain ⟨b, c, hbc⟩ := Unblocked.unblocked u
  rw [sbet_iff_lt] at hbc
  obtain ⟨p, hp⟩ : ∃ p, p < u := by grind
  exact ⟨p, hu.anti hp.le, fun h => absurd (Relation.Lower.le_upper hu h) (not_le.2 hp)⟩

theorem Relation.uSide_nonempty [Unblocked Q] (x : Relation Q) : x.USide.Nonempty := by
  obtain ⟨u, hu⟩ := x.exists_upper
  obtain ⟨b, c, hbc⟩ := Unblocked.unblocked u
  rw [sbet_iff_lt] at hbc
  obtain ⟨p, hp⟩ : ∃ p, u < p := by grind
  exact ⟨p, hu.mono hp.le, fun h => absurd (Relation.Lower.le_upper h hu) (not_le.2 hp)⟩

/-- For an orientation, the lower side, the roots and the upper side form a symmetric cut. -/
theorem Relation.isSymCut_sides (x : Relation Q) (hL : x.LSide.Nonempty)
    (hU : x.USide.Nonempty) : IsSymCut x.LSide {q | x.IsRoot q} x.USide := by
  refine ⟨⟨hL, hU⟩, ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩, ?_, ?_, ?_⟩
  · intro e he b hb c hc
    have := Relation.lSide_lt_uSide he hb
    have := Relation.lSide_lt_uSide he hc
    rw [sbet_iff_lt]; grind
  · intro f hf b hb c hc
    have := Relation.lSide_lt_uSide hb hf
    have := Relation.lSide_lt_uSide hc hf
    rw [sbet_iff_lt]; grind
  · intro p hp; exact absurd hp (Relation.not_mem_lSide_and_uSide p)
  · rw [Set.disjoint_left]; intro p hp hp'; exact Relation.not_mem_lSide_and_uSide p ⟨hp, hp'⟩
  · intro b hb a ha c hc
    have hb' := Relation.isRoot_iff.1 hb
    have h1 := Relation.Lower.le_upper ha.1 hb'.2
    have h2 := Relation.Lower.le_upper hb'.1 hc.1
    have h3 : a ≠ b := fun h => ha.2 (h ▸ hb'.2)
    have h4 : b ≠ c := fun h => hc.2 (h ▸ hb'.1)
    rw [sbet_iff_lt]; left; exact ⟨lt_of_le_of_ne h1 h3, lt_of_le_of_ne h2 h4⟩
  · ext q
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    have := (Relation.mem_sides_iff (x := x) q)
    tauto
  · intro p hp q hq; exact x.root_unique hp hq
  · intro a ha c hc
    constructor
    · obtain ⟨c1, hc1, hl1⟩ := Relation.exists_gt_lower_of_not_upper ha.2
      obtain ⟨a', h1, h2⟩ := exists_between hc1
      have ha' : a' ∈ x.LSide := by
        refine ⟨hl1.anti h2.le, fun hu => ?_⟩
        have r1 : x.IsRoot a' := Relation.isRoot_iff.2 ⟨hl1.anti h2.le, hu⟩
        have r2 : x.IsRoot c1 := Relation.isRoot_iff.2 ⟨hl1, hu.mono h2.le⟩
        exact absurd (x.root_unique r1 r2) h2.ne
      exact ⟨a', ha', sbet_iff_lt.2 (Or.inl ⟨h1, Relation.lSide_lt_uSide ha' hc⟩)⟩
    · obtain ⟨c1, hc1, hu1⟩ := Relation.exists_lt_upper_of_not_lower hc.2
      obtain ⟨c', h1, h2⟩ := exists_between hc1
      have hc' : c' ∈ x.USide := by
        refine ⟨hu1.mono h1.le, fun hl => ?_⟩
        have r1 : x.IsRoot c' := Relation.isRoot_iff.2 ⟨hl, hu1.mono h1.le⟩
        have r2 : x.IsRoot c1 := Relation.isRoot_iff.2 ⟨hl.anti h1.le, hu1⟩
        exact absurd (x.root_unique r2 r1) h1.ne
      exact ⟨c', hc', sbet_iff_lt.2 (Or.inl ⟨Relation.lSide_lt_uSide ha hc', h2⟩)⟩

theorem Relation.isCutOf_sides (x : Relation Q) (hL : x.LSide.Nonempty)
    (hU : x.USide.Nonempty) : x.IsCutOf x.LSide {q | x.IsRoot q} x.USide := by
  refine ⟨rfl, hL, hU, fun p => Relation.mem_sides_iff p, ?_, ?_, ?_⟩
  · intro p hp q hq; exact Relation.sameSideOf_iff.2 (Or.inl ⟨hp, hq⟩)
  · intro p hp q hq; exact Relation.sameSideOf_iff.2 (Or.inr ⟨hp, hq⟩)
  · intro p hp q hq h
    rcases Relation.sameSideOf_iff.1 h with h | h
    · exact Relation.not_mem_lSide_and_uSide q ⟨h.2, hq⟩
    · exact Relation.not_mem_lSide_and_uSide p ⟨hp, h.1⟩

/-- For an orientation, the cut of `x` consists of its lower and upper sides, in some order. -/
theorem Relation.IsCutOf.sides {A B C : Set Q} (h : x.IsCutOf A B C) :
    B = {q | x.IsRoot q} ∧
      ((A = x.LSide ∧ C = x.USide) ∨ (A = x.USide ∧ C = x.LSide)) := by
  obtain ⟨hB, ⟨a0, ha0⟩, ⟨c0, hc0⟩, hAC, hAA, hCC, hACn⟩ := h
  refine ⟨hB, ?_⟩
  simp only [Relation.sameSideOf_iff] at hAA hCC hACn
  have hLU := Relation.not_mem_lSide_and_uSide (x := x)
  have hnr := Relation.mem_sides_iff (x := x)
  have hAC' : ∀ p, (p ∈ A ∨ p ∈ C) ↔ ¬ x.IsRoot p := fun p => by
    rw [← hAC p]; exact Iff.rfl
  rcases hAA a0 ha0 a0 ha0 with ha | ha
  · left
    constructor
    · ext p
      have := hAA p; have := hACn a0 ha0 p; have := hAC' p; have := hnr p; have := hLU p
      have := hLU a0
      grind
    · ext p
      have := hCC p; have := hAA p; have := hACn a0 ha0 p; have := hAC' p; have := hnr p
      have := hLU p; have := hLU a0
      grind
  · right
    constructor
    · ext p
      have := hAA p; have := hACn a0 ha0 p; have := hAC' p; have := hnr p; have := hLU p
      have := hLU a0
      grind
    · ext p
      have := hCC p; have := hAA p; have := hACn a0 ha0 p; have := hAC' p; have := hnr p
      have := hLU p; have := hLU a0
      grind

end OrientedSides

/-! ## Lemma 7.2: the two sides of a relation -/

namespace Relation

variable {x : Relation Q}

theorem sameSideOf_refl {p : Q} (hp : ¬ x.IsRoot p) : x.SameSideOf p p := by
  obtain ⟨_, _⟩ := exists_oriented Q
  rw [sameSideOf_iff]
  have := (mem_sides_iff (x := x) p).2 hp
  tauto

theorem SameSideOf.symm {p q : Q} (h : x.SameSideOf p q) : x.SameSideOf q p := by
  obtain ⟨hp, hq, a, b, hab, hdis⟩ := h
  exact ⟨hq, hp, a, b, hab, by rw [interval_comm q p]; exact hdis⟩

theorem SameSideOf.trans {p q r : Q} (h1 : x.SameSideOf p q) (h2 : x.SameSideOf q r) :
    x.SameSideOf p r := by
  obtain ⟨_, _⟩ := exists_oriented Q
  rw [sameSideOf_iff] at *
  have := not_mem_lSide_and_uSide (x := x) q
  tauto

/-- There are at most two sides. -/
theorem sameSideOf_or {p q r : Q} (hp : ¬ x.IsRoot p) (hq : ¬ x.IsRoot q) (hr : ¬ x.IsRoot r) :
    x.SameSideOf p q ∨ x.SameSideOf q r ∨ x.SameSideOf p r := by
  obtain ⟨_, _⟩ := exists_oriented Q
  simp only [sameSideOf_iff]
  have := (mem_sides_iff (x := x) p).2 hp
  have := (mem_sides_iff (x := x) q).2 hq
  have := (mem_sides_iff (x := x) r).2 hr
  tauto

/-- In an unblocked space there are exactly two sides. -/
theorem exists_not_sameSideOf [Unblocked Q] (x : Relation Q) :
    ∃ p q, ¬ x.IsRoot p ∧ ¬ x.IsRoot q ∧ ¬ x.SameSideOf p q := by
  obtain ⟨_, _⟩ := exists_oriented Q
  obtain ⟨p, hp⟩ := x.lSide_nonempty
  obtain ⟨q, hq⟩ := x.uSide_nonempty
  refine ⟨p, q, (mem_sides_iff p).1 (Or.inl hp), (mem_sides_iff q).1 (Or.inr hq), ?_⟩
  rw [sameSideOf_iff]
  have := not_mem_lSide_and_uSide (x := x) p
  have := not_mem_lSide_and_uSide (x := x) q
  tauto

/-- Every relation of an unblocked space has a cut. -/
theorem exists_isCutOf [Unblocked Q] (x : Relation Q) :
    ∃ A C, x.IsCutOf A {q | x.IsRoot q} C := by
  obtain ⟨_, _⟩ := exists_oriented Q
  exact ⟨x.LSide, x.USide, x.isCutOf_sides x.lSide_nonempty x.uSide_nonempty⟩

/-- Proposition 7.2: the two sides of a relation, with its roots, form a symmetric Dedekind
cut. -/
theorem IsCutOf.isSymCut {A B C : Set Q} (h : x.IsCutOf A B C) : IsSymCut A B C := by
  obtain ⟨_, _⟩ := exists_oriented Q
  obtain ⟨hB, hs⟩ := h.sides
  have hA := h.2.1
  have hC := h.2.2.1
  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [hB]; exact x.isSymCut_sides hA hC
  · rw [hB]; exact (x.isSymCut_sides hC hA).swap

/-- Theorem 4, first half: the relation of the cut of `x` is `x`. -/
theorem IsCutOf.cutRelation_eq {A B C : Set Q} (h : x.IsCutOf A B C) (h' : IsSymCut A B C) :
    cutRelation A B C h' = x := by
  obtain ⟨_, _, hAC, hBA, hBC⟩ := h'.exists_oriented
  obtain ⟨hB, hs⟩ := h.sides
  obtain ⟨a0, ha0⟩ := h.2.1
  obtain ⟨c0, hc0⟩ := h.2.2.1
  have hs' : A = x.LSide ∧ C = x.USide := by
    rcases hs with hs | ⟨h1, h2⟩
    · exact hs
    · have := lSide_lt_uSide (h2 ▸ hc0) (h1 ▸ ha0)
      exact absurd (hAC a0 ha0 c0 hc0) (lt_asymm this)
  obtain ⟨rfl, rfl⟩ := hs'
  subst hB
  have key : ∀ a b, a ≤ b → (cutRel x.LSide {q | x.IsRoot q} x.USide a b ↔ x.rel a b) := by
    intro a b hab
    rw [cutRel_iff_of_le h' hAC hBA hBC hab, rel_iff_of_le hab]
    simp only [LSide, USide, Set.mem_ofPred_eq, isRoot_iff]
    tauto
  apply Relation.ext
  funext a b
  apply propext
  rcases le_total a b with hab | hab
  · exact key a b hab
  · exact ⟨fun hc => x.symm ((key b a hab).1 (cutRel_symm hc)),
      fun hx => cutRel_symm ((key b a hab).2 (x.symm hx))⟩

end Relation

/-- Theorem 4, second half: the cut of the relation of a cut is that cut. -/
theorem IsSymCut.isCutOf {A B C : Set Q} (h : IsSymCut A B C) :
    (cutRelation A B C h).IsCutOf A B C := by
  obtain ⟨_, _, hAC, hBA, hBC⟩ := h.exists_oriented
  have hchar := fun a b (hab : a ≤ b) => cutRel_iff_of_le h hAC hBA hBC hab
  have hroot := cutRelation_isRoot h
  have hA : ∀ q, q ∈ A → q ∉ B ∧ q ∉ C := fun q hq =>
    ⟨fun hb => lt_irrefl q (hBA q hb q hq), fun hc => lt_irrefl q (hAC q hq q hc)⟩
  have hC : ∀ q, q ∈ C → q ∉ B := fun q hq hb => lt_irrefl q (hBC q hb q hq)
  obtain ⟨a0, ha0⟩ := h.nonempty.1
  obtain ⟨c0, hc0⟩ := h.nonempty.2
  refine ⟨?_, h.nonempty.1, h.nonempty.2, ?_, ?_, ?_, ?_⟩
  · ext q; exact (hroot q).symm
  · intro p
    rw [hroot]
    have := h.mem_or p; have := hA p; have := hC p
    simp only [Set.mem_union]
    tauto
  · intro p hp q hq
    refine ⟨fun hr => (hA p hp).1 ((hroot p).1 hr), fun hr => (hA q hq).1 ((hroot q).1 hr), ?_⟩
    obtain ⟨m, hm, hpm, hqm⟩ : ∃ m ∈ A, p ≤ m ∧ q ≤ m := by
      rcases le_total p q with hpq | hpq
      · exact ⟨q, hq, hpq, le_rfl⟩
      · exact ⟨p, hp, le_rfl, hpq⟩
    obtain ⟨⟨a', ha', hs⟩, -⟩ := h.isOpen m hm c0 hc0
    have h1 := hAC m hm c0 hc0
    have h2 := hAC a' ha' c0 hc0
    rw [sbet_iff_lt] at hs
    have h3 : m < a' := by grind
    refine ⟨a', c0, (hchar a' c0 h2.le).2 ⟨Or.inl ha', Or.inl hc0⟩, ?_⟩
    rw [disjoint_interval_iff]
    right; exact ⟨by order, by order, by order, by order⟩
  · intro p hp q hq
    refine ⟨fun hr => hC p hp ((hroot p).1 hr), fun hr => hC q hq ((hroot q).1 hr), ?_⟩
    obtain ⟨m, hm, hpm, hqm⟩ : ∃ m ∈ C, m ≤ p ∧ m ≤ q := by
      rcases le_total p q with hpq | hpq
      · exact ⟨p, hp, le_rfl, hpq⟩
      · exact ⟨q, hq, hpq, le_rfl⟩
    obtain ⟨-, ⟨c', hc', hs⟩⟩ := h.isOpen a0 ha0 m hm
    have h1 := hAC a0 ha0 m hm
    have h2 := hAC a0 ha0 c' hc'
    rw [sbet_iff_lt] at hs
    have h3 : c' < m := by grind
    refine ⟨a0, c', (hchar a0 c' h2.le).2 ⟨Or.inl ha0, Or.inl hc'⟩, ?_⟩
    rw [disjoint_interval_iff]
    left; exact ⟨by order, by order, by order, by order⟩
  · rintro p hp q hq ⟨-, -, a, b, hab, hdis⟩
    obtain ⟨e, f, hef, hle, hdis⟩ : ∃ e f, cutRel A B C e f ∧ e ≤ f ∧
        Disjoint (interval e f) (interval p q) := by
      rcases le_total a b with h' | h'
      · exact ⟨a, b, hab, h', hdis⟩
      · exact ⟨b, a, cutRel_symm hab, h', by rw [interval_comm b a]; exact hdis⟩
    rw [hchar e f hle] at hef
    rw [disjoint_interval_iff] at hdis
    have := hAC p hp q hq
    rcases hdis with hd | hd
    · rcases hef.2 with hf | hf
      · have := hAC p hp f hf; order
      · have := hBA f hf p hp; order
    · rcases hef.1 with he | he
      · have := hAC e he q hq; order
      · have := hBC e he q hq; order

/-- Theorem 4: the relation rooted at `q` corresponds to the cut with `B = {q}`. -/
theorem Relation.isCutOf_ofPoint {q : Q} {A B C : Set Q}
    (h : (Relation.ofPoint q).IsCutOf A B C) : B = {q} := by
  rw [h.1]
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Relation.ofPoint_isRoot_iff]

end DedekindRelations
