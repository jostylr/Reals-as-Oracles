import DedekindRelations.RelationField

/-!
# Ordered Dedekind cuts (Section 12 of the paper)

The base is an ordered field `F` (the rationals in the paper).
-/

namespace DedekindRelations

open Classical OrderedFieldBase

set_option linter.unusedSectionVars false

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- A Dedekind cut `(A, B, C)`, labeled so that `A` is below `C`. -/
structure IsOrdCut (A B C : Set F) : Prop where
  /-- Nonempty. -/
  nonempty : A.Nonempty ∧ C.Nonempty
  /-- Ordered. -/
  ordered : (∀ a ∈ A, ∀ c ∈ C, a < c) ∧ ∀ b ∈ B, (∀ a ∈ A, a < b) ∧ ∀ c ∈ C, b < c
  /-- Comprehensive. -/
  comprehensive : A ∪ B ∪ C = Set.univ
  /-- Singular. -/
  singular : B.Subsingleton
  /-- Open. -/
  isOpen : (∀ a ∈ A, ∃ a' ∈ A, a < a') ∧ (∀ c ∈ C, ∃ c' ∈ C, c' < c)

/-- A lower cut. -/
structure IsLowerCut (A : Set F) : Prop where
  /-- Not Trivial. -/
  nontrivial : A.Nonempty ∧ A ≠ Set.univ
  /-- Downward Closed. -/
  downward : ∀ p ∈ A, ∀ q, q < p → q ∈ A
  /-- Open Above. -/
  openAbove : ∀ p ∈ A, ∃ q ∈ A, p < q

/-- An upper cut. -/
structure IsUpperCut (C : Set F) : Prop where
  /-- Not Trivial. -/
  nontrivial : C.Nonempty ∧ C ≠ Set.univ
  /-- Upward Closed. -/
  upward : ∀ p ∈ C, ∀ q, p < q → q ∈ C
  /-- Open Below. -/
  openBelow : ∀ p ∈ C, ∃ q ∈ C, q < p

namespace IsOrdCut

variable {A B C : Set F} (h : IsOrdCut A B C)
include h

theorem mem_or (q : F) : q ∈ A ∨ q ∈ B ∨ q ∈ C := by
  have : q ∈ A ∪ B ∪ C := h.comprehensive ▸ Set.mem_univ q
  simpa [or_assoc] using this

/-- Lemma 12.1(a): the three sets are pairwise disjoint. -/
theorem disjoint : Disjoint A B ∧ Disjoint A C ∧ Disjoint B C := by
  refine ⟨Set.disjoint_left.2 fun q ha hb => lt_irrefl q ((h.ordered.2 q hb).1 q ha),
    Set.disjoint_left.2 fun q ha hc => lt_irrefl q (h.ordered.1 q ha q hc),
    Set.disjoint_left.2 fun q hb hc => lt_irrefl q ((h.ordered.2 q hb).2 q hc)⟩

/-- Lemma 12.1(b). -/
theorem mem_lt_of_lt {a p : F} (ha : a ∈ A ∪ B) (hp : p < a) : p ∈ A := by
  rcases h.mem_or p with h1 | h1 | h1
  · exact h1
  · rcases ha with ha | ha
    · exact absurd ((h.ordered.2 p h1).1 a ha) (not_lt.2 hp.le)
    · exact absurd (h.singular ha h1) (ne_of_gt hp)
  · rcases ha with ha | ha
    · exact absurd (h.ordered.1 a ha p h1) (not_lt.2 hp.le)
    · exact absurd ((h.ordered.2 a ha).2 p h1) (not_lt.2 hp.le)

/-- Lemma 12.1(c). -/
theorem mem_gt_of_lt {b q : F} (hb : b ∈ C ∪ B) (hq : b < q) : q ∈ C := by
  rcases h.mem_or q with h1 | h1 | h1
  · rcases hb with hb | hb
    · exact absurd (h.ordered.1 q h1 b hb) (not_lt.2 hq.le)
    · exact absurd ((h.ordered.2 b hb).1 q h1) (not_lt.2 hq.le)
  · rcases hb with hb | hb
    · exact absurd ((h.ordered.2 q h1).2 b hb) (not_lt.2 hq.le)
    · exact absurd (h.singular hb h1) (ne_of_lt hq)
  · exact h1

/-- Lemma 12.1(d). -/
theorem mem_le_of_le {a p : F} (ha : a ∈ A ∪ B) (hp : p ≤ a) : p ∈ A ∪ B := by
  rcases eq_or_lt_of_le hp with rfl | hp
  · exact ha
  · exact Or.inl (h.mem_lt_of_lt ha hp)

/-- Lemma 12.1(e). -/
theorem mem_ge_of_le {b q : F} (hb : b ∈ C ∪ B) (hq : b ≤ q) : q ∈ C ∪ B := by
  rcases eq_or_lt_of_le hq with rfl | hq
  · exact hb
  · exact Or.inl (h.mem_gt_of_lt hb hq)

/-- Lemma 12.1(g): `A` is a lower cut. -/
theorem isLowerCut : IsLowerCut A := by
  refine ⟨⟨h.nonempty.1, ?_⟩, fun p hp q hq => h.mem_lt_of_lt (Or.inl hp) hq, h.isOpen.1⟩
  obtain ⟨c, hc⟩ := h.nonempty.2
  intro hA
  exact Set.disjoint_left.1 h.disjoint.2.1 (hA ▸ Set.mem_univ c) hc

/-- Lemma 12.1(g): `C` is an upper cut. -/
theorem isUpperCut : IsUpperCut C := by
  refine ⟨⟨h.nonempty.2, ?_⟩, fun p hp q hq => h.mem_gt_of_lt (Or.inl hp) hq, h.isOpen.2⟩
  obtain ⟨a, ha⟩ := h.nonempty.1
  intro hC
  exact Set.disjoint_left.1 h.disjoint.2.1 ha (hC ▸ Set.mem_univ a)

/-- `B` is the set of least elements of the complement of `A`. -/
theorem mem_B_iff {b : F} : b ∈ B ↔ b ∉ A ∧ ∀ r, r ∉ A → b ≤ r := by
  constructor
  · intro hb
    refine ⟨fun ha => Set.disjoint_left.1 h.disjoint.1 ha hb, fun r hr => ?_⟩
    rcases h.mem_or r with h1 | h1 | h1
    · exact absurd h1 hr
    · exact (h.singular hb h1).le
    · exact ((h.ordered.2 b hb).2 r h1).le
  · rintro ⟨hb, hmin⟩
    rcases h.mem_or b with h1 | h1 | h1
    · exact absurd h1 hb
    · exact h1
    · obtain ⟨c', hc', hlt⟩ := h.isOpen.2 b h1
      exact absurd (hmin c' fun ha => Set.disjoint_left.1 h.disjoint.2.1 ha hc') (not_le.2 hlt)

theorem mem_C_iff {c : F} : c ∈ C ↔ c ∉ A ∧ c ∉ B := by
  constructor
  · intro hc
    exact ⟨fun ha => Set.disjoint_left.1 h.disjoint.2.1 ha hc,
      fun hb => Set.disjoint_left.1 h.disjoint.2.2 hb hc⟩
  · rintro ⟨h1, h2⟩
    rcases h.mem_or c with h3 | h3 | h3
    · exact absurd h3 h1
    · exact absurd h3 h2
    · exact h3

omit h in
/-- Uniqueness in Proposition 12.1: `B` and `C` are determined by `A`. -/
theorem unique {A B C B' C' : Set F} (h : IsOrdCut A B C) (h' : IsOrdCut A B' C') :
    B = B' ∧ C = C' := by
  have hB : B = B' := by
    ext b; rw [h.mem_B_iff, h'.mem_B_iff]
  refine ⟨hB, ?_⟩
  ext c; rw [h.mem_C_iff, h'.mem_C_iff, hB]

omit h in
/-- Lemma 12.1(f): a cut `y` equals `x` when `x_<` is inside `y_<` and `x_>` is inside
`y_>`. -/
theorem eq_of_subset {A B C A' B' C' : Set F} (h : IsOrdCut A B C) (h' : IsOrdCut A' B' C')
    (hA : A ⊆ A') (hC : C ⊆ C') : A = A' ∧ B = B' ∧ C = C' := by
  have hA' : A' ⊆ A := by
    intro p hp
    rcases h.mem_or p with h1 | h1 | h1
    · exact h1
    · obtain ⟨p', hp', hlt⟩ := h'.isOpen.1 p hp
      have : p' ∈ C := h.mem_gt_of_lt (Or.inr h1) hlt
      exact absurd (hC this) fun hc => Set.disjoint_left.1 h'.disjoint.2.1 hp' hc
    · exact absurd (hC h1) fun hc => Set.disjoint_left.1 h'.disjoint.2.1 hp hc
  have e : A = A' := Set.Subset.antisymm hA hA'
  subst e
  exact ⟨rfl, h.unique h'⟩

/-- An ordered cut is a symmetric Dedekind cut. -/
theorem isSymCut : IsSymCut A B C := by
  refine ⟨h.nonempty, ⟨⟨⟨?_, ?_, ?_⟩, h.disjoint.2.1⟩, ?_⟩, h.comprehensive, h.singular, ?_⟩
  · intro e he b hb c hc hs
    rw [sbet_iff_lt] at hs
    have := h.ordered.1 e he b hb; have := h.ordered.1 e he c hc
    grind
  · intro f hf b hb c hc hs
    rw [sbet_iff_lt] at hs
    have := h.ordered.1 b hb f hf; have := h.ordered.1 c hc f hf
    grind
  · intro p hp q _
    exact absurd hp.2 fun hc => Set.disjoint_left.1 h.disjoint.2.1 hp.1 hc
  · intro b hb a ha c hc
    exact sbet_iff_lt.2 (Or.inl ⟨(h.ordered.2 b hb).1 a ha, (h.ordered.2 b hb).2 c hc⟩)
  · intro a ha c hc
    obtain ⟨a', ha', h1⟩ := h.isOpen.1 a ha
    obtain ⟨c', hc', h2⟩ := h.isOpen.2 c hc
    exact ⟨⟨a', ha', sbet_iff_lt.2 (Or.inl ⟨h1, h.ordered.1 a' ha' c hc⟩)⟩,
      ⟨c', hc', sbet_iff_lt.2 (Or.inl ⟨h.ordered.1 a ha c' hc', h2⟩)⟩⟩

end IsOrdCut

/-- The order tells the two sides of a symmetric cut apart. -/
theorem IsSymCut.isOrdCut_or {A B C : Set F} (h : IsSymCut A B C) :
    IsOrdCut A B C ∨ IsOrdCut C B A := by
  have key : ∀ {A B C : Set F}, IsSymCut A B C → ∀ a0 ∈ A, ∀ c0 ∈ C, a0 < c0 →
      IsOrdCut A B C := by
    intro A B C h a0 ha0 c0 hc0 hlt
    have hdis := Set.disjoint_left.1 h.separated.1.2
    have hblkA := h.separated.1.1.1
    have hblkC := h.separated.1.1.2.1
    have h1 : ∀ a ∈ A, a < c0 := by
      intro a ha
      by_contra hc
      have hne : a ≠ c0 := fun e => hdis ha (e ▸ hc0)
      exact hblkC c0 hc0 a0 ha0 a ha (sbet_iff_lt.2 (Or.inl ⟨hlt, by grind⟩))
    have hAC : ∀ a ∈ A, ∀ c ∈ C, a < c := by
      intro a ha c hc
      by_contra hcon
      have hne : a ≠ c := fun e => hdis ha (e ▸ hc)
      exact hblkA a ha c hc c0 hc0 (sbet_iff_lt.2 (Or.inl ⟨by grind, h1 a ha⟩))
    refine ⟨h.nonempty, ⟨hAC, fun b hb => ⟨fun a ha => ?_, fun c hc => ?_⟩⟩, h.comprehensive,
      h.singular, fun a ha => ?_, fun c hc => ?_⟩
    · have := h.separated.2 b hb a ha c0 hc0
      rw [sbet_iff_lt] at this
      have := h1 a ha
      grind
    · have := h.separated.2 b hb a0 ha0 c hc
      rw [sbet_iff_lt] at this
      have := hAC a0 ha0 c hc
      grind
    · obtain ⟨a', ha', hs⟩ := (h.isOpen a ha c0 hc0).1
      rw [sbet_iff_lt] at hs
      have := h1 a ha
      exact ⟨a', ha', by grind⟩
    · obtain ⟨c', hc', hs⟩ := (h.isOpen a0 ha0 c hc).2
      rw [sbet_iff_lt] at hs
      have := hAC a0 ha0 c hc
      exact ⟨c', hc', by grind⟩
  obtain ⟨a0, ha0⟩ := h.nonempty.1
  obtain ⟨c0, hc0⟩ := h.nonempty.2
  have hne : a0 ≠ c0 := fun e => Set.disjoint_left.1 h.separated.1.2 ha0 (e ▸ hc0)
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact Or.inl (key h a0 ha0 c0 hc0 hlt)
  · exact Or.inr (key h.swap c0 hc0 a0 ha0 hlt)

/-! ## Lower cuts -/

namespace IsLowerCut

variable {A : Set F} (h : IsLowerCut A)
include h

/-- Lemma 12.1(h): the complement of a lower cut is its set of upper bounds. -/
theorem compl_eq_upperBounds : Aᶜ = upperBounds A := by
  ext q
  constructor
  · intro hq p hp
    by_contra hc
    exact hq (h.downward p hp q (not_le.1 hc))
  · intro hq hqA
    obtain ⟨r, hr, hlt⟩ := h.openAbove q hqA
    exact absurd (hq hr) (not_le.2 hlt)

/-- Lemma 12.1(i): the complement is upward closed. -/
theorem compl_upward {q r : F} (hq : q ∉ A) (hr : q ≤ r) : r ∉ A := by
  intro hrA
  rcases eq_or_lt_of_le hr with rfl | hlt
  · exact hq hrA
  · exact hq (h.downward r hrA q hlt)

/-- Lemma 12.1(i): the complement is not finite. -/
theorem compl_infinite : Aᶜ.Infinite := by
  obtain ⟨q, hq⟩ : ∃ q, q ∉ A := by
    by_contra hc
    push Not at hc
    exact h.nontrivial.2 (Set.eq_univ_of_forall hc)
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => q + n) ?_ ?_
  · intro m n hmn
    exact_mod_cast add_left_cancel hmn
  · intro n
    exact h.compl_upward hq (by simp)

/-- Proposition 12.1: a lower cut `A` is `x_<` for a cut. -/
theorem exists_isOrdCut : ∃ B C, IsOrdCut A B C := by
  obtain ⟨q0, hq0⟩ : ∃ q, q ∉ A := by
    by_contra hc
    push Not at hc
    exact h.nontrivial.2 (Set.eq_univ_of_forall hc)
  have hlt : ∀ a ∈ A, ∀ c, c ∉ A → a < c := by
    intro a ha c hc
    by_contra hcon
    exact h.compl_upward hc (not_lt.1 hcon) ha
  refine ⟨{q | q ∉ A ∧ ∀ r, r ∉ A → q ≤ r}, {q | q ∉ A ∧ ¬ ∀ r, r ∉ A → q ≤ r}, ?_⟩
  have hC : ∀ c, (c ∉ A ∧ ¬ ∀ r, r ∉ A → c ≤ r) → ∃ c', (c' ∉ A ∧ ¬ ∀ r, r ∉ A → c' ≤ r) ∧
      c' < c := by
    rintro c ⟨hc, hnot⟩
    push Not at hnot
    obtain ⟨r, hr, hrc⟩ := hnot
    refine ⟨(r + c) / 2, ⟨h.compl_upward hr (by linarith), ?_⟩, by linarith⟩
    intro hmin
    have := hmin r hr
    linarith
  refine ⟨⟨h.nontrivial.1, ?_⟩, ⟨fun a ha c hc => hlt a ha c hc.1,
    fun b hb => ⟨fun a ha => hlt a ha b hb.1, fun c hc => ?_⟩⟩, ?_, ?_, h.openAbove, ?_⟩
  · by_cases hmin : ∀ r, r ∉ A → q0 ≤ r
    · exact ⟨q0 + 1, h.compl_upward hq0 (by linarith), fun hm => by
        have := hm q0 hq0; linarith⟩
    · exact ⟨q0, hq0, hmin⟩
  · have h1 := hb.2 c hc.1
    rcases eq_or_lt_of_le h1 with rfl | h2
    · exact absurd hb.2 hc.2
    · exact h2
  · ext q
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    tauto
  · intro p hp q hq
    exact le_antisymm (hp.2 q hq.1) (hq.2 p hp.1)
  · intro c hc
    obtain ⟨c', hc', hlt'⟩ := hC c hc
    exact ⟨c', hc', hlt'⟩

/-- Proposition 12.1: the cut with `x_< = A` is unique. -/
theorem existsUnique_isOrdCut : ∃! BC : Set F × Set F, IsOrdCut A BC.1 BC.2 := by
  obtain ⟨B, C, hBC⟩ := h.exists_isOrdCut
  refine ⟨(B, C), hBC, ?_⟩
  rintro ⟨B', C'⟩ h'
  obtain ⟨e1, e2⟩ := h'.unique hBC
  exact Prod.ext e1 e2

end IsLowerCut

/-! ## The bijection in ordered form -/

namespace Relation

/-- `x_<`: the points below `x`. -/
def ltSet (x : Relation F) : Set F := {q | ofPoint q < x}

/-- `x_=`: the roots of `x`. -/
def eqSet (x : Relation F) : Set F := {q | x.IsRoot q}

/-- `x_>`: the points above `x`. -/
def gtSet (x : Relation F) : Set F := {q | x < ofPoint q}

theorem isRoot_iff_eq {x : Relation F} {q : F} : x.IsRoot q ↔ x = ofPoint q :=
  ⟨eq_ofPoint_of_isRoot, fun h => h ▸ ofPoint_isRoot q⟩

/-- The sets `(x_<, x_=, x_>)` form a Dedekind cut. -/
theorem isOrdCut_sets (x : Relation F) : IsOrdCut x.ltSet x.eqSet x.gtSet := by
  refine ⟨⟨?_, ?_⟩, ⟨fun a ha c hc => ofPoint_lt_ofPoint.1 (lt_trans ha hc),
    fun b hb => ?_⟩, ?_, fun p hp q hq => root_unique x hp hq, fun a ha => ?_, fun c hc => ?_⟩
  · obtain ⟨a, ha⟩ := x.exists_lower
    exact ⟨a - 1, lt_of_lt_of_le (ofPoint_lt_ofPoint.2 (by linarith)) (lower_iff.1 ha)⟩
  · obtain ⟨b, hb⟩ := x.exists_upper
    exact ⟨b + 1, lt_of_le_of_lt (upper_iff.1 hb) (ofPoint_lt_ofPoint.2 (by linarith))⟩
  · have e : x = ofPoint b := isRoot_iff_eq.1 hb
    subst e
    exact ⟨fun a ha => ofPoint_lt_ofPoint.1 ha, fun c hc => ofPoint_lt_ofPoint.1 hc⟩
  · ext q
    simp only [Set.mem_union, Set.mem_univ, iff_true]
    rcases lt_trichotomy (ofPoint q) x with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (isRoot_iff_eq.2 h.symm))
    · exact Or.inr h
  · obtain ⟨q, h1, h2⟩ := exists_ofPoint_between ha
    exact ⟨q, h2, ofPoint_lt_ofPoint.1 h1⟩
  · obtain ⟨q, h1, h2⟩ := exists_ofPoint_between hc
    exact ⟨q, h1, ofPoint_lt_ofPoint.1 h2⟩

/-- In ordered form, for `a ≤ b`: `a ∣ₓ b` exactly when `a ∈ x_≤` and `b ∈ x_≥`. -/
theorem rel_iff_sets {x : Relation F} {a b : F} (hab : a ≤ b) :
    x.rel a b ↔ (a ∈ x.ltSet ∨ a ∈ x.eqSet) ∧ (b ∈ x.gtSet ∨ b ∈ x.eqSet) := by
  rw [rel_iff_le_of_le hab]
  simp only [ltSet, eqSet, gtSet, Set.mem_ofPred_eq, isRoot_iff_eq, le_iff_lt_or_eq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1.imp id Eq.symm, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1.imp id Eq.symm, h2⟩

end Relation

/-- In ordered form, for `a ≤ b`, the relation of a cut is given by `a ∈ A ∪ B` and
`b ∈ C ∪ B`. -/
theorem IsOrdCut.cutRel_iff {A B C : Set F} (h : IsOrdCut A B C) {a b : F} (hab : a ≤ b) :
    cutRel A B C a b ↔ (a ∈ A ∨ a ∈ B) ∧ (b ∈ C ∨ b ∈ B) :=
  cutRel_iff_of_le h.isSymCut h.ordered.1 (fun b hb => (h.ordered.2 b hb).1)
    (fun b hb => (h.ordered.2 b hb).2) hab

/-- The relation of the cut `(x_<, x_=, x_>)` is `x`. -/
theorem Relation.cutRelation_sets (x : Relation F) :
    cutRelation x.ltSet x.eqSet x.gtSet x.isOrdCut_sets.isSymCut = x := by
  apply Relation.ext
  funext a b
  apply propext
  have key : ∀ a b, a ≤ b → (cutRel x.ltSet x.eqSet x.gtSet a b ↔ x.rel a b) := fun a b hab => by
    rw [x.isOrdCut_sets.cutRel_iff hab, Relation.rel_iff_sets hab]
  rcases le_total a b with hab | hab
  · exact key a b hab
  · exact ⟨fun hr => x.symm ((key b a hab).1 (cutRel_symm hr)),
      fun hr => cutRel_symm ((key b a hab).2 (x.symm hr))⟩

/-- The cut of the relation of a cut is that cut. -/
theorem IsOrdCut.sets_cutRelation {A B C : Set F} (h : IsOrdCut A B C) :
    (cutRelation A B C h.isSymCut).ltSet = A ∧ (cutRelation A B C h.isSymCut).eqSet = B ∧
      (cutRelation A B C h.isSymCut).gtSet = C := by
  set z := cutRelation A B C h.isSymCut with hz
  have h1 : z.eqSet = B := by
    ext q; exact cutRelation_isRoot h.isSymCut q
  have h2 : z.ltSet = A := by
    ext q
    obtain ⟨a0, ha0⟩ := h.nonempty.1
    show Relation.ofPoint q < z ↔ q ∈ A
    rw [← not_le, ← Relation.upper_iff]
    constructor
    · intro hq
      by_contra hqA
      have hq' : q ∈ C ∨ q ∈ B := by
        rcases h.mem_or q with h3 | h3 | h3
        · exact absurd h3 hqA
        · exact Or.inr h3
        · exact Or.inl h3
      have hlt : a0 < q := by
        rcases hq' with h3 | h3
        · exact h.ordered.1 a0 ha0 q h3
        · exact (h.ordered.2 q h3).1 a0 ha0
      exact hq ⟨a0, hlt.le, (h.cutRel_iff hlt.le).2 ⟨Or.inl ha0, hq'⟩⟩
    · rintro hqA ⟨a, haq, hr⟩
      have := ((h.cutRel_iff haq).1 hr).2
      rcases this with h3 | h3
      · exact Set.disjoint_left.1 h.disjoint.2.1 hqA h3
      · exact Set.disjoint_left.1 h.disjoint.1 hqA h3
  refine ⟨h2, h1, ?_⟩
  have := z.isOrdCut_sets
  rw [h2, h1] at this
  exact (this.unique h).2

theorem IsOrdCut.cutRelation_congr {A B C B' C' : Set F} (h : IsOrdCut A B C)
    (h' : IsOrdCut A B' C') :
    cutRelation A B C h.isSymCut = cutRelation A B' C' h'.isSymCut := by
  obtain ⟨rfl, rfl⟩ := h.unique h'
  rfl

/-- The bijection between relations and lower cuts. -/
noncomputable def Relation.lowerCutEquiv : Relation F ≃ {A : Set F // IsLowerCut A} where
  toFun x := ⟨x.ltSet, x.isOrdCut_sets.isLowerCut⟩
  invFun A := cutRelation A.1 A.2.exists_isOrdCut.choose A.2.exists_isOrdCut.choose_spec.choose
    A.2.exists_isOrdCut.choose_spec.choose_spec.isSymCut
  left_inv x := by
    have hsp := (x.isOrdCut_sets.isLowerCut).exists_isOrdCut.choose_spec.choose_spec
    exact (hsp.cutRelation_congr x.isOrdCut_sets).trans x.cutRelation_sets
  right_inv A := by
    apply Subtype.ext
    exact (A.2.exists_isOrdCut.choose_spec.choose_spec.sets_cutRelation).1

/-! ## Order and completeness -/

namespace Relation

theorem le_iff_ltSet_subset {x y : Relation F} : x ≤ y ↔ x.ltSet ⊆ y.ltSet := by
  constructor
  · intro h q hq
    exact lt_of_lt_of_le hq h
  · intro h
    by_contra hc
    obtain ⟨q, h1, h2⟩ := exists_ofPoint_between (not_le.1 hc)
    exact absurd (h h2) (not_lt.2 h1.le)

/-- Theorem 7: `x < y` for relations exactly when `x_<` is a proper subset of `y_<`, the order
of the cuts. -/
theorem lt_iff_ltSet_ssubset {x y : Relation F} : x < y ↔ x.ltSet ⊂ y.ltSet := by
  rw [lt_iff_le_not_ge, le_iff_ltSet_subset, le_iff_ltSet_subset]
  rfl

/-- The lower cut of a least upper bound is the union of the lower cuts. -/
theorem ltSet_of_isLUB {S : Set (Relation F)} {α : Relation F} (h : IsLUB S α) :
    α.ltSet = ⋃ x ∈ S, x.ltSet := by
  ext q
  simp only [ltSet, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
  exact lt_isLUB_iff h

end Relation

end DedekindRelations
