import DedekindRelations.TightBlock

/-!
# Order (Section 8 of the paper)

Two distinct marked points `o` and `i` (the paper's `0` and `1`) fix a direction.  `PLt o i`
is the paper's order, written with the chain forms of four points.  It is shown to be a
strict linear order compatible with the betweenness, and to be the only such order with
`o` before `i`.
-/

namespace DedekindRelations

open Classical

set_option linter.unusedSectionVars false

variable {Q : Type*} [LinearBetweenness Q]

/-- The paper's order from the marked points `o` and `i`: `x ≠ y` and the chain of
`{o, i, x, y}`, read with `o` before `i`, has `x` before `y`. The six chain forms are the
four displayed in the paper, with `{1, y}` and `{x, 1}` written out. -/
def PLt (o i x y : Q) : Prop :=
  x ≠ y ∧ (BetChain [x, y, o, i] ∨ BetChain [x, o, i, y] ∨ BetChain [x, o, y, i] ∨
    BetChain [o, x, y, i] ∨ BetChain [o, x, i, y] ∨ BetChain [o, i, x, y])

/-- `x ≤ y` for the paper's order. -/
def PLe (o i x y : Q) : Prop := PLt o i x y ∨ x = y

/-- The paper's order is the orientation with `o` before `i`.  This is also the uniqueness
statement: an order compatible with the betweenness is determined by `o < i`. -/
theorem plt_iff_lt [LinearOrder Q] [Oriented Q] {o i : Q} (h : o < i) {x y : Q} :
    PLt o i x y ↔ x < y := by
  simp only [PLt, betChain_four, bet_iff_le]
  grind

theorem ple_iff_le [LinearOrder Q] [Oriented Q] {o i : Q} (h : o < i) {x y : Q} :
    PLe o i x y ↔ x ≤ y := by
  rw [PLe, plt_iff_lt h, le_iff_lt_or_eq]

section Orientation

variable {o i : Q} (hoi : o ≠ i)
include hoi

/-- Proposition 8.1(a): `<` is a strict linear order with `0 < 1`. -/
theorem PLt.base : PLt o i o i := by
  obtain ⟨_, _, h⟩ := exists_oriented_of_ne hoi
  exact (plt_iff_lt h).2 h

omit hoi in
theorem PLt.irrefl (x : Q) : ¬ PLt o i x x := fun h => h.1 rfl

theorem PLt.trans {x y z : Q} (h1 : PLt o i x y) (h2 : PLt o i y z) : PLt o i x z := by
  obtain ⟨_, _, h⟩ := exists_oriented_of_ne hoi
  rw [plt_iff_lt h] at *
  exact lt_trans h1 h2

theorem PLt.trichotomy (x y : Q) : PLt o i x y ∨ x = y ∨ PLt o i y x := by
  obtain ⟨_, _, h⟩ := exists_oriented_of_ne hoi
  simp only [plt_iff_lt h]
  exact lt_trichotomy x y

theorem PLt.asymm {x y : Q} (h1 : PLt o i x y) : ¬ PLt o i y x := by
  obtain ⟨_, _, h⟩ := exists_oriented_of_ne hoi
  rw [plt_iff_lt h] at *
  exact lt_asymm h1

/-- Proposition 8.1(b): betweenness is the betweenness of the order. -/
theorem bet_iff_ple {a b c : Q} :
    Bet a b c ↔ (PLe o i a b ∧ PLe o i b c) ∨ (PLe o i c b ∧ PLe o i b a) := by
  obtain ⟨_, _, h⟩ := exists_oriented_of_ne hoi
  simp only [ple_iff_le h]
  exact bet_iff_le

/-- Proposition 8.1(b), second part: for `a ≤ b`, the interval is `{c | a ≤ c ≤ b}`. -/
theorem mem_interval_iff_ple {a b c : Q} (hab : PLe o i a b) :
    c ∈ interval a b ↔ PLe o i a c ∧ PLe o i c b := by
  obtain ⟨_, _, h⟩ := exists_oriented_of_ne hoi
  rw [ple_iff_le h] at *
  simp only [ple_iff_le h, mem_interval, bet_iff_le]
  grind

/-- Proposition 8.1(c): marked points `p < q` give the same order. -/
theorem plt_of_plt {p q : Q} (hpq : PLt o i p q) {x y : Q} : PLt p q x y ↔ PLt o i x y := by
  obtain ⟨_, _, h⟩ := exists_oriented_of_ne hoi
  rw [plt_iff_lt h] at hpq
  rw [plt_iff_lt h, plt_iff_lt hpq]

/-- Proposition 8.1(c): exchanging the marked points reverses the order. -/
theorem plt_swap {x y : Q} : PLt i o x y ↔ PLt o i y x := by
  obtain ⟨_, _, h⟩ := exists_oriented_of_ne hoi
  rw [plt_iff_lt h]
  simp only [PLt, betChain_four, bet_iff_le]
  grind

/-- A linear betweenness space has exactly two compatible orders: an orientation is the
paper's order for `o, i` or for `i, o`. -/
theorem orientation_eq_or (L : LinearOrder Q) (hL : @Oriented Q _ L) :
    (∀ x y, L.lt x y ↔ PLt o i x y) ∨ (∀ x y, L.lt x y ↔ PLt i o x y) := by
  rcases lt_or_gt_of_ne hoi with h | h
  · exact Or.inl fun x y => (plt_iff_lt h).symm
  · exact Or.inr fun x y => (plt_iff_lt h).symm

end Orientation

/-! ## Blocks and bounds -/

section Bounds

variable [LinearOrder Q] [Oriented Q]

/-- A block of `E` is an upper bound or a lower bound of `E`. -/
theorem isBlock_iff_bound {E : Set Q} {a : Q} :
    IsBlock E a ↔ a ∈ upperBounds E ∨ a ∈ lowerBounds E := by
  constructor
  · intro h
    by_contra hc
    rw [not_or] at hc
    simp only [upperBounds, lowerBounds, Set.mem_ofPred_eq, not_forall, not_le] at hc
    obtain ⟨⟨b, hb, hab⟩, ⟨c, hc, hca⟩⟩ := hc
    exact h c hc b hb (sbet_iff_lt.2 (Or.inl ⟨hca, hab⟩))
  · rintro (h | h) b hb c hc hs
    · rw [sbet_iff_lt] at hs
      have := h hb; have := h hc
      grind
    · rw [sbet_iff_lt] at hs
      have := h hb; have := h hc
      grind

/-- Two upper bounds of `S` are on the same side of `S`. -/
theorem sameSide_of_upperBounds {S : Set Q} {m m' : Q} (hm : m ∈ upperBounds S)
    (hm' : m' ∈ upperBounds S) : SameSide S m m' := by
  refine ⟨isBlock_iff_bound.2 (Or.inl hm), isBlock_iff_bound.2 (Or.inl hm'), ?_, ?_, ?_⟩
  · intro e he b hb c hc hs
    have h1 := hm he; have h2 := hm' he
    rw [sbet_iff_lt] at hs
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb hc
    grind
  · intro f hf
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl
    · exact isBlock_iff_bound.2 (Or.inl hm)
    · exact isBlock_iff_bound.2 (Or.inl hm')
  · intro a ha b hb
    have ha' : a ∈ upperBounds S := by
      have := ha.2; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
      rcases this with rfl | rfl <;> assumption
    have hb' : b ∈ upperBounds S := by
      have := hb.2; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
      rcases this with rfl | rfl <;> assumption
    exact le_antisymm (hb' ha.1) (ha' hb.1)

/-- Theorem 5 (Least upper bound): with the Tight Block property, a nonempty set with an upper
bound `m` has a least upper bound, namely its tight block on the side of `m`. -/
theorem isLUB_of_isTightBlock {S : Set Q} (hne : S.Nonempty) {m t : Q}
    (hm : m ∈ upperBounds S) (ht : IsTightBlock S t) (hs : SameSide S m t) : IsLUB S t := by
  have hub : t ∈ upperBounds S := by
    intro s hsS
    have h1 := ht.2 s hsS m hs
    have h2 := hm hsS
    rw [bet_iff_le] at h1
    grind
  refine ⟨hub, fun m' hm' => ?_⟩
  obtain ⟨s, hsS⟩ := hne
  have h1 := ht.2 s hsS m' (sameSide_of_upperBounds hm' hub)
  have h2 := hm' hsS
  have h3 := hub hsS
  rw [bet_iff_le] at h1
  grind

theorem exists_isLUB_of_tightBlockProperty (hT : TightBlockProperty Q) {S : Set Q}
    (hne : S.Nonempty) (hbdd : BddAbove S) : ∃ t, IsLUB S t := by
  obtain ⟨m, hm⟩ := hbdd
  obtain ⟨t, ht, hs⟩ := hT S hne m (isBlock_iff_bound.2 (Or.inl hm))
  exact ⟨t, isLUB_of_isTightBlock hne hm ht hs⟩

end Bounds

/-! ## The order on the relations -/

namespace Relation

variable [DenseBetweenness Q]

/-- The paper's order on `Q̄`, from `0̄` and `1̄`, is the order of the relations used in the
Completion file, for the orientation of `Q` with `o < i`. -/
theorem plt_iff_lt [LinearOrder Q] [Oriented Q] {o i : Q} (h : o < i) {x y : Relation Q} :
    PLt (ofPoint o) (ofPoint i) x y ↔ x < y :=
  DedekindRelations.plt_iff_lt (ofPoint_lt_ofPoint.2 h)

theorem ple_iff_le [LinearOrder Q] [Oriented Q] {o i : Q} (h : o < i) {x y : Relation Q} :
    PLe (ofPoint o) (ofPoint i) x y ↔ x ≤ y :=
  DedekindRelations.ple_iff_le (ofPoint_lt_ofPoint.2 h)

variable {o i : Q} (hoi : o ≠ i)
include hoi

/-- Proposition 8.2(a): `p̄ < q̄` exactly when `p < q`. -/
theorem plt_ofPoint {p q : Q} :
    PLt (ofPoint o) (ofPoint i) (ofPoint p) (ofPoint q) ↔ PLt o i p q := by
  obtain ⟨_, _, h⟩ := exists_oriented_of_ne hoi
  rw [plt_iff_lt h, DedekindRelations.plt_iff_lt h, ofPoint_lt_ofPoint]

/-- Proposition 8.2(b): for `a ≤ b`, `a ∣ b` is an `x`-interval exactly when
`ā ≤ x ≤ b̄`. -/
theorem rel_iff_ple {x : Relation Q} {a b : Q} (hab : PLe o i a b) :
    x.rel a b ↔ PLe (ofPoint o) (ofPoint i) (ofPoint a) x ∧
      PLe (ofPoint o) (ofPoint i) x (ofPoint b) := by
  obtain ⟨_, _, h⟩ := exists_oriented_of_ne hoi
  rw [DedekindRelations.ple_iff_le h] at hab
  rw [ple_iff_le h, ple_iff_le h]
  exact rel_iff_le_of_le hab

/-- Proposition 8.2(c), first part: `x < y` exactly when some `x`-interval is below some
`y`-interval. -/
theorem plt_iff_exists {x y : Relation Q} :
    PLt (ofPoint o) (ofPoint i) x y ↔ ∃ a b c d, x.rel a b ∧ y.rel c d ∧
      ∀ p ∈ interval a b, ∀ q ∈ interval c d, PLt o i p q := by
  obtain ⟨_, _, h⟩ := exists_oriented_of_ne hoi
  rw [plt_iff_lt h]
  simp only [DedekindRelations.plt_iff_lt h]
  constructor
  · rintro ⟨b, c, hbc, ⟨a, hab, hx⟩, ⟨d, hcd, hy⟩⟩
    refine ⟨a, b, c, d, hx, hy, ?_⟩
    intro p hp q hq
    rw [mem_interval, bet_iff_le] at hp hq
    grind
  · rintro ⟨a, b, c, d, hx, hy, hlt⟩
    have hdis : Disjoint (interval a b) (interval c d) := by
      rw [Set.disjoint_left]
      intro p hp hq
      exact lt_irrefl _ (hlt p hp p hq)
    exact ((lt_iff_of_disjoint (I := (a, b)) (J := (c, d)) hx hy hdis (bet_left a b)
      (bet_left c d)).1).2 (hlt a (left_mem_interval a b) c (left_mem_interval c d))

/-- Proposition 8.2(c), second part: when `x < y`, disjoint intervals of `x` and `y` are in
that order. -/
theorem plt_of_disjoint {x y : Relation Q} (hxy : PLt (ofPoint o) (ofPoint i) x y)
    {a b c d : Q} (hx : x.rel a b) (hy : y.rel c d)
    (hdis : Disjoint (interval a b) (interval c d)) :
    ∀ p ∈ interval a b, ∀ q ∈ interval c d, PLt o i p q := by
  obtain ⟨_, _, h⟩ := exists_oriented_of_ne hoi
  rw [plt_iff_lt h] at hxy
  intro p hp q hq
  rw [DedekindRelations.plt_iff_lt h]
  exact ((lt_iff_of_disjoint (I := (a, b)) (J := (c, d)) hx hy hdis hp hq).1).1 hxy

/-- Corollary 8.1: if `x < y`, some `q̄` lies strictly between. -/
theorem exists_ofPoint_plt {x y : Relation Q} (hxy : PLt (ofPoint o) (ofPoint i) x y) :
    ∃ q, PLt (ofPoint o) (ofPoint i) x (ofPoint q) ∧
      PLt (ofPoint o) (ofPoint i) (ofPoint q) y := by
  obtain ⟨_, _, h⟩ := exists_oriented_of_ne hoi
  simp only [plt_iff_lt h] at *
  exact exists_ofPoint_between hxy

omit hoi

/-- The order on `Q̄` has the least upper bound property, by the Tight Block theorem and
`isLUB_of_isTightBlock`. -/
theorem exists_isLUB' [LinearOrder Q] [Oriented Q] {S : Set (Relation Q)} (hne : S.Nonempty)
    (hbdd : BddAbove S) : ∃ t, IsLUB S t :=
  exists_isLUB_of_tightBlockProperty tightBlockProperty hne hbdd

/-- The intervals of a least upper bound `α` of `S`: for `a ≤ b`, `a ∣ b` is an
`α`-interval exactly when `b̄` is an upper bound of `S` and no upper bound of `S` is less
than `ā`. -/
theorem rel_iff_of_isLUB [LinearOrder Q] [Oriented Q] {S : Set (Relation Q)} {α : Relation Q}
    (hα : IsLUB S α) {a b : Q} (hab : a ≤ b) :
    α.rel a b ↔ ofPoint b ∈ upperBounds S ∧ ∀ m ∈ upperBounds S, ¬ m < ofPoint a := by
  rw [rel_iff_le_of_le hab]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun s hs => le_trans (hα.1 hs) h2, fun m hm => not_lt.2 (le_trans h1 (hα.2 hm))⟩
  · rintro ⟨h1, h2⟩
    exact ⟨not_lt.1 (h2 α hα.1), hα.2 h1⟩

end Relation

end DedekindRelations
