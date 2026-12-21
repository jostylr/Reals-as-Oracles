import DedekindRelations.Isomorphism

/-!
# The arithmetic of Dedekind cuts (Section 12.3 of the paper)

Rudin defines the arithmetic of cuts on lower cuts.  This file shows that the lower cut of
`x + y`, of `-x`, and of `x * y` for positive `x` and `y`, is given by Rudin's formulas.  So
the canonical bijection `Relation.lowerCutEquiv` carries the arithmetic of the relations to
Rudin's arithmetic of cuts, and with `Relation.lt_iff_ltSet_ssubset` it is an isomorphism of
ordered fields.  The field axioms for cuts need no separate proof: they are those of the
relations.
-/

namespace DedekindRelations

open Classical OrderedFieldBase

set_option linter.unusedSectionVars false

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Archimedean F]

namespace Relation

theorem ofPoint_sub (p q : F) : ofPoint (p - q) = ofPoint p - ofPoint q :=
  map_sub ofPointHom p q

theorem ofPoint_pos {q : F} : 0 < ofPoint q ↔ 0 < q := ofPoint_lt_ofPoint

/-- The cut of a point: `q̄_<` is the set of points below `q`. -/
theorem ltSet_ofPoint (q : F) : (ofPoint q).ltSet = {p | p < q} := by
  ext p; exact ofPoint_lt_ofPoint

/-- Rudin's sum: the lower cut of `x + y` is the set of sums `a + c` with `a ∈ x_<` and
`c ∈ y_<`. -/
theorem ltSet_add (x y : Relation F) :
    (x + y).ltSet = {p | ∃ a ∈ x.ltSet, ∃ c ∈ y.ltSet, p = a + c} := by
  ext q
  constructor
  · intro hq
    have hq' : ofPoint q < x + y := hq
    obtain ⟨a, ha1, ha2⟩ := exists_ofPoint_between
      (show x - (x + y - ofPoint q) / 2 < x by linarith)
    refine ⟨a, ha2, q - a, ?_, by ring⟩
    show ofPoint (q - a) < y
    rw [ofPoint_sub]
    linarith
  · rintro ⟨a, ha, c, hc, rfl⟩
    show ofPoint (a + c) < x + y
    rw [← ofPoint_add]
    exact add_lt_add ha hc

/-- Rudin's negative: `p` is in the lower cut of `-x` when `-p - r` is outside `x_<` for some
`r > 0`. -/
theorem ltSet_neg (x : Relation F) :
    (-x).ltSet = {p | ∃ r > 0, -p - r ∉ x.ltSet} := by
  ext p
  constructor
  · intro hp
    have hp' : ofPoint p < -x := hp
    have h1 : x < ofPoint (-p) := by rw [← ofPoint_neg]; linarith
    obtain ⟨s, hs1, hs2⟩ := exists_ofPoint_between h1
    have hs3 := ofPoint_lt_ofPoint.1 hs2
    refine ⟨-p - s, by linarith, ?_⟩
    show ¬ ofPoint (-p - (-p - s)) < x
    rw [show -p - (-p - s) = s by ring]
    exact not_lt.2 hs1.le
  · rintro ⟨r, hr, hn⟩
    have h1 : x ≤ ofPoint (-p - r) := not_lt.1 hn
    have h2 : ofPoint (-p - r) < ofPoint (-p) := ofPoint_lt_ofPoint.2 (by linarith)
    show ofPoint p < -x
    have h3 := lt_of_le_of_lt h1 h2
    rw [← ofPoint_neg] at h3
    linarith

/-- Rudin's product of positive cuts: the lower cut of `x * y` is the set of `p` with
`p ≤ r * s` for some positive `r ∈ x_<` and `s ∈ y_<`. -/
theorem ltSet_mul_of_pos {x y : Relation F} (hx : 0 < x) (hy : 0 < y) :
    (x * y).ltSet = {p | ∃ r ∈ x.ltSet, ∃ s ∈ y.ltSet, 0 < r ∧ 0 < s ∧ p ≤ r * s} := by
  ext p
  constructor
  · intro hp
    have hp' : ofPoint p < x * y := hp
    have h1 : ofPoint p / y < x := by rw [div_lt_iff₀ hy]; exact hp'
    obtain ⟨r, hr1, hr2⟩ := exists_ofPoint_between (max_lt hx h1)
    have hr0 : 0 < ofPoint r := lt_of_le_of_lt (le_max_left _ _) hr1
    have hr3 : ofPoint p / y < ofPoint r := lt_of_le_of_lt (le_max_right _ _) hr1
    have h2 : ofPoint p / ofPoint r < y := by
      rw [div_lt_iff₀ hy] at hr3
      rw [div_lt_iff₀ hr0]; linarith [mul_comm (ofPoint r) y]
    obtain ⟨s, hs1, hs2⟩ := exists_ofPoint_between (max_lt hy h2)
    have hs0 : 0 < ofPoint s := lt_of_le_of_lt (le_max_left _ _) hs1
    have hs3 : ofPoint p / ofPoint r < ofPoint s := lt_of_le_of_lt (le_max_right _ _) hs1
    refine ⟨r, hr2, s, hs2, ofPoint_pos.1 hr0, ofPoint_pos.1 hs0, ?_⟩
    rw [div_lt_iff₀ hr0, ofPoint_mul] at hs3
    have := ofPoint_lt_ofPoint.1 hs3
    linarith [mul_comm r s]
  · rintro ⟨r, hr, s, hs, hr0, hs0, hle⟩
    show ofPoint p < x * y
    have h1 : ofPoint p ≤ ofPoint r * ofPoint s := by
      rw [ofPoint_mul]; exact ofPoint_le_ofPoint.2 hle
    exact lt_of_le_of_lt h1
      (mul_lt_mul'' hr hs (ofPoint_pos.2 hr0).le (ofPoint_pos.2 hs0).le)

end Relation

end DedekindRelations
