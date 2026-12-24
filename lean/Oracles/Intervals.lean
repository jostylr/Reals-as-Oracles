import DedekindRelations.FamilyExamples
import DedekindRelations.IVTExample
import DedekindRelations.Limits
import DedekindRelations.RudinCuts
import DedekindRelations.Variants
import DedekindRelations.YSide
import Oracles.Attr

/-!
# Intervals, lengths, distances and halos (Section 2 of `oracles.tex`)

The oracles paper works over the rationals, or any Archimedean ordered field, and uses order and
distance throughout.  An interval is recorded by its two ends in increasing order.  The results
(D1) to (D7) that the paper quotes from the relations paper are restated here in that form, each
proved from the Lean development of the relations paper in `DedekindRelations`.

The base `D` of Section 10 is carried along from the start: an interval is *in `D`* when its
ends are, and the quoted results are given in the form "there is such an interval with ends in
`D`".  Taking `D` to be everything gives the statements of Sections 2 to 9.
-/

namespace Oracles

open Classical DedekindRelations OrderedFieldBase
open DedekindRelations.Relation (ofPoint)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- An inclusive, nonempty interval `a ∣ b`, given by its ends in increasing order. -/
@[ext] structure Ivl (F : Type*) [LE F] where
  /-- The lower end. -/
  lo : F
  /-- The upper end. -/
  hi : F
  le : lo ≤ hi

namespace Ivl

/-- The interval `a ∣ b` for ends given in either order. -/
def of (a b : F) : Ivl F := ⟨min a b, max a b, min_le_max⟩

/-- The singleton `q ∣ q`. -/
def pt (q : F) : Ivl F := ⟨q, q, le_rfl⟩

/-- The length `|a ∣ b|`. -/
def len (I : Ivl F) : F := I.hi - I.lo

instance : Membership F (Ivl F) := ⟨fun I p => I.lo ≤ p ∧ p ≤ I.hi⟩

/-- The two intervals intersect. -/
def Meets (I J : Ivl F) : Prop := I.lo ≤ J.hi ∧ J.lo ≤ I.hi

instance : HasSubset (Ivl F) := ⟨fun I J => J.lo ≤ I.lo ∧ I.hi ≤ J.hi⟩

/-- `J` lies strictly inside `I`: inside it and containing neither end. -/
def StrictIn (J I : Ivl F) : Prop := I.lo < J.lo ∧ J.hi < I.hi

/-- `J ⊆ I_δ`: `J` lies in the (exclusive) `δ`-halo of `I`. -/
def InHalo (J I : Ivl F) (δ : F) : Prop := I.lo - δ < J.lo ∧ J.hi < I.hi + δ

/-- The inclusive `δ`-halo of `I` (for `δ ≥ 0`). -/
def pad (I : Ivl F) (δ : F) : Ivl F :=
  ⟨I.lo - max δ 0, I.hi + max δ 0, by have := I.le; have := le_max_right δ 0; linarith⟩

/-- The distance between two intervals: `0` if they intersect, otherwise the distance between
the nearest ends. -/
def dist (I J : Ivl F) : F := max 0 (max (J.lo - I.hi) (I.lo - J.hi))

/-- The hull of the union of two intervals. -/
def hull (I J : Ivl F) : Ivl F :=
  ⟨min I.lo J.lo, max I.hi J.hi, (min_le_left _ _).trans (I.le.trans (le_max_left _ _))⟩

/-- The ends of the interval lie in `D`. -/
def In (D : Set F) (I : Ivl F) : Prop := I.lo ∈ D ∧ I.hi ∈ D

@[ivl] theorem mem_def {p : F} {I : Ivl F} : p ∈ I ↔ I.lo ≤ p ∧ p ≤ I.hi := Iff.rfl
@[ivl] theorem subset_def {I J : Ivl F} : I ⊆ J ↔ J.lo ≤ I.lo ∧ I.hi ≤ J.hi := Iff.rfl
@[ivl] theorem of_lo (a b : F) : (of a b).lo = min a b := rfl
@[ivl] theorem of_hi (a b : F) : (of a b).hi = max a b := rfl
@[ivl] theorem pt_lo (q : F) : (pt q).lo = q := rfl
@[ivl] theorem pt_hi (q : F) : (pt q).hi = q := rfl
@[ivl] theorem pad_lo (I : Ivl F) (δ : F) : (I.pad δ).lo = I.lo - max δ 0 := rfl
@[ivl] theorem pad_hi (I : Ivl F) (δ : F) : (I.pad δ).hi = I.hi + max δ 0 := rfl
@[ivl] theorem hull_lo (I J : Ivl F) : (I.hull J).lo = min I.lo J.lo := rfl
@[ivl] theorem hull_hi (I J : Ivl F) : (I.hull J).hi = max I.hi J.hi := rfl
@[ivl] theorem mk_lo (a b : F) (h : a ≤ b) : (Ivl.mk a b h).lo = a := rfl
@[ivl] theorem mk_hi (a b : F) (h : a ≤ b) : (Ivl.mk a b h).hi = b := rfl

attribute [ivl] len Meets StrictIn InHalo dist In

end Ivl

/-- Unfold the interval notions to statements about ends, then call `grind`. -/
macro "ivl" : tactic => `(tactic| ((try simp only [ivl] at *) <;> grind))

/-- The same with extra facts for `grind`. -/
macro "ivl" "[" ts:Lean.Parser.Tactic.grindParam,* "]" : tactic =>
  `(tactic| ((try simp only [ivl] at *) <;> grind [$ts,*]))

namespace Ivl

/-! ## The order form agrees with the set form -/

theorem le' (I : Ivl F) : I.lo ≤ I.hi := I.le

theorem mem_iff_bet {p : F} {I : Ivl F} : p ∈ I ↔ Bet I.lo p I.hi := by
  have := I.le
  rw [bet_iff_le]; ivl

theorem meets_iff {I J : Ivl F} : I.Meets J ↔ ∃ p, p ∈ I ∧ p ∈ J := by
  have := I.le; have := J.le
  constructor
  · intro h; exact ⟨max I.lo J.lo, by ivl⟩
  · rintro ⟨p, hp⟩; ivl

theorem subset_iff {I J : Ivl F} : I ⊆ J ↔ ∀ p, p ∈ I → p ∈ J := by
  have := I.le; have := J.le
  constructor
  · intro h p hp; ivl
  · intro h; have h1 := h I.lo; have h2 := h I.hi; ivl

theorem inHalo_iff {I J : Ivl F} {δ : F} :
    J.InHalo I δ ↔ ∀ p, p ∈ J → I.lo - δ < p ∧ p < I.hi + δ := by
  have := I.le; have := J.le
  constructor
  · intro h p hp; ivl
  · intro h; have h1 := h J.lo; have h2 := h J.hi; ivl

theorem strictIn_iff {I J : Ivl F} : J.StrictIn I ↔ J ⊆ I ∧ I.lo ∉ J ∧ I.hi ∉ J := by
  have := I.le; have := J.le
  ivl

theorem len_nonneg (I : Ivl F) : 0 ≤ I.len := by have := I.le; ivl

theorem len_eq_abs (I : Ivl F) : I.len = |I.lo - I.hi| := by
  have := I.le
  rw [abs_sub_comm, abs_of_nonneg (by linarith)]; rfl

theorem dist_nonneg (I J : Ivl F) : 0 ≤ I.dist J := le_max_left _ _

theorem dist_comm (I J : Ivl F) : I.dist J = J.dist I := by ivl

theorem dist_eq_zero_iff {I J : Ivl F} : I.dist J = 0 ↔ I.Meets J := by
  have := I.le; have := J.le
  ivl

/-- `δ < |I ; J|`, for `δ ≥ 0`, says that `J` lies beyond `I` by more than `δ` on one side. -/
theorem lt_dist_iff {I J : Ivl F} {δ : F} (hδ : 0 ≤ δ) :
    δ < I.dist J ↔ I.hi + δ < J.lo ∨ J.hi + δ < I.lo := by
  have := I.le; have := J.le
  ivl

theorem pad_len (I : Ivl F) {δ : F} (hδ : 0 ≤ δ) : (I.pad δ).len = I.len + 2 * δ := by ivl

/-! ## The two facts about halos -/

/-- (H1) If `J` meets `I` and `|J| < δ`, then `J ⊆ I_δ`. -/
theorem inHalo_of_meets {I J : Ivl F} {δ : F} (h : J.Meets I) (hlen : J.len < δ) :
    J.InHalo I δ := by
  have := I.le; have := J.le
  ivl

/-- (H2) If `J ⊆ I_δ`, then `|J| < |I| + 2δ`. -/
theorem len_lt_of_inHalo {I J : Ivl F} {δ : F} (h : J.InHalo I δ) : J.len < I.len + 2 * δ := by
  ivl

end Ivl

/-! ## The results quoted from the relations paper, in order form -/

section Quoted

variable {x y : Relation F}

/-- (D7) For `a ≤ b`, `a ∣ b` is an `x`-interval exactly when `ā ≤ x ≤ b̄`. -/
theorem rel_iff (I : Ivl F) : x.rel I.lo I.hi ↔ ofPoint I.lo ≤ x ∧ x ≤ ofPoint I.hi :=
  Relation.rel_iff_le_of_le I.le

theorem isRoot_iff {q : F} : x.IsRoot q ↔ x = ofPoint q :=
  ⟨Relation.eq_ofPoint_of_isRoot, fun h => h ▸ Relation.ofPoint_isRoot q⟩

theorem ofPoint_le {p q : F} : ofPoint p ≤ ofPoint q ↔ p ≤ q := Relation.ofPoint_le_ofPoint

theorem ofPoint_lt {p q : F} : ofPoint p < ofPoint q ↔ p < q := Relation.ofPoint_lt_ofPoint

/-- (D1) Any two `x`-intervals intersect. -/
theorem rel_meets {I J : Ivl F} (hI : x.rel I.lo I.hi) (hJ : x.rel J.lo J.hi) : I.Meets J := by
  rw [rel_iff] at hI hJ
  exact ⟨ofPoint_le.1 (hI.1.trans hJ.2), ofPoint_le.1 (hJ.1.trans hI.2)⟩

/-- (D1) The intersection of two `x`-intervals is an `x`-interval. -/
theorem rel_inter {I J : Ivl F} (hI : x.rel I.lo I.hi) (hJ : x.rel J.lo J.hi) :
    ∃ K : Ivl F, K.lo = max I.lo J.lo ∧ K.hi = min I.hi J.hi ∧ x.rel K.lo K.hi := by
  have hm := rel_meets hI hJ
  have := I.le; have := J.le
  refine ⟨⟨max I.lo J.lo, min I.hi J.hi, by ivl⟩, rfl, rfl, ?_⟩
  rw [rel_iff] at *
  constructor
  · rcases max_choice I.lo J.lo with h | h <;> simp only [h] <;> first | exact hI.1 | exact hJ.1
  · rcases min_choice I.hi J.hi with h | h <;> simp only [h] <;> first | exact hI.2 | exact hJ.2

/-- (D1) The root lies in every `x`-interval. -/
theorem root_mem {q : F} {I : Ivl F} (hq : x.IsRoot q) (hI : x.rel I.lo I.hi) : q ∈ I := by
  rw [isRoot_iff] at hq; subst hq
  rw [rel_iff] at hI
  exact ⟨ofPoint_le.1 hI.1, ofPoint_le.1 hI.2⟩

/-- Consistency of relations: an interval containing an `x`-interval is an `x`-interval. -/
theorem rel_mono {I J : Ivl F} (hI : x.rel I.lo I.hi) (h : I ⊆ J) : x.rel J.lo J.hi := by
  rw [rel_iff] at *
  exact ⟨(ofPoint_le.2 h.1).trans hI.1, hI.2.trans (ofPoint_le.2 h.2)⟩

/-- Separation of relations, in the form used for oracles: a point of an `x`-interval splits it
into two intervals, one of which is an `x`-interval. -/
theorem rel_split {I : Ivl F} (hI : x.rel I.lo I.hi) {m : F} (hm : m ∈ I) :
    x.rel (Ivl.of I.lo m).lo (Ivl.of I.lo m).hi ∨ x.rel (Ivl.of m I.hi).lo (Ivl.of m I.hi).hi := by
  simp only [rel_iff] at *
  obtain ⟨h1, h2⟩ := hm
  simp only [Ivl.of_lo, Ivl.of_hi, min_eq_left h1, max_eq_right h1, min_eq_left h2,
    max_eq_right h2]
  rcases le_total x (ofPoint m) with h | h
  · exact Or.inl ⟨hI.1, h⟩
  · exact Or.inr ⟨h, hI.2⟩

/-- A point of `D` strictly between two points of the field. -/
theorem exists_base_between (D : Set F) [hD : IsBase D] {a b : F} (h : a < b) :
    ∃ s ∈ D, a < s ∧ s < b := by
  obtain ⟨s, hs, hsb⟩ := hD.dense a b h.ne
  rw [sbet_iff_lt] at hsb
  exact ⟨s, hs, by grind⟩

/-- A rational interval with ends in `D` squeezed around `x`. -/
theorem exists_rel_between (D : Set F) [hD : IsBase D] {a b : F} (ha : ofPoint a < x)
    (hb : x < ofPoint b) :
    ∃ K : Ivl F, K.In D ∧ x.rel K.lo K.hi ∧ a < K.lo ∧ K.hi < b ∧ ¬ x.IsRoot K.lo ∧
      ¬ x.IsRoot K.hi := by
  obtain ⟨q, hq1, hq2⟩ := Relation.exists_ofPoint_between ha
  obtain ⟨q', hq3, hq4⟩ := Relation.exists_ofPoint_between hb
  obtain ⟨s, hs, hs1, hs2⟩ := exists_base_between D (ofPoint_lt.1 hq1)
  obtain ⟨t, ht, ht1, ht2⟩ := exists_base_between D (ofPoint_lt.1 hq4)
  have hsx : ofPoint s < x := (ofPoint_lt.2 hs2).trans hq2
  have hxt : x < ofPoint t := hq3.trans (ofPoint_lt.2 ht1)
  have hst : s < t := ofPoint_lt.1 (hsx.trans hxt)
  refine ⟨⟨s, t, hst.le⟩, ⟨hs, ht⟩, ?_, hs1, ht2, ?_, ?_⟩
  · rw [rel_iff]; exact ⟨hsx.le, hxt.le⟩
  · rw [isRoot_iff]; exact hsx.ne'
  · rw [isRoot_iff]; exact hxt.ne

theorem exists_lt_ofPoint (x : Relation F) : ∃ b, x < ofPoint b := by
  obtain ⟨b, hb⟩ := x.exists_upper
  exact ⟨b + 1, (Relation.upper_iff.1 hb).trans_lt (ofPoint_lt.2 (by linarith))⟩

theorem exists_ofPoint_lt (x : Relation F) : ∃ a, ofPoint a < x := by
  obtain ⟨a, ha⟩ := x.exists_lower
  exact ⟨a - 1, (ofPoint_lt.2 (by linarith)).trans_le (Relation.lower_iff.1 ha)⟩

/-- (D2) Closed: if `a` is not the root of `x`, some `x`-interval does not contain `a`. -/
theorem exists_rel_not_mem (D : Set F) [IsBase D] {a : F} (ha : ¬ x.IsRoot a) :
    ∃ K : Ivl F, K.In D ∧ x.rel K.lo K.hi ∧ a ∉ K := by
  rw [isRoot_iff] at ha
  rcases lt_or_gt_of_ne ha with h | h
  · obtain ⟨c, hc⟩ := exists_ofPoint_lt x
    obtain ⟨K, hKD, hK, -, h2, -⟩ := exists_rel_between D hc h
    exact ⟨K, hKD, hK, by ivl⟩
  · obtain ⟨c, hc⟩ := exists_lt_ofPoint x
    obtain ⟨K, hKD, hK, h1, -⟩ := exists_rel_between D h hc
    exact ⟨K, hKD, hK, by ivl⟩

/-- (D3) Witness: if `I` is not an `x`-interval, some `x`-interval is disjoint from `I`. -/
theorem exists_rel_not_meets (D : Set F) [IsBase D] {I : Ivl F} (hI : ¬ x.rel I.lo I.hi) :
    ∃ K : Ivl F, K.In D ∧ x.rel K.lo K.hi ∧ ¬ K.Meets I := by
  rw [rel_iff, not_and_or, not_le, not_le] at hI
  rcases hI with h | h
  · obtain ⟨c, hc⟩ := exists_ofPoint_lt x
    obtain ⟨K, hKD, hK, -, h2, -⟩ := exists_rel_between D hc h
    exact ⟨K, hKD, hK, by ivl⟩
  · obtain ⟨c, hc⟩ := exists_lt_ofPoint x
    obtain ⟨K, hKD, hK, h1, -⟩ := exists_rel_between D h hc
    exact ⟨K, hKD, hK, by ivl⟩

/-- (D3) An interval is an `x`-interval exactly when it meets every `x`-interval (and it is
enough to test the `x`-intervals with ends in `D`). -/
theorem rel_iff_forall_meets (D : Set F) [IsBase D] {I : Ivl F} :
    x.rel I.lo I.hi ↔ ∀ K : Ivl F, K.In D → x.rel K.lo K.hi → K.Meets I := by
  constructor
  · intro h K _ hK; exact rel_meets hK h
  · intro h; by_contra hI
    obtain ⟨K, hKD, hK, hKI⟩ := exists_rel_not_meets D hI
    exact hKI (h K hKD hK)

/-- Lemma 2.1.  If `a ∣ b` is an `x`-interval and neither `a` nor `b` is the root of `x`, then
some `x`-interval lies strictly inside `a ∣ b`. -/
theorem exists_rel_strictIn (D : Set F) [IsBase D] {I : Ivl F} (hI : x.rel I.lo I.hi)
    (ha : ¬ x.IsRoot I.lo) (hb : ¬ x.IsRoot I.hi) :
    ∃ K : Ivl F, K.In D ∧ x.rel K.lo K.hi ∧ K.StrictIn I ∧ ¬ x.IsRoot K.lo ∧
      ¬ x.IsRoot K.hi := by
  rw [isRoot_iff] at ha hb
  rw [rel_iff] at hI
  obtain ⟨K, hKD, hK, h1, h2, h3⟩ :=
    exists_rel_between D (lt_of_le_of_ne hI.1 (Ne.symm ha)) (lt_of_le_of_ne hI.2 hb)
  exact ⟨K, hKD, hK, ⟨h1, h2⟩, h3⟩

/-- (D4) Different relations have disjoint intervals. -/
theorem exists_rel_disjoint (D : Set F) [IsBase D] (h : x ≠ y) :
    ∃ I J : Ivl F, I.In D ∧ J.In D ∧ x.rel I.lo I.hi ∧ y.rel J.lo J.hi ∧ ¬ I.Meets J := by
  wlog hxy : x < y generalizing x y
  · obtain ⟨I, J, h1, h2, h3, h4, h5⟩ :=
      this (Ne.symm h) (lt_of_le_of_ne (not_lt.1 hxy) (Ne.symm h))
    exact ⟨J, I, h2, h1, h4, h3, by ivl⟩
  obtain ⟨q, hq1, hq2⟩ := Relation.exists_ofPoint_between hxy
  obtain ⟨c, hc⟩ := exists_ofPoint_lt x
  obtain ⟨d, hd⟩ := exists_lt_ofPoint y
  obtain ⟨I, hID, hI, -, hI2, -⟩ := exists_rel_between D hc hq1
  obtain ⟨J, hJD, hJ, hJ1, -⟩ := exists_rel_between D hq2 hd
  exact ⟨I, J, hID, hJD, hI, hJ, by ivl⟩

/-- (D7) `x < y` exactly when some `x`-interval lies entirely below some `y`-interval. -/
theorem lt_iff_exists_rel (D : Set F) [IsBase D] :
    x < y ↔ ∃ I J : Ivl F, I.In D ∧ J.In D ∧ x.rel I.lo I.hi ∧ y.rel J.lo J.hi ∧ I.hi < J.lo := by
  constructor
  · intro hxy
    obtain ⟨q, hq1, hq2⟩ := Relation.exists_ofPoint_between hxy
    obtain ⟨c, hc⟩ := exists_ofPoint_lt x
    obtain ⟨d, hd⟩ := exists_lt_ofPoint y
    obtain ⟨I, hID, hI, -, hI2, -⟩ := exists_rel_between D hc hq1
    obtain ⟨J, hJD, hJ, hJ1, -⟩ := exists_rel_between D hq2 hd
    exact ⟨I, J, hID, hJD, hI, hJ, by ivl⟩
  · rintro ⟨I, J, -, -, hI, hJ, h⟩
    rw [rel_iff] at hI hJ
    exact hI.2.trans_lt ((ofPoint_lt.2 h).trans_le hJ.1)

/-- (D6) Bisection: every relation has intervals of every positive length, with ends in `D`. -/
theorem exists_rel_short [Archimedean F] (D : Set F) [IsBase D] (x : Relation F) {ε : F}
    (hε : 0 < ε) : ∃ K : Ivl F, K.In D ∧ x.rel K.lo K.hi ∧ K.len < ε := by
  obtain ⟨a, b, hab, hlen⟩ := x.bisection (ε / 3) (by positivity)
  have hI : x.rel (Ivl.of a b).lo (Ivl.of a b).hi := by
    rcases le_total a b with h | h
    · simpa [Ivl.of, min_eq_left h, max_eq_right h] using hab
    · simpa [Ivl.of, min_eq_right h, max_eq_left h] using x.isBetRel.symm hab
  have hlen' : (Ivl.of a b).len < ε / 3 := by
    rw [Ivl.len_eq_abs]
    rcases le_total a b with h | h
    · simpa [Ivl.of, min_eq_left h, max_eq_right h] using hlen
    · simpa [Ivl.of, min_eq_right h, max_eq_left h, abs_sub_comm] using hlen
  rw [rel_iff] at hI
  obtain ⟨K, hKD, hK, h1, h2, -⟩ := exists_rel_between D
    (x := x) (a := (Ivl.of a b).lo - ε / 3) (b := (Ivl.of a b).hi + ε / 3)
    ((ofPoint_lt.2 (by linarith)).trans_le hI.1) (hI.2.trans_lt (ofPoint_lt.2 (by linarith)))
  refine ⟨K, hKD, hK, ?_⟩
  simp only [Ivl.len] at *
  linarith

/-- A relation is determined by its intervals with ends in `D` (Change of base). -/
theorem eq_of_forall_rel (D : Set F) [IsBase D]
    (h : ∀ K : Ivl F, K.In D → x.rel K.lo K.hi → y.rel K.lo K.hi) : x = y := by
  by_contra hne
  obtain ⟨I, J, hID, -, hI, hJ, hIJ⟩ := exists_rel_disjoint D hne
  exact hIJ (rel_meets (h I hID hI) hJ)

end Quoted

/-! ## Families of intervals and the relations they generate (D5) -/

section Families

/-- The family as a set of pairs of ends, the form used in `DedekindRelations`. -/
def pairs (S : Set (Ivl F)) : Set (F × F) := (fun J : Ivl F => (J.lo, J.hi)) '' S

/-- Any two members intersect. -/
def PMeet (S : Set (Ivl F)) : Prop := ∀ P ∈ S, ∀ Q ∈ S, P.Meets Q

/-- A bracketing family. -/
def Bracketing (S : Set (Ivl F)) : Prop :=
  S.Nonempty ∧ PMeet S ∧ ∀ c d : F, c ≠ d → ∃ P ∈ S, ¬ (c ∈ P ∧ d ∈ P)

/-- A fine family. -/
def Fine (S : Set (Ivl F)) : Prop := PMeet S ∧ ∀ ε > 0, ∃ P ∈ S, P.len < ε

/-- A coarse family. -/
def CoarseFam (S : Set (Ivl F)) : Prop :=
  S.Nonempty ∧ PMeet S ∧ ∃ c d : F, c ≠ d ∧ ∀ P ∈ S, c ∈ P ∧ d ∈ P

theorem pairwiseMeet_pairs {S : Set (Ivl F)} : PairwiseMeet (pairs S) ↔ PMeet S := by
  constructor
  · intro h P hP Q hQ
    obtain ⟨m, h1, h2⟩ := h _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩
    exact Ivl.meets_iff.2 ⟨m, Ivl.mem_iff_bet.2 h1, Ivl.mem_iff_bet.2 h2⟩
  · rintro h _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩
    obtain ⟨m, h1, h2⟩ := Ivl.meets_iff.1 (h P hP Q hQ)
    exact ⟨m, Ivl.mem_iff_bet.1 h1, Ivl.mem_iff_bet.1 h2⟩

theorem isBracketing_pairs {S : Set (Ivl F)} : IsBracketing (pairs S) ↔ Bracketing S := by
  unfold IsBracketing Bracketing
  rw [pairwiseMeet_pairs]
  refine and_congr (by simp [pairs]) (and_congr Iff.rfl ?_)
  constructor
  · intro h c d hcd
    obtain ⟨_, ⟨P, hP, rfl⟩, hn⟩ := h c d hcd
    exact ⟨P, hP, by simpa [Ivl.mem_iff_bet] using hn⟩
  · intro h c d hcd
    obtain ⟨P, hP, hn⟩ := h c d hcd
    exact ⟨_, ⟨P, hP, rfl⟩, by simpa [Ivl.mem_iff_bet] using hn⟩

theorem isFineFamily_pairs {S : Set (Ivl F)} : IsFineFamily (pairs S) ↔ Fine S := by
  unfold IsFineFamily Fine
  rw [pairwiseMeet_pairs]
  refine and_congr Iff.rfl (forall₂_congr fun ε _ => ?_)
  constructor
  · rintro ⟨_, ⟨P, hP, rfl⟩, h⟩; exact ⟨P, hP, by rwa [Ivl.len_eq_abs]⟩
  · rintro ⟨P, hP, h⟩; exact ⟨_, ⟨P, hP, rfl⟩, by rwa [Ivl.len_eq_abs] at h⟩

theorem isCoarse_pairs {S : Set (Ivl F)} : IsCoarse (pairs S) ↔ CoarseFam S := by
  unfold IsCoarse CoarseFam
  rw [pairwiseMeet_pairs]
  refine and_congr (by simp [pairs]) (and_congr Iff.rfl ?_)
  simp [pairs, Ivl.mem_iff_bet]

/-- A fine family is a bracketing family. -/
theorem Fine.bracketing {S : Set (Ivl F)} (h : Fine S) : Bracketing S :=
  isBracketing_pairs.1 (isFineFamily_pairs.2 h).isBracketing

/-- The relation `x_S` generated by a bracketing family. -/
noncomputable def gen (S : Set (Ivl F)) (h : Bracketing S) : Relation F :=
  generate (pairs S) (isBracketing_pairs.2 h)

variable {S : Set (Ivl F)}

/-- (D5) The intervals of `x_S` are the intervals that meet every member of `S`. -/
theorem gen_rel (h : Bracketing S) {I : Ivl F} :
    (gen S h).rel I.lo I.hi ↔ ∀ P ∈ S, I.Meets P := by
  unfold gen
  rw [generate_rel]
  constructor
  · intro hg P hP
    obtain ⟨m, h1, h2⟩ := hg _ ⟨P, hP, rfl⟩
    exact Ivl.meets_iff.2 ⟨m, Ivl.mem_iff_bet.2 h1, Ivl.mem_iff_bet.2 h2⟩
  · rintro hg _ ⟨P, hP, rfl⟩
    obtain ⟨m, h1, h2⟩ := Ivl.meets_iff.1 (hg P hP)
    exact ⟨m, Ivl.mem_iff_bet.1 h1, Ivl.mem_iff_bet.1 h2⟩

/-- (D5) Every member of `S` is an `x_S`-interval. -/
theorem mem_gen (h : Bracketing S) {P : Ivl F} (hP : P ∈ S) : (gen S h).rel P.lo P.hi :=
  (gen_rel h).2 fun Q hQ => h.2.1 P hP Q hQ

/-- (D5) `x_S` is the only relation containing `S`. -/
theorem gen_unique (h : Bracketing S) {y : Relation F} (hy : ∀ P ∈ S, y.rel P.lo P.hi) :
    y = gen S h := by
  refine generate_unique _ ?_
  rintro _ ⟨P, hP, rfl⟩
  exact hy P hP

/-- (D5) If every member of `S` meets every member of `T`, they generate the same relation. -/
theorem gen_eq_of_meets {T : Set (Ivl F)} (h : Bracketing S) (h' : Bracketing T)
    (hm : ∀ P ∈ S, ∀ Q ∈ T, P.Meets Q) : gen S h = gen T h' := by
  refine generate_eq_of_meet _ _ ?_
  rintro _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩
  obtain ⟨m, h1, h2⟩ := Ivl.meets_iff.1 (hm P hP Q hQ)
  exact ⟨m, Ivl.mem_iff_bet.1 h1, Ivl.mem_iff_bet.1 h2⟩

/-- A family of `x`-intervals with arbitrarily short members is fine and generates `x`. -/
theorem fine_of_rel {x : Relation F} (h1 : ∀ P ∈ S, x.rel P.lo P.hi)
    (h2 : ∀ ε > 0, ∃ P ∈ S, P.len < ε) : Fine S :=
  ⟨fun P hP Q hQ => rel_meets (h1 P hP) (h1 Q hQ), h2⟩

end Families

/-! ## The whole field as a base -/

instance isBase_univ : IsBase (Set.univ : Set F) where
  dense a b hab := by
    obtain ⟨c, hc⟩ := exists_sbet hab
    exact ⟨c, trivial, hc⟩
  cover q := ⟨q, trivial, q, trivial, bet_left q q⟩

@[simp] theorem Ivl.in_univ (I : Ivl F) : I.In Set.univ := ⟨trivial, trivial⟩

end Oracles
