import DedekindRelations.Archimedean
import DedekindRelations.Compatible

/-!
# Arithmetic (Section 11 of the paper)

`F` is an Archimedean ordered field.  Each operation on relations is defined as the
extension, in the sense of Section 10, of the operation of `F`.  The estimates of
Lemma 11.1 show the operations are compatible everywhere.
-/

namespace DedekindRelations

open Classical OrderedFieldBase

set_option linter.unusedSectionVars false

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-! ## Approximation of a relation by a point -/

/-- `z` is within `δ` of the point `r`: `r - δ ≤ z ≤ r + δ`. -/
def Near (z : Relation F) (r δ : F) : Prop :=
  Relation.ofPoint (r - δ) ≤ z ∧ z ≤ Relation.ofPoint (r + δ)

theorem near_iff_rel {z : Relation F} {r δ : F} (hδ : 0 ≤ δ) :
    Near z r δ ↔ z.rel (r - δ) (r + δ) :=
  (Relation.rel_iff_le_of_le (by linarith)).symm

theorem bet_of_abs_le {v c ε : F} (h : |v - c| ≤ ε) : Bet (c - ε) v (c + ε) := by
  rw [abs_le] at h
  rw [bet_iff_le]
  left; constructor <;> linarith

theorem abs_le_of_bet {v c ε : F} (hε : 0 ≤ ε) (h : Bet (c - ε) v (c + ε)) : |v - c| ≤ ε := by
  rw [bet_iff_le] at h
  rw [abs_le]
  rcases h with h | h <;> constructor <;> linarith

theorem Near.mono {z : Relation F} {r δ δ' : F} (h : Near z r δ) (hδ : δ ≤ δ') : Near z r δ' :=
  ⟨le_trans (Relation.ofPoint_le_ofPoint.2 (by linarith)) h.1,
    le_trans h.2 (Relation.ofPoint_le_ofPoint.2 (by linarith))⟩

theorem Near.shift {z : Relation F} {r p δ δ' : F} (h : Near z r δ) (hp : |p - r| ≤ δ') :
    Near z p (δ + δ') := by
  rw [abs_le] at hp
  exact ⟨le_trans (Relation.ofPoint_le_ofPoint.2 (by linarith)) h.1,
    le_trans h.2 (Relation.ofPoint_le_ofPoint.2 (by linarith))⟩

theorem Near.dist {z : Relation F} {r r' δ δ' : F} (h : Near z r δ) (h' : Near z r' δ') :
    |r - r'| ≤ δ + δ' := by
  have h1 := Relation.ofPoint_le_ofPoint.1 (le_trans h.1 h'.2)
  have h2 := Relation.ofPoint_le_ofPoint.1 (le_trans h'.1 h.2)
  rw [abs_le]; constructor <;> linarith

theorem Near.nonneg {z : Relation F} {r δ : F} (h : Near z r δ) : 0 ≤ δ := by
  have h1 := Relation.ofPoint_le_ofPoint.1 (le_trans h.1 h.2)
  linarith

theorem near_ofPoint {c ε : F} (hε : 0 ≤ ε) : Near (Relation.ofPoint c) c ε :=
  ⟨Relation.ofPoint_le_ofPoint.2 (by linarith), Relation.ofPoint_le_ofPoint.2 (by linarith)⟩

/-- Two relations that are arbitrarily near common points are equal. -/
theorem eq_of_forall_near {z w : Relation F}
    (h : ∀ ε > 0, ∃ v, Near z v ε ∧ Near w v ε) : z = w := by
  have key : ∀ z w : Relation F, (∀ ε > 0, ∃ v, Near z v ε ∧ Near w v ε) → ¬ z < w := by
    intro z w h hlt
    obtain ⟨u, hzu, huw⟩ := Relation.exists_ofPoint_between hlt
    obtain ⟨v, huv, hvw⟩ := Relation.exists_ofPoint_between huw
    have huv' := Relation.ofPoint_lt_ofPoint.1 huv
    obtain ⟨c, hz, hw⟩ := h ((v - u) / 3) (by linarith)
    have h1 := Relation.ofPoint_lt_ofPoint.1 (lt_of_le_of_lt hz.1 hzu)
    have h2 := Relation.ofPoint_lt_ofPoint.1 (lt_of_lt_of_le hvw hw.2)
    linarith
  rcases lt_trichotomy z w with h1 | h1 | h1
  · exact absurd h1 (key z w h)
  · exact h1
  · refine absurd h1 (key w z fun ε hε => ?_)
    obtain ⟨v, h1, h2⟩ := h ε hε
    exact ⟨v, h2, h1⟩

/-- Bisection, in this form: every relation is within `δ` of some point. -/
theorem exists_near [Archimedean F] (z : Relation F) {δ : F} (hδ : 0 < δ) : ∃ r, Near z r δ := by
  obtain ⟨a, b, hab, hlen⟩ := z.bisection δ hδ
  refine ⟨a, (near_iff_rel hδ.le).2 (z.mono hab ?_)⟩
  apply interval_subset_interval <;> rw [mem_interval, bet_iff_le] <;> rw [abs_lt] at hlen <;>
    left <;> constructor <;> linarith

/-- A relation other than `0̄` is bounded away from `0`. -/
theorem exists_pos_of_ne_zero {z : Relation F} (hz : z ≠ Relation.ofPoint 0) :
    ∃ m > 0, Relation.ofPoint m ≤ z ∨ z ≤ Relation.ofPoint (-m) := by
  rcases lt_or_gt_of_ne hz with h | h
  · obtain ⟨q, h1, h2⟩ := Relation.exists_ofPoint_between h
    have := Relation.ofPoint_lt_ofPoint.1 h2
    exact ⟨-q, by linarith, Or.inr (by rw [neg_neg]; exact h1.le)⟩
  · obtain ⟨q, h1, h2⟩ := Relation.exists_ofPoint_between h
    exact ⟨q, Relation.ofPoint_lt_ofPoint.1 h1, Or.inl h2.le⟩

/-! ## Compatibility from uniform estimates -/

section Approx

variable {ι : Type*}

/-- A function whose values on small boxes are nearly constant is compatible. -/
theorem compatible_of_approx (f : (ι → F) → F) (x : ι → Relation F)
    (h : ∀ ε > 0, ∃ I : ι → F × F, IsBox x I ∧ ∃ c, ∀ p ∈ boxSet I, |f p - c| ≤ ε) :
    Compatible f x := by
  apply IsFineFamily.isBracketing
  refine ⟨pairwiseMeet_imageFamily f x, fun ε hε => ?_⟩
  obtain ⟨I, hI, c, hc⟩ := h (ε / 3) (by positivity)
  refine ⟨(c - ε / 3, c + ε / 3), ⟨I, hI, fun p hp => bet_of_abs_le (hc p hp)⟩, ?_⟩
  show |c - ε / 3 - (c + ε / 3)| < ε
  rw [abs_lt]; constructor <;> linarith

theorem near_ext {f : (ι → F) → F} {x : ι → Relation F} (h : Compatible f x)
    {I : ι → F × F} (hI : IsBox x I) {c ε : F} (hc : ∀ p ∈ boxSet I, |f p - c| ≤ ε) :
    Near (ext f x h) c ε := by
  have hε : 0 ≤ ε := by
    obtain ⟨p, hp⟩ := boxSet_nonempty I
    exact le_trans (abs_nonneg _) (hc p hp)
  exact (near_iff_rel hε).2 (ext_rel_of_box h hI fun p hp => bet_of_abs_le (hc p hp))

end Approx

/-! ## Tuples of one and two relations -/

/-- The pair `(x, y)` as a tuple indexed by `Bool` (`true` is the first entry). -/
def tup2 {α : Type*} (x y : α) : Bool → α := fun i => bif i then x else y

theorem isBox_tup2 {x y : Relation F} {I J : F × F} :
    IsBox (tup2 x y) (tup2 I J) ↔ x.rel I.1 I.2 ∧ y.rel J.1 J.2 := by
  constructor
  · intro h; exact ⟨h true, h false⟩
  · rintro ⟨h1, h2⟩ i; cases i
    · exact h2
    · exact h1

theorem mem_boxSet_tup2 {I J : F × F} {p : Bool → F} :
    p ∈ boxSet (tup2 I J) ↔ Bet I.1 (p true) I.2 ∧ Bet J.1 (p false) J.2 := by
  constructor
  · intro h; exact ⟨h true, h false⟩
  · rintro ⟨h1, h2⟩ i; cases i
    · exact h2
    · exact h1

theorem isBox_const {x : Relation F} {I : F × F} :
    IsBox (fun _ : Unit => x) (fun _ => I) ↔ x.rel I.1 I.2 :=
  ⟨fun h => h (), fun h _ => h⟩

theorem mem_boxSet_const {I : F × F} {p : Unit → F} :
    p ∈ boxSet (fun _ : Unit => I) ↔ Bet I.1 (p ()) I.2 :=
  ⟨fun h => h (), fun h _ => h⟩

/-- The symmetric box around `r`. -/
def ball (r δ : F) : F × F := (r - δ, r + δ)

/-! ## Pointwise estimates -/

theorem est_mul {p q r s δ : F} (hp : |p - r| ≤ δ) (hq : |q - s| ≤ δ) :
    |p * q - r * s| ≤ δ * (|r| + |s| + δ) := by
  have hδ : 0 ≤ δ := le_trans (abs_nonneg _) hp
  have e : p * q - r * s = (p - r) * (q - s) + r * (q - s) + s * (p - r) := by ring
  rw [e]
  have h1 : |(p - r) * (q - s)| ≤ δ * δ := by
    rw [abs_mul]; exact mul_le_mul hp hq (abs_nonneg _) hδ
  have h2 : |r * (q - s)| ≤ |r| * δ := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hq (abs_nonneg _)
  have h3 : |s * (p - r)| ≤ |s| * δ := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hp (abs_nonneg _)
  have := abs_add_three ((p - r) * (q - s)) (r * (q - s)) (s * (p - r))
  nlinarith

theorem est_inv {t r m δ : F} (hm : 0 < m) (ht : m ≤ |t|) (hr : m / 2 ≤ |r|)
    (h : |t - r| ≤ δ) : |t⁻¹ - r⁻¹| ≤ 2 * δ / m ^ 2 := by
  have ht0 : t ≠ 0 := fun h0 => by rw [h0, abs_zero] at ht; linarith
  have hr0 : r ≠ 0 := fun h0 => by rw [h0, abs_zero] at hr; linarith
  have hδ : 0 ≤ δ := le_trans (abs_nonneg _) h
  rw [inv_sub_inv ht0 hr0, abs_div, abs_mul, abs_sub_comm]
  have hprod : m * (m / 2) ≤ |t| * |r| := mul_le_mul ht hr (by positivity) (abs_nonneg _)
  calc |t - r| / (|t| * |r|) ≤ δ / (m * (m / 2)) :=
        div_le_div₀ hδ h (by positivity) hprod
    _ = 2 * δ / m ^ 2 := by field_simp

/-- The box used for reciprocals: an `z`-interval near `r` that stays away from `0`. -/
theorem inv_box {z : Relation F} {r m δ : F} (hm : 0 < m)
    (hz : Relation.ofPoint m ≤ z ∨ z ≤ Relation.ofPoint (-m)) (hδm : δ ≤ m / 2)
    (h : Near z r δ) : r ≠ 0 ∧ ∃ I : F × F, I.1 ≤ I.2 ∧ z.rel I.1 I.2 ∧
      ∀ t, Bet I.1 t I.2 → t ≠ 0 ∧ |t⁻¹ - r⁻¹| ≤ 2 * δ / m ^ 2 := by
  have hδ := h.nonneg
  rcases hz with hz | hz
  · have h1 : m ≤ r + δ := Relation.ofPoint_le_ofPoint.1 (le_trans hz h.2)
    have hr : m / 2 ≤ r := by linarith
    refine ⟨by intro h0; rw [h0] at hr; linarith, (max (r - δ) m, r + δ),
      max_le (by linarith) h1, ?_, ?_⟩
    · refine (Relation.rel_iff_le_of_le (max_le (by linarith) h1)).2 ⟨?_, h.2⟩
      rcases max_cases (r - δ) m with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
      · exact h.1
      · exact hz
    · intro t ht
      rw [bet_iff_le] at ht
      have ht1 : max (r - δ) m ≤ t ∧ t ≤ r + δ := by
        rcases ht with ht | ht
        · exact ht
        · have := max_le (show r - δ ≤ r + δ by linarith) h1
          exact ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
      have ht2 : m ≤ t := le_trans (le_max_right _ _) ht1.1
      have ht3 : r - δ ≤ t := le_trans (le_max_left _ _) ht1.1
      refine ⟨by intro h0; rw [h0] at ht2; linarith, est_inv hm ?_ ?_ ?_⟩
      · rw [abs_of_pos (by linarith)]; exact ht2
      · rw [abs_of_pos (by linarith)]; exact hr
      · rw [abs_le]; constructor <;> linarith [ht1.2]
  · have h1 : r - δ ≤ -m := Relation.ofPoint_le_ofPoint.1 (le_trans h.1 hz)
    have hr : r ≤ -(m / 2) := by linarith
    refine ⟨by intro h0; rw [h0] at hr; linarith, (r - δ, min (r + δ) (-m)),
      le_min (by linarith) h1, ?_, ?_⟩
    · refine (Relation.rel_iff_le_of_le (le_min (by linarith) h1)).2 ⟨h.1, ?_⟩
      rcases min_cases (r + δ) (-m) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
      · exact h.2
      · exact hz
    · intro t ht
      rw [bet_iff_le] at ht
      have ht1 : r - δ ≤ t ∧ t ≤ min (r + δ) (-m) := by
        rcases ht with ht | ht
        · exact ht
        · have := le_min (show r - δ ≤ r + δ by linarith) h1
          exact ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
      have ht2 : t ≤ -m := le_trans ht1.2 (min_le_right _ _)
      have ht3 : t ≤ r + δ := le_trans ht1.2 (min_le_left _ _)
      refine ⟨by intro h0; rw [h0] at ht2; linarith, est_inv hm ?_ ?_ ?_⟩
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_le]; constructor <;> linarith [ht1.1]

/-! ## The operations -/

section Operations

variable [Archimedean F]

/-- Addition is compatible at every pair of relations (Lemma 11.1). -/
theorem compatible_add (x y : Relation F) :
    Compatible (fun p : Bool → F => p true + p false) (tup2 x y) := by
  apply compatible_of_approx
  intro ε hε
  obtain ⟨r, hr⟩ := exists_near x (show 0 < ε / 2 by positivity)
  obtain ⟨s, hs⟩ := exists_near y (show 0 < ε / 2 by positivity)
  refine ⟨tup2 (ball r (ε / 2)) (ball s (ε / 2)),
    isBox_tup2.2 ⟨(near_iff_rel hr.nonneg).1 hr, (near_iff_rel hs.nonneg).1 hs⟩, r + s, ?_⟩
  intro p hp
  obtain ⟨h1, h2⟩ := mem_boxSet_tup2.1 hp
  have h1 := abs_le_of_bet hr.nonneg h1
  have h2 := abs_le_of_bet hs.nonneg h2
  rw [abs_le] at *
  constructor <;> linarith

/-- Negation is compatible at every relation. -/
theorem compatible_neg (x : Relation F) :
    Compatible (fun p : Unit → F => -p ()) (fun _ => x) := by
  apply compatible_of_approx
  intro ε hε
  obtain ⟨r, hr⟩ := exists_near x hε
  refine ⟨fun _ => ball r ε, isBox_const.2 ((near_iff_rel hr.nonneg).1 hr), -r, ?_⟩
  intro p hp
  have h1 := abs_le_of_bet hr.nonneg (mem_boxSet_const.1 hp)
  rw [abs_le] at *
  constructor <;> linarith

/-- Multiplication is compatible at every pair of relations. -/
theorem compatible_mul (x y : Relation F) :
    Compatible (fun p : Bool → F => p true * p false) (tup2 x y) := by
  apply compatible_of_approx
  intro ε hε
  obtain ⟨r0, hr0⟩ := exists_near x (show (0 : F) < 1 by norm_num)
  obtain ⟨s0, hs0⟩ := exists_near y (show (0 : F) < 1 by norm_num)
  set M := |r0| + |s0| + 5 with hM
  have hMpos : 0 < M := by positivity
  set δ := min 1 (ε / M) with hδdef
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ * M ≤ ε := by
    have : δ ≤ ε / M := min_le_right _ _
    rwa [le_div_iff₀ hMpos] at this
  obtain ⟨r, hr⟩ := exists_near x hδ
  obtain ⟨s, hs⟩ := exists_near y hδ
  refine ⟨tup2 (ball r δ) (ball s δ),
    isBox_tup2.2 ⟨(near_iff_rel hδ.le).1 hr, (near_iff_rel hδ.le).1 hs⟩, r * s, ?_⟩
  intro p hp
  obtain ⟨h1, h2⟩ := mem_boxSet_tup2.1 hp
  refine le_trans (est_mul (abs_le_of_bet hδ.le h1) (abs_le_of_bet hδ.le h2)) ?_
  have hr' := hr.dist hr0
  have hs' := hs.dist hs0
  have h3 : |r| ≤ |r0| + 2 := by
    have := abs_sub_abs_le_abs_sub r r0; linarith
  have h4 : |s| ≤ |s0| + 2 := by
    have := abs_sub_abs_le_abs_sub s s0; linarith
  calc δ * (|r| + |s| + δ) ≤ δ * M := mul_le_mul_of_nonneg_left (by rw [hM]; linarith) hδ.le
    _ ≤ ε := hδ2

/-- The reciprocal, with `0⁻¹ = 0`, is compatible at every relation. -/
theorem compatible_inv (x : Relation F) :
    Compatible (fun p : Unit → F => (p ())⁻¹) (fun _ => x) := by
  by_cases hx : x = Relation.ofPoint 0
  · subst hx
    exact compatible_rootedAt (Q := fun _ : Unit => F) _ (fun _ => 0)
  apply compatible_of_approx
  intro ε hε
  obtain ⟨m, hm, hz⟩ := exists_pos_of_ne_zero hx
  set δ := min (m / 2) (ε * m ^ 2 / 2) with hδdef
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ2 : 2 * δ / m ^ 2 ≤ ε := by
    have : δ ≤ ε * m ^ 2 / 2 := min_le_right _ _
    rw [div_le_iff₀ (by positivity)]; linarith
  obtain ⟨r, hr⟩ := exists_near x hδ
  obtain ⟨-, I, -, hI, hest⟩ := inv_box hm hz (min_le_left _ _) hr
  refine ⟨fun _ => I, isBox_const.2 hI, r⁻¹, fun p hp => ?_⟩
  exact le_trans (hest _ (mem_boxSet_const.1 hp)).2 hδ2

noncomputable instance : Add (Relation F) := ⟨fun x y => ext _ _ (compatible_add x y)⟩
noncomputable instance : Neg (Relation F) := ⟨fun x => ext _ _ (compatible_neg x)⟩
noncomputable instance : Mul (Relation F) := ⟨fun x y => ext _ _ (compatible_mul x y)⟩
noncomputable instance : Inv (Relation F) := ⟨fun x => ext _ _ (compatible_inv x)⟩
noncomputable instance : Zero (Relation F) := ⟨Relation.ofPoint 0⟩
noncomputable instance : One (Relation F) := ⟨Relation.ofPoint 1⟩

theorem Relation.add_def (x y : Relation F) : x + y = ext _ _ (compatible_add x y) := rfl
theorem Relation.neg_def (x : Relation F) : -x = ext _ _ (compatible_neg x) := rfl
theorem Relation.mul_def (x y : Relation F) : x * y = ext _ _ (compatible_mul x y) := rfl
theorem Relation.inv_def (x : Relation F) : x⁻¹ = ext _ _ (compatible_inv x) := rfl
theorem Relation.zero_def : (0 : Relation F) = Relation.ofPoint 0 := rfl
theorem Relation.one_def : (1 : Relation F) = Relation.ofPoint 1 := rfl

/-! ### Interval arithmetic is sound -/

/-- If `I` is an `x`-interval and `J` a `y`-interval, an interval containing all sums is an
`(x + y)`-interval. -/
theorem Relation.add_rel {x y : Relation F} {I J : F × F} (hI : x.rel I.1 I.2)
    (hJ : y.rel J.1 J.2) {a b : F} (h : ∀ p q, Bet I.1 p I.2 → Bet J.1 q J.2 → Bet a (p + q) b) :
    (x + y).rel a b :=
  ext_rel_of_box (compatible_add x y) (isBox_tup2.2 ⟨hI, hJ⟩) fun p hp =>
    h _ _ (mem_boxSet_tup2.1 hp).1 (mem_boxSet_tup2.1 hp).2

theorem Relation.mul_rel {x y : Relation F} {I J : F × F} (hI : x.rel I.1 I.2)
    (hJ : y.rel J.1 J.2) {a b : F} (h : ∀ p q, Bet I.1 p I.2 → Bet J.1 q J.2 → Bet a (p * q) b) :
    (x * y).rel a b :=
  ext_rel_of_box (compatible_mul x y) (isBox_tup2.2 ⟨hI, hJ⟩) fun p hp =>
    h _ _ (mem_boxSet_tup2.1 hp).1 (mem_boxSet_tup2.1 hp).2

theorem Relation.neg_rel {x : Relation F} {I : F × F} (hI : x.rel I.1 I.2) {a b : F}
    (h : ∀ p, Bet I.1 p I.2 → Bet a (-p) b) : (-x).rel a b :=
  ext_rel_of_box (compatible_neg x) (isBox_const.2 hI) fun p hp => h _ (mem_boxSet_const.1 hp)

theorem Relation.inv_rel {x : Relation F} {I : F × F} (hI : x.rel I.1 I.2) {a b : F}
    (h : ∀ p, Bet I.1 p I.2 → Bet a p⁻¹ b) : (x⁻¹).rel a b :=
  ext_rel_of_box (compatible_inv x) (isBox_const.2 hI) fun p hp => h _ (mem_boxSet_const.1 hp)

/-! ### The operations on rooted relations (last part of Lemma 11.1) -/

theorem Relation.ofPoint_add (p q : F) :
    Relation.ofPoint p + Relation.ofPoint q = Relation.ofPoint (p + q) := by
  have e : tup2 (Relation.ofPoint p) (Relation.ofPoint q) =
      rootedAt (Q := fun _ : Bool => F) (tup2 p q) := by
    funext i; cases i <;> rfl
  have := ext_rootedAt (Q := fun _ : Bool => F) (fun p : Bool → F => p true + p false) (tup2 p q)
    (e ▸ compatible_add _ _)
  rw [Relation.add_def]
  convert this using 2 <;> rfl

theorem Relation.ofPoint_mul (p q : F) :
    Relation.ofPoint p * Relation.ofPoint q = Relation.ofPoint (p * q) := by
  have e : tup2 (Relation.ofPoint p) (Relation.ofPoint q) =
      rootedAt (Q := fun _ : Bool => F) (tup2 p q) := by
    funext i; cases i <;> rfl
  have := ext_rootedAt (Q := fun _ : Bool => F) (fun p : Bool → F => p true * p false) (tup2 p q)
    (e ▸ compatible_mul _ _)
  rw [Relation.mul_def]
  convert this using 2 <;> rfl

theorem Relation.ofPoint_neg (p : F) : -Relation.ofPoint p = Relation.ofPoint (-p) :=
  ext_rootedAt (Q := fun _ : Unit => F) (fun p : Unit → F => -p ()) (fun _ => p) _

theorem Relation.ofPoint_inv (p : F) : (Relation.ofPoint p)⁻¹ = Relation.ofPoint p⁻¹ :=
  ext_rootedAt (Q := fun _ : Unit => F) (fun p : Unit → F => (p ())⁻¹) (fun _ => p) _

/-! ### Approximations pass through the operations -/

theorem Near.add {z w : Relation F} {r s δ δ' : F} (h : Near z r δ) (h' : Near w s δ') :
    Near (z + w) (r + s) (δ + δ') := by
  have hδ := h.nonneg; have hδ' := h'.nonneg
  rw [near_iff_rel (by linarith)]
  refine Relation.add_rel (I := ball r δ) (J := ball s δ') ((near_iff_rel hδ).1 h)
    ((near_iff_rel hδ').1 h') fun p q hp hq => bet_of_abs_le ?_
  have h1 := abs_le_of_bet hδ hp
  have h2 := abs_le_of_bet hδ' hq
  rw [abs_le] at *
  constructor <;> linarith

theorem Near.neg {z : Relation F} {r δ : F} (h : Near z r δ) : Near (-z) (-r) δ := by
  have hδ := h.nonneg
  rw [near_iff_rel hδ]
  refine Relation.neg_rel (I := ball r δ) ((near_iff_rel hδ).1 h) fun p hp => bet_of_abs_le ?_
  have h1 := abs_le_of_bet hδ hp
  rw [abs_le] at *
  constructor <;> linarith

theorem Near.mul {z w : Relation F} {r s δ : F} (h : Near z r δ) (h' : Near w s δ) :
    Near (z * w) (r * s) (δ * (|r| + |s| + δ)) := by
  have hδ := h.nonneg
  rw [near_iff_rel (by positivity)]
  exact Relation.mul_rel (I := ball r δ) (J := ball s δ) ((near_iff_rel hδ).1 h)
    ((near_iff_rel hδ).1 h') fun p q hp hq =>
      bet_of_abs_le (est_mul (abs_le_of_bet hδ hp) (abs_le_of_bet hδ hq))

theorem Near.inv {z : Relation F} {r m δ : F} (hm : 0 < m)
    (hz : Relation.ofPoint m ≤ z ∨ z ≤ Relation.ofPoint (-m)) (hδm : δ ≤ m / 2)
    (h : Near z r δ) : r ≠ 0 ∧ Near z⁻¹ r⁻¹ (2 * δ / m ^ 2) := by
  have hδ := h.nonneg
  obtain ⟨hr, I, -, hI, hest⟩ := inv_box hm hz hδm h
  refine ⟨hr, (near_iff_rel (by positivity)).2 ?_⟩
  exact Relation.inv_rel hI fun p hp => bet_of_abs_le (hest p hp).2

end Operations

/-! ## Expressions and the Identities theorem -/

/-- Expressions in variables indexed by `ι`, with constants from `F`. -/
inductive Expr (F : Type*) (ι : Type*) where
  | var : ι → Expr F ι
  | const : F → Expr F ι
  | add : Expr F ι → Expr F ι → Expr F ι
  | neg : Expr F ι → Expr F ι
  | mul : Expr F ι → Expr F ι → Expr F ι
  | inv : Expr F ι → Expr F ι

namespace Expr

variable {ι : Type*}

/-- Evaluation on elements of `F`. -/
def evalF : Expr F ι → (ι → F) → F
  | var i, p => p i
  | const c, _ => c
  | add a b, p => evalF a p + evalF b p
  | neg a, p => -evalF a p
  | mul a b, p => evalF a p * evalF b p
  | inv a, p => (evalF a p)⁻¹

/-- The expression is defined at `p`: no reciprocal of zero is required. -/
def DefF : Expr F ι → (ι → F) → Prop
  | var _, _ => True
  | const _, _ => True
  | add a b, p => DefF a p ∧ DefF b p
  | neg a, p => DefF a p
  | mul a b, p => DefF a p ∧ DefF b p
  | inv a, p => DefF a p ∧ evalF a p ≠ 0

variable [Archimedean F]

/-- Evaluation on relations. -/
noncomputable def evalR : Expr F ι → (ι → Relation F) → Relation F
  | var i, x => x i
  | const c, _ => Relation.ofPoint c
  | add a b, x => evalR a x + evalR b x
  | neg a, x => -evalR a x
  | mul a b, x => evalR a x * evalR b x
  | inv a, x => (evalR a x)⁻¹

/-- The expression is defined at the tuple `x` of relations: no reciprocal of `0̄` is
required. -/
def DefR : Expr F ι → (ι → Relation F) → Prop
  | var _, _ => True
  | const _, _ => True
  | add a b, x => DefR a x ∧ DefR b x
  | neg a, x => DefR a x
  | mul a b, x => DefR a x ∧ DefR b x
  | inv a, x => DefR a x ∧ evalR a x ≠ Relation.ofPoint 0

theorem exists_box (x : ι → Relation F) {ε : F} (hε : 0 < ε) :
    ∃ I : ι → F × F, IsBox x I ∧ ∀ p ∈ boxSet I, ∀ i, Near (x i) (p i) ε := by
  have key := fun i => exists_near (x i) (show 0 < ε / 2 by positivity)
  choose r hr using key
  refine ⟨fun i => ball (r i) (ε / 2), fun i => (near_iff_rel (hr i).nonneg).1 (hr i), ?_⟩
  intro p hp i
  have := (hr i).shift (abs_le_of_bet (hr i).nonneg (hp i))
  rwa [add_halves] at this

/-- First step of the Identities theorem: on small enough boxes of `x`, the expression is
defined at every point and its value is near `e(x)`. -/
theorem approx (e : Expr F ι) (x : ι → Relation F) (h : e.DefR x) :
    ∀ ε > 0, ∃ I : ι → F × F, IsBox x I ∧
      ∀ p ∈ boxSet I, e.DefF p ∧ Near (e.evalR x) (e.evalF p) ε := by
  induction e with
  | var i =>
    intro ε hε
    obtain ⟨I, hI, hp⟩ := exists_box x hε
    exact ⟨I, hI, fun p hpI => ⟨trivial, hp p hpI i⟩⟩
  | const c =>
    intro ε hε
    obtain ⟨I, hI, -⟩ := exists_box x hε
    exact ⟨I, hI, fun p _ => ⟨trivial, near_ofPoint hε.le⟩⟩
  | add a b iha ihb =>
    intro ε hε
    obtain ⟨I, hI, hIa⟩ := iha h.1 (ε / 2) (by positivity)
    obtain ⟨J, hJ, hJb⟩ := ihb h.2 (ε / 2) (by positivity)
    obtain ⟨K, hK, hset⟩ := hI.inter hJ
    refine ⟨K, hK, fun p hp => ?_⟩
    rw [hset] at hp
    obtain ⟨h1, h2⟩ := hIa p hp.1
    obtain ⟨h3, h4⟩ := hJb p hp.2
    refine ⟨⟨h1, h3⟩, ?_⟩
    have := h2.add h4
    rwa [add_halves] at this
  | neg a iha =>
    intro ε hε
    obtain ⟨I, hI, hIa⟩ := iha h ε hε
    exact ⟨I, hI, fun p hp => ⟨(hIa p hp).1, (hIa p hp).2.neg⟩⟩
  | mul a b iha ihb =>
    intro ε hε
    obtain ⟨I0, hI0, hIa0⟩ := iha h.1 1 one_pos
    obtain ⟨J0, hJ0, hJb0⟩ := ihb h.2 1 one_pos
    obtain ⟨K0, hK0, hset0⟩ := hI0.inter hJ0
    obtain ⟨p0, hp0⟩ := boxSet_nonempty K0
    rw [hset0] at hp0
    set M := |a.evalF p0| + |b.evalF p0| + 5 with hM
    have hMpos : 0 < M := by positivity
    set δ := min 1 (ε / M) with hδdef
    have hδ : 0 < δ := lt_min one_pos (by positivity)
    have hδ1 : δ ≤ 1 := min_le_left _ _
    have hδ2 : δ * M ≤ ε := by
      have : δ ≤ ε / M := min_le_right _ _
      rwa [le_div_iff₀ hMpos] at this
    obtain ⟨I, hI, hIa⟩ := iha h.1 δ hδ
    obtain ⟨J, hJ, hJb⟩ := ihb h.2 δ hδ
    obtain ⟨K, hK, hset⟩ := hI.inter hJ
    obtain ⟨L, hL, hsetL⟩ := hK.inter hK0
    refine ⟨L, hL, fun p hp => ?_⟩
    rw [hsetL, hset, hset0] at hp
    obtain ⟨⟨hpI, hpJ⟩, hpI0, hpJ0⟩ := hp
    obtain ⟨h1, h2⟩ := hIa p hpI
    obtain ⟨h3, h4⟩ := hJb p hpJ
    refine ⟨⟨h1, h3⟩, (h2.mul h4).mono ?_⟩
    have hr' := (hIa0 p hpI0).2.dist (hIa0 p0 hp0.1).2
    have hs' := (hJb0 p hpJ0).2.dist (hJb0 p0 hp0.2).2
    have h5 : |a.evalF p| ≤ |a.evalF p0| + 2 := by
      have := abs_sub_abs_le_abs_sub (a.evalF p) (a.evalF p0); linarith
    have h6 : |b.evalF p| ≤ |b.evalF p0| + 2 := by
      have := abs_sub_abs_le_abs_sub (b.evalF p) (b.evalF p0); linarith
    calc δ * (|a.evalF p| + |b.evalF p| + δ) ≤ δ * M :=
          mul_le_mul_of_nonneg_left (by rw [hM]; linarith) hδ.le
      _ ≤ ε := hδ2
  | inv a iha =>
    intro ε hε
    obtain ⟨m, hm, hz⟩ := exists_pos_of_ne_zero h.2
    set δ := min (m / 2) (ε * m ^ 2 / 2) with hδdef
    have hδ : 0 < δ := lt_min (by positivity) (by positivity)
    have hδ2 : 2 * δ / m ^ 2 ≤ ε := by
      have : δ ≤ ε * m ^ 2 / 2 := min_le_right _ _
      rw [div_le_iff₀ (by positivity)]; linarith
    obtain ⟨I, hI, hIa⟩ := iha h.1 δ hδ
    refine ⟨I, hI, fun p hp => ?_⟩
    obtain ⟨h1, h2⟩ := hIa p hp
    obtain ⟨h3, h4⟩ := h2.inv hm hz (min_le_left _ _)
    exact ⟨⟨h1, h3⟩, h4.mono hδ2⟩

/-- Theorem 6 (Identities): if two expressions agree at every tuple of `F` at which both are
defined, they agree at every tuple of relations at which both are defined. -/
theorem identity (e₁ e₂ : Expr F ι)
    (h : ∀ p : ι → F, e₁.DefF p → e₂.DefF p → e₁.evalF p = e₂.evalF p)
    (x : ι → Relation F) (h₁ : e₁.DefR x) (h₂ : e₂.DefR x) : e₁.evalR x = e₂.evalR x := by
  apply eq_of_forall_near
  intro ε hε
  obtain ⟨I, hI, hI1⟩ := e₁.approx x h₁ ε hε
  obtain ⟨J, hJ, hJ2⟩ := e₂.approx x h₂ ε hε
  obtain ⟨K, hK, hset⟩ := hI.inter hJ
  obtain ⟨p, hp⟩ := boxSet_nonempty K
  rw [hset] at hp
  obtain ⟨d1, n1⟩ := hI1 p hp.1
  obtain ⟨d2, n2⟩ := hJ2 p hp.2
  exact ⟨e₁.evalF p, n1, h p d1 d2 ▸ n2⟩

end Expr

end DedekindRelations
