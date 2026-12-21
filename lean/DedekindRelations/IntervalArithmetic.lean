import DedekindRelations.RelationField
import DedekindRelations.ChangeBase

/-!
# Interval formulas (Section 11 of the paper)

The paper defines the operations by interval formulas.  Here the operations are defined as
extensions, and this file shows that the families given by the paper's formulas are fine
families that generate them (Lemma 11.1).  It also proves the description of reciprocals
through multiplication.
-/

namespace DedekindRelations

open Classical OrderedFieldBase

set_option linter.unusedSectionVars false

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- The lower end of `I · J`. -/
def mulLo (a b c d : F) : F := min (min (a * c) (a * d)) (min (b * c) (b * d))

/-- The upper end of `I · J`. -/
def mulHi (a b c d : F) : F := max (max (a * c) (a * d)) (max (b * c) (b * d))

theorem between_mul {a p b : F} (hp : Bet a p b) (q : F) :
    min (a * q) (b * q) ≤ p * q ∧ p * q ≤ max (a * q) (b * q) := by
  rw [bet_iff_le] at hp
  rcases le_total 0 q with hq | hq <;> rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_right h1 hq),
      le_max_of_le_right (mul_le_mul_of_nonneg_right h2 hq)⟩
  · exact ⟨min_le_of_right_le (mul_le_mul_of_nonneg_right h1 hq),
      le_max_of_le_left (mul_le_mul_of_nonneg_right h2 hq)⟩
  · exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_right h2 hq),
      le_max_of_le_left (mul_le_mul_of_nonpos_right h1 hq)⟩
  · exact ⟨min_le_of_left_le (mul_le_mul_of_nonpos_right h2 hq),
      le_max_of_le_right (mul_le_mul_of_nonpos_right h1 hq)⟩

/-- The product interval contains every product of elements of the two intervals. -/
theorem mul_mem_hull {a b c d p q : F} (hp : Bet a p b) (hq : Bet c q d) :
    mulLo a b c d ≤ p * q ∧ p * q ≤ mulHi a b c d := by
  obtain ⟨h1, h2⟩ := between_mul hp q
  have h3 := between_mul hq a
  have h4 := between_mul hq b
  rw [mul_comm c a, mul_comm d a, mul_comm q a] at h3
  rw [mul_comm c b, mul_comm d b, mul_comm q b] at h4
  simp only [mulLo, mulHi, min_le_iff, le_max_iff] at *
  grind

theorem mulLo_le_mulHi (a b c d : F) : mulLo a b c d ≤ mulHi a b c d :=
  le_trans (mul_mem_hull (bet_left a b) (bet_left c d)).1
    (mul_mem_hull (bet_left a b) (bet_left c d)).2

theorem bet_mul_hull {a b c d p q : F} (hp : Bet a p b) (hq : Bet c q d) :
    Bet (mulLo a b c d) (p * q) (mulHi a b c d) :=
  bet_iff_le.2 (Or.inl (mul_mem_hull hp hq))

variable [Archimedean F]

/-! ## The paper's families -/

/-- The intervals `I + J`. -/
def addFam (x y : Relation F) : Set (F × F) :=
  {K | ∃ a b c d, x.rel a b ∧ y.rel c d ∧ a ≤ b ∧ c ≤ d ∧ K = (a + c, b + d)}

/-- The intervals `-I`. -/
def negFam (x : Relation F) : Set (F × F) :=
  {K | ∃ a b, x.rel a b ∧ a ≤ b ∧ K = (-b, -a)}

/-- The intervals `I · J`. -/
def mulFam (x y : Relation F) : Set (F × F) :=
  {K | ∃ a b c d, x.rel a b ∧ y.rel c d ∧ a ≤ b ∧ c ≤ d ∧ K = (mulLo a b c d, mulHi a b c d)}

/-- The intervals `1 / I`, for `x`-intervals `I` that do not contain `0`. -/
def invFam (x : Relation F) : Set (F × F) :=
  {K | ∃ a b, x.rel a b ∧ a ≤ b ∧ ¬ Bet a 0 b ∧ K = (b⁻¹, a⁻¹)}

theorem addFam_subset (x y : Relation F) : addFam x y ⊆ (x + y).family := by
  rintro K ⟨a, b, c, d, hx, hy, hab, hcd, rfl⟩
  refine Relation.add_rel (I := (a, b)) (J := (c, d)) hx hy fun p q hp hq => ?_
  rw [bet_iff_le] at hp hq ⊢
  left; constructor <;> grind

theorem negFam_subset (x : Relation F) : negFam x ⊆ (-x).family := by
  rintro K ⟨a, b, hx, hab, rfl⟩
  refine Relation.neg_rel (I := (a, b)) hx fun p hp => ?_
  rw [bet_iff_le] at hp ⊢
  left; constructor <;> grind

theorem mulFam_subset (x y : Relation F) : mulFam x y ⊆ (x * y).family := by
  rintro K ⟨a, b, c, d, hx, hy, hab, hcd, rfl⟩
  exact Relation.mul_rel (I := (a, b)) (J := (c, d)) hx hy fun p q hp hq => bet_mul_hull hp hq

theorem invFam_subset (x : Relation F) : invFam x ⊆ (x⁻¹).family := by
  rintro K ⟨a, b, hx, hab, h0, rfl⟩
  refine Relation.inv_rel (I := (a, b)) hx fun p hp => ?_
  rw [bet_iff_le] at hp h0 ⊢
  have hp' : a ≤ p ∧ p ≤ b := by grind
  left
  rcases lt_or_ge 0 a with ha | ha
  · exact ⟨inv_anti₀ (by linarith) hp'.2, inv_anti₀ ha hp'.1⟩
  · have hb : b < 0 := by grind
    have ha' : a < 0 := by linarith
    have hpn : p < 0 := by linarith
    constructor
    · rw [← neg_le_neg_iff, ← inv_neg, ← inv_neg]
      exact inv_anti₀ (by linarith) (by linarith)
    · rw [← neg_le_neg_iff, ← inv_neg, ← inv_neg]
      exact inv_anti₀ (by linarith) (by linarith)

/-- A family inside a relation is pairwise intersecting. -/
theorem pairwiseMeet_of_subset {G : Set (F × F)} {z : Relation F} (h : G ⊆ z.family) :
    PairwiseMeet G := fun p hp q hq => z.isBracketing_family.2.1 p (h hp) q (h hq)

/-- Lemma 11.1, sums. -/
theorem isFineFamily_addFam (x y : Relation F) : IsFineFamily (addFam x y) := by
  refine ⟨pairwiseMeet_of_subset (addFam_subset x y), fun ε hε => ?_⟩
  obtain ⟨r, hr⟩ := exists_near x (show 0 < ε / 5 by positivity)
  obtain ⟨s, hs⟩ := exists_near y (show 0 < ε / 5 by positivity)
  refine ⟨_, ⟨r - ε / 5, r + ε / 5, s - ε / 5, s + ε / 5, (near_iff_rel hr.nonneg).1 hr,
    (near_iff_rel hs.nonneg).1 hs, by linarith, by linarith, rfl⟩, ?_⟩
  show |r - ε / 5 + (s - ε / 5) - (r + ε / 5 + (s + ε / 5))| < ε
  rw [abs_lt]; constructor <;> linarith

/-- Lemma 11.1, negatives. -/
theorem isFineFamily_negFam (x : Relation F) : IsFineFamily (negFam x) := by
  refine ⟨pairwiseMeet_of_subset (negFam_subset x), fun ε hε => ?_⟩
  obtain ⟨r, hr⟩ := exists_near x (show 0 < ε / 3 by positivity)
  refine ⟨_, ⟨r - ε / 3, r + ε / 3, (near_iff_rel hr.nonneg).1 hr, by linarith, rfl⟩, ?_⟩
  show |-(r + ε / 3) - -(r - ε / 3)| < ε
  rw [abs_lt]; constructor <;> linarith

/-- Lemma 11.1, products. -/
theorem isFineFamily_mulFam (x y : Relation F) : IsFineFamily (mulFam x y) := by
  refine ⟨pairwiseMeet_of_subset (mulFam_subset x y), fun ε hε => ?_⟩
  obtain ⟨r0, hr0⟩ := exists_near x (show (0 : F) < 1 by norm_num)
  obtain ⟨s0, hs0⟩ := exists_near y (show (0 : F) < 1 by norm_num)
  set M := |r0| + |s0| + 5 with hM
  have hMpos : 0 < M := by positivity
  set δ := min 1 (ε / (3 * M)) with hδdef
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ * M ≤ ε / 3 := by
    have : δ ≤ ε / (3 * M) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  obtain ⟨r, hr⟩ := exists_near x hδ
  obtain ⟨s, hs⟩ := exists_near y hδ
  refine ⟨_, ⟨r - δ, r + δ, s - δ, s + δ, (near_iff_rel hδ.le).1 hr, (near_iff_rel hδ.le).1 hs,
    by linarith, by linarith, rfl⟩, ?_⟩
  have hr' := hr.dist hr0
  have hs' := hs.dist hs0
  have h3 : |r| ≤ |r0| + 2 := by
    have := abs_sub_abs_le_abs_sub r r0; linarith
  have h4 : |s| ≤ |s0| + 2 := by
    have := abs_sub_abs_le_abs_sub s s0; linarith
  have hbound : δ * (|r| + |s| + δ) ≤ ε / 3 :=
    le_trans (mul_le_mul_of_nonneg_left (by rw [hM]; linarith) hδ.le) hδ2
  -- every corner product is within `ε / 3` of `r * s`
  have corner : ∀ p q, |p - r| ≤ δ → |q - s| ≤ δ → |p * q - r * s| ≤ ε / 3 := fun p q hp hq =>
    le_trans (est_mul hp hq) hbound
  have e1 : |r - δ - r| ≤ δ := by rw [abs_le]; constructor <;> linarith
  have e2 : |r + δ - r| ≤ δ := by rw [abs_le]; constructor <;> linarith
  have e3 : |s - δ - s| ≤ δ := by rw [abs_le]; constructor <;> linarith
  have e4 : |s + δ - s| ≤ δ := by rw [abs_le]; constructor <;> linarith
  have c1 := abs_le.1 (corner _ _ e1 e3)
  have c2 := abs_le.1 (corner _ _ e1 e4)
  have c3 := abs_le.1 (corner _ _ e2 e3)
  have c4 := abs_le.1 (corner _ _ e2 e4)
  have hlo : r * s - ε / 3 ≤ mulLo (r - δ) (r + δ) (s - δ) (s + δ) := by
    simp only [mulLo, le_min_iff]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  have hhi : mulHi (r - δ) (r + δ) (s - δ) (s + δ) ≤ r * s + ε / 3 := by
    simp only [mulHi, max_le_iff]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  have := mulLo_le_mulHi (r - δ) (r + δ) (s - δ) (s + δ)
  show |mulLo (r - δ) (r + δ) (s - δ) (s + δ) - mulHi (r - δ) (r + δ) (s - δ) (s + δ)| < ε
  rw [abs_lt]; constructor <;> linarith

/-- Lemma 11.1, reciprocals. -/
theorem isFineFamily_invFam {x : Relation F} (hx : x ≠ 0) : IsFineFamily (invFam x) := by
  refine ⟨pairwiseMeet_of_subset (invFam_subset x), fun ε hε => ?_⟩
  obtain ⟨m, hm, hz⟩ := exists_pos_of_ne_zero hx
  set δ := min (m / 2) (ε * m ^ 2 / 6) with hδdef
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ2 : 2 * δ / m ^ 2 ≤ ε / 3 := by
    have : δ ≤ ε * m ^ 2 / 6 := min_le_right _ _
    rw [div_le_iff₀ (by positivity)]; linarith
  obtain ⟨r, hr⟩ := exists_near x hδ
  obtain ⟨-, I, hsort, hI, hest⟩ := inv_box hm hz (min_le_left _ _) hr
  have h0 : ¬ Bet I.1 0 I.2 := fun h => (hest 0 h).1 rfl
  refine ⟨_, ⟨I.1, I.2, hI, hsort, h0, rfl⟩, ?_⟩
  have h1 := abs_le.1 (le_trans (hest I.1 (bet_left _ _)).2 hδ2)
  have h2 := abs_le.1 (le_trans (hest I.2 (bet_right _ _)).2 hδ2)
  show |I.2⁻¹ - I.1⁻¹| < ε
  rw [abs_lt]; constructor <;> linarith

/-- Lemma 11.1: the families generate the operations. -/
theorem generate_addFam (x y : Relation F) :
    generate (addFam x y) (isFineFamily_addFam x y).isBracketing = x + y :=
  (generate_unique _ (addFam_subset x y)).symm

theorem generate_negFam (x : Relation F) :
    generate (negFam x) (isFineFamily_negFam x).isBracketing = -x :=
  (generate_unique _ (negFam_subset x)).symm

theorem generate_mulFam (x y : Relation F) :
    generate (mulFam x y) (isFineFamily_mulFam x y).isBracketing = x * y :=
  (generate_unique _ (mulFam_subset x y)).symm

theorem generate_invFam {x : Relation F} (hx : x ≠ 0) :
    generate (invFam x) (isFineFamily_invFam hx).isBracketing = x⁻¹ :=
  (generate_unique _ (invFam_subset x)).symm

/-! ## Reciprocals from multiplication -/

/-- If `1` lies in `I · J`, some point of `I` has its reciprocal in `J`. -/
theorem exists_inv_mem_of_one_mem_hull {a b c d : F} (h1 : mulLo a b c d ≤ 1)
    (h2 : 1 ≤ mulHi a b c d) : ∃ p, Bet a p b ∧ p ≠ 0 ∧ Bet c p⁻¹ d := by
  -- an edge of the rectangle on which the product passes `1`
  have edge : ∀ a c d : F, (a * c ≤ 1 ∧ 1 ≤ a * d) ∨ (a * d ≤ 1 ∧ 1 ≤ a * c) →
      a ≠ 0 ∧ Bet c a⁻¹ d := by
    intro a c d h
    have ha : a ≠ 0 := by
      rintro rfl
      simp only [zero_mul] at h
      rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
    refine ⟨ha, bet_iff_le.2 ?_⟩
    rcases lt_or_gt_of_ne ha with hneg | hpos
    · have hi : a⁻¹ < 0 := inv_lt_zero.2 hneg
      rcases h with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · right
        constructor
        · have := mul_le_mul_of_nonpos_left h4 hi.le
          rwa [← mul_assoc, inv_mul_cancel₀ ha, one_mul, mul_one] at this
        · have := mul_le_mul_of_nonpos_left h3 hi.le
          rwa [← mul_assoc, inv_mul_cancel₀ ha, one_mul, mul_one] at this
      · left
        constructor
        · have := mul_le_mul_of_nonpos_left h4 hi.le
          rwa [← mul_assoc, inv_mul_cancel₀ ha, one_mul, mul_one] at this
        · have := mul_le_mul_of_nonpos_left h3 hi.le
          rwa [← mul_assoc, inv_mul_cancel₀ ha, one_mul, mul_one] at this
    · have hi : 0 < a⁻¹ := inv_pos.2 hpos
      rcases h with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · left
        constructor
        · have := mul_le_mul_of_nonneg_left h3 hi.le
          rwa [← mul_assoc, inv_mul_cancel₀ ha, one_mul, mul_one] at this
        · have := mul_le_mul_of_nonneg_left h4 hi.le
          rwa [← mul_assoc, inv_mul_cancel₀ ha, one_mul, mul_one] at this
      · right
        constructor
        · have := mul_le_mul_of_nonneg_left h3 hi.le
          rwa [← mul_assoc, inv_mul_cancel₀ ha, one_mul, mul_one] at this
        · have := mul_le_mul_of_nonneg_left h4 hi.le
          rwa [← mul_assoc, inv_mul_cancel₀ ha, one_mul, mul_one] at this
  -- the other kind of edge: `q` fixed at an end of `J`
  have edge' : ∀ a b c : F, (a * c ≤ 1 ∧ 1 ≤ b * c) ∨ (b * c ≤ 1 ∧ 1 ≤ a * c) →
      ∃ p, Bet a p b ∧ p ≠ 0 ∧ p⁻¹ = c := by
    intro a b c h
    rw [mul_comm a c, mul_comm b c] at h
    obtain ⟨hc, hb⟩ := edge c a b h
    exact ⟨c⁻¹, hb, inv_ne_zero hc, inv_inv c⟩
  simp only [mulLo, mulHi, min_le_iff, le_max_iff] at h1 h2
  have cases : ((a * c ≤ 1 ∧ 1 ≤ a * d) ∨ (a * d ≤ 1 ∧ 1 ≤ a * c)) ∨
      ((b * c ≤ 1 ∧ 1 ≤ b * d) ∨ (b * d ≤ 1 ∧ 1 ≤ b * c)) ∨
      ((a * c ≤ 1 ∧ 1 ≤ b * c) ∨ (b * c ≤ 1 ∧ 1 ≤ a * c)) ∨
      ((a * d ≤ 1 ∧ 1 ≤ b * d) ∨ (b * d ≤ 1 ∧ 1 ≤ a * d)) := by
    have := le_total (a * c) 1; have := le_total (a * d) 1
    have := le_total (b * c) 1; have := le_total (b * d) 1
    grind
  rcases cases with h | h | h | h
  · obtain ⟨ha, hb⟩ := edge a c d h
    exact ⟨a, bet_left a b, ha, hb⟩
  · obtain ⟨ha, hb⟩ := edge b c d h
    exact ⟨b, bet_right a b, ha, hb⟩
  · obtain ⟨p, hp, hp0, e⟩ := edge' a b c h
    exact ⟨p, hp, hp0, e ▸ bet_left c d⟩
  · obtain ⟨p, hp, hp0, e⟩ := edge' a b d h
    exact ⟨p, hp, hp0, e ▸ bet_right c d⟩

/-- Proposition 11.1: for `x ≠ 0̄`, an interval `J` is a `1/x`-interval exactly when `1 ∈ I · J`
for every `x`-interval `I`. -/
theorem Relation.inv_rel_iff {x : Relation F} (hx : x ≠ 0) {c d : F} :
    (x⁻¹).rel c d ↔ ∀ a b, x.rel a b → mulLo a b c d ≤ 1 ∧ 1 ≤ mulHi a b c d := by
  constructor
  · intro hJ a b hI
    have h1 : (x * x⁻¹).rel (mulLo a b c d) (mulHi a b c d) :=
      Relation.mul_rel (I := (a, b)) (J := (c, d)) hI hJ fun p q hp hq => bet_mul_hull hp hq
    rw [mul_inv_cancel₀ hx, Relation.one_def, Relation.ofPoint_rel, bet_iff_le] at h1
    have := mulLo_le_mulHi a b c d
    rcases h1 with h1 | h1
    · exact h1
    · exact ⟨by linarith [h1.1, h1.2], by linarith [h1.1, h1.2]⟩
  · intro h
    rw [Relation.inv_def]
    rintro K ⟨I, hI, hK⟩
    obtain ⟨p, hp, -, hpJ⟩ := exists_inv_mem_of_one_mem_hull (h _ _ (hI ())).1 (h _ _ (hI ())).2
    exact ⟨p⁻¹, hpJ, hK (fun _ => p) (fun _ => hp)⟩

/-! ## Reciprocals over a base -/

/-- A point of `D` strictly between two points of the field. -/
theorem IsBase.exists_between {D : Set F} [hD : IsBase D] {a b : F} (h : a < b) :
    ∃ s ∈ D, a < s ∧ s < b := by
  obtain ⟨s, hs, hsb⟩ := hD.dense a b h.ne
  rw [sbet_iff_lt] at hsb
  exact ⟨s, hs, by grind⟩

/-- For `x ≠ 0̄`, the intervals containing `1 / I` for an `x`-interval `I` with ends in `D`
include intervals of every positive length. -/
theorem exists_short_inv_base {D : Set F} [IsBase D] {x : Relation F} (hx : x ≠ 0) {ε : F}
    (hε : 0 < ε) : ∃ a ∈ D, ∃ b ∈ D, x.rel a b ∧ ∃ c : F,
      ∀ t, Bet a t b → t ≠ 0 ∧ |t⁻¹ - c| ≤ ε := by
  obtain ⟨m, hm, hz⟩ := exists_pos_of_ne_zero hx
  set δ := min (m / 4) (ε * m ^ 2 / 16) with hδdef
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδm : δ ≤ m / 4 := min_le_left _ _
  have hδ2 : 2 * (2 * δ) / (m / 2) ^ 2 ≤ ε := by
    have : δ ≤ ε * m ^ 2 / 16 := min_le_right _ _
    rw [div_le_iff₀ (by positivity)]; nlinarith
  obtain ⟨r, hr⟩ := exists_near x hδ
  rcases hz with hz | hz
  · have h1 : m ≤ r + δ := Relation.ofPoint_le_ofPoint.1 (le_trans hz hr.2)
    obtain ⟨a, ha, ha1, ha2⟩ := IsBase.exists_between (D := D)
      (show max (r - δ) m - δ < max (r - δ) m by linarith)
    obtain ⟨b, hb, hb1, hb2⟩ := IsBase.exists_between (D := D) (show r + δ < r + δ + δ by linarith)
    have hmax1 := le_max_left (r - δ) m
    have hmax2 := le_max_right (r - δ) m
    have hxa : Relation.ofPoint a ≤ x := by
      refine le_trans (Relation.ofPoint_le_ofPoint.2 ha2.le) ?_
      rcases max_cases (r - δ) m with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
      · exact hr.1
      · exact hz
    have hxb : x ≤ Relation.ofPoint b := le_trans hr.2 (Relation.ofPoint_le_ofPoint.2 hb1.le)
    have hab : a ≤ b := Relation.ofPoint_le_ofPoint.1 (le_trans hxa hxb)
    refine ⟨a, ha, b, hb, (Relation.rel_iff_le_of_le hab).2 ⟨hxa, hxb⟩, r⁻¹, fun t ht => ?_⟩
    rw [bet_iff_le] at ht
    have ht' : a ≤ t ∧ t ≤ b := by grind
    have htm : m / 2 ≤ t := by linarith
    refine ⟨by intro h0; rw [h0] at htm; linarith, le_trans (est_inv (by positivity) ?_ ?_ ?_) hδ2⟩
    · rw [abs_of_pos (by linarith)]; exact htm
    · rw [abs_of_pos (by linarith)]; linarith
    · rw [abs_le]; constructor <;> linarith
  · have h1 : r - δ ≤ -m := Relation.ofPoint_le_ofPoint.1 (le_trans hr.1 hz)
    obtain ⟨b, hb, hb1, hb2⟩ := IsBase.exists_between (D := D)
      (show min (r + δ) (-m) < min (r + δ) (-m) + δ by linarith)
    obtain ⟨a, ha, ha1, ha2⟩ := IsBase.exists_between (D := D) (show r - δ - δ < r - δ by linarith)
    have hmin1 := min_le_left (r + δ) (-m)
    have hmin2 := min_le_right (r + δ) (-m)
    have hxb : x ≤ Relation.ofPoint b := by
      refine le_trans ?_ (Relation.ofPoint_le_ofPoint.2 hb1.le)
      rcases min_cases (r + δ) (-m) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
      · exact hr.2
      · exact hz
    have hxa : Relation.ofPoint a ≤ x := le_trans (Relation.ofPoint_le_ofPoint.2 ha2.le) hr.1
    have hab : a ≤ b := Relation.ofPoint_le_ofPoint.1 (le_trans hxa hxb)
    refine ⟨a, ha, b, hb, (Relation.rel_iff_le_of_le hab).2 ⟨hxa, hxb⟩, r⁻¹, fun t ht => ?_⟩
    rw [bet_iff_le] at ht
    have ht' : a ≤ t ∧ t ≤ b := by grind
    have htm : t ≤ -(m / 2) := by linarith
    refine ⟨by intro h0; rw [h0] at htm; linarith, le_trans (est_inv (by positivity) ?_ ?_ ?_) hδ2⟩
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_le]; constructor <;> linarith

/-- Proposition 11.3, second statement: over a base `D`, an interval `J` is a `1/x`-interval
exactly when `1 ∈ I · J` for every `x`-interval `I` with ends in `D`.  (That `D` contains `1`
and is closed under multiplication is not needed for this; it keeps the products in `D`.) -/
theorem Relation.inv_rel_iff_base {D : Set F} [IsBase D] {x : Relation F} (hx : x ≠ 0)
    {c d : F} : (x⁻¹).rel c d ↔
      ∀ a ∈ D, ∀ b ∈ D, x.rel a b → mulLo a b c d ≤ 1 ∧ 1 ≤ mulHi a b c d := by
  constructor
  · intro h a _ b _ hab
    exact (Relation.inv_rel_iff hx).1 h a b hab
  · intro h
    -- the intervals containing `1 / I`, for `I` with ends in `D`
    set G : Set (F × F) := {K | ∃ a ∈ D, ∃ b ∈ D, x.rel a b ∧ ∀ t, Bet a t b → Bet K.1 t⁻¹ K.2}
      with hG
    have hsub : G ⊆ (x⁻¹).family := by
      rintro K ⟨a, _, b, _, hab, hK⟩
      exact Relation.inv_rel (I := (a, b)) hab hK
    have hfine : IsFineFamily G := by
      refine ⟨pairwiseMeet_of_subset hsub, fun ε hε => ?_⟩
      obtain ⟨a, ha, b, hb, hab, c, hc⟩ := exists_short_inv_base (D := D) hx
        (show 0 < ε / 3 by positivity)
      refine ⟨(c - ε / 3, c + ε / 3), ⟨a, ha, b, hb, hab, fun t ht => bet_of_abs_le (hc t ht).2⟩, ?_⟩
      show |c - ε / 3 - (c + ε / 3)| < ε
      rw [abs_lt]; constructor <;> linarith
    have hgen : x⁻¹ = generate G hfine.isBracketing := generate_unique _ hsub
    rw [hgen]
    rintro K ⟨a, ha, b, hb, hab, hK⟩
    obtain ⟨p, hp, -, hpJ⟩ :=
      exists_inv_mem_of_one_mem_hull (h a ha b hb hab).1 (h a ha b hb hab).2
    exact ⟨p⁻¹, hpJ, hK p hp⟩

end DedekindRelations
