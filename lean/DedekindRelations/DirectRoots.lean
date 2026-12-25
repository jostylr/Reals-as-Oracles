import DedekindRelations.RelationField

/-!
# Roots by the five rules (Section 3)

Construct the positive root by testing the endpoints in the base field. A strict gap
between two powers can be probed by a power strictly inside it. This gives Inward,
and the same argument in the ordered field of relations proves the power identity.
No completeness theorem or identification with another field is needed.
-/

namespace DedekindRelations

open OrderedFieldBase

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  {n : ℕ} {q : F}

namespace DirectRoots

/-- Clipping before taking powers excludes the negative branch, even for even degrees. -/
def test (n : ℕ) (t : F) : F := max 0 t ^ n

private theorem mono (n : ℕ) : Monotone (test (F := F) n) :=
  fun _ _ hab => pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl hab) n

omit [IsStrictOrderedRing F] in
private theorem positive {a : F} (hn : n ≠ 0) (h : 0 < test n a) : 0 < a := by
  by_contra! ha
  simp [test, max_eq_left ha, zero_pow hn] at h

private theorem upper (hn : n ≠ 0) (q : F) : q ≤ max 1 q ^ n :=
  (le_max_right 1 q).trans (le_self_pow₀ (le_max_left _ _) hn)

private theorem map_bet {a b c : F} (n : ℕ) (h : Bet a c b) :
    Bet (test n a) (test n c) (test n b) := by
  rcases bet_iff_le.mp h with ⟨u, v⟩ | ⟨u, v⟩
  · exact bet_iff_le.mpr (.inl ⟨mono n u, mono n v⟩)
  · exact bet_iff_le.mpr (.inr ⟨mono n u, mono n v⟩)

variable [Archimedean F]

/-- Move the first endpoint strictly inward. Only its gap from the target matters,
so the other endpoint may itself be an exact root. -/
private theorem inward (hn : n ≠ 0) (hq : 0 < q) :
    Rel.Inward (fun a b => Bet (test n a) q (test n b)) := by
  intro a b ha hab
  have ne : test n a ≠ q := fun e => ha (bet_iff_le.mpr (.inl ⟨e.le, e.ge⟩))
  rcases bet_iff_le.mp hab with ⟨hl, hu⟩ | ⟨hl, hu⟩
  · obtain ⟨c, hc, h₁, h₂⟩ := exists_pow_btwn hn (hl.lt_of_ne ne) hq
    have he : test n c = c ^ n := by rw [test, max_eq_right hc.le]
    have hac : a < c := (mono n).reflect_lt (h₁.trans_eq he.symm)
    have hcb : c < b := (mono n).reflect_lt (he.trans_lt (h₂.trans_le hu))
    exact ⟨c, hac.ne', bet_iff_le.mpr (.inl ⟨hac.le, hcb.le⟩),
      bet_iff_le.mpr (.inl ⟨he.trans_le h₂.le, hu⟩)⟩
  · obtain ⟨c, hc, h₁, h₂⟩ := exists_pow_btwn hn (hu.lt_of_ne ne.symm) (hq.trans_le hu)
    have he : test n c = c ^ n := by rw [test, max_eq_right hc.le]
    have hbc : b < c := (mono n).reflect_lt ((hl.trans_lt h₁).trans_eq he.symm)
    have hca : c < a := (mono n).reflect_lt (he.trans_lt h₂)
    exact ⟨c, hca.ne, bet_iff_le.mpr (.inr ⟨hbc.le, hca.le⟩),
      bet_iff_le.mpr (.inr ⟨hl, h₁.le.trans he.ge⟩)⟩

/-- Symmetry and all five rules for the endpoint test. -/
theorem isBetRel (hn : n ≠ 0) (hq : 0 < q) :
    IsBetRel (fun a b => Bet (test n a) q (test n b)) where
  symm := fun _ _ h => h.symm
  existence := ⟨0, max 1 q, bet_iff_le.mpr (.inl
    ⟨by simpa [test, zero_pow hn] using hq.le, by
      rw [test, max_eq_right (zero_le_one.trans (le_max_left 1 q))]
      exact upper hn q⟩)⟩
  separation := by
    intro a b c hab hcut
    have h := map_bet n hcut.bet
    simp only [ExactlyOne, bet_iff_le] at hab h ⊢
    grind
  consistency := by
    intro a b c d h hab
    obtain ⟨_, hca, hcb, _⟩ := betChain_four.mp h
    exact interval_subset_interval (map_bet n hca) (map_bet n hcb) hab
  singular := by
    intro a b ha hb
    have eq : ∀ {t}, Bet (test n t) q (test n t) → test n t = q := by
      intro t h
      rcases bet_iff_le.mp h with h | h <;> exact le_antisymm h.1 h.2
    have ea := eq ha
    have eb := eq hb
    have e := (pow_left_inj₀ (le_max_left 0 a) (le_max_left 0 b) hn).mp (ea.trans eb.symm)
    rwa [max_eq_right (positive hn (hq.trans_eq ea.symm)).le,
      max_eq_right (positive hn (hq.trans_eq eb.symm)).le] at e
  inward := inward hn hq

end DirectRoots

open DirectRoots

variable [Archimedean F]

/-- The nonnegative root. For zero use the point relation, since the clipped
test for zero would accept every negative singleton. -/
noncomputable def directNthRoot (hn : n ≠ 0) (hq : 0 ≤ q) : Relation F :=
  if h : q = 0 then Relation.ofPoint 0 else ⟨_, DirectRoots.isBetRel hn (hq.lt_of_ne (Ne.symm h))⟩

theorem directNthRoot_rel (hn : n ≠ 0) (hq : 0 < q) {a b : F} :
    (directNthRoot hn hq.le).rel a b ↔ Bet (max 0 a ^ n) q (max 0 b ^ n) := by
  rw [directNthRoot, dite_eq_right hq.ne']
  rfl

@[simp] theorem directNthRoot_zero (hn : n ≠ 0) :
    directNthRoot hn (le_refl (0 : F)) = 0 := by
  simp [directNthRoot, Relation.zero_def]

private theorem root_bounds (hn : n ≠ 0) (hq : 0 < q) {a b : F}
    (ha : 0 ≤ a) (hl : a ^ n ≤ q) (hu : q ≤ b ^ n) (hb : 0 ≤ b) :
    Relation.ofPoint a ≤ directNthRoot hn hq.le ∧ directNthRoot hn hq.le ≤ Relation.ofPoint b := by
  have hab := le_of_pow_le_pow_left₀ hn hb (hl.trans hu)
  rw [← Relation.rel_iff_le_of_le hab, directNthRoot_rel hn hq,
    max_eq_right ha, max_eq_right hb]
  exact bet_iff_le.mpr (.inl ⟨hl, hu⟩)

theorem directNthRoot_nonneg (hn : n ≠ 0) (hq : 0 ≤ q) : 0 ≤ directNthRoot hn hq := by
  rcases hq.eq_or_lt with rfl | h
  · exact (directNthRoot_zero hn).ge
  have hb : 0 ≤ max 1 q := le_trans zero_le_one (le_max_left _ _)
  exact (root_bounds hn h le_rfl (by rw [zero_pow hn]; exact h.le) (upper hn q) hb).1

/-- A power of an embedded base point fits inside any positive gap.
The Archimedean estimate here is purely algebraic, also for the relation field. -/
private theorem power_gap (hn : n ≠ 0) {x y : Relation F} (h : x < y) (hy : 0 < y) :
    ∃ r : F, 0 < r ∧ x < Relation.ofPoint r ^ n ∧ Relation.ofPoint r ^ n < y := by
  obtain ⟨r, hr, hl, hu⟩ := exists_rat_pow_btwn hn h hy
  rw [← map_ratCast (Relation.ofPointHom (F := F)) r] at hl hu
  exact ⟨r, Rat.cast_pos.mpr hr, hl, hu⟩

/-- A strict gap on either side of the claimed identity would contain an embedded
power. Testing its base as an endpoint puts the root on the opposite side. -/
theorem directNthRoot_pow (hn : n ≠ 0) (hq : 0 ≤ q) :
    directNthRoot hn hq ^ n = Relation.ofPoint q := by
  rcases hq.eq_or_lt with rfl | h
  · rw [directNthRoot_zero, zero_pow hn, Relation.zero_def]
  have hq' : (0 : Relation F) < Relation.ofPoint q := Relation.ofPoint_lt_ofPoint.mpr h
  have map (r : F) : Relation.ofPoint (r ^ n) = Relation.ofPoint r ^ n :=
    map_pow Relation.ofPointHom r n
  apply le_antisymm <;> apply le_of_not_gt <;> intro gap
  · obtain ⟨r, hr, hl, hu⟩ := power_gap hn gap (hq'.trans gap)
    rw [← map] at hl
    have hqr := Relation.ofPoint_lt_ofPoint.mp hl
    have bound := root_bounds hn h (le_refl 0) (by rw [zero_pow hn]; exact h.le) hqr.le hr.le
    exact hu.not_ge (pow_le_pow_left₀ (directNthRoot_nonneg hn h.le) bound.2 n)
  · obtain ⟨r, hr, hl, hu⟩ := power_gap hn gap hq'
    rw [← map] at hu
    have hrq := Relation.ofPoint_lt_ofPoint.mp hu
    have hb : 0 ≤ max 1 q := le_trans zero_le_one (le_max_left _ _)
    have bound := root_bounds hn h hr.le hrq.le (upper hn q) hb
    exact hl.not_ge (pow_le_pow_left₀ (Relation.ofPoint_le_ofPoint.mpr hr.le) bound.1 n)

/-- Uniqueness among nonnegative relations, including exact base-field roots. -/
theorem directNthRoot_unique (hn : n ≠ 0) (hq : 0 ≤ q) {x : Relation F}
    (hx : 0 ≤ x) (he : x ^ n = Relation.ofPoint q) : x = directNthRoot hn hq :=
  (pow_left_inj₀ hx (directNthRoot_nonneg hn hq) hn).mp (he.trans (directNthRoot_pow hn hq).symm)

/-- A perfect power recovers the embedded point, even on the boundary at zero. -/
theorem directNthRoot_of_pow (hn : n ≠ 0) {r : F} (hr : 0 ≤ r) :
    directNthRoot hn (pow_nonneg hr n) = Relation.ofPoint r :=
  (directNthRoot_unique hn _ (Relation.ofPoint_le_ofPoint.mpr hr)
    (map_pow Relation.ofPointHom r n).symm).symm

end DedekindRelations
