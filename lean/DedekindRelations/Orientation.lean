import DedekindRelations.Betweenness

/-!
# Orientation: a linear betweenness space is the betweenness of a linear order

This file constructs, from two distinct points `u` and `v`, a linear order with `u < v`
whose betweenness is the given one.  It is the technical heart of the formalization: later
files state everything with betweenness alone, as the paper does, but most proofs pick an
orientation and let `grind` do the order reasoning.

The paper's own definition of the order (through strict chains of four points, Section 8) is
formalized in `Order.lean` and shown to agree with this one.
-/

namespace DedekindRelations

open Classical

variable {Q : Type*} [LinearBetweenness Q]

/-- The order with `u` before `v`, written out with sides of `u`. Auxiliary. -/
def OLt (u v a b : Q) : Prop :=
  (SBet a u v ∧ SBet b u v ∧ SBet a b u) ∨ (SBet a u v ∧ ¬ SBet b u v) ∨
  (a = u ∧ b ≠ u ∧ ¬ SBet b u v) ∨
  (a ≠ u ∧ ¬ SBet a u v ∧ b ≠ u ∧ ¬ SBet b u v ∧ SBet u a b)

theorem OLt.irrefl {u v : Q} (a : Q) : ¬ OLt u v a a := by
  grind [OLt, SBet.ne12, SBet.ne13, SBet.ne23]

theorem OLt.trans {u v a b c : Q} (h1 : OLt u v a b) (h2 : OLt u v b c) :
    OLt u v a c := by
  have := @four_bundle Q _ u v a b
  have := @four_bundle Q _ u v a c
  have := @four_bundle Q _ u v b c
  have := @four_bundle Q _ u a b c
  grind +splitImp [OLt, SBet.symm, SBet.not_left, SBet.not_right, SBet.ne12, SBet.ne13,
    SBet.ne23]

theorem OLt.total {u v a b : Q} (huv : u ≠ v) (hab : a ≠ b) : OLt u v a b ∨ OLt u v b a := by
  have := @four_bundle Q _ u v a b
  have := @sbet_trichotomy Q _ u a b
  have := @sbet_trichotomy Q _ u v a
  have := @sbet_trichotomy Q _ u v b
  grind +splitImp [OLt, SBet.symm, SBet.not_left, SBet.not_right, SBet.ne12, SBet.ne13,
    SBet.ne23]

theorem OLt.sbet {u v a b c : Q} (huv : u ≠ v) (h1 : OLt u v a b) (h2 : OLt u v b c) :
    SBet a b c := by
  have := @four_bundle Q _ u v a b
  have := @four_bundle Q _ u v a c
  have := @four_bundle Q _ u v b c
  have := @four_bundle Q _ u a b c
  have := @sbet_trichotomy Q _ u a b
  have := @sbet_trichotomy Q _ u a c
  have := @sbet_trichotomy Q _ u b c
  have := @sbet_trichotomy Q _ a b c
  grind +splitImp [OLt, SBet.symm, SBet.not_left, SBet.not_right, SBet.ne12, SBet.ne13,
    SBet.ne23]

theorem OLt.base {u v : Q} (huv : u ≠ v) : OLt u v u v := by
  grind [OLt, SBet.ne12, SBet.ne13, SBet.ne23]

/-- The linear order determined by `u` before `v`. -/
@[reducible] noncomputable def orientation (u v : Q) (huv : u ≠ v) : LinearOrder Q :=
  haveI : IsStrictTotalOrder Q (OLt u v) :=
    { trichotomous := fun a b h1 h2 => by
        by_contra h
        rcases OLt.total huv h with h | h
        · exact h1 h
        · exact h2 h
      irrefl := OLt.irrefl
      trans := fun _ _ _ => OLt.trans }
  linearOrderOfSTO (OLt u v)


/-- Orientation with given marked points: there is a linear order with `u < v` whose
strict and inclusive betweenness are the given ones. -/
theorem exists_orientation_of_ne {u v : Q} (huv : u ≠ v) :
    ∃ _ : LinearOrder Q, u < v ∧
      (∀ a b c : Q, SBet a b c ↔ (a < b ∧ b < c) ∨ (c < b ∧ b < a)) ∧
      (∀ a b c : Q, Bet a b c ↔ (a ≤ b ∧ b ≤ c) ∨ (c ≤ b ∧ b ≤ a)) := by
  let _ := orientation u v huv
  have hs : ∀ a b c : Q, a < b → b < c → SBet a b c := fun a b c h1 h2 => OLt.sbet huv h1 h2
  have hS : ∀ a b c : Q, SBet a b c ↔ (a < b ∧ b < c) ∨ (c < b ∧ b < a) := by
    intro a b c
    constructor
    · intro h
      have hab := h.ne12
      have hac := h.ne13
      have hbc := h.ne23
      have n1 := h.not_left
      have n2 := h.not_right
      have n3 := h.symm.not_left
      have n4 := h.symm.not_right
      rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne hac with h2 | h2 <;>
        rcases lt_or_gt_of_ne hbc with h3 | h3 <;>
        grind [SBet.symm]
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact hs _ _ _ h1 h2
      · exact (hs _ _ _ h1 h2).symm
  refine ⟨inferInstance, OLt.base huv, hS, ?_⟩
  intro a b c
  unfold Bet
  rw [hS]
  grind

variable (Q) in
/-- Orientation: every linear betweenness space is the betweenness of some linear order. -/
theorem exists_orientation :
    ∃ _ : LinearOrder Q,
      (∀ a b c : Q, SBet a b c ↔ (a < b ∧ b < c) ∨ (c < b ∧ b < a)) ∧
      (∀ a b c : Q, Bet a b c ↔ (a ≤ b ∧ b ≤ c) ∨ (c ≤ b ∧ b ≤ a)) := by
  obtain ⟨u, v, huv⟩ := LinearBetweenness.exists_pair (Q := Q)
  obtain ⟨L, -, h⟩ := exists_orientation_of_ne huv
  exact ⟨L, h⟩

/-- A linear order on a betweenness space is an *orientation* when its betweenness is the
given one.  Used as a proof device. -/
class Oriented (Q : Type*) [LinearBetweenness Q] [LinearOrder Q] : Prop where
  sbet_iff : ∀ a b c : Q, SBet a b c ↔ (a < b ∧ b < c) ∨ (c < b ∧ b < a)
  bet_iff : ∀ a b c : Q, Bet a b c ↔ (a ≤ b ∧ b ≤ c) ∨ (c ≤ b ∧ b ≤ a)

theorem Oriented.of_bet [LinearOrder Q]
    (h : ∀ a b c : Q, Bet a b c ↔ (a ≤ b ∧ b ≤ c) ∨ (c ≤ b ∧ b ≤ a)) : Oriented Q :=
  ⟨fun a b c => by rw [sbet_iff_bet, h]; grind, h⟩

variable (Q) in
theorem exists_oriented : ∃ _ : LinearOrder Q, Oriented Q := by
  obtain ⟨L, h1, h2⟩ := exists_orientation Q
  exact ⟨L, ⟨h1, h2⟩⟩

theorem exists_oriented_of_ne {u v : Q} (huv : u ≠ v) :
    ∃ _ : LinearOrder Q, Oriented Q ∧ u < v := by
  obtain ⟨L, h0, h1, h2⟩ := exists_orientation_of_ne huv
  exact ⟨L, ⟨h1, h2⟩, h0⟩

/-- An orientation can be chosen with `a ≤ b` for any given `a` and `b`. -/
theorem exists_oriented_le (a b : Q) : ∃ _ : LinearOrder Q, Oriented Q ∧ a ≤ b := by
  by_cases h : a = b
  · obtain ⟨L, hL⟩ := exists_oriented Q
    exact ⟨L, hL, h.le⟩
  · obtain ⟨L, hL, hlt⟩ := exists_oriented_of_ne h
    exact ⟨L, hL, hlt.le⟩

theorem sbet_iff_lt [LinearOrder Q] [Oriented Q] {a b c : Q} :
    SBet a b c ↔ (a < b ∧ b < c) ∨ (c < b ∧ b < a) := Oriented.sbet_iff a b c

theorem bet_iff_le [LinearOrder Q] [Oriented Q] {a b c : Q} :
    Bet a b c ↔ (a ≤ b ∧ b ≤ c) ∨ (c ≤ b ∧ b ≤ a) := Oriented.bet_iff a b c

/-! ## Building betweenness spaces from orders -/

section ofRep

variable {R : Type*} (B : R → R → R → Prop)
  (hrep : ∃ _ : LinearOrder R, ∀ a b c, B a b c ↔ (a ≤ b ∧ b ≤ c) ∨ (c ≤ b ∧ b ≤ a))

/-- The middle of three points for a ternary relation `B`. -/
noncomputable def midOf (a b c : R) : R := if B b a c then a else if B a b c then b else c

include hrep in
theorem midOf_spec {a b c : R} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (midOf B a b c = a ↔ B b a c) ∧ (midOf B a b c = b ↔ B a b c) ∧
    (midOf B a b c = c ↔ B a c b) := by
  obtain ⟨_, h⟩ := hrep
  unfold midOf
  simp only [h]
  split_ifs <;> grind

/-- A ternary relation that is the inclusive betweenness of some linear order, on a type with
two distinct elements, gives a linear betweenness space. -/
@[reducible] noncomputable def LinearBetweenness.ofRep (hpair : ∃ a b : R, a ≠ b) : LinearBetweenness R where
  mid := midOf B
  exists_pair := hpair
  mid_mem := by
    intro a b c _ _ _
    unfold midOf
    split_ifs <;> simp
  mid_swap_left := by
    intro a b c hab hac hbc
    have h1 := midOf_spec B hrep hab hac hbc
    have h2 := midOf_spec B hrep hab.symm hbc hac
    obtain ⟨_, h⟩ := hrep
    simp only [h] at h1 h2
    have : midOf B a b c = a ∨ midOf B a b c = b ∨ midOf B a b c = c := by
      unfold midOf; split_ifs <;> simp
    grind
  mid_swap_right := by
    intro a b c hab hac hbc
    have h1 := midOf_spec B hrep hab hac hbc
    have h2 := midOf_spec B hrep hac hab hbc.symm
    obtain ⟨_, h⟩ := hrep
    simp only [h] at h1 h2
    have : midOf B a b c = a ∨ midOf B a b c = b ∨ midOf B a b c = c := by
      unfold midOf; split_ifs <;> simp
    grind
  four_point := by
    intro a b c d hab hac had hbc hbd hcd
    have h1 := midOf_spec B hrep hbc hbd hcd
    have h2 := midOf_spec B hrep hac had hcd
    have h3 := midOf_spec B hrep hab had hbd
    have h4 := midOf_spec B hrep hab hac hbc
    have m1 : midOf B b c d = b ∨ midOf B b c d = c ∨ midOf B b c d = d := by
      unfold midOf; split_ifs <;> simp
    have m2 : midOf B a c d = a ∨ midOf B a c d = c ∨ midOf B a c d = d := by
      unfold midOf; split_ifs <;> simp
    have m3 : midOf B a b d = a ∨ midOf B a b d = b ∨ midOf B a b d = d := by
      unfold midOf; split_ifs <;> simp
    have m4 : midOf B a b c = a ∨ midOf B a b c = b ∨ midOf B a b c = c := by
      unfold midOf; split_ifs <;> simp
    obtain ⟨_, h⟩ := hrep
    simp only [h] at h1 h2 h3 h4
    have key : (midOf B b c d = midOf B a c d ∧ midOf B a b d = midOf B a b c ∧
          midOf B b c d ≠ midOf B a b d) ∨
        (midOf B b c d = midOf B a b d ∧ midOf B a c d = midOf B a b c ∧
          midOf B b c d ≠ midOf B a c d) ∨
        (midOf B b c d = midOf B a b c ∧ midOf B a c d = midOf B a b d ∧
          midOf B b c d ≠ midOf B a c d) := by
      rcases lt_or_gt_of_ne hab with o1 | o1 <;> rcases lt_or_gt_of_ne hac with o2 | o2 <;>
        rcases lt_or_gt_of_ne had with o3 | o3 <;> rcases lt_or_gt_of_ne hbc with o4 | o4 <;>
        rcases lt_or_gt_of_ne hbd with o5 | o5 <;> rcases lt_or_gt_of_ne hcd with o6 | o6 <;>
        grind
    generalize midOf B b c d = A at *
    generalize midOf B a c d = B' at *
    generalize midOf B a b d = C at *
    generalize midOf B a b c = D at *
    rcases key with ⟨rfl, rfl, hne⟩ | ⟨rfl, rfl, hne⟩ | ⟨rfl, rfl, hne⟩
    · exact ⟨A, C, hne, List.Perm.refl _⟩
    · exact ⟨A, B', hne, by
        exact List.Perm.cons _ (List.Perm.swap _ _ _)⟩
    · exact ⟨A, B', hne, by
        exact List.Perm.cons _ (List.perm_append_comm (l₁ := [B', B']) (l₂ := [A]))⟩

include hrep in
/-- In the space built by `ofRep`, betweenness is the relation it was built from. -/
theorem LinearBetweenness.ofRep_bet (hpair : ∃ a b : R, a ≠ b) (a b c : R) :
    @Bet R (LinearBetweenness.ofRep B hrep hpair) a b c ↔ B a b c := by
  let _ := LinearBetweenness.ofRep B hrep hpair
  have hm : ∀ a b c : R, LinearBetweenness.mid a b c = midOf B a b c := fun _ _ _ => rfl
  unfold Bet SBet
  rw [hm]
  by_cases hab : a = b
  · subst hab
    obtain ⟨_, h⟩ := hrep
    simp [h, le_total]
  by_cases hbc : b = c
  · subst hbc
    obtain ⟨_, h⟩ := hrep
    simp [h, le_total]
  by_cases hac : a = c
  · subst hac
    obtain ⟨_, h⟩ := hrep
    simp only [h]
    grind
  have := midOf_spec B hrep hab hac hbc
  grind

end ofRep

/-- The betweenness of a linear order: `b` is between `a` and `c` when `a ≤ b ≤ c` or
`c ≤ b ≤ a`. Not an instance, so that spaces carrying both structures stay unambiguous. -/
@[reducible] noncomputable def LinearBetweenness.ofLinearOrder (R : Type*) [LinearOrder R]
    [Nontrivial R] : LinearBetweenness R :=
  LinearBetweenness.ofRep (fun a b c : R => (a ≤ b ∧ b ≤ c) ∨ (c ≤ b ∧ b ≤ a))
    ⟨inferInstance, fun _ _ _ => Iff.rfl⟩ (exists_pair_ne R)

theorem LinearBetweenness.ofLinearOrder_bet {R : Type*} [LinearOrder R] [Nontrivial R]
    (a b c : R) :
    @Bet R (LinearBetweenness.ofLinearOrder R) a b c ↔ (a ≤ b ∧ b ≤ c) ∨ (c ≤ b ∧ b ≤ a) :=
  LinearBetweenness.ofRep_bet _ _ _ a b c

theorem LinearBetweenness.ofLinearOrder_sbet {R : Type*} [LinearOrder R] [Nontrivial R]
    (a b c : R) :
    @SBet R (LinearBetweenness.ofLinearOrder R) a b c ↔ (a < b ∧ b < c) ∨ (c < b ∧ b < a) := by
  let _ := LinearBetweenness.ofLinearOrder R
  rw [sbet_iff_bet, LinearBetweenness.ofLinearOrder_bet]
  grind

end DedekindRelations
