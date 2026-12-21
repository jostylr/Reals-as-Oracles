import DedekindRelations.Betweenness
namespace DedekindRelations
open Classical
variable {Q : Type*} [LinearBetweenness Q]

def OLt (u v a b : Q) : Prop :=
  (SBet a u v ∧ SBet b u v ∧ SBet a b u) ∨ (SBet a u v ∧ ¬ SBet b u v) ∨
  (a = u ∧ b ≠ u ∧ ¬ SBet b u v) ∨
  (a ≠ u ∧ ¬ SBet a u v ∧ b ≠ u ∧ ¬ SBet b u v ∧ SBet u a b)

theorem OLt.total {u v a b : Q} (huv : u ≠ v) (hab : a ≠ b) : OLt u v a b ∨ OLt u v b a := by
  have := @four_bundle Q _ u v a b
  have := @sbet_trichotomy Q _ u a b
  have := @sbet_trichotomy Q _ u v a
  have := @sbet_trichotomy Q _ u v b
  grind +splitImp [OLt, SBet.symm, SBet.not_left, SBet.not_right, SBet.ne12, SBet.ne13, SBet.ne23]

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
  grind +splitImp [OLt, SBet.symm, SBet.not_left, SBet.not_right, SBet.ne12, SBet.ne13, SBet.ne23]
end DedekindRelations
