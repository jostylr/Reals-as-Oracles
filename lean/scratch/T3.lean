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
  unfold OLt
  by_cases hau : a = u <;> by_cases hbu : b = u <;> by_cases h1 : SBet a u v <;> by_cases h2 : SBet b u v <;> by_cases hav : a = v <;> by_cases hbv : b = v <;>
  (try grind [SBet.symm, SBet.not_left, SBet.not_right, SBet.ne12, SBet.ne13, SBet.ne23])
end DedekindRelations
