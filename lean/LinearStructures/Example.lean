import LinearStructures.Completion

/-!
# The basic example (Example 2.1 of `linear_structures.tex`)

A linear order with the convex subsets that have at least two points is a line system, and it is
dense when the order is.  So the definitions are not vacuous and the theorem on completion along
lines applies to it.
-/

namespace LinearStructures

open Set

variable {Q : Type*} [LinearOrder Q]

/-- The convex subsets with at least two points. -/
def convexLines (Q : Type*) [LinearOrder Q] : Set (Set Q) := {m | m.Nontrivial ∧ m.OrdConnected}

/-- Example 2.1: a line with its convex subsets is a line system. -/
theorem isLineSystem_convexLines : IsLineSystem (convexLines Q) where
  two := fun _ hl => hl.1
  seg := fun _ hl => ⟨(· ≤ ·), ⟨fun _ _ => le_rfl, fun _ _ _ _ _ _ => le_trans,
      fun _ _ _ _ => le_antisymm, fun a _ b _ => le_total a b⟩, fun _ hml hm2 =>
    ⟨fun hm _ ha _ hb _ _ hac hcb => hm.2.out ha hb ⟨hac, hcb⟩,
      fun h => ⟨hm2, ⟨fun a ha b hb c hc =>
        h a ha b hb c (hl.2.out (hml ha) (hml hb) hc) hc.1 hc.2⟩⟩⟩⟩

theorem ordLine_convexLines {l : Set Q} (hl : l ∈ convexLines Q) : OrdLine (convexLines Q) l :=
  fun _ hml hm2 =>
    ⟨fun hm _ ha _ hb _ _ hac hcb => hm.2.out ha hb ⟨hac, hcb⟩,
      fun h => ⟨hm2, ⟨fun a ha b hb c hc =>
        h a ha b hb c (hl.2.out (hml ha) (hml hb) hc) hc.1 hc.2⟩⟩⟩

/-- A dense order gives a dense line system. -/
theorem isDense_convexLines [DenselyOrdered Q] : IsDense (convexLines Q) := by
  intro l hl a ha b hb hab
  have key : ∀ a ∈ l, ∀ b ∈ l, a < b → ∃ c ∈ between (convexLines Q) l a b, c ≠ a ∧ c ≠ b := by
    intro a ha b hb hlt
    obtain ⟨c, hac, hcb⟩ := exists_between hlt
    rw [(ordLine_convexLines hl).between_eq ha hb hlt]
    exact ⟨c, ⟨⟨hac.le, hcb.le⟩, hl.2.out ha hb ⟨hac.le, hcb.le⟩⟩, hac.ne', hcb.ne⟩
  rcases lt_or_gt_of_ne hab with h | h
  · exact key a ha b hb h
  · rw [between_comm]
    obtain ⟨c, h1, h2, h3⟩ := key b hb a ha h
    exact ⟨c, h1, h3, h2⟩

end LinearStructures
