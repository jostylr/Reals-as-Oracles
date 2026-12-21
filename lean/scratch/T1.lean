import Mathlib

example {Q : Type*} [LinearOrder Q] (B : Q → Q → Q → Prop)
    (hB : ∀ a b c, B a b c ↔ (a ≤ b ∧ b ≤ c) ∨ (c ≤ b ∧ b ≤ a))
    (a b c d m : Q) (h1 : B c a d) (h2 : B c b d) (h3 : B a m b) : B c m d := by
  simp only [hB] at *
  grind

example {Q : Type*} [LinearOrder Q] (B : Q → Q → Q → Prop)
    (hB : ∀ a b c, B a b c ↔ (a ≤ b ∧ b ≤ c) ∨ (c ≤ b ∧ b ≤ a))
    (a b c d m : Q) (h1 : B c a d) (h2 : B c b d) (h3 : B a m b) : B c m d := by
  grind
