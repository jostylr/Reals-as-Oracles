import Mathlib

/-!
# Linear betweenness spaces (Section 2 of the paper)

A linear betweenness space is a set with at least two elements and a *middle*
assignment on its three-element subsets, subject to the Four-point condition.

Encoding.  A function on three-element subsets is encoded as a function
`mid : Q → Q → Q → Q` that is only constrained on triples of distinct points,
where it is required to be invariant under permuting its arguments and to take
one of its arguments as value.  Four-point says that the list of the four
middles of a four-element set is a rearrangement of `[p, p, q, q]` for some
`p ≠ q`.
-/

namespace DedekindRelations

open Classical

/-- A linear betweenness space: a middle assignment satisfying Four-point. -/
class LinearBetweenness (Q : Type*) where
  /-- The middle of a three-element set, given by its three elements. -/
  mid : Q → Q → Q → Q
  /-- At least two elements. -/
  exists_pair : ∃ a b : Q, a ≠ b
  mid_mem : ∀ {a b c : Q}, a ≠ b → a ≠ c → b ≠ c →
    mid a b c = a ∨ mid a b c = b ∨ mid a b c = c
  mid_swap_left : ∀ {a b c : Q}, a ≠ b → a ≠ c → b ≠ c → mid b a c = mid a b c
  mid_swap_right : ∀ {a b c : Q}, a ≠ b → a ≠ c → b ≠ c → mid a c b = mid a b c
  /-- Four-point: the middles of the four triples of a four-element set are two
  elements, each occurring twice. -/
  four_point : ∀ {a b c d : Q}, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    ∃ p q, p ≠ q ∧ List.Perm [mid b c d, mid a c d, mid a b d, mid a b c] [p, p, q, q]

open LinearBetweenness (mid)

variable {Q : Type*} [LinearBetweenness Q]

/-- `SBet a b c`: `b` is strictly between `a` and `c`. -/
def SBet (a b c : Q) : Prop := a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ mid a b c = b

/-- `Bet a b c`: `b` is between `a` and `c` (inclusive). -/
def Bet (a b c : Q) : Prop := b = a ∨ b = c ∨ SBet a b c

theorem mid_perm {a b c : Q} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    mid b a c = mid a b c ∧ mid a c b = mid a b c ∧ mid b c a = mid a b c ∧
    mid c a b = mid a b c ∧ mid c b a = mid a b c := by
  have h1 := LinearBetweenness.mid_swap_left hab hac hbc
  have h2 := LinearBetweenness.mid_swap_right hab hac hbc
  have h3 := LinearBetweenness.mid_swap_right hab.symm hbc hac
  have h4 := LinearBetweenness.mid_swap_left hac hab hbc.symm
  have h5 := LinearBetweenness.mid_swap_right hac.symm hbc.symm hab
  grind

theorem four_point_pairing {a b c d : Q} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (mid b c d = mid a c d ∧ mid a b d = mid a b c ∧ mid b c d ≠ mid a b d) ∨
    (mid b c d = mid a b d ∧ mid a c d = mid a b c ∧ mid b c d ≠ mid a c d) ∨
    (mid b c d = mid a b c ∧ mid a c d = mid a b d ∧ mid b c d ≠ mid a c d) := by
  obtain ⟨p, q, hpq, hperm⟩ := LinearBetweenness.four_point hab hac had hbc hbd hcd
  generalize mid b c d = A at *
  generalize mid a c d = B at *
  generalize mid a b d = C at *
  generalize mid a b c = D at *
  have hp := hperm.count_eq p
  have hq := hperm.count_eq q
  have hA : A ∈ [p, p, q, q] := hperm.subset (by simp)
  have hB : B ∈ [p, p, q, q] := hperm.subset (by simp)
  have hC : C ∈ [p, p, q, q] := hperm.subset (by simp)
  have hD : D ∈ [p, p, q, q] := hperm.subset (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left, or_self] at hA hB hC hD
  simp only [List.count_cons, List.count_nil, beq_iff_eq] at hp hq
  rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;> rcases hC with rfl | rfl <;>
    rcases hD with rfl | rfl <;> simp_all <;> exact fun h => hpq h.symm

/-! ## Reflexive, Symmetric, Trichotomy -/

theorem SBet.symm {a b c : Q} (h : SBet a b c) : SBet c b a := by
  obtain ⟨hab, hac, hbc, hm⟩ := h
  have := mid_perm hab hac hbc
  exact ⟨hbc.symm, hac.symm, hab.symm, by grind⟩

theorem sbet_comm {a b c : Q} : SBet a b c ↔ SBet c b a := ⟨SBet.symm, SBet.symm⟩

theorem SBet.ne12 {a b c : Q} (h : SBet a b c) : a ≠ b := h.1
theorem SBet.ne13 {a b c : Q} (h : SBet a b c) : a ≠ c := h.2.1
theorem SBet.ne23 {a b c : Q} (h : SBet a b c) : b ≠ c := h.2.2.1

theorem SBet.bet {a b c : Q} (h : SBet a b c) : Bet a b c := Or.inr (Or.inr h)

/-- Symmetric. -/
theorem Bet.symm {a b c : Q} (h : Bet a b c) : Bet c b a := by
  rcases h with h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr h.symm)

theorem bet_comm {a b c : Q} : Bet a b c ↔ Bet c b a := ⟨Bet.symm, Bet.symm⟩

/-- Reflexive, first half. -/
theorem bet_left (a b : Q) : Bet a a b := Or.inl rfl

theorem bet_right (a b : Q) : Bet a b b := Or.inr (Or.inl rfl)

/-- Reflexive, second half: `a ∣ b ∣ a` forces `b = a`. -/
theorem Bet.eq_of_same {a b : Q} (h : Bet a b a) : b = a := by
  rcases h with h | h | h
  · exact h
  · exact h
  · exact absurd rfl h.ne13

theorem bet_self_iff {a b : Q} : Bet a b a ↔ b = a := ⟨Bet.eq_of_same, fun h => Or.inl h⟩

/-- Trichotomy, existence: one of three distinct points is strictly between the others. -/
theorem sbet_trichotomy {a b c : Q} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    SBet a b c ∨ SBet b a c ∨ SBet a c b := by
  have := mid_perm hab hac hbc
  have := LinearBetweenness.mid_mem hab hac hbc
  unfold SBet
  grind

/-- Trichotomy, uniqueness. -/
theorem SBet.not_left {a b c : Q} (h : SBet a b c) : ¬ SBet b a c := by
  obtain ⟨hab, hac, hbc, hm⟩ := h
  have := mid_perm hab hac hbc
  unfold SBet
  grind

theorem SBet.not_right {a b c : Q} (h : SBet a b c) : ¬ SBet a c b := by
  obtain ⟨hab, hac, hbc, hm⟩ := h
  have := mid_perm hab hac hbc
  unfold SBet
  grind

theorem sbet_iff_bet {a b c : Q} : SBet a b c ↔ Bet a b c ∧ a ≠ b ∧ b ≠ c := by
  constructor
  · intro h; exact ⟨h.bet, h.ne12, h.ne23⟩
  · rintro ⟨h | h | h, h1, h2⟩
    · exact absurd h.symm h1
    · exact absurd h h2
    · exact h

/-- Trichotomy as stated in the paper: for distinct points exactly one of the three holds. -/
theorem bet_trichotomy {a b c : Q} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (Bet a b c ∧ ¬ Bet a c b ∧ ¬ Bet b a c) ∨ (¬ Bet a b c ∧ Bet a c b ∧ ¬ Bet b a c) ∨
    (¬ Bet a b c ∧ ¬ Bet a c b ∧ Bet b a c) := by
  have e1 : Bet a b c ↔ SBet a b c := by rw [sbet_iff_bet]; grind
  have e2 : Bet a c b ↔ SBet a c b := by rw [sbet_iff_bet]; grind
  have e3 : Bet b a c ↔ SBet b a c := by rw [sbet_iff_bet]; grind
  rw [e1, e2, e3]
  have h1 : SBet a b c → ¬ SBet b a c := SBet.not_left
  have h2 : SBet a b c → ¬ SBet a c b := SBet.not_right
  have h3 : SBet a c b → ¬ SBet b a c := fun h h' => h'.not_right h.symm
  rcases sbet_trichotomy hab hac hbc with h | h | h <;> tauto

/-! ## Four-point consequences -/

/-- All the information about four distinct points: they are arranged in one of the twelve
ways that four points can lie on a line (up to reversal). -/
theorem four_bundle {a b c d : Q} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ((SBet a b c ∧ SBet a b d ∧ SBet a c d ∧ SBet b c d) ∨
     (SBet a b d ∧ SBet a b c ∧ SBet a d c ∧ SBet b d c) ∨
     (SBet a c b ∧ SBet a c d ∧ SBet a b d ∧ SBet c b d) ∨
     (SBet a c d ∧ SBet a c b ∧ SBet a d b ∧ SBet c d b) ∨
     (SBet a d b ∧ SBet a d c ∧ SBet a b c ∧ SBet d b c) ∨
     (SBet a d c ∧ SBet a d b ∧ SBet a c b ∧ SBet d c b) ∨
     (SBet b a c ∧ SBet b a d ∧ SBet b c d ∧ SBet a c d) ∨
     (SBet b a d ∧ SBet b a c ∧ SBet b d c ∧ SBet a d c) ∨
     (SBet c a b ∧ SBet c a d ∧ SBet c b d ∧ SBet a b d) ∨
     (SBet c a d ∧ SBet c a b ∧ SBet c d b ∧ SBet a d b) ∨
     (SBet d a b ∧ SBet d a c ∧ SBet d b c ∧ SBet a b c) ∨
     (SBet d a c ∧ SBet d a b ∧ SBet d c b ∧ SBet a c b)) := by
  obtain ⟨p11, p12, -, p14, -⟩ := mid_perm hab hac hbc
  obtain ⟨p21, p22, -, p24, -⟩ := mid_perm hab had hbd
  obtain ⟨p31, p32, -, p34, -⟩ := mid_perm hac had hcd
  obtain ⟨p41, p42, p43, p44, p45⟩ := mid_perm hbc hbd hcd
  have m1 := LinearBetweenness.mid_mem hab hac hbc
  have m2 := LinearBetweenness.mid_mem hab had hbd
  have m3 := LinearBetweenness.mid_mem hac had hcd
  have m4 := LinearBetweenness.mid_mem hbc hbd hcd
  have key := four_point_pairing hab hac had hbc hbd hcd
  have hba := hab.symm
  have hca := hac.symm
  have hda := had.symm
  have hcb := hbc.symm
  have hdb := hbd.symm
  have hdc := hcd.symm
  simp only [SBet, p11, p12, p14, p21, p22, p24, p31, p32, p34, p41, p42, p43, p44, p45]
  rcases m1 with h1 | h1 | h1 <;> rcases m2 with h2 | h2 | h2 <;>
    rcases m3 with h3 | h3 | h3 <;> rcases m4 with h4 | h4 | h4 <;>
    rw [h1, h2, h3, h4] at key ⊢ <;> simp_all

/-- Lemma 2.1 (Transitive), part 1: `a ∣ b ∤ c` and `b ∤ c ∣ d` give `a ∣ b ∤ d` and
`a ∤ c ∣ d`. -/
theorem bet_trans₁ {a b c d : Q} (h1 : Bet a b c) (hbc : b ≠ c) (h2 : Bet b c d) :
    (Bet a b d ∧ b ≠ d) ∧ (a ≠ c ∧ Bet a c d) := by
  have := @four_bundle Q _ a b c d
  grind [Bet, SBet.symm, SBet.not_left, SBet.not_right, SBet.ne12, SBet.ne13, SBet.ne23]

/-- Lemma 2.1 (Transitive), part 2: `a ∣ b ∤ c` and `a ∤ c ∣ d` give `b ∤ c ∣ d` and
`a ∣ b ∤ d`. -/
theorem bet_trans₂ {a b c d : Q} (h1 : Bet a b c) (hbc : b ≠ c) (hac : a ≠ c) (h2 : Bet a c d) :
    (b ≠ c ∧ Bet b c d) ∧ (Bet a b d ∧ b ≠ d) := by
  have := @four_bundle Q _ a b c d
  grind [Bet, SBet.symm, SBet.not_left, SBet.not_right, SBet.ne12, SBet.ne13, SBet.ne23]
