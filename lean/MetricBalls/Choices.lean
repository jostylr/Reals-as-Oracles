import Mathlib.Topology.Compactness.Compact

/-!
# Finite choices and padded products

The coordinate sets can vary. No global default element of their product
is required. The proof of the finite intersection condition uses induction
on a finite set, and a simultaneous selection is extracted from one point.
-/

namespace MetricBalls.Rulers
open Set

variable (A : ℕ → Type*)

abbrev Padded := ∀ n, Option (A n)

def present (n : ℕ) := {x : Padded A | (x n).isSome = true}

theorem finite_choices (h : ∀ n, Nonempty (A n)) (s : Finset ℕ) :
    (⋂ i ∈ s, present A i).Nonempty := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => none,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨x,hx⟩ := ih
    obtain ⟨a⟩ := h i
    refine ⟨Function.update x i (some a),mem_iInter₂.mpr ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hjs
    · simp [present]
    · have ne : j ≠ i := by intro e; exact hi (e ▸ hjs)
      simpa only [present,mem_ofPred_eq,Function.update_of_ne ne] using
        (mem_iInter₂.mp hx j hjs)

theorem padded_iff :
    (⋂ i, present A i).Nonempty ↔ Nonempty (∀ n, A n) := by
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨fun n => (x n).get (mem_iInter.mp hx n)⟩
  · rintro ⟨f⟩
    exact ⟨fun i => some (f i),mem_iInter.mpr fun _ => rfl⟩

theorem choice_of_padded_compact [TopologicalSpace (Padded A)] [CompactSpace (Padded A)]
    (h : ∀ n, Nonempty (A n)) (closed : ∀ n, IsClosed (present A n)) :
    Nonempty (∀ n, A n) :=
  (padded_iff A).mp (CompactSpace.iInter_nonempty closed (finite_choices A h))

/-- A branch through the tree of partial selections, indexed from zero. -/
structure Selections where
  node : ∀ n, (i : ℕ) → i < n → A i
  coherent : ∀ n m i (hi : i < n) (hj : i < m), node n i hi = node m i hj

theorem Selections.ext {x y : Selections A} (h : x.node = y.node) : x = y := by
  cases x; cases y; congr

def selectionsEquiv : Selections A ≃ (∀ n, A n) where
  toFun x i := x.node (i+1) i (Nat.lt_succ_self i)
  invFun f := ⟨fun _ i _ => f i,fun _ _ _ _ _ => rfl⟩
  right_inv _ := rfl
  left_inv x := by
    have eq : (fun (n i : ℕ) (_ : i < n) => x.node (i+1) i (Nat.lt_succ_self i)) = x.node :=
      funext fun n => funext fun i => funext fun hi => x.coherent _ _ i _ hi
    exact Selections.ext A eq

end MetricBalls.Rulers
