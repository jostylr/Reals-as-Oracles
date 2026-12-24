import DedekindRelations.Arithmetic

/-!
# The field of relations (Section 11 of the paper, continued)

The field axioms follow from the Identities theorem.  The order of Section 8 makes `F̄` an
ordered field with least upper bounds, containing `F` as a dense subfield.
-/

namespace DedekindRelations

open Classical OrderedFieldBase

set_option linter.unusedSectionVars false

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Archimedean F]

/-- Three variable names. -/
inductive V3 | a | b | c

/-- A triple as a tuple indexed by `V3`. -/
def tup3 {α : Type*} (x y z : α) : V3 → α
  | V3.a => x
  | V3.b => y
  | V3.c => z

namespace Relation

open _root_.DedekindRelations.Expr

section Identities

variable (x y z : Relation F)

/-- Proves an identity of relations from the same identity in `F`, by Theorem 8. -/
local macro "identity_tac" t:term "," e₁:term "," e₂:term : tactic =>
  `(tactic| exact Expr.identity (F := F) (ι := V3) $e₁ $e₂
      (fun p _ _ => by simp only [Expr.evalF]; ring) $t
      (by simp [Expr.DefR]) (by simp [Expr.DefR]))

protected theorem add_assoc : x + y + z = x + (y + z) := by
  identity_tac tup3 x y z, add (add (var V3.a) (var V3.b)) (var V3.c),
    add (var V3.a) (add (var V3.b) (var V3.c))

protected theorem add_comm : x + y = y + x := by
  identity_tac tup3 x y y, add (var V3.a) (var V3.b), add (var V3.b) (var V3.a)

protected theorem zero_add : 0 + x = x := by
  identity_tac tup3 x x x, add (const 0) (var V3.a), var V3.a

protected theorem neg_add_cancel : -x + x = 0 := by
  identity_tac tup3 x x x, add (neg (var V3.a)) (var V3.a), const 0

protected theorem mul_assoc : x * y * z = x * (y * z) := by
  identity_tac tup3 x y z, mul (mul (var V3.a) (var V3.b)) (var V3.c),
    mul (var V3.a) (mul (var V3.b) (var V3.c))

protected theorem mul_comm : x * y = y * x := by
  identity_tac tup3 x y y, mul (var V3.a) (var V3.b), mul (var V3.b) (var V3.a)

protected theorem one_mul : 1 * x = x := by
  identity_tac tup3 x x x, mul (const 1) (var V3.a), var V3.a

protected theorem zero_mul : 0 * x = 0 := by
  identity_tac tup3 x x x, mul (const 0) (var V3.a), const 0

protected theorem left_distrib : x * (y + z) = x * y + x * z := by
  identity_tac tup3 x y z, mul (var V3.a) (add (var V3.b) (var V3.c)),
    add (mul (var V3.a) (var V3.b)) (mul (var V3.a) (var V3.c))

protected theorem mul_inv_cancel (hx : x ≠ 0) : x * x⁻¹ = 1 :=
  Expr.identity (F := F) (ι := V3) (mul (var V3.a) (inv (var V3.a))) (const 1)
    (fun p h _ => by
      simp only [Expr.evalF]
      exact mul_inv_cancel₀ h.2.2) (tup3 x x x)
    ⟨trivial, trivial, hx⟩ trivial

end Identities

protected theorem inv_zero : (0 : Relation F)⁻¹ = 0 := by
  rw [zero_def, ofPoint_inv, inv_zero]

/-- Corollary 11.2: `F̄` is a commutative ring. -/
noncomputable instance instCommRing : CommRing (Relation F) where
  add_assoc := Relation.add_assoc
  zero_add := Relation.zero_add
  add_zero x := by rw [Relation.add_comm]; exact Relation.zero_add x
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel := Relation.neg_add_cancel
  add_comm := Relation.add_comm
  left_distrib := Relation.left_distrib
  right_distrib x y z := by
    rw [Relation.mul_comm, Relation.left_distrib, Relation.mul_comm z x, Relation.mul_comm z y]
  zero_mul := Relation.zero_mul
  mul_zero x := by rw [Relation.mul_comm]; exact Relation.zero_mul x
  mul_assoc := Relation.mul_assoc
  one_mul := Relation.one_mul
  mul_one x := by rw [Relation.mul_comm]; exact Relation.one_mul x
  mul_comm := Relation.mul_comm

/-- Corollary 11.2: `F̄` is a field. -/
noncomputable instance instField : Field (Relation F) where
  exists_pair_ne := ⟨0, 1, fun h => zero_ne_one (ofPoint_injective h)⟩
  mul_inv_cancel x hx := Relation.mul_inv_cancel x hx
  inv_zero := Relation.inv_zero
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl

/-- Corollary 11.2: `q ↦ q̄` is a field embedding. -/
noncomputable def ofPointHom : F →+* Relation F where
  toFun := ofPoint
  map_one' := rfl
  map_mul' p q := (ofPoint_mul p q).symm
  map_zero' := rfl
  map_add' p q := (ofPoint_add p q).symm

@[simp] theorem ofPointHom_apply (q : F) : ofPointHom q = ofPoint q := rfl

/-! ## The ordered field -/

theorem add_lt_add_right' {x y : Relation F} (h : x < y) (z : Relation F) : x + z < y + z := by
  obtain ⟨b, c, hbc, ⟨a, hab, hx⟩, ⟨d, hcd, hy⟩⟩ := h
  obtain ⟨r, hr⟩ := exists_near z (show 0 < (c - b) / 4 by linarith)
  have hδ := hr.nonneg
  have h1 : (x + z).rel (a + (r - (c - b) / 4)) (b + (r + (c - b) / 4)) := by
    refine add_rel (I := (a, b)) (J := ball r ((c - b) / 4)) hx ((near_iff_rel hδ).1 hr) ?_
    intro p q hp hq
    have hq' := abs_le_of_bet hδ hq
    rw [abs_le] at hq'
    rw [bet_iff_le] at hp ⊢
    left; constructor <;> grind
  have h2 : (y + z).rel (c + (r - (c - b) / 4)) (d + (r + (c - b) / 4)) := by
    refine add_rel (I := (c, d)) (J := ball r ((c - b) / 4)) hy ((near_iff_rel hδ).1 hr) ?_
    intro p q hp hq
    have hq' := abs_le_of_bet hδ hq
    rw [abs_le] at hq'
    rw [bet_iff_le] at hp ⊢
    left; constructor <;> grind
  have h3 := ((rel_iff_le_of_le (by linarith)).1 h1).2
  have h4 := ((rel_iff_le_of_le (by linarith)).1 h2).1
  exact lt_of_le_of_lt h3 (lt_of_lt_of_le (ofPoint_lt_ofPoint.2 (by linarith)) h4)

theorem mul_pos' {x y : Relation F} (hx : 0 < x) (hy : 0 < y) : 0 < x * y := by
  obtain ⟨b, c, hbc, hb, ⟨d, hcd, hxr⟩⟩ := hx
  obtain ⟨b', c', hbc', hb', ⟨d', hcd', hyr⟩⟩ := hy
  have hb0 : 0 ≤ b := ofPoint_upper.1 hb
  have hb0' : 0 ≤ b' := ofPoint_upper.1 hb'
  have h1 : (x * y).rel (c * c') (d * d') := by
    refine mul_rel (I := (c, d)) (J := (c', d')) hxr hyr ?_
    intro p q hp hq
    rw [bet_iff_le] at hp hq ⊢
    have hp' : c ≤ p ∧ p ≤ d := by grind
    have hq' : c' ≤ q ∧ q ≤ d' := by grind
    left
    exact ⟨mul_le_mul hp'.1 hq'.1 (by linarith) (by linarith),
      mul_le_mul hp'.2 hq'.2 (by linarith) (by linarith)⟩
  have h2 := ((rel_iff_le_of_le (mul_le_mul hcd hcd' (by linarith) (by linarith))).1 h1).1
  exact lt_of_lt_of_le (ofPoint_lt_ofPoint.2 (mul_pos (by linarith) (by linarith))) h2

instance instIsOrderedAddMonoid : IsOrderedAddMonoid (Relation F) where
  add_le_add_left x y h z := by
    rcases eq_or_lt_of_le h with rfl | h
    · exact le_rfl
    · exact (add_lt_add_right' h z).le

instance instZeroLEOneClass : ZeroLEOneClass (Relation F) :=
  ⟨ofPoint_le_ofPoint.2 zero_le_one⟩

/-- Proposition 11.3: `F̄` is an ordered field. -/
instance instIsStrictOrderedRing : IsStrictOrderedRing (Relation F) :=
  IsStrictOrderedRing.of_mul_pos fun _ _ => mul_pos'

/-- Proposition 11.3: `F̄` is Archimedean. -/
instance instArchimedean : Archimedean (Relation F) := by
  rw [archimedean_iff_nat_lt]
  intro x
  obtain ⟨n, hn⟩ := x.exists_nat_gt
  refine ⟨n, ?_⟩
  have e : (n : Relation F) = ofPoint (n : F) := (map_natCast ofPointHom n).symm
  rw [e]; exact hn

/-- Proposition 11.3: `F` is dense in `F̄`. -/
theorem exists_ofPoint_btwn {x y : Relation F} (h : x < y) :
    ∃ q : F, x < ofPoint q ∧ ofPoint q < y := exists_ofPoint_between h

/-- Proposition 11.3: `F̄` is complete (least upper bounds exist). -/
theorem exists_isLUB_of_bddAbove {S : Set (Relation F)} (hne : S.Nonempty) (hbdd : BddAbove S) :
    ∃ t, IsLUB S t := exists_isLUB' hne hbdd

end Relation

end DedekindRelations
