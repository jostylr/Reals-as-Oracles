import Mathlib

/-!
# Balls and locating families (Sections 2 to 4 of `metric.tex`)

A ball is a pair of a center and a radius.  A set of balls is a set of pairs `(c, r)`; every
family considered here carries the requirement that its radii are nonnegative.
-/

namespace MetricBalls

open Set

variable {E : Type*} [MetricSpace E]

/-- A formal ball: a center and a radius.  Radii are required to be nonnegative by each family
of balls (`LocatingFamily.nonneg`, `FineFamily.nonneg`). -/
abbrev Ball (E : Type*) := E × ℝ

namespace Ball

/-- The span `r_A + d(c_A, c_B) + r_B`. -/
def span (A B : Ball E) : ℝ := A.2 + dist A.1 B.1 + B.2

/-- The gap `d(c_A, c_B) - r_A - r_B`. -/
def gap (A B : Ball E) : ℝ := dist A.1 B.1 - A.2 - B.2

/-- The point `q` is in the ball. -/
def Has (A : Ball E) (q : E) : Prop := dist A.1 q ≤ A.2

/-- `A` encloses `B`: the moat of `B` in `A` is nonnegative. -/
def Encloses (A B : Ball E) : Prop := dist A.1 B.1 + B.2 ≤ A.2

/-- `A` and `B` meet: the gap is not positive. -/
def Meets (A B : Ball E) : Prop := dist A.1 B.1 ≤ A.2 + B.2

/-- `A` and `B` are separated: the gap is positive. -/
def Separated (A B : Ball E) : Prop := A.2 + B.2 < dist A.1 B.1

theorem span_comm (A B : Ball E) : span A B = span B A := by
  simp only [span, dist_comm]; ring

theorem gap_comm (A B : Ball E) : gap A B = gap B A := by
  simp only [gap, dist_comm]; ring

/-- Section 2: `gap ≤ d(p, q) ≤ span` for `p` in `A` and `q` in `B`. -/
theorem gap_le_dist {A B : Ball E} {p q : E} (hp : A.Has p) (hq : B.Has q) :
    gap A B ≤ dist p q := by
  unfold gap Has at *
  have h1 := dist_triangle A.1 p B.1
  have h2 := dist_triangle p q B.1
  rw [dist_comm q B.1] at h2
  linarith

theorem dist_le_span {A B : Ball E} {p q : E} (hp : A.Has p) (hq : B.Has q) :
    dist p q ≤ span A B := by
  unfold span Has at *
  have h1 := dist_triangle p A.1 q
  have h2 := dist_triangle A.1 B.1 q
  rw [dist_comm p A.1] at h1
  linarith

theorem Encloses.has {A B : Ball E} (h : A.Encloses B) {q : E} (hq : B.Has q) : A.Has q := by
  unfold Encloses Has at *
  have := dist_triangle A.1 B.1 q
  linarith

theorem Encloses.refl (A : Ball E) : A.Encloses A := by simp [Encloses]

theorem Encloses.trans {A B C : Ball E} (h1 : A.Encloses B) (h2 : B.Encloses C) :
    A.Encloses C := by
  unfold Encloses at *
  have := dist_triangle A.1 B.1 C.1
  linarith

theorem encloses_same_center {c : E} {r r' : ℝ} :
    Encloses (c, r') (c, r) ↔ r ≤ r' := by simp [Encloses]

theorem encloses_point {A : Ball E} {p : E} : A.Encloses (p, 0) ↔ A.Has p := by
  simp [Encloses, Has]

theorem Meets.symm {A B : Ball E} (h : A.Meets B) : B.Meets A := by
  unfold Meets at *; rw [dist_comm]; linarith

theorem meets_comm {A B : Ball E} : A.Meets B ↔ B.Meets A := ⟨Meets.symm, Meets.symm⟩

theorem meets_of_common {A B : Ball E} {q : E} (hA : A.Has q) (hB : B.Has q) : A.Meets B := by
  unfold Meets Has at *
  have := dist_triangle A.1 q B.1
  rw [dist_comm q B.1] at this
  linarith

/-- If `A` encloses `B`, then `A` meets every ball that `B` meets. -/
theorem Encloses.meets {A B C : Ball E} (h : A.Encloses B) (hBC : B.Meets C) : A.Meets C := by
  unfold Encloses Meets at *
  have := dist_triangle A.1 B.1 C.1
  linarith

theorem Encloses.meets_self {A B : Ball E} (h : A.Encloses B) (hB : 0 ≤ B.2) : A.Meets B := by
  unfold Encloses Meets at *; linarith

theorem point_meets_point {p q : E} : Meets (p, (0 : ℝ)) (q, 0) ↔ p = q := by
  simp [Meets]

theorem meets_point {A : Ball E} {p : E} : A.Meets (p, 0) ↔ A.Has p := by
  simp [Meets, Has]

theorem not_meets_iff {A B : Ball E} : ¬ A.Meets B ↔ A.Separated B := by
  simp [Meets, Separated]

end Ball

open Ball

/-- A locating family (Section 3): a set of balls with the five properties. -/
structure LocatingFamily (E : Type*) [MetricSpace E] where
  /-- The `x`-balls. -/
  balls : Set (Ball E)
  nonneg : ∀ A ∈ balls, 0 ≤ A.2
  /-- Existence. -/
  nonempty : balls.Nonempty
  /-- Consistency. -/
  consistency : ∀ A B : Ball E, B ∈ balls → A.Encloses B → A ∈ balls
  /-- Meeting. -/
  meeting : ∀ A ∈ balls, ∀ B ∈ balls, A.Meets B
  /-- Fine: Existence and Shrinking together (`fine_iff_existence_shrinking`). -/
  fine : ∀ ε > 0, ∃ A ∈ balls, A.2 < ε
  /-- Closed. -/
  closed : ∀ (c : E) (r : ℝ), (∀ r' > r, (c, r') ∈ balls) → (c, r) ∈ balls

namespace LocatingFamily

@[ext] theorem ext {x y : LocatingFamily E} (h : x.balls = y.balls) : x = y := by
  cases x; cases y; simp_all

instance : Membership (Ball E) (LocatingFamily E) := ⟨fun x A => A ∈ x.balls⟩

theorem mem_def {x : LocatingFamily E} {A : Ball E} : A ∈ x ↔ A ∈ x.balls := Iff.rfl

/-- The family `p̂` of all balls that contain `p`. -/
def point (p : E) : LocatingFamily E where
  balls := {A | A.Has p}
  nonneg A hA := le_trans dist_nonneg hA
  nonempty := ⟨(p, 0), by simp [Has]⟩
  consistency A B hB hAB := hAB.has hB
  meeting A hA B hB := meets_of_common hA hB
  fine ε hε := ⟨(p, 0), by simp [Has], hε⟩
  closed c r h := by
    simp only [mem_ofPred_eq, Has] at *
    exact le_of_forall_gt_imp_ge_of_dense h

@[simp] theorem mem_point {p : E} {A : Ball E} : A ∈ point p ↔ A.Has p := Iff.rfl

/-- `x` is rooted at `p`. -/
def RootedAt (x : LocatingFamily E) (p : E) : Prop := (p, (0 : ℝ)) ∈ x

/-- `x` is rooted. -/
def Rooted (x : LocatingFamily E) : Prop := ∃ p, x.RootedAt p

/-- Proposition 3.1, first part: rooted at `p` iff equal to `p̂`. -/
theorem rootedAt_iff_eq {x : LocatingFamily E} {p : E} : x.RootedAt p ↔ x = point p := by
  constructor
  · intro h
    ext A
    constructor
    · intro hA
      exact meets_point.1 (x.meeting A hA _ h)
    · intro hA
      exact x.consistency A _ h (encloses_point.2 hA)
  · rintro rfl
    simp [RootedAt, mem_def, point, Has]

/-- Proposition 3.1, second part: rooted at `p` iff `p` is in every `x`-ball. -/
theorem rootedAt_iff_forall {x : LocatingFamily E} {p : E} :
    x.RootedAt p ↔ ∀ A ∈ x, A.Has p := by
  constructor
  · intro h A hA
    exact meets_point.1 (x.meeting A hA _ h)
  · intro h
    apply x.closed
    intro r' hr'
    obtain ⟨A, hA, hAr⟩ := x.fine (r' / 2) (by linarith)
    apply x.consistency _ A hA
    have := h A hA
    unfold Encloses Has at *
    simp only
    rw [dist_comm]
    linarith

/-- Proposition 3.1, third part: at most one root. -/
theorem root_unique {x : LocatingFamily E} {p q : E} (hp : x.RootedAt p) (hq : x.RootedAt q) :
    p = q := point_meets_point.1 (x.meeting _ hp _ hq)

theorem point_injective : Function.Injective (point : E → LocatingFamily E) := by
  intro p q h
  have hp : (point p).RootedAt p := rootedAt_iff_eq.2 rfl
  have hq : (point p).RootedAt q := rootedAt_iff_eq.2 h
  exact root_unique hp hq

/-- For a completion point and any `p`, some `x`-ball does not contain `p`. -/
theorem exists_not_has {x : LocatingFamily E} (hx : ¬ x.Rooted) (p : E) :
    ∃ A ∈ x, ¬ A.Has p := by
  by_contra h
  push Not at h
  exact hx ⟨p, rootedAt_iff_forall.2 h⟩

/-! ### The radius function -/

/-- The radius function `ρ_x(c)`: the least radius of an `x`-ball at `c`. -/
noncomputable def rad (x : LocatingFamily E) (c : E) : ℝ := sInf {r | (c, r) ∈ x}

theorem exists_radius (x : LocatingFamily E) (c : E) : ∃ r, (c, r) ∈ x := by
  obtain ⟨A, hA⟩ := x.nonempty
  exact ⟨dist c A.1 + A.2, x.consistency _ A hA (by simp [Encloses])⟩

theorem mono {x : LocatingFamily E} {c : E} {r r' : ℝ} (h : (c, r) ∈ x) (hr : r ≤ r') :
    (c, r') ∈ x := x.consistency _ _ h (encloses_same_center.2 hr)

/-- Lemma 3.2, first statement: `c[r]` is an `x`-ball exactly when `r ≥ ρ_x(c)`. -/
theorem mem_iff_rad {x : LocatingFamily E} {c : E} {r : ℝ} : (c, r) ∈ x ↔ x.rad c ≤ r := by
  have hne : {r | (c, r) ∈ x}.Nonempty := x.exists_radius c
  have hbdd : BddBelow {r | (c, r) ∈ x} := ⟨0, fun r hr => x.nonneg _ hr⟩
  constructor
  · intro h
    exact csInf_le hbdd h
  · intro h
    have hrad : (c, x.rad c) ∈ x := by
      apply x.closed
      intro r' hr'
      obtain ⟨r0, hr0, hlt⟩ := exists_lt_of_csInf_lt hne hr'
      exact mono hr0 hlt.le
    exact mono hrad h

theorem rad_mem (x : LocatingFamily E) (c : E) : (c, x.rad c) ∈ x := mem_iff_rad.2 le_rfl

theorem rad_nonneg (x : LocatingFamily E) (c : E) : 0 ≤ x.rad c := x.nonneg _ (x.rad_mem c)

/-- Lemma 3.2 (a). -/
theorem rad_le_dist_add (x : LocatingFamily E) (c c' : E) : x.rad c ≤ dist c c' + x.rad c' :=
  mem_iff_rad.1 (x.consistency _ _ (x.rad_mem c') (by simp [Encloses]))

/-- Lemma 3.2 (b). -/
theorem dist_le_rad_add (x : LocatingFamily E) (c c' : E) : dist c c' ≤ x.rad c + x.rad c' :=
  x.meeting _ (x.rad_mem c) _ (x.rad_mem c')

/-- Lemma 3.2 (c). -/
theorem exists_rad_lt (x : LocatingFamily E) {ε : ℝ} (hε : 0 < ε) : ∃ c, x.rad c < ε := by
  obtain ⟨A, hA, hlt⟩ := x.fine ε hε
  exact ⟨A.1, lt_of_le_of_lt (mem_iff_rad.1 hA) hlt⟩

/-- Lemma 3.2: rooted at `p` exactly when `ρ_x(p) = 0`. -/
theorem rootedAt_iff_rad {x : LocatingFamily E} {p : E} : x.RootedAt p ↔ x.rad p = 0 := by
  unfold RootedAt
  rw [mem_iff_rad]
  exact ⟨fun h => le_antisymm h (x.rad_nonneg p), fun h => h.le⟩

/-- Lemma 3.2: if `x` is rooted at `p`, then `ρ_x(c) = d(c, p)`. -/
theorem rad_eq_dist {x : LocatingFamily E} {p : E} (h : x.RootedAt p) (c : E) :
    x.rad c = dist c p := by
  have h0 := rootedAt_iff_rad.1 h
  have h1 := x.rad_le_dist_add c p
  have h2 := x.dist_le_rad_add c p
  linarith

theorem ext_rad {x y : LocatingFamily E} (h : ∀ c, x.rad c = y.rad c) : x = y := by
  ext ⟨c, r⟩
  change (c, r) ∈ x ↔ (c, r) ∈ y
  rw [mem_iff_rad, mem_iff_rad, h]

/-- Proposition 3.2: a function with (a), (b), (c) is the radius function of a locating family. -/
def ofRadius (ρ : E → ℝ) (ha : ∀ c c', ρ c ≤ dist c c' + ρ c')
    (hb : ∀ c c', dist c c' ≤ ρ c + ρ c') (hc : ∀ ε > 0, ∃ c, ρ c < ε) : LocatingFamily E where
  balls := {A | ρ A.1 ≤ A.2}
  nonneg A hA := by
    have := hb A.1 A.1
    simp only [dist_self, mem_ofPred_eq] at *
    linarith
  nonempty := by
    obtain ⟨c, _⟩ := hc 1 one_pos
    exact ⟨(c, ρ c), le_refl (ρ c)⟩
  consistency A B hB hAB := by
    have := ha A.1 B.1
    simp only [mem_ofPred_eq, Encloses] at *
    linarith
  meeting A hA B hB := by
    have := hb A.1 B.1
    simp only [mem_ofPred_eq, Meets] at *
    linarith
  fine ε hε := by
    obtain ⟨c, hc⟩ := hc ε hε
    exact ⟨(c, ρ c), le_refl (ρ c), hc⟩
  closed c r h := by
    simp only [mem_ofPred_eq] at *
    exact le_of_forall_gt_imp_ge_of_dense h

theorem rad_ofRadius (ρ : E → ℝ) (ha : ∀ c c', ρ c ≤ dist c c' + ρ c')
    (hb : ∀ c c', dist c c' ≤ ρ c + ρ c') (hc : ∀ ε > 0, ∃ c, ρ c < ε) (c : E) :
    (ofRadius ρ ha hb hc).rad c = ρ c := by
  apply le_antisymm
  · exact mem_iff_rad.1 (show (c, ρ c) ∈ ofRadius ρ ha hb hc from le_rfl (a := ρ c))
  · exact (ofRadius ρ ha hb hc).rad_mem c

/-- Proposition 3.2, the bijection: a locating family is recovered from its radius function. -/
theorem ofRadius_rad (x : LocatingFamily E) :
    ofRadius x.rad x.rad_le_dist_add x.dist_le_rad_add (fun _ hε => x.exists_rad_lt hε) = x :=
  ext_rad fun c => rad_ofRadius _ _ _ _ c

end LocatingFamily

/-! ### Fine families and generation (Section 4) -/

/-- A fine family: a nonempty set of balls that pairwise meet and have arbitrarily small
radii. -/
structure FineFamily (E : Type*) [MetricSpace E] where
  balls : Set (Ball E)
  nonneg : ∀ A ∈ balls, 0 ≤ A.2
  meeting : ∀ A ∈ balls, ∀ B ∈ balls, A.Meets B
  fine : ∀ ε > 0, ∃ A ∈ balls, A.2 < ε

namespace FineFamily

theorem nonempty (F : FineFamily E) : F.balls.Nonempty := by
  obtain ⟨A, hA, _⟩ := F.fine 1 one_pos
  exact ⟨A, hA⟩

/-- The locating family `x_F` generated by `F`: the balls that meet every member. -/
def gen (F : FineFamily E) : LocatingFamily E where
  balls := {A | ∀ B ∈ F.balls, A.Meets B}
  nonneg A hA := by
    by_contra hneg
    push Not at hneg
    obtain ⟨B, hB, hBr⟩ := F.fine (-A.2) (by linarith)
    have := hA B hB
    unfold Meets at this
    have := dist_nonneg (x := A.1) (y := B.1)
    linarith
  nonempty := by
    obtain ⟨A, hA⟩ := F.nonempty
    exact ⟨A, fun B hB => F.meeting A hA B hB⟩
  consistency A B hB hAB C hC := hAB.meets (hB C hC)
  meeting A hA A' hA' := by
    unfold Meets
    apply le_of_forall_pos_lt_add
    intro ε hε
    obtain ⟨B, hB, hBr⟩ := F.fine (ε / 2) (by linarith)
    have h1 := hA B hB
    have h2 := hA' B hB
    unfold Meets at h1 h2
    have := dist_triangle A.1 B.1 A'.1
    rw [dist_comm B.1 A'.1] at this
    linarith
  fine ε hε := by
    obtain ⟨A, hA, hlt⟩ := F.fine ε hε
    exact ⟨A, fun B hB => F.meeting A hA B hB, hlt⟩
  closed c r h B hB := by
    unfold Meets
    apply le_of_forall_pos_lt_add
    intro ε hε
    have := h (r + ε / 2) (by linarith) B hB
    unfold Meets at this
    simp only at *
    linarith

theorem mem_gen {F : FineFamily E} {A : Ball E} : A ∈ F.gen ↔ ∀ B ∈ F.balls, A.Meets B :=
  Iff.rfl

/-- Theorem 1 (Generation): `x_F` contains `F`. -/
theorem subset_gen (F : FineFamily E) : F.balls ⊆ F.gen.balls :=
  fun A hA B hB => F.meeting A hA B hB

/-- Theorem 1 (Generation): `x_F` is the only locating family that contains `F`. -/
theorem gen_unique (F : FineFamily E) {y : LocatingFamily E} (h : F.balls ⊆ y.balls) :
    y = F.gen := by
  ext A
  constructor
  · intro hA B hB
    exact y.meeting A hA B (h hB)
  · intro hA
    obtain ⟨c, r⟩ := A
    apply y.closed
    intro r' hr'
    obtain ⟨B, hB, hBr⟩ := F.fine ((r' - r) / 2) (by linarith)
    apply y.consistency _ B (h hB)
    have := hA B hB
    unfold Meets at this
    unfold Encloses
    simp only at *
    linarith

/-- Theorem 1 (Generation): the radius function is the supremum of `d(c, a) - t`. -/
theorem isLUB_rad_gen (F : FineFamily E) (c : E) :
    IsLUB ((fun B : Ball E => dist c B.1 - B.2) '' F.balls) (F.gen.rad c) := by
  constructor
  · rintro _ ⟨B, hB, rfl⟩
    have := F.gen.rad_mem c B hB
    unfold Meets at this
    simp only at *
    linarith
  · intro u hu
    apply LocatingFamily.mem_iff_rad.1
    intro B hB
    have := hu ⟨B, hB, rfl⟩
    unfold Meets
    simp only at *
    linarith

/-- Theorem 1 (Generation): the radius function is the infimum of `d(c, a) + t`. -/
theorem isGLB_rad_gen (F : FineFamily E) (c : E) :
    IsGLB ((fun B : Ball E => dist c B.1 + B.2) '' F.balls) (F.gen.rad c) := by
  constructor
  · rintro _ ⟨B, hB, rfl⟩
    exact LocatingFamily.mem_iff_rad.1
      (F.gen.consistency _ B (F.subset_gen hB) (by simp [Encloses]))
  · intro l hl
    apply le_of_forall_pos_lt_add
    intro ε hε
    obtain ⟨B, hB, hBr⟩ := F.fine (ε / 2) (by linarith)
    have h1 := hl ⟨B, hB, rfl⟩
    have h2 := (F.isLUB_rad_gen c).1 ⟨B, hB, rfl⟩
    simp only at *
    linarith

end FineFamily

namespace LocatingFamily

/-- A locating family is a fine family. -/
def toFine (x : LocatingFamily E) : FineFamily E := ⟨x.balls, x.nonneg, x.meeting, x.fine⟩

theorem gen_toFine (x : LocatingFamily E) : x.toFine.gen = x :=
  (x.toFine.gen_unique (y := x) subset_rfl).symm

/-- Corollary 4.1 (a): a ball is an `x`-ball iff it meets every `x`-ball. -/
theorem mem_iff_meets {x : LocatingFamily E} {A : Ball E} : A ∈ x ↔ ∀ B ∈ x, A.Meets B := by
  conv_lhs => rw [← x.gen_toFine]
  rfl

/-- Corollary 4.1 (a): a ball that is not an `x`-ball is separated from some `x`-ball. -/
theorem exists_separated {x : LocatingFamily E} {A : Ball E} (h : A ∉ x) :
    ∃ B ∈ x, A.Separated B := by
  rw [mem_iff_meets] at h
  push Not at h
  obtain ⟨B, hB, hAB⟩ := h
  exact ⟨B, hB, not_meets_iff.1 hAB⟩

/-- Corollary 4.1 (b): a locating family is a maximal fine family. -/
theorem maximal (x : LocatingFamily E) (G : FineFamily E) (h : x.balls ⊆ G.balls) :
    G.balls = x.balls := by
  apply Subset.antisymm _ h
  have : G.gen = x := by
    rw [← x.gen_toFine]
    exact (x.toFine.gen_unique (y := G.gen) (h.trans G.subset_gen))
  rw [← this]
  exact G.subset_gen

end LocatingFamily

namespace FineFamily

/-- Corollary 4.1 (b), converse: a maximal fine family is a locating family. -/
theorem eq_gen_of_maximal (M : FineFamily E)
    (hmax : ∀ G : FineFamily E, M.balls ⊆ G.balls → G.balls = M.balls) :
    M.gen.balls = M.balls := hmax M.gen.toFine M.subset_gen

/-- Corollary 4.1 (c): two fine families generate the same locating family iff every member of
one meets every member of the other. -/
theorem gen_eq_iff {F G : FineFamily E} :
    F.gen = G.gen ↔ ∀ A ∈ F.balls, ∀ B ∈ G.balls, A.Meets B := by
  constructor
  · intro h A hA B hB
    exact F.gen.meeting A (F.subset_gen hA) B (h ▸ G.subset_gen hB)
  · intro h
    let U : FineFamily E :=
      { balls := F.balls ∪ G.balls
        nonneg := fun A hA => hA.elim (F.nonneg A) (G.nonneg A)
        meeting := by
          rintro A (hA | hA) B (hB | hB)
          · exact F.meeting A hA B hB
          · exact h A hA B hB
          · exact (h B hB A hA).symm
          · exact G.meeting A hA B hB
        fine := fun ε hε => by
          obtain ⟨A, hA, hlt⟩ := F.fine ε hε
          exact ⟨A, Or.inl hA, hlt⟩ }
    have h1 : U.gen = F.gen := F.gen_unique (subset_union_left.trans U.subset_gen)
    have h2 : U.gen = G.gen := G.gen_unique (subset_union_right.trans U.subset_gen)
    rw [← h1, ← h2]

/-- The fine family consisting of the single ball `p[0]`. -/
def single (p : E) : FineFamily E where
  balls := {(p, 0)}
  nonneg := by rintro A rfl; exact le_rfl
  meeting := by rintro A rfl B rfl; simp [Meets]
  fine ε hε := ⟨(p, 0), rfl, hε⟩

theorem gen_single (p : E) : (single p).gen = LocatingFamily.point p := by
  symm
  apply gen_unique
  rintro A rfl
  simp [LocatingFamily.point, Has]

/-- Corollary 4.1 (e): a fine family generates `p̂` iff `p` is in every member. -/
theorem gen_eq_point_iff {F : FineFamily E} {p : E} :
    F.gen = LocatingFamily.point p ↔ ∀ A ∈ F.balls, A.Has p := by
  rw [← gen_single, gen_eq_iff]
  constructor
  · intro h A hA
    exact meets_point.1 (h A hA _ rfl)
  · rintro h A hA B rfl
    exact meets_point.2 (h A hA)

end FineFamily

namespace LocatingFamily

/-- Corollary 4.1 (d): locating families are equal iff all their balls meet. -/
theorem eq_iff_meets {x y : LocatingFamily E} : x = y ↔ ∀ A ∈ x, ∀ B ∈ y, A.Meets B := by
  rw [← x.gen_toFine, ← y.gen_toFine, FineFamily.gen_eq_iff]
  simp only [gen_toFine]
  rfl

/-- Corollary 4.1 (d): different locating families have separated balls. -/
theorem exists_separated_of_ne {x y : LocatingFamily E} (h : x ≠ y) :
    ∃ A ∈ x, ∃ B ∈ y, A.Separated B := by
  rw [Ne, eq_iff_meets] at h
  push Not at h
  obtain ⟨A, hA, B, hB, hAB⟩ := h
  exact ⟨A, hA, B, hB, not_meets_iff.1 hAB⟩

end LocatingFamily

/-! ### Sources of fine families (Section 4) -/

/-- Nested balls with radii tending to `0` form a fine family. -/
def FineFamily.ofNested (A : ℕ → Ball E) (hr : ∀ n, 0 ≤ (A n).2)
    (hn : ∀ n, (A n).Encloses (A (n + 1)))
    (h0 : ∀ ε > 0, ∃ n, (A n).2 < ε) : FineFamily E where
  balls := range A
  nonneg := by rintro _ ⟨n, rfl⟩; exact hr n
  meeting := by
    have key : ∀ n k, (A n).Encloses (A (n + k)) := by
      intro n k
      induction k with
      | zero => exact Encloses.refl _
      | succ k ih => exact ih.trans (hn (n + k))
    rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩
    rcases le_total n m with h | h
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      exact (key n k).meets_self (hr _)
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      exact ((key m k).meets_self (hr _)).symm
  fine ε hε := by
    obtain ⟨n, hn⟩ := h0 ε hε
    exact ⟨A n, ⟨n, rfl⟩, hn⟩

end MetricBalls
