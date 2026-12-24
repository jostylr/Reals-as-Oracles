import LinearStructures.WallHoles
import LinearStructures.WallLattice

/-!
# Turning the cut (Example 9.1) and the dimension of the lattice (Proposition 8.12, last claim)
-/

namespace LinearStructures.Walls

open Set Topology Filter

/-! ### Example 9.1 -/

/-- The rational points of the plane outside the closed unit disc. -/
abbrev OutDisc : Set (Fin 2 → ℝ) := ratMinus {z | z 0 ^ 2 + z 1 ^ 2 ≤ 1}

theorem lin_two (a b : ℚ) (z : Fin 2 → ℝ) : lin ![a, b] z = a * z 0 + b * z 1 := by
  simp [lin, Fin.sum_univ_two]

theorem two_ne {a b : ℚ} (h : a ≠ 0 ∨ b ≠ 0) : (![a, b] : Fin 2 → ℚ) ≠ 0 := fun e => by
  have h0 : a = 0 := congrFun e 0
  have h1 : b = 0 := congrFun e 1
  tauto

/-- The rim point `(1, 0)`. -/
def rimPt : Fin 2 → ℝ := ![1, 0]

theorem outside_disc (p : OutDisc) : 1 < p.1 0 ^ 2 + p.1 1 ^ 2 := not_le.1 p.2.1

theorem plane_tails : Tails OutDisc := tails_ratMinus (by
  refine (Metric.isBounded_Icc (fun _ => -1 : Fin 2 → ℝ) fun _ => 1).subset fun z hz => ?_
  have hz : z 0 ^ 2 + z 1 ^ 2 ≤ 1 := hz
  constructor <;> intro i <;> fin_cases i <;> simp <;> nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)])

/-- The points `(1, σ t)`. -/
def rimNear (σ t : ℚ) (hσ : σ ^ 2 = 1) (ht : 0 < t) : OutDisc := ⟨rat ![1, σ * t], by
  have h : (σ : ℝ) ^ 2 = 1 := by exact_mod_cast hσ
  have ht : (0 : ℝ) < t := by exact_mod_cast ht
  change ¬ ((rat ![1, σ * t] : Fin 2 → ℝ) 0 ^ 2 + (rat ![1, σ * t] : Fin 2 → ℝ) 1 ^ 2 ≤ 1)
  simp only [rat, Matrix.cons_val_zero, Matrix.cons_val_one, Rat.cast_mul, Rat.cast_one]
  rw [mul_pow, h]; nlinarith, _, rfl⟩

theorem cast_quarter {t : ℚ} (h : t < 1 / 4) : (t : ℝ) < 1 / 4 := by
  have : (t : ℝ) < ((1 / 4 : ℚ) : ℝ) := Rat.cast_lt.2 h
  norm_num at this ⊢; exact this

theorem rim_closure {A : Set OutDisc} {σ : ℚ} (hσ : σ ^ 2 = 1)
    (h : ∀ t : ℚ, ∀ ht : 0 < t, t < 1 / 4 → rimNear σ t hσ ht ∈ A) :
    rimPt ∈ closure (Subtype.val '' A) := by
  have hpos : ∀ n : ℕ, (0 : ℚ) < 1 / ((n : ℚ) + 5) := fun n => by positivity
  refine mem_closure_of_tendsto (f := fun n : ℕ => (rimNear σ (1 / ((n : ℚ) + 5)) hσ (hpos n)).1)
    (b := atTop) ?_ (.of_forall fun n => ⟨_, h _ (hpos n) ?_, rfl⟩)
  · refine tendsto_pi_nhds.2 fun k => ?_
    fin_cases k
    · simp [rimNear, rat, rimPt]
    · have h1 : Tendsto (fun n : ℕ => (σ : ℝ) * (1 / ((n : ℝ) + 5))) atTop (𝓝 0) := by
        have := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 5)
        simpa [Function.comp_def] using this.const_mul (σ : ℝ)
      simpa [rimNear, rat, rimPt] using h1
  · rw [div_lt_div_iff_of_pos_left one_pos (by positivity) (by norm_num)]
    linarith [(Nat.cast_nonneg n : (0 : ℚ) ≤ n)]

/-- The triangle with vertices `(1, 1)`, `(1, -1)`, `(-2, 0)`. -/
def tri : List (Cut OutDisc) := [hcut _ ![1, 0] 1, hcut _ ![-1, 3] 2, hcut _ ![-1, -3] 2]

/-- The quadrilateral with vertices `(1, 0)`, `(1, 1)`, `(-2, 0)`, `(-2, -1)`. -/
def quad : List (Cut OutDisc) :=
  [hcut _ ![1, 0] 1, hcut _ ![-1, 0] 2, hcut _ ![-1, 3] 2, hcut _ ![1, -3] 1]

/-- The horizontal cut `y ≤ 0`. -/
def hor : Cut OutDisc := hcut _ ![0, 1] 0

theorem mem_hor {p : OutDisc} : p ∈ hor.side ↔ p.1 1 ≤ 0 := by
  change lin _ p.1 ≤ _ ↔ _; rw [lin_two]; simp
theorem mem_hor' {p : OutDisc} : p ∈ hor.opp ↔ 0 ≤ p.1 1 := by
  change _ ≤ lin _ p.1 ↔ _; rw [lin_two]; simp

theorem mem_tri {p : OutDisc} : p ∈ inter tri ↔
    p.1 0 ≤ 1 ∧ -p.1 0 + 3 * p.1 1 ≤ 2 ∧ -p.1 0 - 3 * p.1 1 ≤ 2 := by
  simp only [tri, inter_cons, inter_nil, inter_univ, mem_inter_iff]
  change lin _ p.1 ≤ _ ∧ lin _ p.1 ≤ _ ∧ lin _ p.1 ≤ _ ↔ _
  simp only [lin_two]; push_cast
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem mem_quad {p : OutDisc} : p ∈ inter quad ↔
    p.1 0 ≤ 1 ∧ -2 ≤ p.1 0 ∧ -p.1 0 + 3 * p.1 1 ≤ 2 ∧ p.1 0 - 3 * p.1 1 ≤ 1 := by
  simp only [quad, inter_cons, inter_nil, inter_univ, mem_inter_iff]
  change lin _ p.1 ≤ _ ∧ lin _ p.1 ≤ _ ∧ lin _ p.1 ≤ _ ∧ lin _ p.1 ≤ _ ↔ _
  simp only [lin_two]; push_cast
  constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- The retained side `z₁ ≥ 1/2` and its outer side `z₁ ≥ 0`. -/
def inn : Cut OutDisc := hcut _ ![-1, 0] (-1 / 2)
def out : Cut OutDisc := hcut _ ![-1, 0] 0

theorem mem_inn {p : OutDisc} : p ∈ inn.side ↔ 1 / 2 ≤ p.1 0 := by
  change lin _ p.1 ≤ _ ↔ _; rw [lin_two]; push_cast
  constructor <;> intro h <;> linarith
theorem mem_out {p : OutDisc} : p ∈ out.side ↔ 0 ≤ p.1 0 := by
  change lin _ p.1 ≤ _ ↔ _; rw [lin_two]; push_cast
  constructor <;> intro h <;> linarith

theorem inn_out : Prec (affSpace OutDisc).W inn out :=
  plane_tails.prec_of (two_ne (Or.inl (by norm_num))) (by norm_num)

theorem bdd_of {A : Set OutDisc} (h : ∀ p ∈ A, ∀ i, -2 ≤ p.1 i ∧ p.1 i ≤ 2) :
    (affSpace OutDisc).Bdd A := by
  refine (Metric.isBounded_Icc (fun _ => -2 : Fin 2 → ℝ) fun _ => 2).subset ?_
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨fun i => (h p hp i).1, fun i => (h p hp i).2⟩

theorem tri_bdd {p : OutDisc} (hp : p ∈ inter tri) (i : Fin 2) : -2 ≤ p.1 i ∧ p.1 i ≤ 2 := by
  obtain ⟨h1, h2, h3⟩ := mem_tri.1 hp
  fin_cases i <;> constructor <;> simp <;> linarith

theorem quad_bdd {p : OutDisc} (hp : p ∈ inter quad) (i : Fin 2) : -2 ≤ p.1 i ∧ p.1 i ≤ 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := mem_quad.1 hp
  fin_cases i <;> constructor <;> simp <;> linarith

theorem tri_mem : ∀ c ∈ tri, c ∈ (affSpace OutDisc).W := by
  intro c hc
  simp only [tri, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl <;> exact hcut_mem (two_ne (Or.inl (by norm_num))) _

theorem quad_mem : ∀ c ∈ quad, c ∈ (affSpace OutDisc).W := by
  intro c hc
  simp only [quad, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl <;> exact hcut_mem (two_ne (Or.inl (by norm_num))) _

theorem hor_mem : hor ∈ (affSpace OutDisc).W := hcut_mem (two_ne (Or.inr one_ne_zero)) _
theorem hor_flip_mem : hor.flip ∈ (affSpace OutDisc).W := (affSpace OutDisc).flip _ hor_mem

/-- A finite cut-out part of a bounded set, with points approaching the rim point, is a member. -/
theorem mem_F_of {L M : List (Cut OutDisc)} (hL : ∀ c ∈ L, c ∈ (affSpace OutDisc).W)
    (hM : ∀ c ∈ M, c ∈ (affSpace OutDisc).W)
    (hb : ∀ p ∈ inter L, ∀ i, -2 ≤ p.1 i ∧ p.1 i ≤ 2) {σ : ℚ} (hσ : σ ^ 2 = 1)
    (h : ∀ t : ℚ, ∀ ht : 0 < t, t < 1 / 4 → rimNear σ t hσ ht ∈ inter L ∩ inter M) :
    inter L ∩ inter M ∈ F OutDisc rimPt := by
  refine ⟨⟨⟨_, h (1 / 5) (by norm_num) (by norm_num)⟩, bdd_of fun p hp => hb p hp.1, L ++ M, ?_,
    (inter_append L M).symm⟩, rim_closure hσ h⟩
  intro c hc
  exact (List.mem_append.1 hc).elim (hL c) (hM c)

theorem rimNear_zero {σ t : ℚ} {hσ : σ ^ 2 = 1} {ht : 0 < t} : (rimNear σ t hσ ht).1 0 = 1 := by
  simp [rimNear, rat]
theorem rimNear_one {σ t : ℚ} {hσ : σ ^ 2 = 1} {ht : 0 < t} :
    (rimNear σ t hσ ht).1 1 = σ * t := by simp [rimNear, rat]

theorem inter_one (c : Cut OutDisc) : inter [c] = c.side := by simp

/-- A set in the half-plane `z₁ ≤ -1/2`, or `z₁ < 0`, does not accumulate at the rim point. -/
theorem not_rim {A : Set OutDisc} (h : ∀ p ∈ A, p.1 0 ≤ 0) : A ∉ F OutDisc rimPt := by
  rintro ⟨_, h1⟩
  have h2 := closure_side_le (a := ![1, 0]) (s := 0) (fun p hp => by
    rw [lin_two]; push_cast; linarith [h p hp]) h1
  rw [lin_two] at h2
  norm_num [rimPt] at h2

/-- Example 9.1, the triangle.  Both halves are members at the rim point `(1, 0)`.  Their common
side consists of the points of the axis with `-2 ≤ z₁ < -1` and is not a member.  Retaining
`z₁ ≥ 1/2` in the upper half keeps a member and the outer side `z₁ ≥ 0` misses the common side. -/
theorem turning_triangle :
    inter tri ∩ hor.side ∈ F OutDisc rimPt ∧ inter tri ∩ hor.opp ∈ F OutDisc rimPt ∧
    (∀ p ∈ inter tri ∩ hor.opp ∩ hor.side, p.1 1 = 0 ∧ -2 ≤ p.1 0 ∧ p.1 0 < -1) ∧
    inter tri ∩ hor.opp ∩ hor.side ∉ F OutDisc rimPt ∧
    Prec (affSpace OutDisc).W inn out ∧ inter tri ∩ hor.opp ∩ inn.side ∈ F OutDisc rimPt ∧
    inter tri ∩ hor.opp ∩ hor.side ∩ out.side = ∅ := by
  have key : ∀ p ∈ inter tri ∩ hor.opp ∩ hor.side, p.1 1 = 0 ∧ -2 ≤ p.1 0 ∧ p.1 0 < -1 := by
    rintro p ⟨⟨h1, h2⟩, h3⟩
    obtain ⟨h4, h5, h6⟩ := mem_tri.1 h1
    have h7 : p.1 1 = 0 := le_antisymm (mem_hor.1 h3) (mem_hor'.1 h2)
    have h8 := outside_disc p
    rw [h7] at h5 h8
    refine ⟨h7, by linarith, ?_⟩
    by_contra h9
    nlinarith
  refine ⟨?_, ?_, key, not_rim fun p hp => by linarith [(key p hp).2.2], inn_out, ?_, ?_⟩
  · rw [← inter_one hor]
    refine mem_F_of tri_mem (by simpa using hor_mem) (fun p hp => tri_bdd hp) (σ := -1)
      (by norm_num) fun t ht h => ?_
    have h1 : (0 : ℝ) < t := by exact_mod_cast ht
    have h2 : (t : ℝ) < 1 / 4 := cast_quarter h
    rw [inter_one]
    refine ⟨mem_tri.2 ?_, mem_hor.2 ?_⟩ <;> rw [rimNear_one] <;> try rw [rimNear_zero]
    · push_cast; refine ⟨le_rfl, ?_, ?_⟩ <;> linarith
    · push_cast; linarith
  · change inter tri ∩ hor.flip.side ∈ _
    rw [← inter_one hor.flip]
    refine mem_F_of tri_mem (by simpa using hor_flip_mem) (fun p hp => tri_bdd hp) (σ := 1)
      (by norm_num) fun t ht h => ?_
    have h1 : (0 : ℝ) < t := by exact_mod_cast ht
    have h2 : (t : ℝ) < 1 / 4 := cast_quarter h
    rw [inter_one]
    refine ⟨mem_tri.2 ?_, mem_hor'.2 ?_⟩ <;> rw [rimNear_one] <;> try rw [rimNear_zero]
    · push_cast; refine ⟨le_rfl, ?_, ?_⟩ <;> linarith
    · push_cast; linarith
  · have e : inter tri ∩ hor.opp ∩ inn.side = inter tri ∩ inter [hor.flip, inn] := by
      simp [inter_assoc]
    rw [e]
    refine mem_F_of tri_mem ?_ (fun p hp => tri_bdd hp) (σ := 1) (by norm_num) fun t ht h => ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro c (rfl | rfl)
      · exact hor_flip_mem
      · exact inn_out.inner_mem
    have h1 : (0 : ℝ) < t := by exact_mod_cast ht
    have h2 : (t : ℝ) < 1 / 4 := cast_quarter h
    simp only [inter_cons, inter_nil, inter_univ]
    refine ⟨mem_tri.2 ?_, mem_hor'.2 ?_, mem_inn.2 ?_⟩ <;> try rw [rimNear_one]
    · rw [rimNear_zero]; push_cast; refine ⟨le_rfl, ?_, ?_⟩ <;> linarith
    · push_cast; linarith
    · rw [rimNear_zero]; norm_num
  · refine eq_empty_of_forall_notMem fun p ⟨hp, h⟩ => ?_
    linarith [(key p hp).2.2, mem_out.1 h]

/-- Example 9.1, the quadrilateral.  It is a member at the rim point.  The points of its lower half
all have `z₁ < 0`, so that half is rejected by the same vertical guard.  No cut `y ≥ s` with
`s > 0` keeps a member. -/
theorem turning_quadrilateral :
    inter quad ∈ F OutDisc rimPt ∧ (∀ p ∈ inter quad ∩ hor.side, p.1 0 < 0) ∧
    inter quad ∩ hor.side ∉ F OutDisc rimPt ∧
    (∀ s : ℚ, 0 < s → inter quad ∩ (hcut OutDisc ![0, 1] s).opp ∉ F OutDisc rimPt) ∧
    inter quad ∩ inn.side ∈ F OutDisc rimPt ∧ inter quad ∩ hor.side ∩ out.side = ∅ := by
  have key : ∀ p ∈ inter quad ∩ hor.side, p.1 0 < 0 := by
    rintro p ⟨h1, h2⟩
    obtain ⟨h3, _, h5, h6⟩ := mem_quad.1 h1
    have h7 := mem_hor.1 h2
    have h8 := outside_disc p
    by_contra h9
    push Not at h9
    nlinarith
  have hin : ∀ M : List (Cut OutDisc), (∀ c ∈ M, c ∈ (affSpace OutDisc).W) →
      (∀ t : ℚ, ∀ ht : 0 < t, t < 1 / 4 → rimNear 1 t (by norm_num) ht ∈ inter M) →
      inter quad ∩ inter M ∈ F OutDisc rimPt := fun M hM h =>
    mem_F_of quad_mem hM (fun p hp => quad_bdd hp) (by norm_num) fun t ht h' => ⟨mem_quad.2 (by
      have h1 : (0 : ℝ) < t := by exact_mod_cast ht
      have h2 : (t : ℝ) < 1 / 4 := cast_quarter h'
      rw [rimNear_one, rimNear_zero]; push_cast
      refine ⟨le_rfl, ?_, ?_, ?_⟩ <;> linarith), h t ht h'⟩
  refine ⟨?_, key, not_rim fun p hp => (key p hp).le, fun s hs h => ?_, ?_, ?_⟩
  · have := hin [] (by simp) (by simp)
    rwa [inter_nil, inter_univ] at this
  · have h1 := closure_side_ge (fun p (hp : p ∈ _ ∩ (hcut OutDisc ![0, 1] s).opp) => hp.2) h.2
    rw [lin_two] at h1
    have h2 : (0 : ℝ) < s := by exact_mod_cast hs
    simp [rimPt] at h1
    linarith
  · rw [← inter_one inn]
    refine hin _ (by simpa using inn_out.inner_mem) fun t ht h => ?_
    rw [inter_one, mem_inn, rimNear_zero]; norm_num
  · refine eq_empty_of_forall_notMem fun p ⟨hp, h⟩ => ?_
    linarith [key p hp, mem_out.1 h]

/-! ### Proposition 8.12, the number of steps down to a point -/

variable {ι : Type*} [Fintype ι]

/-- `B` is a nonempty proper middle of `A`. -/
def MiddleStep (A B : Set (ι → ℤ)) : Prop :=
  ∃ C ∈ (latSpace ι).W, B = A ∩ (C.side ∩ C.opp) ∧ B.Nonempty ∧ B ≠ A

/-- `A` is reached from the whole lattice by `n` successive middles. -/
inductive Reached : ℕ → Set (ι → ℤ) → Prop
  | start : Reached 0 univ
  | step {n A B} : Reached n A → MiddleStep A B → Reached (n + 1) B

/-- The points with the coordinates of `p` at the indices in `J`. -/
def latFlat (J : Finset ι) (p : ι → ℤ) : Set (ι → ℤ) := {z | ∀ i ∈ J, z i = p i}

omit [Fintype ι] in
theorem middle_eq {C : Cut (ι → ℤ)} (hC : C ∈ (latSpace ι).W) :
    ∃ i h, C.side ∩ C.opp = {z | 2 * z i = h} := by
  obtain ⟨i, h, rfl | rfl⟩ := hC
  · exact ⟨i, h, by ext z; exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩⟩
  · exact ⟨i, h, by ext z; exact ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩⟩

omit [Fintype ι] in
theorem middleStep_flat {J : Finset ι} {p : ι → ℤ} {B : Set (ι → ℤ)}
    (h : MiddleStep (latFlat J p) B) : ∃ (i : ι) (hi : i ∉ J) (q : ι → ℤ),
      B = latFlat (J.cons i hi) q := by
  classical
  obtain ⟨C, hC, rfl, ⟨q, hq, hq'⟩, hne⟩ := h
  obtain ⟨i, h, e⟩ := middle_eq hC
  rw [e] at hq' hne ⊢
  have hq' : 2 * q i = h := hq'
  subst hq'
  have hi : i ∉ J := fun hi => hne (inter_eq_left.2 fun z hz => by
    change 2 * z i = 2 * q i; rw [hz i hi, hq i hi])
  refine ⟨i, hi, q, ?_⟩
  ext z
  simp only [mem_inter_iff, latFlat, mem_ofPred_eq, Finset.mem_cons, forall_eq_or_imp]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by omega, fun j hj => (h1 j hj).trans (hq j hj).symm⟩
  · rintro ⟨h1, h2⟩; exact ⟨fun j hj => (h2 j hj).trans (hq j hj), by rw [h1]⟩

omit [Fintype ι] in
theorem reached_flat {n : ℕ} {A : Set (ι → ℤ)} (h : Reached n A) :
    ∃ J p, J.card = n ∧ A = latFlat J p := by
  induction h with
  | start => exact ⟨∅, 0, rfl, by simp [latFlat]⟩
  | step _ hs ih =>
    obtain ⟨J, p, hJ, rfl⟩ := ih
    obtain ⟨i, hi, q, rfl⟩ := middleStep_flat hs
    exact ⟨_, q, by rw [Finset.card_cons, hJ], rfl⟩

/-- Proposition 8.12, last claim: successive nonempty proper middles reach a point after exactly
`k` steps.  After fewer steps there is always another middle, and after `k` steps there is none. -/
theorem lattice_steps {n : ℕ} {A : Set (ι → ℤ)} (h : Reached n A) :
    n ≤ Fintype.card ι ∧ ((∃ p, A = {p}) ↔ n = Fintype.card ι) ∧
      ((∃ B, MiddleStep A B) ↔ n < Fintype.card ι) := by
  classical
  obtain ⟨J, p, rfl, rfl⟩ := reached_flat h
  have hle : J.card ≤ Fintype.card ι := Finset.card_le_univ J
  have hfull : J.card = Fintype.card ι ↔ J = Finset.univ := Finset.card_eq_iff_eq_univ J
  refine ⟨hle, ?_, ?_⟩
  · rw [hfull]
    constructor
    · rintro ⟨q, hq⟩
      by_contra hne
      obtain ⟨i, hi⟩ : ∃ i, i ∉ J := by
        by_contra hc; push Not at hc; exact hne (Finset.eq_univ_iff_forall.2 hc)
      have h1 : p ∈ latFlat J p := fun _ _ => rfl
      have h2 : Function.update p i (p i + 1) ∈ latFlat J p := fun j hj => by
        rw [Function.update_of_ne]; rintro rfl; exact hi hj
      rw [hq] at h1 h2
      have := congrFun (h1.trans h2.symm : p = _) i
      simp at this
    · rintro rfl
      exact ⟨p, by ext z; simp [latFlat, funext_iff]⟩
  · constructor
    · rintro ⟨B, hB⟩
      obtain ⟨i, hi, _⟩ := middleStep_flat hB
      exact Finset.card_lt_univ_of_notMem hi
    · intro hlt
      obtain ⟨i, hi⟩ : ∃ i, i ∉ J := by
        by_contra hc; push Not at hc
        exact hlt.ne (hfull.2 (Finset.eq_univ_iff_forall.2 hc))
      refine ⟨_, half i (2 * p i), half_mem _ _, rfl, ⟨p, fun _ _ => rfl, le_refl (2 * p i), le_refl (2 * p i)⟩,
        fun e => ?_⟩
      have h2 : Function.update p i (p i + 1) ∈ latFlat J p := fun j hj => by
        rw [Function.update_of_ne]; rintro rfl; exact hi hj
      rw [← e] at h2
      have h3 : 2 * Function.update p i (p i + 1) i ≤ 2 * p i := h2.2.1
      simp at h3

end LinearStructures.Walls
