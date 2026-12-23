import LinearStructures.WallSpace

/-!
# The lattice (Section 8.6)

Proposition 8.11: with all induced paths of the lattice as lines, or with all simple arcs of a
real vector space of dimension at least two, there is no wall.  Proposition 8.12: with coordinate walls
at integer and half-integer levels the locating families of the lattice are its points.
-/

namespace LinearStructures.Walls

open Set

section Paths

variable {ι : Type*} [Fintype ι]

/-- The shortest path distance of the lattice. -/
def ell (p q : ι → ℤ) : ℤ := ∑ i, |p i - q i|

/-- Lattice neighbors. -/
def Nbr (p q : ι → ℤ) : Prop := ell p q = 1

/-- A finite path `f 0, …, f n` of lattice neighbors in which no two vertices coincide or are
neighbors unless they are consecutive.  Its vertex set is a closed line of Example 2.5. -/
def Induced (n : ℕ) (f : ℕ → ι → ℤ) : Prop :=
  (∀ i < n, Nbr (f i) (f (i + 1))) ∧ ∀ i j, i + 1 < j → j ≤ n → f i ≠ f j ∧ ¬ Nbr (f i) (f j)

/-- Convexity for these paths. -/
def PathConvex (A : Set (ι → ℤ)) : Prop :=
  ∀ n f, Induced n f → f 0 ∈ A → f n ∈ A → ∀ i ≤ n, f i ∈ A

theorem ell_comm (p q : ι → ℤ) : ell p q = ell q p := by simp only [ell, abs_sub_comm]

variable [DecidableEq ι]

/-- The points of a coordinate plane. -/
def pl (c : ι → ℤ) (i j : ι) (x y : ℤ) : ι → ℤ := c + Pi.single i x + Pi.single j y

theorem ell_pl (c : ι → ℤ) {i j : ι} (h : i ≠ j) (x y x' y' : ℤ) :
    ell (pl c i j x y) (pl c i j x' y') = |x - x'| + |y - y'| := by
  have e : ∀ k, |pl c i j x y k - pl c i j x' y' k| =
      (if k = i then |x - x'| else 0) + (if k = j then |y - y'| else 0) := by
    intro k
    simp only [pl, Pi.add_apply, Pi.single_apply]
    by_cases h1 : k = i
    · subst h1; simp [h]
    · by_cases h2 : k = j
      · subst h2; simp [h1]
      · simp [h1, h2]
  simp only [ell, e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem pl_inj (c : ι → ℤ) {i j : ι} (h : i ≠ j) {x y x' y' : ℤ}
    (e : pl c i j x y = pl c i j x' y') : x = x' ∧ y = y' := by
  have h1 := ell_pl c h x y x' y'
  rw [e, ell_pl c h] at h1
  simp only [sub_self, abs_zero, add_zero] at h1
  have h2 := abs_nonneg (x - x')
  have h3 := abs_nonneg (y - y')
  exact ⟨sub_eq_zero.1 (abs_eq_zero.1 (by omega)), sub_eq_zero.1 (abs_eq_zero.1 (by omega))⟩

/-- A path in a coordinate plane. -/
theorem induced_pl (c : ι → ℤ) {i j : ι} (h : i ≠ j) (n : ℕ) (x y : ℕ → ℤ)
    (h1 : ∀ k < n, |x k - x (k + 1)| + |y k - y (k + 1)| = 1)
    (h2 : ∀ k l, k + 1 < l → l ≤ n → 1 < |x k - x l| + |y k - y l|) :
    Induced n fun k => pl c i j (x k) (y k) := by
  refine ⟨fun k hk => by rw [Nbr, ell_pl c h]; exact h1 k hk, fun k l hk hl => ⟨fun e => ?_, ?_⟩⟩
  · obtain ⟨e1, e2⟩ := pl_inj c h e
    have := h2 k l hk hl
    simp [e1, e2] at this
  · rw [Nbr, ell_pl c h]; exact (h2 k l hk hl).ne'

theorem shift_mem {A : Set (ι → ℤ)}
    (hA : ∀ p ∈ A, ∀ i, p + Pi.single i 1 ∈ A ∧ p + Pi.single i (-1) ∈ A) {p : ι → ℤ}
    (hp : p ∈ A) (q : ι → ℤ) : q ∈ A := by
  have h1 : ∀ p ∈ A, ∀ i (m : ℤ), p + Pi.single i m ∈ A := by
    intro p hp i m
    induction m using Int.induction_on with
    | zero => simpa using hp
    | succ n ih =>
      have := (hA _ ih i).1
      rwa [add_assoc, ← Pi.single_add] at this
    | pred n ih =>
      have := (hA _ ih i).2
      rwa [add_assoc, ← Pi.single_add, ← sub_eq_add_neg] at this
  have h2 : ∀ s : Finset ι, p + ∑ i ∈ s, Pi.single i (q i - p i) ∈ A := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using hp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, add_comm (Pi.single a _), ← add_assoc]
      exact h1 _ ih a _
  have h3 := h2 Finset.univ
  rwa [show (∑ i, Pi.single i (q i - p i) : ι → ℤ) = q - p from
    Finset.univ_sum_single (q - p), add_sub_cancel] at h3

/-- Proposition 8.11 for the lattice: it is not the union of two disjoint nonempty convex
sets.  A wall would give the two convex sets `oppᶜ` and `opp`. -/
theorem no_lattice_wall [Nontrivial ι] :
    ¬ ∃ A : Set (ι → ℤ), A.Nonempty ∧ Aᶜ.Nonempty ∧ PathConvex A ∧ PathConvex Aᶜ := by
  rintro ⟨A, ⟨p, hp⟩, ⟨q, hq⟩, hA, hA'⟩
  -- an edge crossing the partition
  obtain ⟨c, hc, i, s, hs, hd⟩ : ∃ c ∈ A, ∃ i, ∃ s : ℤ, |s| = 1 ∧ c + Pi.single i s ∉ A := by
    by_contra hcon
    push Not at hcon
    exact hq (shift_mem (fun p hp i => ⟨hcon p hp i 1 (by simp), hcon p hp i (-1) (by simp)⟩) hp q)
  obtain ⟨j, hj⟩ := exists_ne i
  have hij : i ≠ j := hj.symm
  -- `x` is the coordinate along the edge, `y` along the perpendicular direction
  have hc0 : pl c i j 0 0 ∈ A := by simpa [pl] using hc
  have hd0 : pl c i j s 0 ∉ A := by simpa [pl] using hd
  have hs' : s = 1 ∨ s = -1 := by rcases abs_eq (by norm_num : (0:ℤ) ≤ 1) |>.1 hs with h | h <;> simp [h]
  have three : ∀ {B : Set (ι → ℤ)}, PathConvex B → ∀ x₀ y₀ x₁ y₁ x₂ y₂ : ℤ,
      |x₀ - x₁| + |y₀ - y₁| = 1 → |x₁ - x₂| + |y₁ - y₂| = 1 → 1 < |x₀ - x₂| + |y₀ - y₂| →
      pl c i j x₀ y₀ ∈ B → pl c i j x₂ y₂ ∈ B → pl c i j x₁ y₁ ∈ B := by
    intro B hB x₀ y₀ x₁ y₁ x₂ y₂ h1 h2 h3 h4 h5
    have := hB 2 _ (induced_pl c hij 2 (fun k => if k = 0 then x₀ else if k = 1 then x₁ else x₂)
      (fun k => if k = 0 then y₀ else if k = 1 then y₁ else y₂) (by
        intro k hk
        interval_cases k
        · simpa using h1
        · simpa using h2) (by
        intro k l hk hl
        obtain ⟨rfl, rfl⟩ : k = 0 ∧ l = 2 := by omega
        simpa using h3)) (by simpa using h4) (by simpa using h5) 1 (by norm_num)
    simpa using this
  have step : ∀ y : ℤ, pl c i j 0 y ∈ A → pl c i j s y ∉ A →
      pl c i j 0 (y + 1) ∈ A ∧ pl c i j s (y + 1) ∉ A := by
    intro y h1 h2
    constructor
    · by_contra h3
      refine three hA' s y 0 y 0 (y + 1) ?_ ?_ ?_ h2 h3 h1 <;>
        rcases hs' with rfl | rfl <;> norm_num
    · intro h3
      refine h2 (three hA 0 y s y s (y + 1) ?_ ?_ ?_ h1 h3) <;>
        rcases hs' with rfl | rfl <;> norm_num
  obtain ⟨h1, h2⟩ := step 0 hc0 hd0
  obtain ⟨h3, h4⟩ := step _ h1 h2
  norm_num at h3
  have := hA 4 _ (induced_pl c hij 4 (fun k => if k = 0 then 0 else if k = 4 then 0 else s)
    (fun k => if k = 0 then 0 else if k = 1 then 0 else if k = 2 then 1 else 2) (by
      intro k hk
      interval_cases k <;> rcases hs' with rfl | rfl <;> norm_num) (by
      intro k l hk hl
      have hk' : k ≤ 2 := by omega
      interval_cases k <;> interval_cases l <;> rcases hs' with rfl | rfl <;> norm_num))
    (by simpa using hc0) (by simpa using h3) 1 (by norm_num)
  exact hd0 (by simpa using this)

end Paths

/-! ### Arcs in a real vector space -/

section Arcs

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E]

/-- Convexity for simple arcs: an arc with both ends in `A` stays in `A`. -/
def ArcConvex (A : Set E) : Prop :=
  ∀ γ : ℝ → E, ContinuousOn γ (Icc 0 1) → InjOn γ (Icc 0 1) → γ 0 ∈ A → γ 1 ∈ A →
    ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ A

/-- The arc `a, c, b` with a corner at `c`. -/
theorem ArcConvex.corner {A : Set E} (hA : ArcConvex A) {a b c : E}
    (h : LinearIndependent ℝ ![a - c, b - c]) (ha : a ∈ A) (hb : b ∈ A) : c ∈ A := by
  let γ : ℝ → E := fun t => c + (max (1 - 2 * t) 0) • (a - c) + (max (2 * t - 1) 0) • (b - c)
  have hli : ∀ x y : ℝ, x • (a - c) + y • (b - c) = 0 → x = 0 ∧ y = 0 := fun x y h' =>
    LinearIndependent.pair_iff.1 h x y h'
  have h1 := hA γ (Continuous.continuousOn (by fun_prop)) (fun t _ t' _ e => by
    have e' : (max (1 - 2 * t) 0 - max (1 - 2 * t') 0) • (a - c) +
        (max (2 * t - 1) 0 - max (2 * t' - 1) 0) • (b - c) = 0 := by
      simp only [γ, add_assoc, add_right_inj] at e
      rw [sub_smul, sub_smul, ← sub_eq_zero.2 e]; abel
    obtain ⟨e1, e2⟩ := hli _ _ e'
    rcases le_total (1 - 2 * t) 0 with h1 | h1 <;> rcases le_total (1 - 2 * t') 0 with h2 | h2
    all_goals
      first
      | rw [max_eq_right h1] at e1
      | rw [max_eq_left h1] at e1
    all_goals
      first
      | rw [max_eq_right h2] at e1
      | rw [max_eq_left h2] at e1
    · rw [max_eq_left (by linarith), max_eq_left (by linarith)] at e2; linarith
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)] at e2; linarith
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)] at e2; linarith
    · linarith) (by simpa [γ] using ha) (by norm_num [γ]; exact hb) (1 / 2) (by norm_num)
  simpa [γ] using h1

theorem ArcConvex.segment {A : Set E} (hA : ArcConvex A) {a b : E} (hne : a ≠ b) (ha : a ∈ A)
    (hb : b ∈ A) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : a + t • (b - a) ∈ A := by
  refine hA (fun t => a + t • (b - a)) (Continuous.continuousOn (by fun_prop)) (fun t _ t' _ e => ?_)
    (by simpa using ha) (by simpa using hb) t ht
  simp only [add_right_inj] at e
  exact smul_left_injective ℝ (sub_ne_zero.2 hne.symm) e

/-- Proposition 8.11 for the simple arcs of a real space of dimension at least two. -/
theorem no_arc_wall (hE : ∀ v : E, ∃ w : E, v ≠ 0 → LinearIndependent ℝ ![v, w]) :
    ¬ ∃ A : Set E, A.Nonempty ∧ Aᶜ.Nonempty ∧ ArcConvex A ∧ ArcConvex Aᶜ := by
  -- a convex part with two points is everything
  have key : ∀ A : Set E, ArcConvex A → ArcConvex Aᶜ → ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ∀ c, c ∈ A := by
    intro A hA hA' a ha b hb hab c
    by_contra hc
    have hca : c - a ≠ 0 := sub_ne_zero.2 fun e => hc (e ▸ ha)
    have hba : b - a ≠ 0 := sub_ne_zero.2 hab.symm
    obtain ⟨w, hw⟩ := hE (b - a)
    have hw := hw hba
    -- a point off the line `a b`
    have hd : a + w ∈ A := by
      refine hA.corner (a := a) (b := b) ?_ ha hb
      rw [LinearIndependent.pair_iff] at hw ⊢
      intro x y h
      have := hw y (-(x + y)) (by rw [← h]; module)
      constructor <;> linarith [this.1, this.2]
    by_cases hcl : LinearIndependent ℝ ![b - a, c - a]
    · refine hc (hA.corner (a := a) (b := b) ?_ ha hb)
      rw [LinearIndependent.pair_iff] at hcl ⊢
      intro x y h
      have := hcl y (-(x + y)) (by rw [← h]; module)
      constructor <;> linarith [this.1, this.2]
    · -- `c` is on the line, so not on the line from `a` to the new point
      obtain ⟨r, hr⟩ : ∃ r : ℝ, r • (b - a) = c - a := by
        by_contra h
        push Not at h
        exact hcl ((LinearIndependent.pair_iff' hba).2 h)
      refine hc (hA.corner (a := a) (b := a + w) ?_ ha hd)
      rw [LinearIndependent.pair_iff] at hw ⊢
      intro x y h
      have hr0 : r ≠ 0 := fun e => hca (by rw [← hr, e, zero_smul])
      have := hw (-(x + y) * r) y (by rw [← h, mul_smul, hr]; module)
      have h1 := (mul_eq_zero.1 this.1).resolve_right hr0
      exact ⟨by linarith [this.2], this.2⟩
  rintro ⟨A, ⟨a, ha⟩, ⟨b, hb⟩, hA, hA'⟩
  have hab : b - a ≠ 0 := sub_ne_zero.2 fun e => hb (e ▸ ha)
  obtain ⟨w, hw⟩ := hE (b - a)
  have hw := (LinearIndependent.pair_iff.1 (hw hab))
  by_cases h : a + w ∈ A
  · refine hb (key A hA hA' a ha _ h (fun e => ?_) b)
    have := hw 0 1 (by simpa using e)
    norm_num at this
  · refine key Aᶜ hA' (by rwa [compl_compl]) b hb _ h (fun e => ?_) a ha
    have := hw 1 (-1) (by rw [e]; module)
    norm_num at this

end Arcs

/-! ### Coordinate walls at integer and half-integer levels -/

section Coord

variable {ι : Type*}

/-- The cut at level `h / 2` in coordinate `i`. -/
def half (i : ι) (h : ℤ) : Cut (ι → ℤ) :=
  ⟨{z | 2 * z i ≤ h}, {z | h ≤ 2 * z i}, fun z => le_total (2 * z i) h⟩

/-- The walls of Proposition 8.12.  Bounded means finite. -/
def latSpace (ι : Type*) : Space (ι → ℤ) where
  W := {c | ∃ i h, c = half i h ∨ c = (half i h).flip}
  flip := by
    rintro c ⟨i, h, rfl | rfl⟩
    · exact ⟨i, h, .inr rfl⟩
    · exact ⟨i, h, .inl rfl⟩
  Bdd := Set.Finite
  mono := fun _ _ h hB => hB.subset h

theorem half_mem (i : ι) (h : ℤ) : half i h ∈ (latSpace ι).W := ⟨i, h, .inl rfl⟩
theorem half_flip_mem (i : ι) (h : ℤ) : (half i h).flip ∈ (latSpace ι).W := ⟨i, h, .inr rfl⟩

/-- Consecutive levels form a guard, even though between an integer and the next half-integer
level the two closed sides have the same vertices. -/
theorem half_prec (i : ι) (h : ℤ) : Prec (latSpace ι).W (half i h) (half i (h + 1)) := by
  classical
  refine ⟨half_mem _ _, half_mem _ _, fun e => ?_, fun p hp hq => ?_⟩
  · have hs := congrArg Cut.side e
    have ho := congrArg Cut.opp e
    rcases Int.even_or_odd' h with ⟨m, rfl | rfl⟩
    · have : (fun _ => m : ι → ℤ) ∈ (half i (2 * m)).opp := le_refl (2 * m)
      rw [ho] at this
      have : 2 * m + 1 ≤ 2 * m := this
      omega
    · have : (fun _ => m + 1 : ι → ℤ) ∈ (half i (2 * m + 1 + 1)).side := by
        change 2 * (m + 1) ≤ _; omega
      rw [← hs] at this
      have : 2 * (m + 1) ≤ 2 * m + 1 := this
      omega
  · have h1 : 2 * p i ≤ h := hp
    have h2 : h + 1 ≤ 2 * p i := hq
    omega

variable [Fintype ι]

/-- The sides cutting out the single point `p`. -/
noncomputable def cell (p : ι → ℤ) : List (Cut (ι → ℤ)) :=
  (Finset.univ : Finset ι).toList.flatMap fun i =>
    [half i (2 * p i + 1), (half i (2 * p i - 1)).flip]

theorem mem_cell {p : ι → ℤ} {c : Cut (ι → ℤ)} :
    c ∈ cell p ↔ ∃ i, c = half i (2 * p i + 1) ∨ c = (half i (2 * p i - 1)).flip := by
  simp [cell]

theorem inter_cell (p : ι → ℤ) : inter (cell p) = {p} := by
  ext z
  rw [mem_singleton_iff]
  constructor
  · intro h
    funext i
    have h1 : 2 * z i ≤ 2 * p i + 1 := h _ (mem_cell.2 ⟨i, .inl rfl⟩)
    have h2 : 2 * p i - 1 ≤ 2 * z i := h _ (mem_cell.2 ⟨i, .inr rfl⟩)
    omega
  · rintro rfl c hc
    obtain ⟨i, rfl | rfl⟩ := mem_cell.1 hc
    · change 2 * z i ≤ 2 * z i + 1; omega
    · change 2 * z i - 1 ≤ 2 * z i; omega

theorem cell_mem {p : ι → ℤ} : ∀ c ∈ cell p, c ∈ (latSpace ι).W := by
  intro c hc
  obtain ⟨i, rfl | rfl⟩ := mem_cell.1 hc
  · exact half_mem _ _
  · exact half_flip_mem _ _

theorem singleton_box (p : ι → ℤ) : {p} ∈ (latSpace ι).Box :=
  ⟨singleton_nonempty p, finite_singleton p, cell p, cell_mem, (inter_cell p).symm⟩

omit [Fintype ι] in
theorem lat_oneGuard (p : ι → ℤ) : OneGuard (latSpace ι) (pointFam (latSpace ι) p) := by
  rintro K hK _ ⟨i, h, rfl | rfl⟩ hne hn
  · have hp : ¬ 2 * p i ≤ h := fun hp => hn ⟨Space.box_side hK.1 (half_mem i h) hne, hK.2, hp⟩
    have hpD : p ∈ (half i (2 * p i)).flip.side := le_refl (2 * p i)
    refine ⟨(half i (2 * p i)).flip, (half i (2 * p i - 1)).flip, ?_,
      ⟨Space.box_side hK.1 (half_flip_mem _ _) ⟨p, hK.2, hpD⟩, hK.2, hpD⟩, ?_⟩
    · have := half_prec i (2 * p i - 1)
      rw [sub_add_cancel] at this
      exact Space.prec_flip this
    · rw [eq_empty_iff_forall_notMem]
      rintro z ⟨⟨_, h1⟩, h2⟩
      have h1 : 2 * z i ≤ h := h1
      have h2 : 2 * p i - 1 ≤ 2 * z i := h2
      omega
  · have hp : ¬ h ≤ 2 * p i := fun hp => hn ⟨Space.box_side hK.1 (half_flip_mem i h) hne, hK.2, hp⟩
    have hpD : p ∈ (half i (2 * p i)).side := le_refl (2 * p i)
    refine ⟨half i (2 * p i), half i (2 * p i + 1), half_prec _ _,
      ⟨Space.box_side hK.1 (half_mem _ _) ⟨p, hK.2, hpD⟩, hK.2, hpD⟩, ?_⟩
    rw [eq_empty_iff_forall_notMem]
    rintro z ⟨⟨_, h1⟩, h2⟩
    have h1 : h ≤ 2 * z i := h1
    have h2 : 2 * z i ≤ 2 * p i + 1 := h2
    omega

/-- Proposition 8.12: the locating families of the lattice are its points, with one guard. -/
theorem lattice_points {x : Set (Set (ι → ℤ))} :
    (latSpace ι).Loc x ↔ ∃ p, x = pointFam (latSpace ι) p := by
  constructor
  · intro hx
    obtain ⟨M, hM⟩ := hx.existence
    have hfin : M.Finite := (hx.boxes hM).2.1
    have key : ∀ i, ∃ m : ℤ, Witness x (half i (2 * m)).side ∧ Witness x (half i (2 * m)).opp := by
      intro i
      obtain ⟨B, hB⟩ := (hfin.image fun z => z i).bddBelow
      obtain ⟨B', hB'⟩ := (hfin.image fun z => z i).bddAbove
      have hne : ∃ m, Witness x (half i (2 * m + 1)).side := ⟨B', M, hM, fun z hz => by
        have : z i ≤ B' := hB' ⟨z, hz, rfl⟩
        change 2 * z i ≤ _; omega⟩
      have hbd : ∀ m, Witness x (half i (2 * m + 1)).side → B ≤ m := by
        intro m hm
        by_contra hlt
        refine hx.not_both (half_prec i (2 * m + 1)) hm ⟨M, hM, fun z hz => ?_⟩
        have : B ≤ z i := hB ⟨z, hz, rfl⟩
        change _ ≤ 2 * z i; omega
      obtain ⟨m, hm, hmin⟩ := Int.exists_least_of_bdd ⟨B, hbd⟩ hne
      refine ⟨m, ?_, ?_⟩
      · obtain ⟨J, hJ, hs⟩ := hm
        exact ⟨J, hJ, fun z hz => by
          have : 2 * z i ≤ 2 * m + 1 := hs hz
          change 2 * z i ≤ 2 * m; omega⟩
      · obtain ⟨J, hJ, hs⟩ := (hx.witness (latSpace ι).geometry
          (half_mem i (2 * (m - 1) + 1))).resolve_left fun h => by
            have := hmin _ h; omega
        exact ⟨J, hJ, fun z hz => by
          have : 2 * (m - 1) + 1 ≤ 2 * z i := hs hz
          change 2 * m ≤ 2 * z i; omega⟩
    choose p hp1 hp2 using key
    have hcut : ∀ K ∈ x, K ∩ {p} ∈ x := by
      intro K hK
      rw [← inter_cell p]
      refine hx.cuts hK cell_mem fun c hc => ?_
      obtain ⟨i, rfl | rfl⟩ := mem_cell.1 hc
      · exact hx.not_both (half_prec i (2 * p i)) (hp1 i)
      · have := half_prec i (2 * p i - 1)
        rw [sub_add_cancel] at this
        exact hx.not_both (Space.prec_flip this) (hp2 i)
    refine ⟨p, Subset.antisymm (fun K hK => ⟨hx.boxes hK, ?_⟩) fun K hK => ?_⟩
    · obtain ⟨z, hz, rfl⟩ := (hx.boxes (hcut K hK)).1
      exact hz
    · exact hx.mono (hcut M hM) hK.1 (inter_subset_right.trans (singleton_subset_iff.2 hK.2))
  · rintro ⟨p, rfl⟩
    exact
      { boxes := fun _ h => h.1
        existence := ⟨{p}, singleton_box p, rfl⟩
        consistency := fun _ hJ _ hL h => ⟨hL, h hJ.2⟩
        singular := by
          rintro g ⟨⟨J, hJ, hJs⟩, -⟩ ⟨-, K, hK, hKs⟩
          exact g.gap p (hJs hJ.2) (hKs hK.2)
        refinement := fun _ hK _ hc hne => (lat_oneGuard p).refinement hK hc hne }

end Coord

end LinearStructures.Walls
