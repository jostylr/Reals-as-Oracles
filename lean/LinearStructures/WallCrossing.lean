import LinearStructures.WallCoord
import LinearStructures.WallAffine

/-!
# Fewer directions, and two lines that may or may not cross (Examples 10.4 and 10.5)
-/

namespace LinearStructures.Walls

open Set Topology Filter

/-! ### Example 10.4 -/

/-- The dyadic levels. -/
def dyadics : Set ℝ := {s | ∃ (m : ℤ) (n : ℕ), s = m / 2 ^ n}

theorem levels_dyadics : Levels dyadics where
  countable := by
    have : dyadics = range fun z : ℤ × ℕ => (z.1 : ℝ) / 2 ^ z.2 := by
      ext s; exact ⟨fun ⟨m, n, h⟩ => ⟨(m, n), h.symm⟩, fun ⟨z, h⟩ => ⟨z.1, z.2, h.symm⟩⟩
    rw [this]; exact countable_range _
  dense := by
    refine dense_of_exists_between fun a b hab => ?_
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / (b - a)) (one_lt_two (α := ℝ))
    have h2 : (0 : ℝ) < 2 ^ n := by positivity
    rw [div_lt_iff₀ (by linarith)] at hn
    refine ⟨((⌊a * 2 ^ n⌋ + 1 : ℤ) : ℝ) / 2 ^ n, ⟨_, n, rfl⟩, ?_, ?_⟩
    · rw [lt_div_iff₀ h2]; push_cast; exact Int.lt_floor_add_one _
    · rw [div_lt_iff₀ h2]; push_cast; linarith [Int.floor_le (a * 2 ^ n)]
  neg := by rintro _ ⟨m, n, rfl⟩; exact ⟨-m, n, by push_cast; ring⟩

/-- The rational levels. -/
def ratLevels : Set ℝ := range ((↑) : ℚ → ℝ)

theorem levels_rat : Levels ratLevels where
  countable := countable_range _
  dense := Rat.denseRange_cast
  neg := by rintro _ ⟨q, rfl⟩; exact ⟨-q, by push_cast; rfl⟩

section Coordinates

variable {ι : Type*} [Fintype ι] {S : Set (ι → ℝ)}

/-- The coordinates of a set of points of `ℝⁿ`. -/
def coords (S : Set (ι → ℝ)) : S → ι → ℝ := Subtype.val

/-- The coefficients of a signed coordinate. -/
def sgn [DecidableEq ι] (b : Bool) (k : ι) : ι → ℚ := Pi.single k (if b then 1 else -1)

omit [Fintype ι] in
theorem sgn_ne [DecidableEq ι] (b : Bool) (k : ι) : sgn b k ≠ 0 := by
  cases b
  · exact single_ne k (by simp)
  · exact single_ne k (by simp)

theorem lin_sgn [DecidableEq ι] (b : Bool) (k : ι) (p : S) :
    lin (sgn b k) p.1 = sv (coords S) b k p := by
  rw [sgn, lin_single]; cases b <;> simp [sv, coords]

theorem coords_dense [Nontrivial ι] (hS : Tails S) : DenseValues (coords S) := by
  classical
  intro k s t hst
  obtain ⟨m, h1, h2⟩ := exists_rat_btwn hst
  obtain ⟨p, hp⟩ := hS.level (sgn_ne true k) m
  rw [lin_sgn] at hp
  have hp : p.1 k = m := by simpa [sv, coords] using hp
  exact ⟨p, by change s < p.1 k ∧ p.1 k < t; rw [hp]; exact ⟨h1, h2⟩⟩

theorem coords_room [Nontrivial ι] (hS : Tails S) (L : Set ℝ) : Room (coords S) L := by
  classical
  intro b k s hs b' k' t ht hne h
  have hd := coords_dense hS
  -- compare with rational levels: the two forms are positive multiples
  have key : ∃ r : ℝ, 0 < r ∧ ∀ z, lin (sgn b' k') z = r * lin (sgn b k) z := by
    obtain ⟨s₀, h1⟩ := exists_rat_lt s
    obtain ⟨t₀, h2⟩ := exists_rat_gt t
    obtain ⟨r, h3, h4, _⟩ := hS.prec_real (s := s₀) (t := t₀) (sgn_ne b k) (sgn_ne b' k')
      fun p hp => by
        rw [lin_sgn] at hp ⊢
        exact (h p (hp.trans h1.le)).trans h2
    exact ⟨r, h3, h4⟩
  obtain ⟨r, hr, h1⟩ := key
  have h2 := h1 (Pi.single k 1)
  simp only [sgn, lin_single, Pi.single_apply] at h2
  have hk : k' = k := by
    by_contra hk
    rw [ite_eq_right hk, mul_zero] at h2
    cases b <;> simp at h2 <;> first | exact hr.ne h2 | exact hr.ne' h2
  subst hk
  have hb : b = b' ∧ r = 1 := by
    cases b <;> cases b' <;> simp at h2 <;> first | exact ⟨rfl, by linarith⟩ | exact absurd h2 (by linarith)
  obtain ⟨rfl, -⟩ := hb
  have hst : s < t := by
    refine lt_of_le_of_ne ?_ fun e => hne ⟨rfl, rfl, e⟩
    by_contra hc
    obtain ⟨p, h3, h4⟩ := hd.sv b k' (not_le.1 hc)
    exact (h p h4.le).not_gt h3
  exact ⟨(s + t) / 2, by simp only [gt_iff_lt]; linarith, fun p hp => by linarith⟩

/-- Example 10.4: with coordinate walls at any countable dense symmetric set of levels, for example
the dyadic ones, the locating families are the points of the closure of `S`, the same completion
as with all rational affine walls. -/
theorem coordinate_guards [Nontrivial ι] (hS : Tails S) {L : Set ℝ} (hL : Levels L) :
    ∃ (h𝒮 : Good (coordSpace (coords S) hL)) (Φ : Fam (coordSpace (coords S) hL) ≃ₜ closure S),
      (∀ p : S, (Φ (h𝒮.old p) : ι → ℝ) = p.1) ∧
      ∃ Ψ : Fam (coordSpace (coords S) hL) ≃ₜ Fam (affSpace S),
        ∀ p, Ψ (h𝒮.old p) = hS.good.old p := by
  have hinj : Function.Injective (coords S) := Subtype.val_injective
  obtain ⟨Φ, hΦ⟩ := coord_homeo hL hinj (coords_dense hS) (coords_room hS L)
  have e : closure (range (coords S)) = closure S := by rw [coords, Subtype.range_coe]
  let Φ' := Φ.trans (Homeomorph.setCongr e)
  have h1 : ∀ p : S, (Φ' ((coord_good hL hinj (coords_dense hS) (coords_room hS L)).old p) :
      ι → ℝ) = p.1 := hΦ
  refine ⟨_, Φ', h1, Φ'.trans hS.homeo, fun p => ?_⟩
  have h2 : Φ' ((coord_good hL hinj (coords_dense hS) (coords_room hS L)).old p) =
      ⟨p.1, subset_closure p.2⟩ := Subtype.ext (h1 p)
  rw [Homeomorph.trans_apply, h2]
  exact Subtype.ext (F_old p)

end Coordinates

/-! ### Example 10.5 -/

/-- Two disjoint copies of the rational line: `(true, t)` is `A(t)` and `(false, t)` is `B(t)`. -/
abbrev TwoLines : Type := Bool × ℚ

/-- A coordinate `σ t + d` on each copy, with `σ = ±1`. -/
structure Slope {κ : Type*} (c : TwoLines → κ → ℝ) (σ : Bool → κ → Bool → ℝ) (d : Bool → κ → Bool → ℝ) :
    Prop where
  unit : ∀ b k x, σ b k x = 1 ∨ σ b k x = -1
  eq : ∀ b k x t, sv c b k (x, t) = σ b k x * (t : ℝ) + d b k x

theorem slope_le {σ σ' d d' s u : ℝ} (hσ : σ = 1 ∨ σ = -1) (hσ' : σ' = 1 ∨ σ' = -1)
    (h : ∀ t : ℚ, σ * t + d ≤ s → σ' * t + d' < u) :
    σ = σ' ∧ s - d ≤ u - d' ∧ ((∃ q : ℚ, s - d = q) → s - d < u - d') := by
  have h1 : σ = σ' := by
    rcases hσ with rfl | rfl <;> rcases hσ' with rfl | rfl
    · rfl
    · obtain ⟨q, hq⟩ := exists_rat_lt (min (s - d) (d' - u))
      have h1 := hq.trans_le (min_le_left _ _)
      have h2 := hq.trans_le (min_le_right _ _)
      have := h q (by linarith)
      linarith
    · obtain ⟨q, hq⟩ := exists_rat_gt (max (d - s) (u - d'))
      have h1 := (le_max_left _ _).trans_lt hq
      have h2 := (le_max_right _ _).trans_lt hq
      have := h q (by linarith)
      linarith
    · rfl
  subst h1
  refine ⟨rfl, ?_, ?_⟩
  · by_contra hc
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn (not_le.1 hc)
    rcases hσ with rfl | rfl
    · linarith [h q (by linarith)]
    · have := h (-q) (by push_cast; linarith)
      push_cast at this; linarith
  · rintro ⟨q, hq⟩
    rcases hσ with rfl | rfl
    · linarith [h q (by linarith)]
    · have := h (-q) (by push_cast; linarith)
      push_cast at this; linarith

/-- Room, from the strict inequality of the offsets on both copies. -/
theorem Slope.room {κ : Type*} {c : TwoLines → κ → ℝ} {σ d : Bool → κ → Bool → ℝ}
    (hc : Slope c σ d)
    (hstrict : ∀ b k (s : ℚ) b' k' (u : ℚ), ¬ (b = b' ∧ k = k' ∧ (s : ℝ) = u) →
      (∀ x, σ b k x = σ b' k' x) → (∀ x, (s : ℝ) - d b k x ≤ u - d b' k' x) →
      (∀ x, (∃ q : ℚ, (s : ℝ) - d b k x = q) → (s : ℝ) - d b k x < u - d b' k' x) →
      ∀ x, (s : ℝ) - d b k x < u - d b' k' x) : Room c ratLevels := by
  rintro b k _ ⟨s, rfl⟩ b' k' _ ⟨u, rfl⟩ hne h
  have h1 := fun x => slope_le (hc.unit b k x) (hc.unit b' k' x) (d := d b k x) (d' := d b' k' x)
    (s := s) (u := u) fun t ht => by
      have := h (x, t) (by rw [hc.eq]; exact ht)
      rwa [hc.eq] at this
  have h2 := hstrict b k s b' k' u hne (fun x => (h1 x).1) (fun x => (h1 x).2.1) fun x => (h1 x).2.2
  let δ := min ((u - d b' k' true) - (s - d b k true)) ((u - d b' k' false) - (s - d b k false))
  have hδ : 0 < δ := lt_min (by linarith [h2 true]) (by linarith [h2 false])
  have hδx : ∀ x, δ ≤ (u - d b' k' x) - (s - d b k x) := fun x => by
    cases x
    · exact min_le_right _ _
    · exact min_le_left _ _
  refine ⟨s + δ / 2, by simp only [gt_iff_lt]; linarith, ?_⟩
  rintro ⟨x, t⟩ hp
  rw [hc.eq] at hp ⊢
  rw [← (h1 x).1]
  linarith [hδx x]

/-- The coordinates `f, g`. -/
noncomputable def cFG (p : TwoLines) : Fin 2 → ℝ := ![p.2, if p.1 then p.2 - √2 else √2 - p.2]

/-- The coordinates `f, g, h`. -/
noncomputable def cFGH (p : TwoLines) : Fin 3 → ℝ :=
  ![p.2, if p.1 then p.2 - √2 else √2 - p.2, if p.1 then p.2 else p.2 + 1]

theorem sqrt_ne_rat (q : ℚ) : (q : ℝ) ≠ √2 := fun h => irrational_sqrt_two ⟨q, h⟩

theorem cFG_inj : Function.Injective cFG := by
  rintro ⟨x, s⟩ ⟨y, t⟩ h
  have h0 : (s : ℝ) = t := congrFun h 0
  have h1 : (if x then (s : ℝ) - √2 else √2 - s) = if y then (t : ℝ) - √2 else √2 - t := congrFun h 1
  have hst : s = t := by exact_mod_cast h0
  subst hst
  cases x <;> cases y <;> simp at h1 ⊢
  · exact sqrt_ne_rat s (by linarith)
  · exact sqrt_ne_rat s (by linarith)

theorem cFGH_inj : Function.Injective cFGH := fun p q h =>
  cFG_inj (funext fun k => by
    fin_cases k
    · exact congrFun h 0
    · exact congrFun h 1)

theorem dense_shift (e : ℝ) {s t : ℝ} (h : s < t) : ∃ q : ℚ, s < q + e ∧ (q : ℝ) + e < t := by
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show s - e < t - e by linarith)
  exact ⟨q, by linarith, by linarith⟩

theorem cFG_dense : DenseValues cFG := by
  intro k s t h
  fin_cases k
  · obtain ⟨q, h1, h2⟩ := dense_shift 0 h; exact ⟨(true, q), by constructor <;> simp [cFG] <;> linarith⟩
  · obtain ⟨q, h1, h2⟩ := dense_shift (-√2) h
    exact ⟨(true, q), by constructor <;> simp [cFG] <;> linarith⟩

theorem cFGH_dense : DenseValues cFGH := by
  intro k s t h
  fin_cases k
  · obtain ⟨q, h1, h2⟩ := dense_shift 0 h; exact ⟨(true, q), by constructor <;> simp [cFGH] <;> linarith⟩
  · obtain ⟨q, h1, h2⟩ := dense_shift (-√2) h
    exact ⟨(true, q), by constructor <;> simp [cFGH] <;> linarith⟩
  · obtain ⟨q, h1, h2⟩ := dense_shift 0 h; exact ⟨(true, q), by constructor <;> simp [cFGH] <;> linarith⟩

/-- Slopes and offsets of the coordinates. -/
def sl (b : Bool) (k : ℕ) (x : Bool) : ℝ :=
  (if b then 1 else -1) * (if k = 1 then (if x then 1 else -1) else 1)

noncomputable def of (b : Bool) (k : ℕ) (x : Bool) : ℝ :=
  (if b then 1 else -1) * (if k = 0 then 0 else if k = 1 then (if x then -√2 else √2)
    else if x then 0 else 1)

theorem strict_offsets {b : Bool} {k : ℕ} {s : ℚ} {b' : Bool} {k' : ℕ} {u : ℚ}
    (hne : ¬ (b = b' ∧ k = k' ∧ (s : ℝ) = u))
    (h1 : ∀ x, sl b k x = sl b' k' x) (h2 : ∀ x, (s : ℝ) - of b k x ≤ u - of b' k' x)
    (h3 : ∀ x, (∃ q : ℚ, (s : ℝ) - of b k x = q) → (s : ℝ) - of b k x < u - of b' k' x) (x : Bool) :
    (s : ℝ) - of b k x < u - of b' k' x := by
  by_cases hk : k = 1
  · subst hk
    have hk' : k' = 1 := by
      by_contra hk'
      have := h1 true; have := h1 false
      cases b <;> cases b' <;> simp [sl, hk'] at * <;> linarith
    subst hk'
    have hb : b = b' := by
      have := h1 true
      cases b <;> cases b' <;> simp [sl] at * <;> linarith
    subst hb
    refine lt_of_le_of_ne (h2 x) fun e => hne ⟨rfl, rfl, by linarith⟩
  · refine h3 x ?_
    cases b <;> cases x <;> by_cases hk0 : k = 0 <;> simp only [of, hk, hk0] <;>
      first
        | (refine ⟨s, ?_⟩; simp; done)
        | (refine ⟨s + 1, ?_⟩; simp; done)
        | exact ⟨s - 1, by simp⟩

theorem cFG_room : Room cFG ratLevels := by
  refine Slope.room (σ := fun b k x => sl b k x) (d := fun b k x => of b k x) ⟨?_, ?_⟩ ?_
  · intro b k x; cases b <;> cases x <;> simp only [sl] <;> split_ifs <;> simp_all
  · intro b k x t
    fin_cases k <;> cases b <;> cases x <;> simp [sv, cFG, sl, of] <;> ring
  · intro b k s b' k' u hne h1 h2 h3 x
    exact strict_offsets (fun h => hne ⟨h.1, Fin.ext h.2.1, h.2.2⟩) h1 h2 h3 x

theorem cFGH_room : Room cFGH ratLevels := by
  refine Slope.room (σ := fun b k x => sl b k x) (d := fun b k x => of b k x) ⟨?_, ?_⟩ ?_
  · intro b k x; cases b <;> cases x <;> simp only [sl] <;> split_ifs <;> simp_all
  · intro b k x t
    fin_cases k <;> cases b <;> cases x <;> simp [sv, cFGH, sl, of] <;> ring
  · intro b k s b' k' u hne h1 h2 h3 x
    exact strict_offsets (fun h => hne ⟨h.1, Fin.ext h.2.1, h.2.2⟩) h1 h2 h3 x

/-- The completed lines in the two coordinate systems. -/
noncomputable def lineFG (x : Bool) (u : ℝ) : Fin 2 → ℝ := ![u, if x then u - √2 else √2 - u]
noncomputable def lineFGH (x : Bool) (u : ℝ) : Fin 3 → ℝ :=
  ![u, if x then u - √2 else √2 - u, if x then u else u + 1]

theorem closure_two {κ : Type*} [Fintype κ] {c : TwoLines → κ → ℝ} {ln : Bool → ℝ → κ → ℝ}
    (hln : ∀ x, Continuous (ln x)) (k : κ) (hk : ∀ x u, ln x u k = u)
    (hc : ∀ x (t : ℚ), c (x, t) = ln x t) :
    closure (range c) = range (ln true) ∪ range (ln false) := by
  have hcl : ∀ x, IsClosed (range (ln x)) := fun x => by
    have : range (ln x) = {z | ln x (z k) = z} := by
      ext z
      exact ⟨by rintro ⟨u, rfl⟩; exact congrArg _ (hk x u), fun h => ⟨_, h⟩⟩
    rw [this]
    exact isClosed_eq ((hln x).comp (continuous_apply k)) continuous_id
  apply Subset.antisymm
  · refine closure_minimal ?_ ((hcl _).union (hcl _))
    rintro _ ⟨⟨x, t⟩, rfl⟩
    rw [hc]
    cases x
    · exact Or.inr ⟨_, rfl⟩
    · exact Or.inl ⟨_, rfl⟩
  · have : ∀ x, range (ln x) ⊆ closure (range c) := fun x => by
      rintro _ ⟨u, rfl⟩
      exact (Rat.denseRange_cast (𝕜 := ℝ)).induction_on (p := fun u => ln x u ∈ closure (range c)) u
        (isClosed_closure.preimage (hln x)) fun q => subset_closure ⟨(x, q), hc x q⟩
    exact union_subset (this _) (this _)

theorem continuous_lineFG (x : Bool) : Continuous (lineFG x) := by
  refine continuous_pi fun k => ?_
  fin_cases k <;> cases x <;> simp [lineFG] <;> fun_prop

theorem continuous_lineFGH (x : Bool) : Continuous (lineFGH x) := by
  refine continuous_pi fun k => ?_
  fin_cases k <;> cases x <;> simp [lineFGH] <;> fun_prop

/-- With `f, g` the two completed lines cross exactly at `(√2, 0)`. -/
theorem lines_cross : range (lineFG true) ∩ range (lineFG false) = {![√2, 0]} := by
  ext z
  constructor
  · rintro ⟨⟨u, rfl⟩, v, h⟩
    have h0 : v = u := congrFun h 0
    have h1 : √2 - v = u - √2 := congrFun h 1
    have : u = √2 := by linarith
    subst this
    simp [lineFG]
  · rintro rfl
    exact ⟨⟨√2, by simp [lineFG]⟩, √2, by simp [lineFG]⟩

/-- With `h` as well they are disjoint. -/
theorem lines_disjoint : Disjoint (range (lineFGH true)) (range (lineFGH false)) := by
  rw [disjoint_left]
  rintro _ ⟨u, rfl⟩ ⟨v, h⟩
  have h0 : v = u := congrFun h 0
  have h2 : v + 1 = u := congrFun h 2
  linarith

/-- Both choices of walls give the same topology on the old points. -/
theorem same_topology : TopologicalSpace.induced cFG inferInstance =
    TopologicalSpace.induced cFGH inferInstance := by
  apply le_antisymm
  · let _ : TopologicalSpace TwoLines := TopologicalSpace.induced cFG inferInstance
    have hc : Continuous cFG := continuous_induced_dom
    have h0 : Continuous fun p : TwoLines => (p.2 : ℝ) := (continuous_apply 0).comp hc
    have h1 : Continuous fun p : TwoLines => if p.1 then (p.2 : ℝ) - √2 else √2 - p.2 :=
      (continuous_apply 1).comp hc
    refine continuous_iff_le_induced.1 (continuous_pi fun k => ?_)
    fin_cases k
    · exact h0
    · exact h1
    · -- `h - f` is a function of the ratio of `g` and `f - √2`
      have h2 : Continuous fun p : TwoLines =>
          (p.2 : ℝ) + (1 - (if p.1 then (p.2 : ℝ) - √2 else √2 - p.2) / ((p.2 : ℝ) - √2)) / 2 :=
        h0.add ((continuous_const.sub (h1.div (h0.sub continuous_const) fun p =>
          sub_ne_zero.2 (sqrt_ne_rat p.2))).div_const 2)
      refine h2.congr fun p => ?_
      have hne := sub_ne_zero.2 (sqrt_ne_rat p.2)
      rcases p with ⟨x, t⟩
      cases x
      · have : (√2 - (t : ℝ)) / (t - √2) = -1 := by rw [div_eq_iff hne]; ring
        simp [cFGH, this]
      · have : ((t : ℝ) - √2) / (t - √2) = 1 := div_self hne
        simp [cFGH, this]
  · let _ : TopologicalSpace TwoLines := TopologicalSpace.induced cFGH inferInstance
    have hc : Continuous cFGH := continuous_induced_dom
    refine continuous_iff_le_induced.1 (continuous_pi fun k => ?_)
    fin_cases k
    · exact (continuous_apply (0 : Fin 3)).comp hc
    · exact (continuous_apply (1 : Fin 3)).comp hc

/-- Example 10.5.  With the walls of `f, g` the locating families are the points of two real lines
that cross at `(√2, 0)`; with those of `f, g, h` they are the points of two disjoint real lines.
Forgetting `h` is continuous and onto, fixes the old points, and identifies exactly the two
points over the crossing. -/
theorem two_lines : ∃ (h₁ : Good (coordSpace cFG levels_rat)) (h₂ : Good (coordSpace cFGH levels_rat))
    (Φ₁ : Fam (coordSpace cFG levels_rat) ≃ₜ ↥(range (lineFG true) ∪ range (lineFG false)))
    (Φ₂ : Fam (coordSpace cFGH levels_rat) ≃ₜ ↥(range (lineFGH true) ∪ range (lineFGH false)))
    (H : Fam (coordSpace cFGH levels_rat) → Fam (coordSpace cFG levels_rat)),
    (∀ p, (Φ₁ (h₁.old p) : Fin 2 → ℝ) = cFG p) ∧ (∀ p, (Φ₂ (h₂.old p) : Fin 3 → ℝ) = cFGH p) ∧
    Continuous H ∧ Function.Surjective H ∧ (∀ p, H (h₂.old p) = h₁.old p) ∧
    ∃ a b, (Φ₂ a : Fin 3 → ℝ) = ![√2, 0, √2] ∧ (Φ₂ b : Fin 3 → ℝ) = ![√2, 0, √2 + 1] ∧ a ≠ b ∧
      ∀ x y, H x = H y ↔ x = y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  have e₁ : closure (range cFG) = _ := closure_two continuous_lineFG 0 (fun _ _ => rfl) fun x t => rfl
  have e₂ : closure (range cFGH) = _ :=
    closure_two continuous_lineFGH 0 (fun _ _ => rfl) fun x t => rfl
  obtain ⟨Ψ₁, hΨ₁⟩ := coord_homeo levels_rat cFG_inj cFG_dense cFG_room
  obtain ⟨Ψ₂, hΨ₂⟩ := coord_homeo levels_rat cFGH_inj cFGH_dense cFGH_room
  let Φ₁ := Ψ₁.trans (Homeomorph.setCongr e₁)
  let Φ₂ := Ψ₂.trans (Homeomorph.setCongr e₂)
  have hπ : ∀ z ∈ range (lineFGH true) ∪ range (lineFGH false),
      ![z 0, z 1] ∈ range (lineFG true) ∪ range (lineFG false) := by
    rintro _ (⟨u, rfl⟩ | ⟨u, rfl⟩)
    · exact Or.inl ⟨u, rfl⟩
    · exact Or.inr ⟨u, rfl⟩
  let π : ↥(range (lineFGH true) ∪ range (lineFGH false)) →
      ↥(range (lineFG true) ∪ range (lineFG false)) := fun z => ⟨_, hπ z.1 z.2⟩
  have hπc : Continuous π := by
    refine Continuous.subtype_mk (continuous_pi fun k => ?_) _
    fin_cases k
    · exact (continuous_apply (0 : Fin 3)).comp continuous_subtypeVal
    · exact (continuous_apply (1 : Fin 3)).comp continuous_subtypeVal
  have ha : ![√2, 0, √2] ∈ range (lineFGH true) ∪ range (lineFGH false) :=
    Or.inl ⟨√2, by simp [lineFGH]⟩
  have hb : ![√2, 0, √2 + 1] ∈ range (lineFGH true) ∪ range (lineFGH false) :=
    Or.inr ⟨√2, by simp [lineFGH]⟩
  refine ⟨coord_good levels_rat cFG_inj cFG_dense cFG_room,
    coord_good levels_rat cFGH_inj cFGH_dense cFGH_room, Φ₁, Φ₂, fun x => Φ₁.symm (π (Φ₂ x)),
    hΨ₁, hΨ₂, Φ₁.symm.continuous.comp (hπc.comp Φ₂.continuous), ?_, fun p => ?_,
    Φ₂.symm ⟨_, ha⟩, Φ₂.symm ⟨_, hb⟩, by simp, by simp, ?_, fun x y => ?_⟩
  · intro y
    obtain ⟨z, hz⟩ : ∃ z, π z = Φ₁ y := by
      rcases (Φ₁ y).2 with ⟨u, hu⟩ | ⟨u, hu⟩
      · exact ⟨⟨_, Or.inl ⟨u, rfl⟩⟩, Subtype.ext hu⟩
      · exact ⟨⟨_, Or.inr ⟨u, rfl⟩⟩, Subtype.ext hu⟩
    exact ⟨Φ₂.symm z, by simp [hz]⟩
  · rw [Homeomorph.symm_apply_eq]
    refine Subtype.ext ?_
    have h1 : (Φ₂ ((coord_good levels_rat cFGH_inj cFGH_dense cFGH_room).old p) : Fin 3 → ℝ) =
      cFGH p := hΨ₂ p
    have h2 : (Φ₁ ((coord_good levels_rat cFG_inj cFG_dense cFG_room).old p) : Fin 2 → ℝ) =
      cFG p := hΨ₁ p
    rw [h2]
    change ![_, _] = _
    rw [h1]; rfl
  · intro e
    have := congrFun (Subtype.ext_iff.1 (Φ₂.symm.injective e)) 2
    simp at this
  · rw [Φ₁.symm.injective.eq_iff, Homeomorph.eq_symm_apply, Homeomorph.eq_symm_apply,
      Homeomorph.eq_symm_apply, Homeomorph.eq_symm_apply, ← Φ₂.injective.eq_iff]
    generalize Φ₂ x = z
    generalize Φ₂ y = w
    constructor
    · intro h
      have h0 : z.1 0 = w.1 0 := congrFun (Subtype.ext_iff.1 h) 0
      have h1 : z.1 1 = w.1 1 := congrFun (Subtype.ext_iff.1 h) 1
      obtain ⟨z, ⟨u, rfl⟩ | ⟨u, rfl⟩⟩ := z <;> obtain ⟨w, ⟨v, rfl⟩ | ⟨v, rfl⟩⟩ := w
      · have : u = v := h0
        subst this; exact Or.inl rfl
      · have h0 : u = v := h0
        have h1 : u - √2 = √2 - v := h1
        have : u = √2 := by linarith
        subst h0; subst this
        exact Or.inr (Or.inl ⟨Subtype.ext (by simp [lineFGH]), Subtype.ext (by simp [lineFGH])⟩)
      · have h0 : u = v := h0
        have h1 : √2 - u = v - √2 := h1
        have : u = √2 := by linarith
        subst h0; subst this
        exact Or.inr (Or.inr ⟨Subtype.ext (by simp [lineFGH]), Subtype.ext (by simp [lineFGH])⟩)
      · have : u = v := h0
        subst this; exact Or.inl rfl
    · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rfl
      · exact Subtype.ext (by simp [π])
      · exact Subtype.ext (by simp [π])

end LinearStructures.Walls
