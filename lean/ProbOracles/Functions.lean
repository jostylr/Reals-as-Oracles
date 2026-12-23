import ProbOracles.Combine

/-!
# Products, reciprocals and functions as instances of the union bound (Section 5.1 of
`probabilistic_oracles.tex`)

`IsGen.eval` restates Theorem 5.1 for generators in place of single runs.  The rest of the
file verifies its hypotheses for the operations listed after the theorem.
-/

namespace ProbOracles

open MeasureTheory Set RI

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The generator of Theorem 5.1: run every input at `t ε` and evaluate `F`. -/
noncomputable def evalGen {ι : Type*} (U : ι → RI) (F : (ι → RI) → RI) (G : ι → ℚ → Ω → RI)
    (t : ℚ → ℚ) (ε : ℚ) (ω : Ω) : RI := unionOut U F (fun i => G i (t ε)) ω

/-- Theorem 5.1 for generators: evaluating `F` on the outputs of `p i`-generators for `x i` gives
a `∑ p i`-generator for `z`, whatever the joint distribution. -/
theorem IsGen.eval [IsFiniteMeasure μ] {ι : Type*} [Fintype ι] {U K : ι → RI}
    {F : (ι → RI) → RI} {G : ι → ℚ → Ω → RI} {x : ι → ℝ} {z : ℝ} {p : ι → ℝ} {t : ℚ → ℚ} {g : ℚ}
    (hG : ∀ i, IsGen μ (G i) (x i) 0 (p i)) (hK : ∀ i, (K i).Has (x i))
    (hU : ∀ i, (U i).lo ≤ (K i).lo - g ∧ (K i).hi + g ≤ (U i).hi)
    (ht0 : ∀ ε, 0 < ε → 0 < t ε) (htg : ∀ ε, 0 < ε → t ε ≤ g)
    (hlen : ∀ ε, 0 < ε → ∀ I : ι → RI, (∀ i, (I i).Sub (U i)) → (∀ i, (I i).len < t ε) →
      (F I).len < ε)
    (hF : ∀ I : ι → RI, (∀ i, (I i).Sub (U i)) → (∀ i, (I i).Has (x i)) → (F I).Has z) :
    IsGen μ (evalGen U F G t) z 0 (∑ i, p i) where
  short := fun ε hε _ ω => unionOut_short hε
    (fun i ω => (hG i).short _ (ht0 ε hε) (ht0 ε hε) ω) (hlen ε hε) ω
  good := fun ε hε _ => union_bound (htg ε hε) hK hU
    (fun i ω => (hG i).short _ (ht0 ε hε) (ht0 ε hε) ω)
    (fun i => (hG i).good _ (ht0 ε hε) (ht0 ε hε)) hF

/-! ### Negatives -/

/-- The negative of an interval. -/
def RI.neg (I : RI) : RI := ⟨-I.hi, -I.lo, neg_le_neg I.le⟩

theorem IsGen.neg {G : ℚ → Ω → RI} {x p : ℝ} (hG : IsGen μ G x 0 p) [IsFiniteMeasure μ] :
    IsGen μ (fun ε ω => (G ε ω).neg) (-x) 0 p where
  short := fun ε hε h ω => by
    have := hG.short ε hε h ω
    unfold RI.len RI.neg at *; simp only; linarith
  good := fun ε hε h => by
    refine le_trans (measureReal_mono (fun ω hω => ?_)) (hG.good ε hε h)
    refine fun hx => hω ?_
    unfold RI.Has RI.neg at *
    push_cast
    exact ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩

/-! ### Products -/

/-- The product of two intervals: the hull of the four products of ends. -/
def RI.mul (I J : RI) : RI :=
  ⟨min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi)),
    max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi)),
    (min_le_left _ _).trans ((min_le_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))⟩

theorem mul_between {a b x y : ℝ} (h1 : a ≤ x) (h2 : x ≤ b) :
    min (a * y) (b * y) ≤ x * y ∧ x * y ≤ max (a * y) (b * y) := by
  rcases le_total 0 y with hy | hy
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right h1 hy),
      (mul_le_mul_of_nonneg_right h2 hy).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right h2 hy),
      (mul_le_mul_of_nonpos_right h1 hy).trans (le_max_left _ _)⟩

theorem RI.Has.mul {I J : RI} {x y : ℝ} (hx : I.Has x) (hy : J.Has y) :
    (I.mul J).Has (x * y) := by
  have h1 := mul_between (y := y) hx.1 hx.2
  have h2 := mul_between (y := (I.lo : ℝ)) hy.1 hy.2
  have h3 := mul_between (y := (I.hi : ℝ)) hy.1 hy.2
  simp only [mul_comm _ (I.lo : ℝ), mul_comm _ (I.hi : ℝ)] at h2 h3
  unfold RI.Has RI.mul
  push_cast
  exact ⟨(min_le_min h2.1 h3.1).trans h1.1, h1.2.trans (max_le_max h2.2 h3.2)⟩

theorem RI.mul_len {I J : RI} {M : ℚ} (hI : -M ≤ I.lo ∧ I.hi ≤ M) (hJ : -M ≤ J.lo ∧ J.hi ≤ M) :
    (I.mul J).len ≤ M * I.len + M * J.len := by
  have hIl := I.le
  have hJl := J.le
  have key : ∀ a a' c c' : ℚ, a ∈ Icc I.lo I.hi → a' ∈ Icc I.lo I.hi → c ∈ Icc J.lo J.hi →
      c' ∈ Icc J.lo J.hi → a * c - a' * c' ≤ M * I.len + M * J.len := by
    intro a a' c c' ha ha' hc hc'
    have e : a * c - a' * c' = a * (c - c') + c' * (a - a') := by ring
    have h1 : |a| ≤ M := abs_le.2 ⟨by linarith [ha.1], by linarith [ha.2]⟩
    have h2 : |c'| ≤ M := abs_le.2 ⟨by linarith [hc'.1], by linarith [hc'.2]⟩
    have h3 : |c - c'| ≤ J.len := by
      unfold RI.len; exact abs_le.2 ⟨by linarith [hc.1, hc'.2], by linarith [hc.2, hc'.1]⟩
    have h4 : |a - a'| ≤ I.len := by
      unfold RI.len; exact abs_le.2 ⟨by linarith [ha.1, ha'.2], by linarith [ha.2, ha'.1]⟩
    have hM : 0 ≤ M := (abs_nonneg _).trans h1
    have h5 : a * (c - c') ≤ M * J.len := (le_abs_self _).trans
      ((abs_mul _ _).trans_le (mul_le_mul h1 h3 (abs_nonneg _) hM))
    have h6 : c' * (a - a') ≤ M * I.len := (le_abs_self _).trans
      ((abs_mul _ _).trans_le (mul_le_mul h2 h4 (abs_nonneg _) hM))
    linarith
  have l1 : I.lo ∈ Icc I.lo I.hi := ⟨le_rfl, I.le⟩
  have l2 : I.hi ∈ Icc I.lo I.hi := ⟨I.le, le_rfl⟩
  have l3 : J.lo ∈ Icc J.lo J.hi := ⟨le_rfl, J.le⟩
  have l4 : J.hi ∈ Icc J.lo J.hi := ⟨J.le, le_rfl⟩
  change max _ _ - min _ _ ≤ _
  rw [sub_le_iff_le_add, max_le_iff, max_le_iff, max_le_iff]
  simp only [← sub_le_iff_le_add']
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> rw [le_min_iff, le_min_iff, le_min_iff] <;>
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> rw [sub_le_comm] <;> apply key <;> assumption

/-- Products: if `U₁` and `U₂` lie in `[-M, M]`, the interval product of the runs at
`min g (ε / (2 M))` is a `(p + q)`-generator for `x y`. -/
theorem IsGen.mul [IsFiniteMeasure μ] {G H : ℚ → Ω → RI} {x y p q : ℝ} {K L U V : RI} {g M : ℚ}
    (hG : IsGen μ G x 0 p) (hH : IsGen μ H y 0 q) (hK : K.Has x) (hL : L.Has y) (hg : 0 < g)
    (hU : U.lo ≤ K.lo - g ∧ K.hi + g ≤ U.hi) (hV : V.lo ≤ L.lo - g ∧ L.hi + g ≤ V.hi)
    (hM : 0 < M) (hUM : -M ≤ U.lo ∧ U.hi ≤ M) (hVM : -M ≤ V.lo ∧ V.hi ≤ M) :
    IsGen μ (evalGen ![U, V] (fun I => (I 0).mul (I 1)) ![G, H] fun ε => min g (ε / (2 * M)))
      (x * y) 0 (p + q) := by
  have h := IsGen.eval (μ := μ) (U := ![U, V]) (K := ![K, L]) (F := fun I => (I 0).mul (I 1))
    (G := ![G, H]) (x := ![x, y]) (z := x * y) (p := ![p, q])
    (t := fun ε => min g (ε / (2 * M))) (g := g)
    (Fin.forall_fin_two.2 ⟨hG, hH⟩) (Fin.forall_fin_two.2 ⟨hK, hL⟩) (Fin.forall_fin_two.2 ⟨hU, hV⟩)
    (fun ε hε => lt_min hg (by positivity)) (fun ε _ => min_le_left _ _) ?_ ?_
  · simpa [Fin.sum_univ_two] using h
  · intro ε hε I hs hl
    obtain ⟨h1, h2⟩ := Fin.forall_fin_two.1 hs
    have h3 := (Fin.forall_fin_two.1 hl).1.trans_le (min_le_right _ _)
    have h4 := (Fin.forall_fin_two.1 hl).2.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h3 h4
    refine (RI.mul_len (M := M) ⟨hUM.1.trans h1.1, h1.2.trans hUM.2⟩
      ⟨hVM.1.trans h2.1, h2.2.trans hVM.2⟩).trans_lt ?_
    linarith
  · intro I _ hx
    exact (hx 0).mul (hx 1)

/-! ### Reciprocals -/

/-- The reciprocal of an interval that misses `0`, and `0 ∣ 0` for the others. -/
def RI.inv (I : RI) : RI :=
  if h : 0 < I.lo ∨ I.hi < 0 then ⟨I.hi⁻¹, I.lo⁻¹, by
    have := I.le
    rcases h with h | h
    · exact inv_anti₀ h this
    · exact (inv_le_inv_of_neg h (this.trans_lt h)).2 this⟩
  else RI.pt 0

theorem RI.Has.inv {I : RI} {x : ℝ} (h0 : 0 < I.lo ∨ I.hi < 0) (hx : I.Has x) :
    I.inv.Has x⁻¹ := by
  rw [RI.inv, dite_eq_left h0]
  unfold RI.Has at *
  push_cast
  rcases h0 with h | h
  · have h' : (0 : ℝ) < I.lo := by exact_mod_cast h
    exact ⟨inv_anti₀ (h'.trans_le hx.1) hx.2, inv_anti₀ h' hx.1⟩
  · have h' : (I.hi : ℝ) < 0 := by exact_mod_cast h
    have h2 := hx.2.trans_lt h'
    exact ⟨(inv_le_inv_of_neg h' h2).2 hx.2, (inv_le_inv_of_neg h2 (hx.1.trans_lt h2)).2 hx.1⟩

theorem RI.inv_len {I : RI} {m : ℚ} (hm : 0 < m) (h0 : m ≤ I.lo ∨ I.hi ≤ -m) :
    I.inv.len ≤ I.len / m ^ 2 := by
  have hle := I.le
  have h1 : 0 < I.lo ∨ I.hi < 0 := h0.imp hm.trans_le fun h => h.trans_lt (neg_neg_of_pos hm)
  have h2 : m ^ 2 ≤ I.lo * I.hi := by
    rcases h0 with h | h
    · nlinarith
    · nlinarith
  have h3 : I.lo ≠ 0 := by rintro e; rw [e, zero_mul] at h2; nlinarith
  have h4 : I.hi ≠ 0 := by rintro e; rw [e, mul_zero] at h2; nlinarith
  rw [RI.inv, dite_eq_left h1]
  change I.lo⁻¹ - I.hi⁻¹ ≤ _
  rw [inv_sub_inv h3 h4]
  exact div_le_div_of_nonneg_left I.len_nonneg (by positivity) h2

/-- Reciprocals: if every element of `U` is at least `m > 0` in absolute value, the reciprocal of
a run at `min g (m² ε)` is a `p`-generator for `1 / x`. -/
theorem IsGen.inv [IsFiniteMeasure μ] {G : ℚ → Ω → RI} {x p : ℝ} {K U : RI} {g m : ℚ}
    (hG : IsGen μ G x 0 p) (hK : K.Has x) (hg : 0 < g)
    (hU : U.lo ≤ K.lo - g ∧ K.hi + g ≤ U.hi) (hm : 0 < m) (hUm : m ≤ U.lo ∨ U.hi ≤ -m) :
    IsGen μ (evalGen (fun _ : Unit => U) (fun I => (I ()).inv) (fun _ => G)
      fun ε => min g (m ^ 2 * ε)) x⁻¹ 0 p := by
  have hsub : ∀ I : RI, I.Sub U → m ≤ I.lo ∨ I.hi ≤ -m := fun I hI =>
    hUm.imp (fun h => h.trans hI.1) fun h => hI.2.trans h
  have h := IsGen.eval (μ := μ) (U := fun _ : Unit => U) (K := fun _ => K)
    (F := fun I => (I ()).inv) (G := fun _ => G) (x := fun _ => x) (z := x⁻¹) (p := fun _ => p)
    (t := fun ε => min g (m ^ 2 * ε)) (g := g) (fun _ => hG) (fun _ => hK) (fun _ => hU)
    (fun ε hε => lt_min hg (by positivity)) (fun ε _ => min_le_left _ _) ?_ ?_
  · simpa using h
  · intro ε hε I hs hl
    refine (RI.inv_len hm (hsub _ (hs ()))).trans_lt ?_
    rw [div_lt_iff₀ (by positivity), mul_comm]
    exact (hl ()).trans_le (min_le_right _ _)
  · intro I hs hx
    exact (hx ()).inv ((hsub _ (hs ())).imp hm.trans_le
      fun h => h.trans_lt (neg_neg_of_pos hm))

/-! ### Functions -/

/-- Functions: `F` is an interval extension on `U` of a real function `f`, with modulus `w`.  A
run at a `t ε ≤ g` with `w (t ε) < ε` gives a `p`-generator for `f x`. -/
theorem IsGen.map [IsFiniteMeasure μ] {G : ℚ → Ω → RI} {x p : ℝ} {K U : RI} {g : ℚ}
    {f : ℝ → ℝ} {F : RI → RI} {w t : ℚ → ℚ}
    (hG : IsGen μ G x 0 p) (hK : K.Has x) (hU : U.lo ≤ K.lo - g ∧ K.hi + g ≤ U.hi)
    (hF : ∀ I : RI, I.Sub U → ∀ u, I.Has u → (F I).Has (f u))
    (hw : ∀ I : RI, I.Sub U → (F I).len ≤ w I.len) (hmono : Monotone w)
    (ht0 : ∀ ε, 0 < ε → 0 < t ε) (htg : ∀ ε, 0 < ε → t ε ≤ g) (htw : ∀ ε, 0 < ε → w (t ε) < ε) :
    IsGen μ (evalGen (fun _ : Unit => U) (fun I => F (I ())) (fun _ => G) t) (f x) 0 p := by
  have h := IsGen.eval (μ := μ) (U := fun _ : Unit => U) (K := fun _ => K)
    (F := fun I => F (I ())) (G := fun _ => G) (x := fun _ => x) (z := f x) (p := fun _ => p)
    (t := t) (g := g) (fun _ => hG) (fun _ => hK) (fun _ => hU) ht0 htg
    (fun ε hε I hs hl => ((hw _ (hs ())).trans (hmono (hl ()).le)).trans_lt (htw ε hε))
    (fun I hs hx => hF _ (hs ()) _ (hx ()))
  simpa using h

/-- Multiplying by a positive rational, as in the last step of the generator for `π`. -/
def RI.scale (c : ℚ) (hc : 0 < c) (I : RI) : RI :=
  ⟨c * I.lo, c * I.hi, mul_le_mul_of_nonneg_left I.le hc.le⟩

theorem IsGen.scale [IsFiniteMeasure μ] {G : ℚ → Ω → RI} {x p : ℝ} (hG : IsGen μ G x 0 p)
    {c : ℚ} (hc : 0 < c) : IsGen μ (fun ε ω => (G (ε / c) ω).scale c hc) (c * x) 0 p where
  short := fun ε hε _ ω => by
    have := hG.short (ε / c) (by positivity) (by positivity) ω
    rw [lt_div_iff₀ hc] at this
    unfold RI.len RI.scale at *; simp only; linarith
  good := fun ε hε _ => by
    refine le_trans (measureReal_mono (fun ω hω => ?_))
      (hG.good (ε / c) (by positivity) (by positivity))
    refine fun hx => hω ?_
    have hc' : (0 : ℝ) ≤ c := by exact_mod_cast hc.le
    unfold RI.Has RI.scale at *
    push_cast
    exact ⟨mul_le_mul_of_nonneg_left hx.1 hc', mul_le_mul_of_nonneg_left hx.2 hc'⟩

end ProbOracles
