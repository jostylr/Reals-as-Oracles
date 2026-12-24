import ProbOracles.Records
import ProbOracles.Rounded
import Mathlib.Probability.Independence.InfinitePi

/-!
# Oracle to generator as one random procedure (Theorem 3.6 of `probabilistic-oracles.tex`)

A confident oracle answers from a random seed `s : Seed` with law `ν`.  Fresh randomness for every
run means that the bisection has an independent seed for each step and each half, so it is a
procedure on the product space `ℕ × Bool → Seed` with the product measure.  The questions of a
step depend on the answers of the earlier steps, and hence on their seeds.
-/

namespace ProbOracles

open MeasureTheory ProbabilityTheory Set

/-! ### Outputs are discrete random variables -/

theorem RI.ends_injective : Function.Injective fun I : RI => (I.lo, I.hi) := fun _ _ h =>
  RI.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

instance : Countable RI := RI.ends_injective.countable

instance : Countable Ans := by
  let f : Ans → Option (Bool × RI) := fun
    | .yes J => some (true, J)
    | .no J => some (false, J)
    | .fail => none
  have hf : Function.Injective f := by
    intro a b h
    cases a <;> cases b <;> simp_all [f]
  exact hf.countable

instance : MeasurableSpace RI := ⊤
instance : MeasurableSpace Ans := ⊤
instance : DiscreteMeasurableSpace RI := ⟨fun _ => trivial⟩
instance : DiscreteMeasurableSpace Ans := ⟨fun _ => trivial⟩

variable {Seed : Type*} [MeasurableSpace Seed]

/-- Definition 3.2: a confident oracle for `x`, answering from a seed with law `ν`. -/
structure IsConfidentOracle (ν : Measure Seed) (R : ℝ → RI → ℚ → Seed → Ans) (x : ℝ) : Prop where
  measurable : ∀ p I δ, Measurable (R p I δ)
  range : ∀ p I δ, 0 < δ → ∀ s, (R p I δ s).Range I δ
  good : ∀ p, 0 < p → p < 1 → IsOracle ν (R p) x 0 p

/-- Proposition 3.5: the oracle-type of a confident generator is a confident oracle. -/
theorem IsConfidentGen.isConfidentOracle {ν : Measure Seed} [IsFiniteMeasure ν]
    {G : ℝ → ℚ → Seed → RI} {x : ℝ} (hG : IsConfidentGen ν G x) (hm : ∀ p ε, Measurable (G p ε))
    (hs : ∀ p ε, 0 < ε → ∀ s, (G p ε s).len < ε) :
    IsConfidentOracle ν (fun p => ofGen (G p)) x where
  measurable := fun p I δ => by
    classical
    exact (Measurable.of_discrete
      (f := fun J : RI => if J.Meets I then Ans.yes J else Ans.no J)).comp (hm p δ)
  range := fun p _ _ hδ s => ofGen_range (hs p _ hδ s)
  good := fun p hp hp1 => (hG p hp hp1).isOracle_ofGen

/-! ### The procedure -/

/-- The half asked about: `false` for the lower one. -/
def RI.half (P : RI) (b : Bool) : RI := if b then P.right else P.left

/-- The run on one half of `P` at step `i`. -/
noncomputable def halfRun (R : ℝ → RI → ℚ → Seed → Ans) (p : ℝ) (i : ℕ) (P : RI) (b : Bool) (s : Seed) : Ans :=
  R (p / 2 ^ (i + 2)) (P.half b) (P.len / 12) s

/-- The interval of the bisection of Theorem 3.6 after `i` steps.  It stays the same once it is
shorter than `ε`. -/
noncomputable def bisect (R : ℝ → RI → ℚ → Seed → Ans) (P₀ : RI) (p : ℝ) (ε : ℚ) :
    ℕ → (ℕ × Bool → Seed) → RI
  | 0, _ => P₀
  | i + 1, ω =>
    let P := bisect R P₀ p ε i ω
    if P.len < ε then P
    else bisectStep P (halfRun R p i P false (ω (i, false))) (halfRun R p i P true (ω (i, true)))

/-- The generator of Theorem 3.6: the interval at which the bisection stops. -/
noncomputable def bisectGen (R : ℝ → RI → ℚ → Seed → Ans) (P₀ : RI) (p : ℝ) (ε : ℚ) (ω : ℕ × Bool → Seed) : RI :=
  bisect R P₀ p ε ⌈2 * P₀.len / ε⌉₊ ω

variable {R : ℝ → RI → ℚ → Seed → Ans} {P₀ : RI} {p : ℝ} {ε : ℚ}

omit [MeasurableSpace Seed] in
theorem bisect_succ_stop {i : ℕ} {ω : ℕ × Bool → Seed} (h : (bisect R P₀ p ε i ω).len < ε) :
    bisect R P₀ p ε (i + 1) ω = bisect R P₀ p ε i ω := by
  rw [bisect]; exact ite_eq_left h

omit [MeasurableSpace Seed] in
theorem bisect_succ_go {i : ℕ} {ω : ℕ × Bool → Seed} (h : ¬ (bisect R P₀ p ε i ω).len < ε) :
    bisect R P₀ p ε (i + 1) ω = bisectStep (bisect R P₀ p ε i ω)
      (halfRun R p i (bisect R P₀ p ε i ω) false (ω (i, false)))
      (halfRun R p i (bisect R P₀ p ε i ω) true (ω (i, true))) := by
  rw [bisect]; exact ite_eq_right h

omit [MeasurableSpace Seed] in
/-- Once the procedure has stopped its interval does not change. -/
theorem bisect_stopped {i j : ℕ} (hij : i ≤ j) {ω : ℕ × Bool → Seed}
    (h : (bisect R P₀ p ε i ω).len < ε) : bisect R P₀ p ε j ω = bisect R P₀ p ε i ω := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j _ ih => rw [bisect_succ_stop (by rw [ih]; exact h), ih]

omit [MeasurableSpace Seed] in
/-- A step that is made shortens the interval to at most two thirds, on every run. -/
theorem bisect_len (hR : ∀ p I δ, 0 < δ → ∀ s, (R p I δ s).Range I δ) (hε : 0 < ε) {i : ℕ}
    {ω : ℕ × Bool → Seed} (h : ¬ (bisect R P₀ p ε i ω).len < ε) :
    (bisect R P₀ p ε (i + 1) ω).len ≤ 2 / 3 * (bisect R P₀ p ε i ω).len := by
  have hpos : 0 < (bisect R P₀ p ε i ω).len / 12 := by
    have := not_lt.1 h; linarith
  rw [bisect_succ_go h]
  refine (bisectStep_len (hR _ _ _ hpos _) (hR _ _ _ hpos _)).trans_eq (by ring)

omit [MeasurableSpace Seed] in
/-- Theorem 3.6, the number of steps: on every run the procedure has stopped after `n` steps as
soon as `n ≥ 2 ℓ₀ / ε`. -/
theorem bisect_stops (hR : ∀ p I δ, 0 < δ → ∀ s, (R p I δ s).Range I δ) (hε : 0 < ε) {n : ℕ}
    (hn : 2 * P₀.len / ε ≤ n) (ω : ℕ × Bool → Seed) : (bisect R P₀ p ε n ω).len < ε := by
  by_contra hc
  have hgo : ∀ i ≤ n, ¬ (bisect R P₀ p ε i ω).len < ε := fun i hi h => by
    rw [bisect_stopped hi h] at hc; exact hc h
  -- the lengths, continued by shrinking after step `n`
  let ℓ : ℕ → ℚ := fun i => if i ≤ n then (bisect R P₀ p ε i ω).len else 0
  have h1 : ∀ i, ℓ (i + 1) ≤ 2 / 3 * ℓ i := by
    intro i
    by_cases hi : i + 1 ≤ n
    · simp only [ℓ, hi, Nat.le_of_succ_le hi, ite_true]
      exact bisect_len hR hε (hgo i (Nat.le_of_succ_le hi))
    · have : 0 ≤ ℓ i := by
        simp only [ℓ]; split_ifs
        · exact RI.len_nonneg _
        · exact le_rfl
      simp only [ℓ, hi, ite_false]
      change 0 ≤ 2 / 3 * ℓ i
      positivity
  have h0 : ℓ 0 = P₀.len := by simp [ℓ, bisect]
  have := bisection_steps h1 hε (n := n) (by rw [h0]; exact hn)
  simp only [ℓ, le_refl, ite_true] at this
  exact hc this

/-! ### The questions of step `i` depend only on the earlier seeds -/

/-- What is known from the seeds of the steps before `i`. -/
@[reducible] def past (i : ℕ) : MeasurableSpace (ℕ × Bool → Seed) :=
  ⨆ j ∈ {j : ℕ × Bool | j.1 < i}, MeasurableSpace.comap (fun ω => ω j) inferInstance

theorem past_mono {i j : ℕ} (h : i ≤ j) : past (Seed := Seed) i ≤ past j :=
  biSup_mono fun _ hk => lt_of_lt_of_le hk h

theorem seed_past {i : ℕ} {j : ℕ × Bool} (h : j.1 < i) :
    Measurable[past i] fun ω : ℕ × Bool → Seed => ω j :=
  measurable_iff_comap_le.2 (le_biSup (fun j : ℕ × Bool =>
    MeasurableSpace.comap (fun ω : ℕ × Bool → Seed => ω j) inferInstance) h)

theorem past_le (i : ℕ) : past (Seed := Seed) i ≤ MeasurableSpace.pi :=
  iSup₂_le fun j _ => measurable_iff_comap_le.1 (measurable_pi_apply j)

theorem comp_three {α : Type*} {m : MeasurableSpace α} {Φ : RI × Seed × Seed → RI}
    (hΦ : Measurable Φ) {f : α → RI} {g h : α → Seed} (hf : Measurable f) (hg : Measurable g)
    (hh : Measurable h) : Measurable fun a => Φ (f a, g a, h a) :=
  hΦ.comp (hf.prodMk (hg.prodMk hh))

theorem bisect_past (hm : ∀ p I δ, Measurable (R p I δ)) (i : ℕ) :
    Measurable[past i] (bisect R P₀ p ε i) := by
  induction i with
  | zero => exact measurable_const
  | succ i ih =>
    let Φ : RI × Seed × Seed → RI := fun z => if z.1.len < ε then z.1 else
      bisectStep z.1 (halfRun R p i z.1 false z.2.1) (halfRun R p i z.1 true z.2.2)
    have hΦ : Measurable Φ := by
      refine measurable_from_prod_countable_right fun P => ?_
      by_cases h : P.len < ε
      · simp only [Φ, h, ite_true]; exact measurable_const
      · simp only [Φ, h, ite_false]
        have h1 : Measurable fun s : Seed × Seed =>
            (halfRun R p i P false s.1, halfRun R p i P true s.2) :=
          ((hm _ _ _).comp measurable_fst).prodMk ((hm _ _ _).comp measurable_snd)
        exact (Measurable.of_discrete (f := fun a : Ans × Ans => bisectStep P a.1 a.2)).comp h1
    have h1 : Measurable[past (i + 1)] (bisect R P₀ p ε i) :=
      ih.mono (past_mono i.le_succ) le_rfl
    have h2 := seed_past (Seed := Seed) (i := i + 1) (j := (i, false)) i.lt_succ_self
    have h3 := seed_past (Seed := Seed) (i := i + 1) (j := (i, true)) i.lt_succ_self
    have e : bisect R P₀ p ε (i + 1) =
        fun ω => Φ (bisect R P₀ p ε i ω, ω (i, false), ω (i, true)) := by
      funext ω; rw [bisect]
    rw [e]
    exact comp_three hΦ h1 h2 h3

variable {ν : Measure Seed} [IsProbabilityMeasure ν]

/-- The law of the seeds: independent, each with law `ν`. -/
noncomputable abbrev seeds (ν : Measure Seed) [IsProbabilityMeasure ν] :
    Measure (ℕ × Bool → Seed) := Measure.infinitePi fun _ => ν

theorem past_indep (i : ℕ) (b : Bool) :
    Indep (past i) (MeasurableSpace.comap (fun ω : ℕ × Bool → Seed => ω (i, b)) inferInstance)
      (seeds ν) := by
  have h : iIndepFun (fun (j : ℕ × Bool) (ω : ℕ × Bool → Seed) => ω j) (seeds ν) :=
    iIndepFun_infinitePi (P := fun _ : ℕ × Bool => ν) (X := fun _ s => s) fun _ => measurable_id
  have h1 := indep_iSup_of_disjoint (fun j => measurable_iff_comap_le.1 (measurable_pi_apply j)) h
    (S := {j | j.1 < i}) (T := {(i, b)}) (by
      rw [disjoint_singleton_right]; exact lt_irrefl i)
  simpa [past] using h1

/-- The run on the half `b` at step `i` is made and is bad. -/
def badRun (R : ℝ → RI → ℚ → Seed → Ans) (P₀ : RI) (p : ℝ) (ε : ℚ) (x : ℝ) (i : ℕ) (b : Bool) :
    Set (ℕ × Bool → Seed) :=
  {ω | ¬ (bisect R P₀ p ε i ω).len < ε ∧
    ¬ (halfRun R p i (bisect R P₀ p ε i ω) b (ω (i, b))).Good x ((bisect R P₀ p ε i ω).half b)
      ((bisect R P₀ p ε i ω).len / 12)}

/-- With fresh seeds a run whose question depends on the earlier runs is bad with probability at
most its failure rate. -/
theorem badRun_le {x : ℝ} (hR : IsConfidentOracle ν R x) (hε : 0 < ε) (hp : 0 < p) (hp1 : p < 1)
    (i : ℕ) (b : Bool) : (seeds ν).real (badRun R P₀ p ε x i b) ≤ p / 2 ^ (i + 2) := by
  have hq : 0 < p / 2 ^ (i + 2) := by positivity
  have hq1 : p / 2 ^ (i + 2) < 1 := (div_le_self hp.le (one_le_pow₀ one_le_two)).trans_lt hp1
  let B : Set (RI × Seed) := {z | ¬ z.1.len < ε ∧
    ¬ (halfRun R p i z.1 b z.2).Good x (z.1.half b) (z.1.len / 12)}
  have hB : MeasurableSet B := by
    have e : B = ⋃ P : RI, {P} ×ˢ {s | ¬ P.len < ε ∧
        ¬ (halfRun R p i P b s).Good x (P.half b) (P.len / 12)} := by
      ext ⟨P, s⟩; simp [B]
    rw [e]
    refine MeasurableSet.iUnion fun P => (MeasurableSet.singleton P).prod ?_
    exact hR.measurable _ _ _ (MeasurableSet.of_discrete
      (s := {a : Ans | ¬ P.len < ε ∧ ¬ a.Good x (P.half b) (P.len / 12)}))
  have hX := bisect_past (P₀ := P₀) (p := p) (ε := ε) hR.measurable i
  have hind : IndepFun (bisect R P₀ p ε i) (fun ω : ℕ × Bool → Seed => ω (i, b)) (seeds ν) :=
    indep_of_indep_of_le_left (past_indep i b) (measurable_iff_comap_le.1 hX)
  refine fresh_bound (hX.mono (past_le i) le_rfl) (measurable_pi_apply (i, b)) hind hB hq.le
    fun P => ?_
  by_cases hP : P.len < ε
  · have : {ω : ℕ × Bool → Seed | (P, ω (i, b)) ∈ B} = ∅ := by ext; simp [B, hP]
    rw [this, measureReal_empty]; exact hq.le
  · have hpos : 0 < P.len / 12 := by have := not_lt.1 hP; linarith
    refine le_trans (le_of_eq ?_) (hR.good _ hq hq1 (P.half b) _ hpos hpos)
    have hS : MeasurableSet {s | ¬ (R (p / 2 ^ (i + 2)) (P.half b) (P.len / 12) s).Good x
        (P.half b) (P.len / 12)} := hR.measurable _ _ _ (MeasurableSet.of_discrete
      (s := {a : Ans | ¬ a.Good x (P.half b) (P.len / 12)}))
    rw [← (measurePreserving_eval_infinitePi (fun _ : ℕ × Bool => ν) (i, b)).measureReal_preimage
      hS.nullMeasurableSet]
    congr 1
    ext ω
    exact and_iff_right (a := ¬ P.len < ε) hP

/-- Theorem 3.6, the probability: with probability at least `1 - p` all of `P₀, …, Pₙ` are
`x`-intervals, for every `n`. -/
theorem bisect_good {x : ℝ} (hR : IsConfidentOracle ν R x) (h0 : P₀.Has x) (hε : 0 < ε)
    (hp : 0 < p) (hp1 : p < 1) (n : ℕ) :
    (seeds ν).real {ω | ∃ i ≤ n, ¬ (bisect R P₀ p ε i ω).Has x} ≤ p := by
  refine bisection_budget (Bad := fun i => badRun R P₀ p ε x i false ∪ badRun R P₀ p ε x i true)
    hp.le (fun _ => by rw [bisect]; exact h0) (fun i ω hω hx => ?_) (fun i => ?_) n
  · by_cases h : (bisect R P₀ p ε i ω).len < ε
    · rw [bisect_succ_stop h]; exact hx
    · rw [bisect_succ_go h]
      simp only [mem_union, not_or] at hω
      refine bisectStep_has (δ := (bisect R P₀ p ε i ω).len / 12) hx ?_ ?_
      · by_contra hc; exact hω.1 ⟨h, hc⟩
      · by_contra hc; exact hω.2 ⟨h, hc⟩
  · refine (measureReal_union_le _ _).trans ((add_le_add (badRun_le hR hε hp hp1 i false)
      (badRun_le hR hε hp hp1 i true)).trans_eq ?_)
    rw [pow_succ _ (i + 1)]; field_simp; ring

/-- Theorem 3.6 (Oracle to generator): from a confident oracle for `x` and an `x`-interval, the
bisection with fresh randomness is a confident generator for `x`. -/
theorem oracle_to_generator {x : ℝ} (hR : IsConfidentOracle ν R x) (h0 : P₀.Has x) :
    IsConfidentGen (seeds ν) (bisectGen R P₀) x := fun p hp hp1 =>
  { short := fun _ hε _ ω => bisect_stops hR.range hε (Nat.le_ceil _) ω
    good := fun ε hε _ => by
      refine (measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)).trans
        (bisect_good hR h0 hε hp hp1 ⌈2 * P₀.len / ε⌉₊)
      exact ⟨_, le_rfl, hω⟩ }

/-- The bound on the number of steps in the statement of Theorem 3.6. -/
theorem steps_le (hε : 0 < ε) : (⌈2 * P₀.len / ε⌉₊ : ℚ) ≤ 2 * P₀.len / ε + 1 :=
  (Nat.ceil_lt_add_one (div_nonneg (mul_nonneg zero_le_two P₀.len_nonneg) hε.le)).le

end ProbOracles
