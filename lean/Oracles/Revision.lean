import Oracles.CoarseWork
import Oracles.Examples

/-!
# Claims added to `oracles_short.tex` in the December revision

* Theorem on complete oracles, part (c): there are uncountably many fine families, already for the
  number `0`.
* Section 2: a bounded set of rationals need not have a smallest enclosing rational interval.
* Section 7, Measurement: a device whose possible reading intervals are `[0, 2]` and `[3, 5]`, or
  any two intervals with a gap, is not `η`-coarse for any `η`.
* Section 8, the Collatz constant: arbitrarily good upper bounds for the mass of the successes
  decide each individual question, and conversely.
* Section 9: the overlapping comparison `|x - y| < b` or `|x - y| > a`.
-/

namespace Oracles

open DedekindRelations DedekindRelations.OrderedFieldBase Set

/-! ### Fine families are uncountable -/

/-- `0 ∣ 0` together with the intervals `0 ∣ 1/(n+1)` for `n ∈ A`. -/
def zeroFamily (A : Set ℕ) : Set (Ivl ℚ) :=
  insert (Ivl.pt 0) {J | ∃ n ∈ A, J = ⟨0, 1 / ((n : ℚ) + 1), by positivity⟩}

theorem zeroFamily_fine (A : Set ℕ) : Fine (zeroFamily A) := by
  have h0 : ∀ J ∈ zeroFamily A, J.lo = 0 := by
    rintro J (rfl | ⟨n, -, rfl⟩) <;> rfl
  refine ⟨fun I hI J hJ => ?_, fun ε hε => ⟨_, Or.inl rfl, by simpa [Ivl.len, Ivl.pt] using hε⟩⟩
  have h1 := h0 I hI; have h2 := h0 J hJ
  have h3 := I.le; have h4 := J.le
  ivl

theorem zeroFamily_injective : Function.Injective zeroFamily := by
  have key : ∀ A B : Set ℕ, zeroFamily A = zeroFamily B → A ⊆ B := by
    intro A B h n hn
    have h1 : (⟨0, 1 / ((n : ℚ) + 1), by positivity⟩ : Ivl ℚ) ∈ zeroFamily B :=
      h ▸ Or.inr ⟨n, hn, rfl⟩
    rcases h1 with h1 | ⟨m, hm, h1⟩
    · have h2 : 1 / ((n : ℚ) + 1) = 0 := congrArg Ivl.hi h1
      have : (0 : ℚ) < 1 / ((n : ℚ) + 1) := by positivity
      exact absurd h2 this.ne'
    · have h2 : 1 / ((n : ℚ) + 1) = 1 / ((m : ℚ) + 1) := congrArg Ivl.hi h1
      have h3 : (n : ℚ) + 1 = m + 1 := by simpa using h2
      have h4 : n = m := by exact_mod_cast add_right_cancel h3
      exact h4 ▸ hm
  exact fun A B h => (key A B h).antisymm (key B A h.symm)

/-- There are uncountably many fine families, all for the number `0`. -/
theorem uncountable_fine : ¬ {S : Set (Ivl ℚ) | Fine S ∧ Ivl.pt 0 ∈ S}.Countable := by
  intro h
  have h1 : (range zeroFamily).Countable := h.mono (by
    rintro _ ⟨A, rfl⟩; exact ⟨zeroFamily_fine A, Or.inl rfl⟩)
  have := h1.to_subtype
  have h3 : Countable (Set ℕ) := (Equiv.ofInjective zeroFamily zeroFamily_injective).injective.countable
  exact Function.cantor_surjective _ (exists_surjective_nat (Set ℕ)).choose_spec

/-! ### No smallest enclosing interval -/

/-- `{q ≥ 0 : q² < 2}` has no smallest enclosing rational interval. -/
theorem no_smallest_interval :
    ¬ ∃ I : Ivl ℚ, (∀ q : ℚ, 0 ≤ q → q ^ 2 < 2 → q ∈ I) ∧
      ∀ J : Ivl ℚ, (∀ q : ℚ, 0 ≤ q → q ^ 2 < 2 → q ∈ J) → I ⊆ J := by
  rintro ⟨I, h1, h2⟩
  have h0 : I.lo ≤ 0 ∧ 0 ≤ I.hi := h1 0 le_rfl (by norm_num)
  have hs : (0 : ℝ) ≤ √2 := Real.sqrt_nonneg 2
  have hsq : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hirr := irrational_sqrt_two
  rcases lt_trichotomy (I.hi : ℝ) √2 with h | h | h
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h
    have hq0 : (0 : ℚ) ≤ q := by
      have : (I.hi : ℝ) < q := hq1
      exact h0.2.trans (by exact_mod_cast this.le)
    have hq0' : (0 : ℝ) ≤ q := by exact_mod_cast hq0
    have : (q : ℝ) ^ 2 < 2 := by nlinarith
    have h3 := (h1 q hq0 (by exact_mod_cast this)).2
    have : (q : ℝ) ≤ I.hi := by exact_mod_cast h3
    linarith
  · exact hirr ⟨I.hi, h⟩
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h
    have hq0' : (0 : ℝ) ≤ q := hs.trans hq1.le
    have hq0 : (0 : ℚ) ≤ q := by exact_mod_cast hq0'
    have h3 := (h2 ⟨0, q, hq0⟩ fun p hp hp2 => ⟨hp, by
      have hp2' : (p : ℝ) ^ 2 < 2 := by exact_mod_cast hp2
      have : (p : ℝ) ≤ q := by
        by_contra hc; push Not at hc
        nlinarith
      exact_mod_cast this⟩).2
    have : (I.hi : ℝ) ≤ q := by exact_mod_cast h3
    linarith

/-! ### Two reading intervals with a gap -/

section Gap

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- If two possible reading intervals of the measuring device are disjoint, with the left one
of positive length, then `δ`-Separation fails at every tolerance: the left interval can be a
prophecy, and both of its halves can receive a No from the right one.  The paper's case is
`[0, 2]`, `[3, 5]`; the gap `c - b` can be as small as one likes. -/
theorem gap_not_separated {a b c d : F} (hab : a < b) (hbc : b < c) (hcd : c ≤ d) (δ : F) :
    ¬ Proc.SepAt univ (familyProc {⟨a, b, hab.le⟩, ⟨c, d, hcd⟩})
      (Proc.Pro univ (familyProc {⟨a, b, hab.le⟩, ⟨c, d, hcd⟩})) δ := by
  rw [familyProc_pro fun J _ => Ivl.in_univ J]
  intro h
  have key : ∀ x y : F, x ≤ b → y ≤ b →
      Out.no ⟨c, d, hcd⟩ ∈ familyProc {⟨a, b, hab.le⟩, ⟨c, d, hcd⟩} (Ivl.of x y) δ :=
    fun x y hx hy => no_mem_familyProc.2 ⟨Or.inr rfl, by ivl⟩
  rcases h ⟨a, b, hab.le⟩ (Or.inl rfl) b trivial ⟨hab.le, le_rfl⟩ with h1 | h1
  · exact h1 _ (key _ _ hab.le le_rfl)
  · exact h1 _ (key _ _ le_rfl le_rfl)

/-- Hence no resolution makes such a device a coarse oracle. -/
theorem gap_not_coarse {a b c d : F} (hab : a < b) (hbc : b < c) (hcd : c ≤ d) (η : F) :
    ¬ (familyOracle (D := univ) {⟨a, b, hab.le⟩, ⟨c, d, hcd⟩} ⟨_, Or.inl rfl⟩
      fun J _ => Ivl.in_univ J).Coarse η :=
  fun h => gap_not_separated hab hbc hcd η (h.separation η le_rfl)

end Gap

/-! ### The overlapping comparison -/

/-- For `0 < a < b`, any interval around `z` shorter than `b - a` certifies `z < b` or `z > a`. -/
theorem overlap_decides {a b lo hi : ℚ} (h : hi - lo < b - a) : hi < b ∨ a < lo := by
  by_contra hc; push Not at hc; linarith [hc.1, hc.2]

/-! ### The Collatz constant -/

section Collatz

/-- `1/n²`, with value `0` at `n = 0`. -/
noncomputable def w (n : ℕ) : ℝ := 1 / (n : ℝ) ^ 2

theorem summable_w : Summable w := Real.summable_one_div_nat_pow.2 (by norm_num)

theorem w_nonneg (n : ℕ) : 0 ≤ w n := by unfold w; positivity

variable (S : Set ℕ)

/-- The mass `d` of the `n` that succeed. -/
noncomputable def mass : ℝ := ∑' n, S.indicator w n

theorem summable_mass : Summable (S.indicator w) := summable_w.indicator S

/-- `d = Σ 1/n² - c`, with `c` the mass of the `n` that do not succeed. -/
theorem mass_compl : mass S = ∑' n, w n - mass Sᶜ := by
  have := (summable_mass S).tsum_add (summable_mass Sᶜ)
  unfold mass
  rw [eq_sub_iff_add_eq, ← this]
  exact tsum_congr fun n => congrFun (indicator_self_add_compl S w) n

variable {S}

theorem sum_le_mass {T : Finset ℕ} (hT : (T : Set ℕ) ⊆ S) : ∑ n ∈ T, w n ≤ mass S := by
  have h : ∑ n ∈ T, w n = ∑ n ∈ T, S.indicator w n :=
    Finset.sum_congr rfl fun n hn => (indicator_of_mem (hT hn) w).symm
  rw [h]
  exact (summable_mass S).sum_le_tsum T fun n _ => indicator_nonneg (fun n _ => w_nonneg n) n

/-- The stopping test is correct: if an upper bound for `d` minus the mass found so far is below
`1/n²`, and `n` is not among the successes found so far, then `n` never succeeds. -/
theorem test_correct {T : Finset ℕ} (hT : (T : Set ℕ) ⊆ S) {u : ℝ} (hu : mass S ≤ u) {n : ℕ}
    (hn : n ∉ T) (h : u - ∑ m ∈ T, w m < w n) : n ∉ S := by
  intro hS
  have h1 : ((insert n T : Finset ℕ) : Set ℕ) ⊆ S := by
    rw [Finset.coe_insert]; exact insert_subset hS hT
  have h2 := sum_le_mass h1
  rw [Finset.sum_insert hn] at h2
  linarith

/-- The stopping test terminates: if the stages `T k` exhaust the successes and the bounds `u k`
tend to `d`, then for each `n ≥ 1` either `n` is found at some stage, or the bound falls below
`1/n²` at some stage.  With `test_correct`, computable enclosures of `c` decide each individual
question. -/
theorem test_terminates {T : ℕ → Finset ℕ} (hmono : Monotone T) (hT : ∀ n, n ∈ S ↔ ∃ k, n ∈ T k)
    {u : ℕ → ℝ} (hu : Filter.Tendsto u Filter.atTop (nhds (mass S))) {n : ℕ} (hn : 1 ≤ n) :
    ∃ k, n ∈ T k ∨ u k - ∑ m ∈ T k, w m < w n := by
  have hsum : Filter.Tendsto (fun k => ∑ m ∈ T k, w m) Filter.atTop (nhds (mass S)) := by
    have h1 : ∀ k, ∑ m ∈ T k, w m = ∑ m ∈ T k, S.indicator w m := fun k =>
      Finset.sum_congr rfl fun m hm => (indicator_of_mem ((hT m).2 ⟨k, hm⟩) w).symm
    simp only [h1]
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (summable_mass S).hasSum.tendsto_sum_nat ε hε
    -- all successes below `N` are found by some stage
    have h2 : ∀ N, ∃ K, ∀ m < N, m ∈ S → m ∈ T K := by
      intro N
      induction N with
      | zero => exact ⟨0, fun m hm => absurd hm (Nat.not_lt_zero m)⟩
      | succ N ih =>
        obtain ⟨K, hK⟩ := ih
        by_cases h : N ∈ S
        · obtain ⟨k, hk⟩ := (hT N).1 h
          refine ⟨max K k, fun m hm hmS => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hm with h' | rfl
          · exact hmono (le_max_left _ _) (hK m h' hmS)
          · exact hmono (le_max_right _ _) hk
        · refine ⟨K, fun m hm hmS => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hm with h' | rfl
          · exact hK m h' hmS
          · exact absurd hmS h
    obtain ⟨K, hK⟩ := h2 N
    refine ⟨K, fun k hk => ?_⟩
    have hsub : ∑ m ∈ Finset.range N, S.indicator w m ≤ ∑ m ∈ T k, S.indicator w m := by
      have e : ∑ m ∈ Finset.range N, S.indicator w m =
          ∑ m ∈ (Finset.range N).filter (· ∈ T k), S.indicator w m := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun m hm hm' => ?_
        apply indicator_of_notMem
        intro hS
        exact hm' (Finset.mem_filter.2 ⟨hm, hmono hk (hK m (Finset.mem_range.1 hm) hS)⟩)
      rw [e]
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => (Finset.mem_filter.1 hm).2)
        fun m _ _ => indicator_nonneg (fun m _ => w_nonneg m) m
    have hle : ∑ m ∈ T k, S.indicator w m ≤ mass S :=
      (summable_mass S).sum_le_tsum _ fun m _ => indicator_nonneg (fun m _ => w_nonneg m) m
    have h3 := hN N le_rfl
    rw [Real.dist_eq, abs_lt] at h3 ⊢
    change -ε < _ - mass S ∧ _ - mass S < ε at h3
    constructor <;> linarith
  have hdiff := hu.sub hsum
  rw [sub_self] at hdiff
  have hw : 0 < w n := by
    unfold w
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  obtain ⟨k, hk⟩ := (hdiff.eventually (gt_mem_nhds hw)).exists
  exact ⟨k, Or.inr hk⟩

/-- The tail estimate `Σ_{n ≥ N} 1/n² ≤ 1/(N-1)`, in the form used in the paper. -/
theorem tail_lt {N : ℕ} (hN : 2 < N) : ∑' n, w (n + N) < 2 / N := by
  have hN' : (2 : ℝ) < N := by exact_mod_cast hN
  have h1 : ∀ k : ℕ, ∑ n ∈ Finset.range k, w (n + N) ≤ 1 / ((N : ℝ) - 1) - 1 / ((N : ℝ) - 1 + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have h2 : w (k + N) ≤ 1 / ((N : ℝ) - 1 + k) - 1 / ((N : ℝ) - 1 + (k + 1 : ℕ)) := by
        unfold w
        push_cast
        have p1 : (0 : ℝ) < N - 1 + k := by linarith
        have p2 : (0 : ℝ) < N - 1 + (k + 1) := by linarith
        have p3 : (0 : ℝ) < k + N := by linarith
        rw [div_sub_div _ _ p1.ne' p2.ne', div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
  have hs : Summable fun n => w (n + N) := (summable_nat_add_iff N).2 summable_w
  have h3 : ∑' n, w (n + N) ≤ 1 / ((N : ℝ) - 1) := by
    refine hs.tsum_le_of_sum_range_le fun k => (h1 k).trans ?_
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have : (0 : ℝ) ≤ 1 / ((N : ℝ) - 1 + k) := by
      have : (0 : ℝ) < N - 1 + k := by linarith
      positivity
    linarith
  refine h3.trans_lt ?_
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  linarith

/-- If the individual questions are decided, finite prefixes give enclosures of the mass `c` of
any set of `n`, of length `2/N`. -/
theorem mass_enclosure (S : Set ℕ) {N : ℕ} (hN : 2 < N) :
    ∑ n ∈ Finset.range N, S.indicator w n ≤ mass S ∧
      mass S < ∑ n ∈ Finset.range N, S.indicator w n + 2 / N := by
  have h1 := (summable_mass S).sum_add_tsum_nat_add N
  have h0 : ∀ n, 0 ≤ S.indicator w n := fun n => indicator_nonneg (fun n _ => w_nonneg n) n
  have h2 : ∑' n, S.indicator w (n + N) ≤ ∑' n, w (n + N) :=
    Summable.tsum_le_tsum (fun n => indicator_le_self' (fun _ _ => w_nonneg _) _)
      ((summable_nat_add_iff N).2 (summable_mass S)) ((summable_nat_add_iff N).2 summable_w)
  have h3 : 0 ≤ ∑' n, S.indicator w (n + N) := tsum_nonneg fun n => h0 _
  have h4 := tail_lt hN
  unfold mass
  constructor <;> linarith

/-- `0 ≤ c < 2/N` when no `n < N` contributes. -/
theorem collatz_bound {S : Set ℕ} {N : ℕ} (hN : 2 < N) (h : ∀ n < N, n ∉ S) :
    0 ≤ mass S ∧ mass S < 2 / N := by
  have h1 := mass_enclosure S hN
  rwa [Finset.sum_eq_zero fun n hn => indicator_of_notMem (h n (Finset.mem_range.1 hn)) w,
    zero_add] at h1

end Collatz

end Oracles
