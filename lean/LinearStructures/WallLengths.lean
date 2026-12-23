import LinearStructures.WallSplit
import LinearStructures.WallMetric

/-!
# Lengths of split gaps (Corollary 10.4 of `linear_structures.tex`)
-/

namespace LinearStructures.Walls

open Set Filter Topology MeasureTheory

variable {S : Type*} {𝒮 : Space S} {I : Type*} [LinearOrder I] {φ : I → S}

theorem SegIn.btw (hφ : SegIn 𝒮 φ) {i j k : I} (h1 : i ≤ j) (h2 : j ≤ k) :
    Btw 𝒮 (φ i) (φ j) (φ k) := fun C hC =>
  ⟨fun hi hk => (hφ.conv' C hC).out hi hk ⟨h1, h2⟩, fun hi hk => (hφ.conv C hC).out hi hk ⟨h1, h2⟩⟩

/-- Corollary 10.4.  `d` is the metric of Theorem 10 and `f` the distance from the first endpoint of
the segment.  On the closure of the segment `f` is an isometry onto a closed subset `T` of
`[0, d(a, b)]` containing both ends; the gaps of `T` are exactly the intervals between the two
limits of the split gaps, one for each; they are countably many, with total length at most
`d(a, b)`. -/
theorem gap_lengths [DenselyOrdered I] [BoundedOrder I] [TopologicalSpace I] [OrderTopology I]
    (h𝒮 : Good 𝒮) (hφ : SegIn 𝒮 φ) (hopen : ∀ C ∈ 𝒮.W, IsOpen (φ ⁻¹' C.oppᶜ))
    {d : Fam 𝒮 → Fam 𝒮 → ℝ} (hd : IsMetric 𝒮 d)
    (hadd : ∀ p q r, Btw 𝒮 p q r →
      d (h𝒮.old p) (h𝒮.old r) = d (h𝒮.old p) (h𝒮.old q) + d (h𝒮.old q) (h𝒮.old r)) :
    let f : Fam 𝒮 → ℝ := d (h𝒮.old (φ ⊥))
    let R := closure (range fun i => h𝒮.old (φ i))
    let T := f '' R
    let D := f (h𝒮.old (φ ⊤))
    (∀ x ∈ R, ∀ y ∈ R, |f x - f y| = d x y) ∧ IsClosed T ∧ T ⊆ Icc 0 D ∧ 0 ∈ T ∧ D ∈ T ∧
    ∃ lo hi : {A : LowerSet I // IsGap A ∧ Splits 𝒮 φ A} → ℝ,
      (∀ A, (∃ x, Tendsto (fun i => h𝒮.old (φ i)) (low A.1) (𝓝 x) ∧ f x = lo A) ∧
        (∃ x, Tendsto (fun i => h𝒮.old (φ i)) (upp A.1) (𝓝 x) ∧ f x = hi A) ∧
        lo A ∈ T ∧ hi A ∈ T ∧ lo A < hi A ∧ Disjoint (Ioo (lo A) (hi A)) T) ∧
      (∀ t ∈ Icc 0 D, t ∉ T → ∃! A, t ∈ Ioo (lo A) (hi A)) ∧
      Countable {A : LowerSet I // IsGap A ∧ Splits 𝒮 φ A} ∧
      Summable (fun A => hi A - lo A) ∧ ∑' A, (hi A - lo A) ≤ D := by
  intro f R T D
  let inst := hd.metricSpace
  have hdist : ∀ x y : Fam 𝒮, dist x y = d x y := fun _ _ => rfl
  let ψ : I → Fam 𝒮 := fun i => h𝒮.old (φ i)
  have hfc : Continuous f := by
    have : f = fun x => dist (h𝒮.old (φ ⊥)) x := rfl
    rw [this]; exact continuous_const.dist continuous_id
  have hf0 : ∀ x, 0 ≤ f x := fun x => by change 0 ≤ dist _ x; exact dist_nonneg
  have hinc : ∀ i j, i ≤ j → f (ψ j) = f (ψ i) + d (ψ i) (ψ j) := fun i j hij =>
    hadd _ _ _ (hφ.btw bot_le hij)
  have hfm : ∀ i j, i ≤ j → f (ψ i) ≤ f (ψ j) := fun i j hij => by
    have h1 := hinc i j hij
    have h2 : 0 ≤ d (ψ i) (ψ j) := by rw [← hdist]; exact dist_nonneg
    linarith
  have hiso : ∀ x ∈ R, ∀ y ∈ R, |f x - f y| = d x y := by
    have hcl : IsClosed {z : Fam 𝒮 × Fam 𝒮 | |f z.1 - f z.2| = dist z.1 z.2} :=
      isClosed_eq (by fun_prop) (by fun_prop)
    have h0 : range ψ ×ˢ range ψ ⊆ {z : Fam 𝒮 × Fam 𝒮 | |f z.1 - f z.2| = dist z.1 z.2} := by
      rintro ⟨_, _⟩ ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩
      change |f (ψ i) - f (ψ j)| = dist (ψ i) (ψ j)
      rcases le_total i j with h | h
      · have := hinc i j h
        rw [this, hdist, sub_add_cancel_left, abs_neg, abs_of_nonneg]
        rw [← hdist]; exact dist_nonneg
      · have := hinc j i h
        rw [this, dist_comm, hdist, add_sub_cancel_left, abs_of_nonneg]
        rw [← hdist]; exact dist_nonneg
    intro x hx y hy
    have := closure_minimal h0 hcl
    rw [closure_prod_eq] at this
    exact this (show (x, y) ∈ R ×ˢ R from ⟨hx, hy⟩)
  have hRc : IsCompact R := by
    obtain ⟨K, hK, h⟩ := hφ.box ⊥ ⊤
    refine (h𝒮.isCompact_hat K).of_isClosed_subset isClosed_closure ?_
    rw [← h𝒮.closure_old hK]
    exact closure_mono (range_subset_iff.2 fun i => ⟨φ i, h i bot_le le_top, rfl⟩)
  have hTc : IsClosed T := (hRc.image hfc).isClosed
  have hTsub : T ⊆ Icc 0 D := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨hf0 x, ?_⟩
    exact closure_minimal (t := {x | f x ≤ D}) (range_subset_iff.2 fun i => hfm i ⊤ le_top)
      (isClosed_le hfc continuous_const) hx
  have hψT : ∀ i, f (ψ i) ∈ T := fun i => ⟨ψ i, subset_closure ⟨i, rfl⟩, rfl⟩
  have h0T : (0 : ℝ) ∈ T := by
    have : f (ψ ⊥) = 0 := hd.self _
    rw [← this]; exact hψT ⊥
  have hDT : D ∈ T := hψT ⊤
  have hinj : ∀ x ∈ R, ∀ y ∈ R, f x = f y → x = y := fun x hx y hy h =>
    hd.eq x y (by rw [← hiso x hx y hy, h, sub_self, abs_zero])
  -- the map on the doubled completion
  have hlimR : ∀ j : Doubled 𝒮 φ, j.lim h𝒮 hφ ∈ R := fun j => by
    change _ ∈ closure (range fun i => h𝒮.old (φ i))
    rw [← Doubled.lim_range h𝒮 hφ hopen]; exact ⟨j, rfl⟩
  have hmono : ∀ j k : Doubled 𝒮 φ, j < k → f (j.lim h𝒮 hφ) < f (k.lim h𝒮 hφ) := by
    intro j k hjk
    have := j.fil_neBot
    have := k.fil_neBot
    have hle : f (j.lim h𝒮 hφ) ≤ f (k.lim h𝒮 hφ) := by
      refine le_of_tendsto ((hfc.tendsto _).comp (j.tendsto_lim h𝒮 hφ)) ?_
      filter_upwards [Doubled.fil_le hjk] with x hx
      refine ge_of_tendsto ((hfc.tendsto _).comp (k.tendsto_lim h𝒮 hφ)) ?_
      filter_upwards [hx] with y hy using hfm x y hy
    refine lt_of_le_of_ne hle fun e => hjk.ne ?_
    exact Doubled.lim_injective h𝒮 hφ (hinj _ (hlimR j) _ (hlimR k) e)
  let G := {A : LowerSet I // IsGap A ∧ Splits 𝒮 φ A}
  let bl : G → Doubled 𝒮 φ := fun A => Doubled.below A.2.1
  let ab : G → Doubled 𝒮 φ := fun A => Doubled.above A.2.1 A.2.2
  have hba : ∀ A, bl A < ab A := fun A => Doubled.lt_iff.2 (Or.inr ⟨rfl, rfl, rfl⟩)
  have hcov : ∀ A (m : Doubled 𝒮 φ), m ≤ bl A ∨ ab A ≤ m := by
    intro A m
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2⟩ := hcon
    rcases Doubled.lt_iff.1 h1 with h3 | ⟨h3, _, h4⟩
    · rcases Doubled.lt_iff.1 h2 with h5 | ⟨h5, _⟩
      · exact (h3.trans h5).false
      · exact (h3.trans_eq h5).false
    · rcases Doubled.lt_iff.1 h2 with h5 | ⟨_, h5, _⟩
      · exact (h5.trans_eq h3).false
      · rw [h4] at h5; cases h5
  let lo : G → ℝ := fun A => f ((bl A).lim h𝒮 hφ)
  let hi : G → ℝ := fun A => f ((ab A).lim h𝒮 hφ)
  have hlohi : ∀ A, lo A < hi A := fun A => hmono _ _ (hba A)
  have hmono' : ∀ j k : Doubled 𝒮 φ, j ≤ k → f (j.lim h𝒮 hφ) ≤ f (k.lim h𝒮 hφ) := fun j k h =>
    h.eq_or_lt.elim (fun e => by rw [e]) fun h => (hmono j k h).le
  have hdisj : ∀ A, Disjoint (Ioo (lo A) (hi A)) T := by
    intro A
    rw [Set.disjoint_left]
    rintro _ ⟨h1, h2⟩ ⟨x, hx, rfl⟩
    change x ∈ closure (range fun i => h𝒮.old (φ i)) at hx
    rw [← Doubled.lim_range h𝒮 hφ hopen] at hx
    obtain ⟨m, rfl⟩ := hx
    rcases hcov A m with h | h
    · exact (hmono' _ _ h).not_gt h1
    · exact (hmono' _ _ h).not_gt h2
  have hloT : ∀ A, lo A ∈ T := fun A => ⟨_, hlimR _, rfl⟩
  have hhiT : ∀ A, hi A ∈ T := fun A => ⟨_, hlimR _, rfl⟩
  have huniq : ∀ A B : G, ∀ t, t ∈ Ioo (lo A) (hi A) → t ∈ Ioo (lo B) (hi B) → A = B := by
    intro A B t hA hB
    have key : ∀ A B : G, t ∈ Ioo (lo A) (hi A) → t ∈ Ioo (lo B) (hi B) → ab A ≤ ab B := by
      intro A B hA hB
      rcases hcov B (ab A) with h | h
      · exact ((hmono' _ _ h).not_gt (hB.1.trans hA.2)).elim
      · by_contra hcon
        rcases hcov A (ab B) with h' | h'
        · exact (hmono' _ _ h').not_gt (hA.1.trans hB.2)
        · exact hcon h'
    have e := le_antisymm (key A B hA hB) (key B A hB hA)
    have : (ab A).lw = (ab B).lw := by rw [e]
    exact Subtype.ext this
  have hcont : Continuous ψ := by
    refine continuous_iff_continuousAt.2 fun i => tendsto_map'_iff.1
      ((h𝒮.tendsto_old_iff).2 fun C hC hx => ?_)
    exact eventually_map.2 ((hopen C hC).mem_nhds ((h𝒮.old_mem_U hC).1 hx))
  have hex : ∀ t ∈ Icc 0 D, t ∉ T → ∃ A : G, t ∈ Ioo (lo A) (hi A) := by
    intro t ht htT
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hTc.isOpen_compl t htT
    have hfar : ∀ i, f (ψ i) < t → f (ψ i) ≤ t - ε := by
      intro i hi
      by_contra hcon
      push Not at hcon
      exact hball (show f (ψ i) ∈ Metric.ball t ε by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith) (hψT i)
    have hfar' : ∀ i, ¬ f (ψ i) < t → t + ε ≤ f (ψ i) := by
      intro i hi
      by_contra hcon
      push Not at hcon hi
      exact hball (show f (ψ i) ∈ Metric.ball t ε by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith) (hψT i)
    let A : LowerSet I := ⟨{i | f (ψ i) < t}, fun i j hji hi => (hfm j i hji).trans_lt hi⟩
    have hmem : ∀ i, i ∈ A ↔ f (ψ i) < t := fun i => Iff.rfl
    have h0 : f (ψ ⊥) = 0 := hd.self _
    have hbot : ⊥ ∈ A := (hmem _).2 (by
      rw [h0]; exact lt_of_le_of_ne ht.1 fun e => htT (e ▸ h0T))
    have htop : ⊤ ∉ A := fun h => ((hmem _).1 h).not_ge ht.2
    have hfψ : Continuous fun i => f (ψ i) := hfc.comp hcont
    have hgap : IsGap A := by
      refine ⟨⟨⊥, hbot⟩, ⟨⊤, htop⟩, fun a ha => ?_, fun a ha => ?_⟩
      · by_contra hcon
        push Not at hcon
        have h1 : ∀ b, a < b → t ≤ f (ψ b) := fun b hb =>
          not_lt.1 fun h => (hcon b h).not_gt hb
        have hat : a < ⊤ := lt_of_le_of_ne le_top fun e => htop (e ▸ ha)
        have : (𝓝[>] a).NeBot := nhdsGT_neBot_of_exists_gt ⟨⊤, hat⟩
        have h2 : t ≤ f (ψ a) := ge_of_tendsto (hfψ.continuousWithinAt (s := Ioi a))
          (eventually_mem_nhdsWithin.mono h1)
        exact h2.not_gt ha
      · by_contra hcon
        push Not at hcon
        have h1 : ∀ b, b < a → f (ψ b) ≤ t - ε := fun b hb =>
          hfar b (by by_contra h; exact (hcon b h).not_gt hb)
        have hat : ⊥ < a := lt_of_le_of_ne bot_le fun e => ha (e ▸ hbot)
        have : (𝓝[<] a).NeBot := nhdsLT_neBot_of_exists_lt ⟨⊥, hat⟩
        have h2 : f (ψ a) ≤ t - ε := le_of_tendsto (hfψ.continuousWithinAt (s := Iio a))
          (eventually_mem_nhdsWithin.mono h1)
        have h3 := hfar' a ha
        linarith
    have := low_neBot hgap.lower
    have := upp_neBot hgap.upper
    obtain ⟨⟨x, hx, -⟩, ⟨y, hy, -⟩⟩ := hφ.exists_limits h𝒮 hgap
    have hxt : f x ≤ t - ε := by
      refine le_of_tendsto ((hfc.tendsto x).comp hx) ?_
      exact (ev_low hgap.lower).2 ⟨⊥, hbot, fun i hi _ => hfar i hi⟩
    have hyt : t + ε ≤ f y := by
      refine ge_of_tendsto ((hfc.tendsto y).comp hy) ?_
      exact (ev_upp hgap.upper).2 ⟨⊤, htop, fun i hi _ => hfar' i hi⟩
    have hne : x ≠ y := by rintro rfl; linarith
    have hs : Splits 𝒮 φ A := by
      obtain ⟨E, C, h1, h2, h3⟩ := (h𝒮.limits_ne_iff (l := map φ (low A)) (l' := map φ (upp A))
        (x := x) (y := y) hx hy).1 hne
      exact ⟨E, C, h1, eventually_map.1 h2, eventually_map.1 h3⟩
    refine ⟨⟨A, hgap, hs⟩, ?_⟩
    have e1 : (bl ⟨A, hgap, hs⟩).lim h𝒮 hφ = x := Doubled.lim_unique h𝒮 hφ _ hx
    have e2 : (ab ⟨A, hgap, hs⟩).lim h𝒮 hφ = y := Doubled.lim_unique h𝒮 hφ _ hy
    change f ((bl ⟨A, hgap, hs⟩).lim h𝒮 hφ) < t ∧ t < f ((ab ⟨A, hgap, hs⟩).lim h𝒮 hφ)
    rw [e1, e2]; constructor <;> linarith
  have hpd : Pairwise (Function.onFun Disjoint fun A : G => Ioo (lo A) (hi A)) := fun A B hAB =>
    Set.disjoint_left.2 fun t h1 h2 => hAB (huniq A B t h1 h2)
  have hcount : Countable G :=
    hpd.countable_of_isOpen_disjoint (fun _ => isOpen_Ioo) fun A => nonempty_Ioo.2 (hlohi A)
  have hsum : ∑' A : G, ENNReal.ofReal (hi A - lo A) ≤ ENNReal.ofReal D := by
    calc ∑' A : G, ENNReal.ofReal (hi A - lo A) = ∑' A : G, volume (Ioo (lo A) (hi A)) := by
          simp only [Real.volume_Ioo]
      _ = volume (⋃ A : G, Ioo (lo A) (hi A)) :=
          (measure_iUnion hpd fun _ => measurableSet_Ioo).symm
      _ ≤ volume (Icc 0 D) := measure_mono (iUnion_subset fun A t ht =>
          ⟨(hTsub (hloT A)).1.trans ht.1.le, ht.2.le.trans (hTsub (hhiT A)).2⟩)
      _ = ENNReal.ofReal D := by rw [Real.volume_Icc, sub_zero]
  have hnn : ∀ A : G, 0 ≤ hi A - lo A := fun A => (sub_pos.2 (hlohi A)).le
  have hsummable : Summable fun A : G => hi A - lo A := by
    have h1 := ENNReal.summable_toReal (hsum.trans_lt ENNReal.ofReal_lt_top).ne
    simpa only [ENNReal.toReal_ofReal (hnn _)] using h1
  refine ⟨hiso, hTc, hTsub, h0T, hDT, lo, hi, fun A => ⟨⟨_, (bl A).tendsto_lim h𝒮 hφ, rfl⟩,
    ⟨_, (ab A).tendsto_lim h𝒮 hφ, rfl⟩, hloT A, hhiT A, hlohi A, hdisj A⟩, fun t ht htT => ?_,
    hcount, hsummable, ?_⟩
  · obtain ⟨A, hA⟩ := hex t ht htT
    exact ⟨A, hA, fun B hB => huniq B A t hB hA⟩
  · rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsummable] at hsum
    exact (ENNReal.ofReal_le_ofReal_iff (hTsub hDT).1).1 hsum

end LinearStructures.Walls
