import LinearStructures.WallMetric

/-!
# Comparing metrics and wall systems (Theorems 11 and 12, Corollary 10.5)
-/

namespace LinearStructures.Walls

open Set Topology Filter

variable {S T : Type*} {𝒮 : Space S} {𝒯 : Space T}

theorem Sep.symm {D C : Cut S} {p q : S} (h : Sep D C p q) : Sep D C q p := Or.symm h

namespace Good

variable (h𝒮 : Good 𝒮)
include h𝒮

/-- On a compact set of pairs of distinct families finitely many guards separate all the pairs
of old points. -/
theorem guards_of_compact {A : Set (Fam 𝒮 × Fam 𝒮)} (hA : IsCompact A)
    (hne : ∀ z ∈ A, z.1 ≠ z.2) :
    ∃ G : List (Cut S × Cut S), (∀ g ∈ G, Prec 𝒮.W g.1 g.2) ∧
      ∀ p q, (h𝒮.old p, h𝒮.old q) ∈ A → ∃ g ∈ G, Sep g.1 g.2 p q := by
  refine hA.induction_on (p := fun A => ∃ G : List (Cut S × Cut S), (∀ g ∈ G, Prec 𝒮.W g.1 g.2) ∧
      ∀ p q, (h𝒮.old p, h𝒮.old q) ∈ A → ∃ g ∈ G, Sep g.1 g.2 p q) ?_ ?_ ?_ ?_
  · exact ⟨[], by simp, by simp⟩
  · rintro s t hst ⟨G, h1, h2⟩
    exact ⟨G, h1, fun p q h => h2 p q (hst h)⟩
  · rintro s t ⟨G, h1, h2⟩ ⟨G', h3, h4⟩
    refine ⟨G ++ G', fun g hg => (List.mem_append.1 hg).elim (h1 g) (h3 g), fun p q h => ?_⟩
    rcases h with h | h
    · obtain ⟨g, hg, h5⟩ := h2 p q h
      exact ⟨g, List.mem_append.2 (.inl hg), h5⟩
    · obtain ⟨g, hg, h5⟩ := h4 p q h
      exact ⟨g, List.mem_append.2 (.inr hg), h5⟩
  · rintro ⟨x, y⟩ hz
    obtain ⟨D, C, h, A', hA', B, hB, h1, h2⟩ := h𝒮.sep_nhds (hne _ hz)
    refine ⟨_, mem_nhdsWithin_of_mem_nhds (prod_mem_nhds hA' hB), [(D, C)], by simpa using h, ?_⟩
    rintro p q ⟨h3, h4⟩
    exact ⟨_, List.mem_singleton.2 rfl, (h𝒮.sep_iff h).2 (Or.inl ⟨h1 h3, h2 h4⟩)⟩

/-- Near a family, finitely many guards separate no two old points. -/
theorem nhds_no_sep (x : Fam 𝒮) (G : List (Cut S × Cut S)) (hG : ∀ g ∈ G, Prec 𝒮.W g.1 g.2) :
    ∃ N ∈ 𝓝 x, ∀ p q, h𝒮.old p ∈ N → h𝒮.old q ∈ N → ∀ g ∈ G, ¬ Sep g.1 g.2 p q := by
  induction G with
  | nil => exact ⟨univ, univ_mem, by simp⟩
  | cons g G ih =>
    obtain ⟨N, hN, h1⟩ := ih fun g hg => hG g (by simp [hg])
    have hg := hG g (by simp)
    have : ∃ M ∈ 𝓝 x, ∀ p q, h𝒮.old p ∈ M → h𝒮.old q ∈ M → ¬ Sep g.1 g.2 p q := by
      by_cases hx : x ∈ V 𝒮 g.1
      · refine ⟨(V 𝒮 g.2.flip)ᶜ, (h𝒮.isClosed_V (𝒮.flip _ hg.outer_mem)).isOpen_compl.mem_nhds
          fun h' => disjoint_left.1 (V_disjoint hg) hx h', fun p q hp hq hs => ?_⟩
        rcases (h𝒮.sep_iff hg).1 hs with ⟨_, h⟩ | ⟨_, h⟩
        · exact hq h
        · exact hp h
      · refine ⟨(V 𝒮 g.1)ᶜ, (h𝒮.isClosed_V hg.inner_mem).isOpen_compl.mem_nhds hx,
          fun p q hp hq hs => ?_⟩
        rcases (h𝒮.sep_iff hg).1 hs with ⟨h, _⟩ | ⟨h, _⟩
        · exact hp h
        · exact hq h
    obtain ⟨M, hM, h2⟩ := this
    refine ⟨N ∩ M, inter_mem hN hM, fun p q hp hq g' hg' => ?_⟩
    rcases List.mem_cons.1 hg' with rfl | hg'
    · exact h2 p q hp.2 hq.2
    · exact h1 p q hp.1 hq.1 g' hg'

end Good

/-! ### Extending a map (Theorem 12) -/

/-- The two tests of Theorem 12. -/
def MapTests (𝒮 : Space S) (𝒯 : Space T) (h : S → T) : Prop :=
  ∀ K ∈ 𝒮.Box, (∃ L ∈ 𝒯.Box, h '' K ⊆ L) ∧
    ∀ D C, Prec 𝒯.W D C → ∃ G : List (Cut S × Cut S), (∀ g ∈ G, Prec 𝒮.W g.1 g.2) ∧
      ∀ p ∈ K, ∀ q ∈ K, Sep D C (h p) (h q) → ∃ g ∈ G, Sep g.1 g.2 p q

section Map

variable (h𝒮 : Good 𝒮) (h𝒯 : Good 𝒯) {h : S → T}
include h𝒮 h𝒯

theorem mapTests_of_extension {H : Fam 𝒮 → Fam 𝒯} (hH : Continuous H)
    (hold : ∀ p, H (h𝒮.old p) = h𝒯.old (h p)) : MapTests 𝒮 𝒯 h := by
  intro K hK
  have := h𝒮.t2
  have hKc := h𝒮.isCompact_hat K
  obtain ⟨p₀, _⟩ := 𝒮.geometry.inhabited K hK
  have : Nonempty T := ⟨h p₀⟩
  constructor
  · obtain ⟨L, hL, h1⟩ := h𝒯.compact_subset_hat (hKc.image hH)
    refine ⟨L, hL, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    refine (h𝒯.old_mem_hat hL).1 (h1 ⟨h𝒮.old p, (h𝒮.old_mem_hat hK).2 hp, hold p⟩)
  · intro D C hDC
    have hcl : IsClosed {z : Fam 𝒮 × Fam 𝒮 | H z.1 ∈ V 𝒯 D ∧ H z.2 ∈ V 𝒯 C.flip} :=
      ((h𝒯.isClosed_V hDC.inner_mem).preimage (hH.comp continuous_fst)).inter
        ((h𝒯.isClosed_V (𝒯.flip _ hDC.outer_mem)).preimage (hH.comp continuous_snd))
    obtain ⟨G, h1, h2⟩ := h𝒮.guards_of_compact ((hKc.prod hKc).inter_right hcl) (by
      rintro ⟨x, y⟩ ⟨_, hx, hy⟩ (rfl : x = y)
      exact disjoint_left.1 (V_disjoint hDC) hx hy)
    refine ⟨G, h1, fun p hp q hq hs => ?_⟩
    have hp' := (h𝒮.old_mem_hat hK).2 hp
    have hq' := (h𝒮.old_mem_hat hK).2 hq
    rcases (h𝒯.sep_iff hDC).1 hs with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact h2 p q ⟨⟨hp', hq'⟩, by simpa [hold] using h3, by simpa [hold] using h4⟩
    · obtain ⟨g, hg, hs'⟩ := h2 q p ⟨⟨hq', hp'⟩, by simpa [hold] using h3, by simpa [hold] using h4⟩
      exact ⟨g, hg, hs'.symm⟩

theorem exists_limit (ht : MapTests 𝒮 𝒯 h) (x : Fam 𝒮) :
    ∃ y, Tendsto (fun p => h𝒯.old (h p)) (comap h𝒮.old (𝓝 x)) (𝓝 y) := by
  obtain ⟨K, hK, hKx⟩ := h𝒮.exists_nhd x
  obtain ⟨⟨L, hL, hKL⟩, hG⟩ := ht K hK
  have hnb : (comap h𝒮.old (𝓝 x)).NeBot := by
    refine comap_neBot fun N hN => ?_
    obtain ⟨_, h1, p, rfl⟩ := mem_closure_iff_nhds.1 (h𝒮.denseRange_old x) N hN
    exact ⟨p, h1⟩
  have hmK : ∀ᶠ p in comap h𝒮.old (𝓝 x), p ∈ K := by
    filter_upwards [preimage_mem_comap hKx] with p hp using (h𝒮.old_mem_hat hK).1 hp
  have hev : ∀ᶠ p in comap h𝒮.old (𝓝 x), h𝒯.old (h p) ∈ hat 𝒯 L := by
    filter_upwards [hmK] with p hp using (h𝒯.old_mem_hat hL).2 (hKL ⟨p, hp, rfl⟩)
  obtain ⟨y, _, hcl⟩ := (h𝒯.isCompact_hat L).exists_mapClusterPt (tendsto_principal.2 hev)
  refine ⟨y, (h𝒯.isCompact_hat L).tendsto_nhds_of_unique_mapClusterPt hev fun y' _ hy' => ?_⟩
  by_contra hne
  obtain ⟨D, C, hDC, A, hA, B, hB, h1, h2⟩ := h𝒯.sep_nhds hne
  obtain ⟨G, hG1, hG2⟩ := hG D C hDC
  obtain ⟨N, hN, h3⟩ := h𝒮.nhds_no_sep x G hG1
  have hN' := hmK.and (preimage_mem_comap hN)
  obtain ⟨p, hp, hpK, hpN⟩ := ((hy'.frequently hA).and_eventually hN').exists
  obtain ⟨q, hq, hqK, hqN⟩ := ((hcl.frequently hB).and_eventually hN').exists
  obtain ⟨g, hg, hs⟩ := hG2 p hpK q hqK ((h𝒯.sep_iff hDC).2 (Or.inl ⟨h1 hp, h2 hq⟩))
  exact h3 p q hpN hqN g hg hs

/-- Theorem 12: `h` extends continuously to the spaces of families exactly when the two tests
hold. -/
theorem extends_iff : (∃ H : Fam 𝒮 → Fam 𝒯, Continuous H ∧ ∀ p, H (h𝒮.old p) = h𝒯.old (h p)) ↔
    MapTests 𝒮 𝒯 h := by
  refine ⟨fun ⟨H, h1, h2⟩ => mapTests_of_extension h𝒮 h𝒯 h1 h2, fun ht => ?_⟩
  let := strictTop 𝒮
  have := h𝒯.t2
  have := h𝒯.locallyCompact
  have hd : IsDenseInducing h𝒮.old := ⟨h𝒮.isEmbedding_old.isInducing, h𝒮.denseRange_old⟩
  refine ⟨hd.extend fun p => h𝒯.old (h p), hd.continuous_extend (exists_limit h𝒮 h𝒯 ht),
    fun p => ?_⟩
  obtain ⟨y, hy⟩ := exists_limit h𝒮 h𝒯 ht (h𝒮.old p)
  rw [hd.extend_eq_of_tendsto hy]
  have h1 : Tendsto (fun q => h𝒯.old (h q)) (pure p) (𝓝 y) := hy.mono_left (by
    rw [← hd.isInducing.nhds_eq_comap]; exact pure_le_nhds p)
  exact tendsto_nhds_unique h1 (tendsto_pure_nhds _ _)

omit h𝒮 h𝒯 in
/-- The extension is unique. -/
theorem extension_unique (h𝒮 : Good 𝒮) (h𝒯 : Good 𝒯) {H H' : Fam 𝒮 → Fam 𝒯} (hH : Continuous H)
    (hH' : Continuous H') (h : ∀ p, H (h𝒮.old p) = H' (h𝒮.old p)) : H = H' := by
  have := h𝒯.t2
  exact h𝒮.denseRange_old.equalizer hH hH' (funext h)

end Map

/-- Corollary 10.5, first statement. -/
theorem homeo_iff {𝒮 𝒯 : Space S} (h𝒮 : Good 𝒮) (h𝒯 : Good 𝒯) :
    (∃ Φ : Fam 𝒮 ≃ₜ Fam 𝒯, ∀ p, Φ (h𝒮.old p) = h𝒯.old p) ↔
      MapTests 𝒮 𝒯 id ∧ MapTests 𝒯 𝒮 id := by
  constructor
  · rintro ⟨Φ, h⟩
    exact ⟨mapTests_of_extension h𝒮 h𝒯 Φ.continuous h,
      mapTests_of_extension h𝒯 h𝒮 Φ.symm.continuous fun p => by simp [← h]⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨H, hH, h3⟩ := (extends_iff h𝒮 h𝒯).2 h1
    obtain ⟨H', hH', h4⟩ := (extends_iff h𝒯 h𝒮).2 h2
    have e1 := extension_unique h𝒮 h𝒮 (hH'.comp hH) continuous_id fun p => by simp [h3, h4]
    have e2 := extension_unique h𝒯 h𝒯 (hH.comp hH') continuous_id fun p => by simp [h3, h4]
    exact ⟨⟨⟨H, H', congrFun e1, congrFun e2⟩, hH, hH'⟩, h3⟩

/-- Corollary 10.5, second statement: adding walls, with the same bounded sets and each new box
inside an old box, gives a continuous surjection from the finer completion to the coarser. -/
theorem forget_walls {𝒮 𝒯 : Space S} (h𝒮 : Good 𝒮) (h𝒯 : Good 𝒯) (hW : 𝒯.W ⊆ 𝒮.W)
    (hB : ∀ K, 𝒯.Bdd K → 𝒮.Bdd K) (hbox : ∀ K ∈ 𝒮.Box, ∃ L ∈ 𝒯.Box, K ⊆ L) :
    ∃ H : Fam 𝒮 → Fam 𝒯, Continuous H ∧ Function.Surjective H ∧
      ∀ p, H (h𝒮.old p) = h𝒯.old p := by
  obtain ⟨H, hH, h1⟩ := (extends_iff h𝒮 h𝒯 (h := id)).2 fun K hK => by
    obtain ⟨L, hL, h1⟩ := hbox K hK
    exact ⟨⟨L, hL, by simpa using h1⟩, fun D C hDC =>
      ⟨[(D, C)], by simpa using ⟨hW hDC.inner_mem, hW hDC.outer_mem, hDC.ne, hDC.gap⟩,
        fun p _ q _ hs => ⟨_, List.mem_singleton.2 rfl, hs⟩⟩⟩
  refine ⟨H, hH, fun y => ?_, h1⟩
  have := h𝒯.t2
  obtain ⟨K, hK⟩ := y.2.existence
  have hKT := y.2.boxes hK
  have hKS : K ∈ 𝒮.Box := ⟨hKT.1, hB _ hKT.2.1, by
    obtain ⟨L, hL, e⟩ := hKT.2.2; exact ⟨L, fun c hc => hW (hL c hc), e⟩⟩
  have hcl : IsClosed (H '' hat 𝒮 K) := ((h𝒮.isCompact_hat K).image hH).isClosed
  have hy : y ∈ hat 𝒯 K := hK
  rw [← h𝒯.closure_old hKT] at hy
  obtain ⟨x, _, hx⟩ := closure_minimal (by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨h𝒮.old p, (h𝒮.old_mem_hat hKS).2 hp, h1 p⟩) hcl hy
  exact ⟨x, hx⟩

/-! ### Testing a metric (Theorem 11) -/

theorem comp_interleave {α β : Type*} (f : α → β) (p q : ℕ → α) :
    (fun n => f (interleave p q n)) = interleave (fun n => f (p n)) fun n => f (q n) := by
  funext n; simp only [interleave]; split_ifs <;> rfl

/-- A map with values in a regular space extends along a dense map as soon as it preserves
convergence of sequences. -/
theorem extend_of_seq {X Y : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    [TopologicalSpace Y] [T3Space Y] {i : S → X} {j : S → Y} (hi : DenseRange i)
    (h : ∀ p : ℕ → S, (∃ x, Tendsto (fun n => i (p n)) atTop (𝓝 x)) →
      ∃ y, Tendsto (fun n => j (p n)) atTop (𝓝 y)) :
    ∃ H : X → Y, Continuous H ∧ ∀ s, H (i s) = j s := by
  let := TopologicalSpace.induced i inferInstance
  have hd : IsDenseInducing i := ⟨⟨rfl⟩, hi⟩
  have hlim : ∀ x, ∃ y, Tendsto j (comap i (𝓝 x)) (𝓝 y) := by
    intro x
    obtain ⟨u, hu, hx⟩ := mem_closure_iff_seq_limit.1 (hi x)
    choose p hp using hu
    have hx' : Tendsto (fun n => i (p n)) atTop (𝓝 x) := by simpa [hp] using hx
    obtain ⟨y, hy⟩ := h p ⟨x, hx'⟩
    refine ⟨y, tendsto_iff_seq_tendsto.2 fun q hq => ?_⟩
    have hq' : Tendsto (fun n => i (q n)) atTop (𝓝 x) := tendsto_comap_iff.1 hq
    obtain ⟨z, hz⟩ := h (interleave p q) ⟨x, by rw [comp_interleave]; exact tendsto_interleave.2 ⟨hx', hq'⟩⟩
    rw [comp_interleave, tendsto_interleave] at hz
    rw [tendsto_nhds_unique hy hz.1]
    exact hz.2
  refine ⟨hd.extend j, hd.continuous_extend hlim, fun s => ?_⟩
  obtain ⟨y, hy⟩ := hlim (i s)
  rw [hd.extend_eq_of_tendsto hy]
  have h1 : Tendsto j (pure s) (𝓝 y) := hy.mono_left (by
    rw [← hd.isInducing.nhds_eq_comap]; exact pure_le_nhds s)
  exact tendsto_nhds_unique h1 (tendsto_pure_nhds _ _)

section Metric

variable [MetricSpace S]

/-- The identity on `S` extends to a homeomorphism of the metric completion with the space of
families. -/
def Compatible (h𝒮 : Good 𝒮) : Prop :=
  ∃ Φ : UniformSpace.Completion S ≃ₜ Fam 𝒮, ∀ p : S, Φ p = h𝒮.old p

/-- The three tests of Theorem 11. -/
structure MetricTests (𝒮 : Space S) : Prop where
  resolution : ∀ K ∈ 𝒮.Box, ∀ ε > 0, ∃ G : List (Cut S × Cut S), (∀ g ∈ G, Prec 𝒮.W g.1 g.2) ∧
    ∀ p ∈ K, ∀ q ∈ K, ε ≤ dist p q → ∃ g ∈ G, Sep g.1 g.2 p q
  positive : ∀ K ∈ 𝒮.Box, ∀ D C, Prec 𝒮.W D C →
    ∃ η > 0, ∀ p ∈ K ∩ D.side, ∀ q ∈ K ∩ C.opp, η ≤ dist p q
  tails : ∀ p : ℕ → S, CauchySeq p → ∃ K ∈ 𝒮.Box, ∃ N, ∀ n ≥ N, p n ∈ K

theorem tests_of_compatible (h𝒮 : Good 𝒮) (h : Compatible h𝒮) : MetricTests 𝒮 := by
  obtain ⟨Φ, hΦ⟩ := h
  have := h𝒮.t2
  have hdist : Continuous fun z : Fam 𝒮 × Fam 𝒮 => dist (Φ.symm z.1) (Φ.symm z.2) :=
    (Φ.symm.continuous.comp continuous_fst).dist (Φ.symm.continuous.comp continuous_snd)
  have hs : ∀ p : S, Φ.symm (h𝒮.old p) = p := fun p => by rw [← hΦ, Φ.symm_apply_apply]
  refine ⟨?_, ?_, ?_⟩
  · intro K hK ε hε
    obtain ⟨G, h1, h2⟩ := h𝒮.guards_of_compact
      (((h𝒮.isCompact_hat K).prod (h𝒮.isCompact_hat K)).inter_right
        (isClosed_le (continuous_const (y := ε)) hdist)) (by
      rintro ⟨x, y⟩ ⟨_, h1⟩ (rfl : x = y)
      have h1 : ε ≤ dist (Φ.symm x) (Φ.symm x) := h1
      rw [dist_self] at h1; exact h1.not_gt hε)
    refine ⟨G, h1, fun p hp q hq hpq => h2 p q
      ⟨⟨(h𝒮.old_mem_hat hK).2 hp, (h𝒮.old_mem_hat hK).2 hq⟩, ?_⟩⟩
    change ε ≤ dist (Φ.symm _) (Φ.symm _)
    rw [hs, hs, UniformSpace.Completion.dist_eq]; exact hpq
  · intro K hK D C h
    have h1 : IsCompact (Φ.symm '' (hat 𝒮 K ∩ V 𝒮 D)) :=
      ((h𝒮.isCompact_hat K).inter_right (h𝒮.isClosed_V h.inner_mem)).image Φ.symm.continuous
    have h2 : IsClosed (Φ.symm '' (hat 𝒮 K ∩ V 𝒮 C.flip)) :=
      (((h𝒮.isCompact_hat K).inter_right
        (h𝒮.isClosed_V (𝒮.flip _ h.outer_mem))).image Φ.symm.continuous).isClosed
    have h3 : Disjoint (Φ.symm '' (hat 𝒮 K ∩ V 𝒮 D)) (Φ.symm '' (hat 𝒮 K ∩ V 𝒮 C.flip)) :=
      (disjoint_image_iff Φ.symm.injective).2
        ((V_disjoint h).mono inter_subset_right inter_subset_right)
    obtain ⟨r, hr, h4⟩ := Metric.exists_pos_forall_lt_edist h1 h2 h3
    refine ⟨r, by exact_mod_cast hr, fun p hp q hq => ?_⟩
    have := h4 p ⟨h𝒮.old p, ⟨(h𝒮.old_mem_hat hK).2 hp.1, (h𝒮.old_mem_V h.inner_mem).2 hp.2⟩, hs p⟩
      q ⟨h𝒮.old q, ⟨(h𝒮.old_mem_hat hK).2 hq.1,
        (h𝒮.old_mem_V (𝒮.flip _ h.outer_mem)).2 hq.2⟩, hs q⟩
    rw [UniformSpace.Completion.edist_eq, eDist_nnDist, ENNReal.coe_lt_coe] at this
    rw [dist_nnDist]; exact_mod_cast this.le
  · intro p hp
    have h1 : CauchySeq fun n => (p n : UniformSpace.Completion S) :=
      hp.map (UniformSpace.Completion.uniformContinuous_coe S)
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete h1
    have h2 := (Φ.continuous.tendsto x).comp hx
    exact (h𝒮.wallCauchy_of_tendsto (x := Φ x) (h2.congr fun n => hΦ (p n))).1

theorem cauchy_of_tests (h : MetricTests 𝒮) (p : ℕ → S) : CauchySeq p ↔ WallCauchy 𝒮 p := by
  constructor
  · intro hp
    obtain ⟨K, hK, N, hN⟩ := h.tails p hp
    refine ⟨⟨K, hK, N, hN⟩, fun D C hDC => ?_⟩
    obtain ⟨η, hη, h1⟩ := h.positive K hK D C hDC
    obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.1 hp η hη
    refine ⟨max N M, fun m hm n hn hs => ?_⟩
    have hmK := hN m ((le_max_left _ _).trans hm)
    have hnK := hN n ((le_max_left _ _).trans hn)
    have hd := hM m ((le_max_right _ _).trans hm) n ((le_max_right _ _).trans hn)
    rcases hs with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · exact (h1 _ ⟨hmK, h2⟩ _ ⟨hnK, h3⟩).not_gt hd
    · exact (h1 _ ⟨hnK, h2⟩ _ ⟨hmK, h3⟩).not_gt (by rwa [dist_comm])
  · rintro ⟨⟨K, hK, N, hN⟩, h1⟩
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨G, hG, h2⟩ := h.resolution K hK ε hε
    have : ∀ G : List (Cut S × Cut S), (∀ g ∈ G, Prec 𝒮.W g.1 g.2) →
        ∃ M, ∀ m ≥ M, ∀ n ≥ M, ∀ g ∈ G, ¬ Sep g.1 g.2 (p m) (p n) := by
      intro G
      induction G with
      | nil => exact fun _ => ⟨0, by simp⟩
      | cons g G ih =>
        intro hG
        obtain ⟨M, hM⟩ := ih fun g hg => hG g (by simp [hg])
        obtain ⟨M', hM'⟩ := h1 g.1 g.2 (hG g (by simp))
        refine ⟨max M M', fun m hm n hn g' hg' => ?_⟩
        rcases List.mem_cons.1 hg' with rfl | hg'
        · exact hM' m ((le_max_right _ _).trans hm) n ((le_max_right _ _).trans hn)
        · exact hM m ((le_max_left _ _).trans hm) n ((le_max_left _ _).trans hn) g' hg'
    obtain ⟨M, hM⟩ := this G hG
    refine ⟨max N M, fun m hm n hn => ?_⟩
    by_contra hd
    obtain ⟨g, hg, hs⟩ := h2 _ (hN m ((le_max_left _ _).trans hm)) _
      (hN n ((le_max_left _ _).trans hn)) (not_lt.1 hd)
    exact hM m ((le_max_right _ _).trans hm) n ((le_max_right _ _).trans hn) g hg hs

theorem compatible_of_cauchy (h𝒮 : Good 𝒮) (hc : 𝒮.W.Countable)
    (h : ∀ p : ℕ → S, CauchySeq p ↔ WallCauchy 𝒮 p) : Compatible h𝒮 := by
  have := h𝒮.t2
  have := h𝒮.locallyCompact
  have := Good.secondCountable hc
  have hcoe : DenseRange ((↑) : S → UniformSpace.Completion S) :=
    UniformSpace.Completion.denseRange_coe
  have hconv : ∀ p : ℕ → S, (∃ x : UniformSpace.Completion S,
      Tendsto (fun n => (p n : UniformSpace.Completion S)) atTop (𝓝 x)) ↔ CauchySeq p := by
    intro p
    constructor
    · rintro ⟨x, hx⟩
      simpa [Metric.cauchySeq_iff, UniformSpace.Completion.dist_eq] using hx.cauchySeq
    · intro hp
      exact cauchySeq_tendsto_of_complete (hp.map (UniformSpace.Completion.uniformContinuous_coe S))
  obtain ⟨H, hH, h1⟩ := extend_of_seq hcoe (j := h𝒮.old) fun p hp =>
    h𝒮.converges_iff.2 ((h p).1 ((hconv p).1 hp))
  obtain ⟨H', hH', h2⟩ := extend_of_seq h𝒮.denseRange_old
    (j := ((↑) : S → UniformSpace.Completion S)) fun p hp =>
    (hconv p).2 ((h p).2 (h𝒮.converges_iff.1 hp))
  have e1 : H' ∘ H = id := hcoe.equalizer (hH'.comp hH) continuous_id
    (funext fun s => by simp [h1, h2])
  have e2 : H ∘ H' = id := h𝒮.denseRange_old.equalizer (hH.comp hH') continuous_id
    (funext fun s => by simp [h1, h2])
  exact ⟨⟨⟨H, H', congrFun e1, congrFun e2⟩, hH, hH'⟩, h1⟩

/-- Theorem 11: compatibility, equality of the Cauchy sequences, and the three tests are
equivalent for a metric on `S` when there are countably many walls. -/
theorem compatible_tfae (h𝒮 : Good 𝒮) (hc : 𝒮.W.Countable) :
    List.TFAE [Compatible h𝒮, ∀ p : ℕ → S, CauchySeq p ↔ WallCauchy 𝒮 p, MetricTests 𝒮] := by
  tfae_have 1 → 3 := tests_of_compatible h𝒮
  tfae_have 3 → 2 := cauchy_of_tests
  tfae_have 2 → 1 := compatible_of_cauchy h𝒮 hc
  tfae_finish

/-- The homeomorphism in the definition of compatibility is unique. -/
theorem compatible_unique (h𝒮 : Good 𝒮) {Φ Ψ : UniformSpace.Completion S ≃ₜ Fam 𝒮}
    (h : ∀ p : S, Φ p = h𝒮.old p) (h' : ∀ p : S, Ψ p = h𝒮.old p) : Φ = Ψ := by
  have := h𝒮.t2
  exact Homeomorph.ext (congrFun (UniformSpace.Completion.denseRange_coe.equalizer Φ.continuous
    Ψ.continuous (funext fun p => (h p).trans (h' p).symm)))

end Metric

end LinearStructures.Walls
