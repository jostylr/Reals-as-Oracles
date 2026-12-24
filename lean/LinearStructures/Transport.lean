import LinearStructures.ConeExamples

/-!
# Carrying a sample of events to another (Sections 2, 4 and 5 of `spacetime.tex`)

A bijection of dense samples that preserves and reflects `≪` extends to exactly one homeomorphism
of the space-times, and this extension preserves and reflects both orders.  `sparse_dense` builds
dense samples in which prescribed coincidences never occur.
-/

namespace LinearStructures.Guarded

open Set Topology Filter

namespace Causal

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M'] {𝒞 : Causal M} {𝒞' : Causal M'}
  {S : Set M} {S' : Set M'}

theorem exists_mid (𝒞 : Causal M) (hS : Dense S) {p q : M} (h : 𝒞.ll p q) :
    ∃ a ∈ S, 𝒞.ll p a ∧ 𝒞.ll a q := by
  obtain ⟨z, hz, hz'⟩ := mem_closure_iff.1 (𝒞.near_future p) _ (𝒞.open_past q) h
  obtain ⟨a, ⟨h1, h2⟩, ha⟩ := hS.inter_open_nonempty _ ((𝒞.open_future p).inter (𝒞.open_past q))
    ⟨z, hz', hz⟩
  exact ⟨a, ha, h1, h2⟩

/-- Old events in the past of `u` have a common old upper bound in the past of `u`. -/
theorem exists_above (𝒞 : Causal M) (hS : Dense S) {p q u : M} (hp : 𝒞.ll p u) (hq : 𝒞.ll q u) :
    ∃ a ∈ S, 𝒞.ll p a ∧ 𝒞.ll q a ∧ 𝒞.ll a u := by
  obtain ⟨z, ⟨h1, h2⟩, h3⟩ := mem_closure_iff.1 (𝒞.near_past u) _
    ((𝒞.open_future p).inter (𝒞.open_future q)) ⟨hp, hq⟩
  obtain ⟨a, ⟨⟨h1, h2⟩, h3⟩, ha⟩ := hS.inter_open_nonempty _
    (((𝒞.open_future p).inter (𝒞.open_future q)).inter (𝒞.open_past u)) ⟨z, ⟨h1, h2⟩, h3⟩
  exact ⟨a, ha, h1, h2, h3⟩

/-- An event whose old past is contained in that of `v` is below `v`. -/
theorem le_of_past (𝒞 : Causal M) (hS : Dense S) {u v : M}
    (h : ∀ a ∈ S, 𝒞.ll a u → 𝒞.ll a v) : 𝒞.le u v := (𝒞.rev.le_iff_old hS).2 h

/-- `u'` corresponds to `u` under the map `f` of old events. -/
def Corr (𝒞 : Causal M) (𝒞' : Causal M') (f : S → S') (u : M) (u' : M') : Prop :=
  (∀ a : S, 𝒞.ll a u → 𝒞'.ll (f a) u') ∧ ∀ a : S, 𝒞.ll u a → 𝒞'.ll u' (f a)

/-- Compact diamonds supply the corresponding event. -/
theorem exists_corr (hS : Dense S) {f : S → S'}
    (hf : ∀ p q : S, 𝒞.ll p q → 𝒞'.ll (f p) (f q)) (u : M) : ∃ u', Corr 𝒞 𝒞' f u u' := by
  have := 𝒞'.t2
  let I := {x : S × S // 𝒞.ll x.1 u ∧ 𝒞.ll u x.2}
  let K : I → Set M' := fun x => {z | 𝒞'.le (f x.1.1) z ∧ 𝒞'.le z (f x.1.2)}
  have hI : Nonempty I := by
    obtain ⟨a, b, ha, hb, -⟩ := 𝒞.small u univ univ_mem
    obtain ⟨a', ha', -, h1⟩ := 𝒞.exists_mid hS ha
    obtain ⟨b', hb', h2, -⟩ := 𝒞.exists_mid hS hb
    exact ⟨⟨(⟨a', ha'⟩, ⟨b', hb'⟩), h1, h2⟩⟩
  have hlt : ∀ x : I, 𝒞'.ll (f x.1.1) (f x.1.2) := fun x => hf _ _ (𝒞.ll_trans x.2.1 x.2.2)
  have hdir : _root_.Directed (fun A B : Set M' => A ⊇ B) K := by
    rintro ⟨⟨a, b⟩, h1, h2⟩ ⟨⟨a', b'⟩, h3, h4⟩
    obtain ⟨c, hc, c1, c2, c3⟩ := 𝒞.exists_above hS h1 h3
    obtain ⟨d, hd, d1, d2, d3⟩ := 𝒞.rev.exists_above hS h2 h4
    refine ⟨⟨(⟨c, hc⟩, ⟨d, hd⟩), c3, d3⟩, fun z hz => ?_, fun z hz => ?_⟩
    · exact ⟨𝒞'.trans _ _ _ (𝒞'.le_of_ll _ _ (hf a ⟨c, hc⟩ c1)) hz.1,
        𝒞'.trans _ _ _ hz.2 (𝒞'.le_of_ll _ _ (hf ⟨d, hd⟩ b d1))⟩
    · exact ⟨𝒞'.trans _ _ _ (𝒞'.le_of_ll _ _ (hf a' ⟨c, hc⟩ c2)) hz.1,
        𝒞'.trans _ _ _ hz.2 (𝒞'.le_of_ll _ _ (hf ⟨d, hd⟩ b' d2))⟩
  obtain ⟨u', hu'⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed K hdir
    (fun x => ⟨_, 𝒞'.refl _, 𝒞'.le_of_ll _ _ (hlt x)⟩) (fun x => 𝒞'.compact _ _ (hlt x))
    fun x => (𝒞'.compact _ _ (hlt x)).isClosed
  rw [mem_iInter] at hu'
  obtain ⟨⟨⟨a₀, b₀⟩, h1, h2⟩⟩ := hI
  refine ⟨u', fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨c, hc, c1, c2⟩ := 𝒞.exists_mid hS ha
    exact 𝒞'.ll_le _ _ _ (hf a ⟨c, hc⟩ c1) (hu' ⟨(⟨c, hc⟩, b₀), c2, h2⟩).1
  · obtain ⟨c, hc, c1, c2⟩ := 𝒞.exists_mid hS hb
    exact 𝒞'.le_ll _ _ _ (hu' ⟨(a₀, ⟨c, hc⟩), h1, c1⟩).2 (hf ⟨c, hc⟩ b c2)

theorem Corr.back (hS : Dense S) {f : S ≃ S'} {u v : M} {u' : M'}
    (h : Corr 𝒞 𝒞' f u u') (h' : Corr 𝒞' 𝒞 f.symm u' v) : v = u := by
  refine 𝒞.antisymm _ _ ?_ ?_
  · refine (𝒞.le_iff_old hS).2 fun a ha hu => ?_
    simpa using h'.2 _ (h.2 ⟨a, ha⟩ hu)
  · refine 𝒞.le_of_past hS fun a ha hu => ?_
    simpa using h'.1 _ (h.1 ⟨a, ha⟩ hu)

/-- **Transport of a sample.**  A bijection of dense samples preserving and reflecting `≪` extends
to a homeomorphism that preserves and reflects both orders, and this is the only continuous
extension. -/
theorem transport (hS : Dense S) (hS' : Dense S') (f : S ≃ S')
    (hf : ∀ p q : S, 𝒞.ll p q ↔ 𝒞'.ll (f p) (f q)) :
    ∃ Φ : M ≃ₜ M', (∀ s : S, Φ s = f s) ∧ (∀ u v, 𝒞.ll u v ↔ 𝒞'.ll (Φ u) (Φ v)) ∧
      (∀ u v, 𝒞.le u v ↔ 𝒞'.le (Φ u) (Φ v)) ∧
      ∀ Ψ : M → M', Continuous Ψ → (∀ s : S, Ψ s = f s) → Ψ = Φ := by
  have hg : ∀ p q : S', 𝒞'.ll p q → 𝒞.ll (f.symm p) (f.symm q) := fun p q h => by
    rw [hf]; simpa using h
  choose G hG using exists_corr (𝒞 := 𝒞) (𝒞' := 𝒞') hS (f := f) fun p q => (hf p q).1
  choose H hH using exists_corr (𝒞 := 𝒞') (𝒞' := 𝒞) hS' (f := f.symm) hg
  have hGH : ∀ u, H (G u) = u := fun u => (hG u).back hS (hH (G u))
  have hHG : ∀ u, G (H u) = u := fun u => Corr.back (f := f.symm) hS' (hH u) (by
    rw [Equiv.symm_symm]; exact hG (H u))
  have hll : ∀ {u v}, 𝒞.ll u v → 𝒞'.ll (G u) (G v) := fun {u v} h => by
    obtain ⟨a, ha, h1, h2⟩ := 𝒞.exists_mid hS h
    exact 𝒞'.ll_trans ((hG u).2 ⟨a, ha⟩ h1) ((hG v).1 ⟨a, ha⟩ h2)
  have hll' : ∀ {u v}, 𝒞'.ll u v → 𝒞.ll (H u) (H v) := fun {u v} h => by
    obtain ⟨a, ha, h1, h2⟩ := 𝒞'.exists_mid hS' h
    exact 𝒞.ll_trans ((hH u).2 ⟨a, ha⟩ h1) ((hH v).1 ⟨a, ha⟩ h2)
  have cG : Continuous G := by
    refine continuous_iff_continuousAt.2 fun u N hN => ?_
    rw [mem_map]
    obtain ⟨a, b, h1, h2, h3⟩ := 𝒞'.small _ N hN
    have h4 := hll' h1; have h5 := hll' h2
    rw [hGH] at h4 h5
    filter_upwards [(𝒞.open_future _).mem_nhds h4, (𝒞.open_past _).mem_nhds h5] with z hz hz'
    have h6 := hll hz; have h7 := hll hz'
    rw [hHG] at h6 h7
    exact h3 ⟨𝒞'.le_of_ll _ _ h6, 𝒞'.le_of_ll _ _ h7⟩
  have cH : Continuous H := by
    refine continuous_iff_continuousAt.2 fun u N hN => ?_
    rw [mem_map]
    obtain ⟨a, b, h1, h2, h3⟩ := 𝒞.small _ N hN
    have h4 := hll h1; have h5 := hll h2
    rw [hHG] at h4 h5
    filter_upwards [(𝒞'.open_future _).mem_nhds h4, (𝒞'.open_past _).mem_nhds h5] with z hz hz'
    have h6 := hll' hz; have h7 := hll' hz'
    rw [hGH] at h6 h7
    exact h3 ⟨𝒞.le_of_ll _ _ h6, 𝒞.le_of_ll _ _ h7⟩
  have hold : ∀ s : S, G s = f s := fun s => by
    refine 𝒞'.antisymm _ _ ?_ ?_
    · refine (𝒞'.le_iff_old hS').2 fun a ha h => ?_
      have := (hG s).2 (f.symm ⟨a, ha⟩) ((hf _ _).2 (by simpa using h))
      simpa using this
    · refine 𝒞'.le_of_past hS' fun a ha h => ?_
      have := (hG s).1 (f.symm ⟨a, ha⟩) ((hf _ _).2 (by simpa using h))
      simpa using this
  have hiff : ∀ u v, 𝒞.ll u v ↔ 𝒞'.ll (G u) (G v) := fun u v =>
    ⟨hll, fun h => by have := hll' h; rwa [hGH, hGH] at this⟩
  refine ⟨⟨⟨G, H, hGH, hHG⟩, cG, cH⟩, hold, hiff, fun u v => ?_, fun Ψ hΨ hs => ?_⟩
  · change _ ↔ 𝒞'.le (G u) (G v)
    rw [𝒞.le_iff_old hS, 𝒞'.le_iff_old hS']
    constructor
    · intro h r hr hv
      have h1 := h (f.symm ⟨r, hr⟩) (f.symm ⟨r, hr⟩).2 ((hiff _ _).2 (by rw [hold]; simpa using hv))
      have h2 := hll h1
      rw [hold] at h2; simpa using h2
    · intro h r hr hv
      have h1 := h (f ⟨r, hr⟩) (f ⟨r, hr⟩).2 (by have := hll hv; rwa [hold ⟨r, hr⟩] at this)
      exact (hiff _ _).2 (by rw [hold ⟨r, hr⟩]; exact h1)
  · have := 𝒞'.t2
    exact hΨ.ext_on hS cG fun s hs' => (hs ⟨s, hs'⟩).trans (hold ⟨s, hs'⟩).symm

end Causal

/-! ### Samples without coincidences -/

/-- A dense countable sample can avoid any relation that finitely many earlier points cannot force
on a whole open set. -/
theorem sparse_dense {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] [Nonempty X]
    (R : X → X → Prop) (h : ∀ O : Set X, IsOpen O → O.Nonempty → ∀ F : Finset X,
      ∃ p ∈ O, ∀ q ∈ F, ¬ R q p) :
    ∃ u : ℕ → X, DenseRange u ∧ ∀ m n, m < n → ¬ R (u m) (u n) := by
  classical
  obtain ⟨b, hbc, hbe, hb⟩ := TopologicalSpace.exists_countable_basis X
  have hne : b.Nonempty := by
    obtain ⟨x⟩ := ‹Nonempty X›
    obtain ⟨V, hV, -⟩ := hb.exists_subset_of_mem_open (mem_univ x) isOpen_univ
    exact ⟨V, hV⟩
  obtain ⟨B, hB⟩ := hbc.exists_eq_range hne
  have hBmem : ∀ n, B n ∈ b := fun n => hB ▸ mem_range_self n
  choose c hc hcF using fun (n : ℕ) => h (B n) (hb.isOpen (hBmem n))
    (ne_empty_iff_nonempty.1 fun h => hbe (h ▸ hBmem n))
  let g : ℕ → Finset X := fun n => Nat.rec ∅ (fun n F => insert (c n F) F) n
  have hmono : Monotone g := monotone_nat_of_le_succ fun n => Finset.subset_insert _ _
  refine ⟨fun n => c n (g n), ?_, fun m n hmn => ?_⟩
  · refine hb.dense_iff.2 fun O hO hOne => ?_
    rw [hB] at hO
    obtain ⟨n, rfl⟩ := hO
    exact ⟨_, hc n (g n), mem_range_self n⟩
  · exact hcF n (g n) _ (hmono (Nat.succ_le_of_lt hmn) (Finset.mem_insert_self _ _))

/-- In positive spatial dimension there is a dense sample of events in which no stationary observer
has two events: different events are at different places. -/
theorem sparse_events (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    [SecondCountableTopology E] :
    ∃ S : Set (ℝ × E), Dense S ∧ S.Countable ∧ InjOn Prod.snd S := by
  classical
  obtain ⟨u, hu, h⟩ := sparse_dense (X := ℝ × E) (fun p q => p.2 = q.2) fun O hO hne F => by
    have h1 : (Prod.snd '' O).Infinite := by
      obtain ⟨z, hz⟩ := hne
      exact infinite_of_mem_nhds z.2 ((isOpenMap_snd O hO).mem_nhds ⟨z, hz, rfl⟩)
    obtain ⟨_, ⟨p, hp, rfl⟩, h2⟩ := h1.exists_notMem_finset (F.image Prod.snd)
    exact ⟨p, hp, fun q hq e => h2 (Finset.mem_image.2 ⟨q, hq, e⟩)⟩
  refine ⟨range u, hu, countable_range u, ?_⟩
  rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ e
  rcases lt_trichotomy m n with hmn | rfl | hmn
  · exact absurd e (h m n hmn)
  · rfl
  · exact absurd e.symm (h n m hmn)

/-- For `n ≥ 2`, and also for `n = 1`, there is a dense sample of `ℝⁿ` in which different points
differ in every coordinate, so that no axis-parallel line has two of them. -/
theorem sparse_grid (ι : Type*) [Fintype ι] :
    ∃ S : Set (ι → ℝ), Dense S ∧ S.Countable ∧ ∀ p ∈ S, ∀ q ∈ S, p ≠ q → ∀ i, p i ≠ q i := by
  classical
  obtain ⟨u, hu, h⟩ := sparse_dense (X := ι → ℝ) (fun p q => ∃ i, p i = q i) fun O hO hne F => by
    obtain ⟨z, hz⟩ := hne
    obtain ⟨ε, hε, hs⟩ := Metric.isOpen_iff.1 hO z hz
    have key : ∀ i, ∃ x ∈ Metric.ball (z i) ε, x ∉ F.image fun q => q i := fun i =>
      (infinite_of_mem_nhds (z i) (Metric.ball_mem_nhds _ hε)).exists_notMem_finset _
    choose p hp hpF using key
    refine ⟨p, hs ?_, fun q hq ⟨i, e⟩ => hpF i (Finset.mem_image.2 ⟨q, hq, e⟩)⟩
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    exact fun i => hp i
  refine ⟨range u, hu, countable_range u, ?_⟩
  rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ hne i e
  rcases lt_trichotomy m n with hmn | rfl | hmn
  · exact h m n hmn ⟨i, e⟩
  · exact hne rfl
  · exact h n m hmn ⟨i, e.symm⟩

/-- A space covered by open parts with countable bases, for instance grid patches, has a countable
base exactly when countably many of the parts already cover it. -/
theorem countable_base_iff {X I : Type*} [TopologicalSpace X] {U : I → Set X}
    (hU : ∀ i, IsOpen (U i)) (hc : ⋃ i, U i = univ) (h2 : ∀ i, SecondCountableTopology (U i)) :
    SecondCountableTopology X ↔ ∃ T : Set I, T.Countable ∧ ⋃ i ∈ T, U i = univ := by
  constructor
  · intro _
    obtain ⟨T, hT, h⟩ := TopologicalSpace.isOpen_iUnion_countable U hU
    exact ⟨T, hT, h.trans hc⟩
  · rintro ⟨T, hT, h⟩
    have := hT.to_subtype
    exact TopologicalSpace.secondCountableTopology_of_countable_cover (U := fun i : T => U i)
      (fun i => hU i) (by rw [← h, biUnion_eq_iUnion])

end LinearStructures.Guarded
