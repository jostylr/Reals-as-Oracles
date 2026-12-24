import LinearStructures.WallSplit

/-!
# A sufficient condition for completed lines (Corollary 8.10)

`OrdCarriers` are carriers indexed by arbitrary linear orders.  When any two of them share at most
one point their convex pieces form a line system, and if every nonempty bounded set in each order
has a supremum then every relation is rooted.  Corollary 8.10 applies this to the carriers with
the split gaps doubled.
-/

namespace LinearStructures

open Set

variable {X κ : Type*} {Q : κ → Type*} [∀ c, LinearOrder (Q c)]

/-- Carriers: linearly ordered sets mapped injectively to `X`, any two with at most one common
point. -/
structure OrdCarriers (X κ : Type*) (Q : κ → Type*) [∀ c, LinearOrder (Q c)] where
  γ : ∀ c, Q c → X
  inj : ∀ c, Function.Injective (γ c)
  meet : ∀ c c', c ≠ c' → (range (γ c) ∩ range (γ c')).Subsingleton

namespace OrdCarriers

/-- The lines: the convex sets of a carrier with at least two points. -/
def lines (P : OrdCarriers X κ Q) : Set (Set X) :=
  {l | ∃ c, ∃ M : Set (Q c), M.OrdConnected ∧ M.Nontrivial ∧ l = P.γ c '' M}

variable {P : OrdCarriers X κ Q}

theorem mem_of_image {c : κ} {M : Set (Q c)} {t : Q c} (h : P.γ c t ∈ P.γ c '' M) : t ∈ M := by
  obtain ⟨s, hs, e⟩ := h
  rwa [← P.inj c e]

theorem line_sub {c : κ} {M : Set (Q c)} {m : Set X} (hm : m ∈ P.lines)
    (hs : m ⊆ P.γ c '' M) :
    ∃ N : Set (Q c), N.OrdConnected ∧ N.Nontrivial ∧ N ⊆ M ∧ m = P.γ c '' N := by
  obtain ⟨c', N, hN, hN2, rfl⟩ := hm
  have hc : c = c' := by
    by_contra hne
    exact (hN2.image (P.inj c')).not_subsingleton ((P.meet c c' hne).anti fun p hp =>
      ⟨image_subset_range _ _ (hs hp), image_subset_range _ _ hp⟩)
  subst hc
  exact ⟨N, hN, hN2, fun t ht => mem_of_image (hs ⟨t, ht, rfl⟩), rfl⟩

/-- The convex pieces of the carriers form a line system. -/
theorem isLineSystem : IsLineSystem P.lines where
  two := by rintro _ ⟨c, M, _, h, rfl⟩; exact h.image (P.inj c)
  seg := by
    rintro _ ⟨c, M, hM, _, rfl⟩
    refine ⟨fun x y => ∃ s t, x = P.γ c s ∧ y = P.γ c t ∧ s ≤ t, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · rintro _ ⟨s, hs, rfl⟩; exact ⟨s, s, rfl, rfl, le_rfl⟩
    · rintro _ - _ - _ - ⟨s, t, rfl, rfl, h⟩ ⟨s', t', e, rfl, h'⟩
      obtain rfl := P.inj c e
      exact ⟨s, t', rfl, rfl, h.trans h'⟩
    · rintro _ - _ - ⟨s, t, rfl, rfl, h⟩ ⟨s', t', e, e', h'⟩
      obtain rfl := P.inj c e
      obtain rfl := P.inj c e'
      rw [le_antisymm h h']
    · rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
      exact (le_total s t).imp (fun h => ⟨s, t, rfl, rfl, h⟩) fun h => ⟨t, s, rfl, rfl, h⟩
    · intro m hml hm2
      constructor
      · intro hm
        obtain ⟨N, hN, _, hNM, rfl⟩ := line_sub hm hml
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨t, ht, rfl⟩ ⟨s, s', e1, e2, h1⟩ ⟨r, r', e3, e4, h2⟩
        obtain rfl := P.inj c e1
        obtain rfl := P.inj c e2
        obtain rfl := P.inj c e3
        obtain rfl := P.inj c e4
        exact ⟨_, hN.out ha hb ⟨h1, h2⟩, rfl⟩
      · intro h
        let N : Set (Q c) := P.γ c ⁻¹' m
        have e : m = P.γ c '' N := by
          rw [image_preimage_eq_inter_range]
          exact (inter_eq_left.2 (hml.trans (image_subset_range _ _))).symm
        refine ⟨c, N, ⟨fun a ha b hb t ht => ?_⟩, ?_, e⟩
        · exact h _ ha _ hb _ ⟨t, hM.out (mem_of_image (hml ha)) (mem_of_image (hml hb)) ht, rfl⟩
            ⟨a, t, rfl, rfl, ht.1⟩ ⟨t, b, rfl, rfl, ht.2⟩
        · rw [e] at hm2; exact nontrivial_of_image _ _ hm2

theorem between_eq {c : κ} {M : Set (Q c)} (hM : M.OrdConnected) {s t : Q c} (hs : s ∈ M)
    (ht : t ∈ M) (hst : s < t) :
    between P.lines (P.γ c '' M) (P.γ c s) (P.γ c t) = P.γ c '' Icc s t := by
  apply Subset.antisymm
  · rintro p ⟨_, h⟩
    exact h _ ⟨c, Icc s t, ordConnected_Icc, ⟨s, ⟨le_rfl, hst.le⟩, t, ⟨hst.le, le_rfl⟩, hst.ne⟩, rfl⟩
      (image_mono (hM.out hs ht)) ⟨s, ⟨le_rfl, hst.le⟩, rfl⟩ ⟨t, ⟨hst.le, le_rfl⟩, rfl⟩
  · rintro _ ⟨r, hr, rfl⟩
    refine ⟨⟨r, hM.out hs ht hr, rfl⟩, fun m hm hml h1 h2 => ?_⟩
    obtain ⟨N, hN, _, _, rfl⟩ := line_sub hm hml
    exact ⟨r, hN.out (mem_of_image h1) (mem_of_image h2) hr, rfl⟩

theorem ivl_iff {c : κ} {M : Set (Q c)} (hM : M.OrdConnected) {I : Set X} :
    Ivl P.lines (P.γ c '' M) I ↔ ∃ s ∈ M, ∃ t ∈ M, s ≤ t ∧ I = P.γ c '' Icc s t := by
  constructor
  · rintro (⟨_, ⟨s, hs, rfl⟩, rfl⟩ | ⟨_, ⟨s, hs, rfl⟩, _, ⟨t, ht, rfl⟩, hne, rfl⟩)
    · exact ⟨s, hs, s, hs, le_rfl, by rw [Icc_self, image_singleton]⟩
    · rcases lt_trichotomy s t with h | rfl | h
      · exact ⟨s, hs, t, ht, h.le, between_eq hM hs ht h⟩
      · exact (hne rfl).elim
      · exact ⟨t, ht, s, hs, h.le, by rw [between_comm]; exact between_eq hM ht hs h⟩
  · rintro ⟨s, hs, t, ht, hst, rfl⟩
    rcases hst.eq_or_lt with rfl | hst
    · exact Or.inl ⟨_, ⟨s, hs, rfl⟩, by rw [Icc_self, image_singleton]⟩
    · exact Or.inr ⟨_, ⟨s, hs, rfl⟩, _, ⟨t, ht, rfl⟩,
        fun e => hst.ne (P.inj c e), (between_eq hM hs ht hst).symm⟩

/-- When nonempty bounded sets have suprema, every relation on a line is rooted. -/
theorem gapFree (hT : ∀ c (A : Set (Q c)), A.Nonempty → BddAbove A → ∃ a, IsLUB A a) {l : Set X}
    (hl : l ∈ P.lines) {x : Set (Set X)} (hx : RelP (Ivl P.lines l) x) : ∃ p, {p} ∈ x := by
  obtain ⟨c, M, hM, hM2, rfl⟩ := hl
  let A : Set (Q c) := {s | s ∈ M ∧ ∃ t ∈ M, s ≤ t ∧ P.γ c '' Icc s t ∈ x}
  have hform : ∀ I ∈ x, ∃ s ∈ A, ∃ t ∈ M, s ≤ t ∧ I = P.γ c '' Icc s t := fun I hI => by
    obtain ⟨s, hs, t, ht, hst, rfl⟩ := (ivl_iff hM).1 (hx.ivl I hI)
    exact ⟨s, ⟨hs, t, ht, hst, hI⟩, t, ht, hst, rfl⟩
  obtain ⟨I₀, hI₀⟩ := hx.nonempty
  obtain ⟨s₀, hs₀, t₀, ht₀, _, e₀⟩ := hform I₀ hI₀
  have hub : ∀ s ∈ A, ∀ s' t', P.γ c '' Icc s' t' ∈ x → s ≤ t' := by
    rintro s ⟨_, t, _, _, h1⟩ s' t' h2
    obtain ⟨p, ⟨r, hr, rfl⟩, ⟨r', hr', e⟩⟩ :=
      ((isLineSystem.ivSys ⟨c, M, hM, hM2, rfl⟩).nonempty _ (hx.ivl _ (hx.inter _ h1 _ h2)))
    obtain rfl := P.inj c e
    exact hr.1.trans hr'.2
  obtain ⟨σ, hσ⟩ := hT c A ⟨s₀, hs₀⟩ ⟨t₀, fun s hs => hub s hs s₀ t₀ (e₀ ▸ hI₀)⟩
  have hσM : σ ∈ M := hM.out hs₀.1 ht₀
    ⟨hσ.1 hs₀, hσ.2 fun s hs => hub s hs s₀ t₀ (e₀ ▸ hI₀)⟩
  refine ⟨P.γ c σ, hx.closed _ (Or.inl ⟨_, ⟨_, hσM, rfl⟩, rfl⟩) fun I hI => ?_⟩
  obtain ⟨s, hs, t, ht, _, rfl⟩ := hform I hI
  exact ⟨_, rfl, _, ⟨hσ.1 hs, hσ.2 fun s' hs' => hub s' hs' s t hI⟩, rfl⟩

/-- Traces: if each carrier `Q₀ c` is embedded in `Q c` and `g` carries the points of the smaller
carriers to the larger ones, the lines of the smaller system are the traces, with at least two
points, of the lines of the larger one. -/
theorem trace_iff {X₀ : Type*} {Q₀ : κ → Type*} [∀ c, LinearOrder (Q₀ c)]
    {P₀ : OrdCarriers X₀ κ Q₀} {g : X₀ → X} (e : ∀ c, Q₀ c ↪o Q c)
    (hg : ∀ c i, g (P₀.γ c i) = P.γ c (e c i))
    (hS : ∀ c p t, g p = P.γ c t → ∃ i, e c i = t ∧ P₀.γ c i = p) :
    (∀ L ∈ P.lines, (g ⁻¹' L).Nontrivial → g ⁻¹' L ∈ P₀.lines) ∧
      ∀ l ∈ P₀.lines, ∃ L ∈ P.lines, l = g ⁻¹' L := by
  have himg : ∀ c M, g ⁻¹' (P.γ c '' M) = P₀.γ c '' (e c ⁻¹' M) := by
    intro c M
    ext p
    constructor
    · rintro ⟨t, ht, h⟩
      obtain ⟨i, rfl, rfl⟩ := hS c p t h.symm
      exact ⟨i, ht, rfl⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨_, hi, (hg c i).symm⟩
  constructor
  · rintro _ ⟨c, M, hM, _, rfl⟩ h2
    rw [himg] at h2 ⊢
    exact ⟨c, _, hM.preimage_mono (e c).monotone, nontrivial_of_image _ _ h2, rfl⟩
  · rintro _ ⟨c, M, hM, hM2, rfl⟩
    refine ⟨P.γ c '' {t | ∃ a ∈ M, ∃ b ∈ M, e c a ≤ t ∧ t ≤ e c b},
      ⟨c, _, ⟨?_⟩, (hM2.image (e c).injective).mono ?_, rfl⟩, ?_⟩
    · rintro s ⟨a, ha, _, _, h1, _⟩ s' ⟨_, _, b, hb, _, h2⟩ t ht
      exact ⟨a, ha, b, hb, h1.trans ht.1, ht.2.trans h2⟩
    · rintro _ ⟨a, ha, rfl⟩; exact ⟨a, ha, a, ha, le_rfl, le_rfl⟩
    · rw [himg]
      congr 1
      ext i
      constructor
      · exact fun hi => ⟨i, hi, i, hi, le_rfl, le_rfl⟩
      · rintro ⟨a, ha, b, hb, h1, h2⟩
        exact hM.out ha hb ⟨(e c).le_iff_le.1 h1, (e c).le_iff_le.1 h2⟩

end OrdCarriers

namespace Walls

open Topology Filter

variable {S : Type*} {𝒮 : Space S} {I : Type*} [LinearOrder I] {φ : I → S}

theorem Doubled.le_of_lw_lt {j k : Doubled 𝒮 φ} (h : j.lw < k.lw) : j ≤ k :=
  (Doubled.lt_iff.2 (Or.inl h)).le

/-- A lower copy is below every point with the same or a larger lower set. -/
theorem Doubled.le_of_false {j k : Doubled 𝒮 φ} (h1 : (ofLex j.1).2 = false) (h : j.lw ≤ k.lw) :
    j ≤ k := by
  rcases h.eq_or_lt with h | h
  · refine le_of_not_gt fun h' => ?_
    rcases Doubled.lt_iff.1 h' with h2 | ⟨_, _, h2⟩
    · exact h2.ne h.symm
    · rw [h1] at h2; cases h2
  · exact Doubled.le_of_lw_lt h

theorem Doubled.lw_mono {j k : Doubled 𝒮 φ} (h : j ≤ k) : j.lw ≤ k.lw := by
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  · rcases Doubled.lt_iff.1 h with h | ⟨h, _⟩
    · exact h.le
    · exact h.le

/-- The old points sit in the doubled completion with their order. -/
noncomputable def Doubled.oldEmb (𝒮 : Space S) (φ : I → S) : I ↪o Doubled 𝒮 φ :=
  OrderEmbedding.ofMapLEIff (Doubled.old 𝒮 φ) fun _ _ =>
    ⟨fun h => LowerSet.Iic_le.1 (Doubled.lw_mono h),
      fun h => Doubled.le_of_false rfl (LowerSet.Iic_le.2 h)⟩

/-- Nonempty bounded sets of the doubled completion have suprema. -/
theorem Doubled.exists_isLUB (T : Set (Doubled 𝒮 φ)) (hT : T.Nonempty) (hb : BddAbove T) :
    ∃ a, IsLUB T a := by
  obtain ⟨j₀, hj₀⟩ := hT
  obtain ⟨k₀, hk₀⟩ := hb
  let A : LowerSet I := ⟨{i | ∃ j ∈ T, i ∈ j.lw}, fun a b hba ⟨j, hj, h⟩ => ⟨j, hj, j.lw.lower hba h⟩⟩
  have hle : ∀ j ∈ T, j.lw ≤ A := fun j hj i hi => ⟨j, hj, hi⟩
  have hub : ∀ k ∈ upperBounds T, A ≤ k.lw := fun k hk i ⟨j, hj, hi⟩ => Doubled.lw_mono (hk hj) hi
  by_cases h1 : ∃ j ∈ T, j.lw = A
  · -- the supremum is a member
    by_cases h2 : ∃ j ∈ T, j.lw = A ∧ (ofLex j.1).2 = true
    · obtain ⟨j, hj, h3, h4⟩ := h2
      refine ⟨j, fun k hk => ?_, fun k hk => hk hj⟩
      by_contra h
      rcases Doubled.lt_iff.1 (not_le.1 h) with h5 | ⟨_, h5, _⟩
      · exact h5.not_ge (h3 ▸ hle k hk)
      · rw [h4] at h5; cases h5
    · obtain ⟨j, hj, h3⟩ := h1
      refine ⟨j, fun k hk => ?_, fun k hk => hk hj⟩
      have : (ofLex k.1).2 = false ∨ k.lw < A := by
        by_contra hc
        push Not at hc
        exact h2 ⟨k, hk, le_antisymm (hle k hk) hc.2, by simpa using hc.1⟩
      rcases this with h4 | h4
      · exact Doubled.le_of_false h4 (h3 ▸ hle k hk)
      · exact Doubled.le_of_lw_lt (h3 ▸ h4)
  push Not at h1
  have hlt : ∀ j ∈ T, j.lw < A := fun j hj => (hle j hj).lt_of_ne (h1 j hj)
  have hmax : ∀ a ∈ A, ∃ b ∈ A, a < b := by
    intro a ha
    by_contra hc
    push Not at hc
    obtain ⟨j, hj, h⟩ := ha
    exact (hlt j hj).not_ge fun i hi => j.lw.lower (hc i hi) h
  obtain ⟨a₀, ha₀⟩ := j₀.lw_nonempty
  have hAne : (A : Set I).Nonempty := ⟨a₀, j₀, hj₀, ha₀⟩
  have hnotIic : ∀ k : Doubled 𝒮 φ, k.lw = A → IsGap A := by
    intro k hk
    rcases k.2 with ⟨_, ⟨i, h⟩ | h⟩ | ⟨_, h, _⟩
    · have h : k.lw = LowerSet.Iic i := h
      rw [hk] at h
      obtain ⟨b, hb, hib⟩ := hmax i (h ▸ le_refl i)
      rw [h] at hb
      exact (hib.not_ge hb).elim
    · exact hk ▸ h
    · exact hk ▸ h
  have hcompl : ((A : Set I)ᶜ).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, compl_empty_iff] at h
    have h2 : k₀.lw = A := le_antisymm (fun i _ => (h ▸ mem_univ i : i ∈ (A : Set I))) (hub k₀ hk₀)
    obtain ⟨b, hb⟩ := (hnotIic k₀ h2).upper
    exact hb (h ▸ mem_univ b)
  by_cases hmin : ∃ m, m ∉ A ∧ ∀ a, a ∉ A → m ≤ a
  · obtain ⟨m, hm, h⟩ := hmin
    refine ⟨Doubled.old 𝒮 φ m, fun j hj => Doubled.le_of_lw_lt ((hlt j hj).trans_le ?_), fun k hk =>
      Doubled.le_of_false rfl ?_⟩
    · exact fun i hi => le_of_not_ge fun h' => hm (A.lower h' hi)
    · have h3 : A < k.lw := (hub k hk).lt_of_ne fun e => by
        obtain ⟨b, hb, hbm⟩ := (hnotIic k e.symm).no_min m hm
        exact (h b hb).not_gt hbm
      obtain ⟨q, hq, hqA⟩ := lowerSet_exists h3
      exact fun i hi => k.lw.lower (le_trans hi (h q hqA)) hq
  · push Not at hmin
    have hG : IsGap A := ⟨hAne, hcompl, hmax, hmin⟩
    exact ⟨Doubled.below hG, fun j hj => Doubled.le_of_lw_lt (hlt j hj), fun k hk =>
      Doubled.le_of_false rfl (hub k hk)⟩

section Abstract

variable {κ : Type*} {J : κ → Type*} [∀ c, LinearOrder (J c)] [∀ c, DenselyOrdered (J c)]
  [∀ c, TopologicalSpace (J c)] [∀ c, OrderTopology (J c)]

/-- The closure of a carrier along its closed segments. -/
def segClosure (h𝒮 : Good 𝒮) (φ : I → S) : Set (Fam 𝒮) :=
  ⋃ a, ⋃ b, closure ((fun i => h𝒮.old (φ i)) '' Icc a b)

/-- The carriers of Corollary 8.10 in the space of locating families: each dense carrier with its
split gaps doubled, mapped to the limits. -/
noncomputable def closedCarriers (h𝒮 : Good 𝒮) {φ : ∀ c, J c → S} (hφ : ∀ c, SegIn 𝒮 (φ c))
    (hopen : ∀ c, ∀ C ∈ 𝒮.W, IsOpen (φ c ⁻¹' C.oppᶜ))
    (hmeet : ∀ c c', c ≠ c' → (segClosure h𝒮 (φ c) ∩ segClosure h𝒮 (φ c')).Subsingleton) :
    OrdCarriers (Fam 𝒮) κ fun c => Doubled 𝒮 (φ c) where
  γ := fun c => Doubled.lim h𝒮 (hφ c)
  inj := fun c => Doubled.lim_injective h𝒮 (hφ c)
  meet := fun c c' h => by
    rw [Doubled.lim_range_segments h𝒮 (hφ c) (hopen c),
      Doubled.lim_range_segments h𝒮 (hφ c') (hopen c')]
    exact hmeet c c' h

omit [∀ c, DenselyOrdered (J c)] [∀ c, TopologicalSpace (J c)] [∀ c, OrderTopology (J c)] in
theorem old_mem_segClosure (h𝒮 : Good 𝒮) (φ : ∀ c, J c → S) (c : κ) (i : J c) :
    h𝒮.old (φ c i) ∈ segClosure h𝒮 (φ c) :=
  mem_iUnion₂.2 ⟨i, i, subset_closure ⟨i, ⟨le_rfl, le_rfl⟩, rfl⟩⟩

/-- The old carriers, two of which share at most one point under the hypothesis of
Corollary 8.10. -/
def oldCarriers (h𝒮 : Good 𝒮) {φ : ∀ c, J c → S} (hφ : ∀ c, SegIn 𝒮 (φ c))
    (hmeet : ∀ c c', c ≠ c' → (segClosure h𝒮 (φ c) ∩ segClosure h𝒮 (φ c')).Subsingleton) :
    OrdCarriers S κ J where
  γ := φ
  inj := fun c => (hφ c).inj
  meet := by
    rintro c c' h _ ⟨⟨i, rfl⟩, i', e⟩ _ ⟨⟨j, rfl⟩, j', e'⟩
    exact h𝒮.old_injective (hmeet c c' h
      ⟨old_mem_segClosure h𝒮 φ c i, e ▸ old_mem_segClosure h𝒮 φ c' i'⟩
      ⟨old_mem_segClosure h𝒮 φ c j, e' ▸ old_mem_segClosure h𝒮 φ c' j'⟩)

/-- Corollary 8.10.  Let the old lines be the convex sets with at least two points of dense carriers
`φ c`, whose closed segments lie in boxes and meet the walls as in Theorem 6.  If the unions of
the closures of the closed segments of distinct carriers have at most one common point, these
unions, ordered as the carriers with split gaps doubled, carry a line system on the space of
locating families in which every relation is rooted. -/
theorem abstract_lines (h𝒮 : Good 𝒮) {φ : ∀ c, J c → S} (hφ : ∀ c, SegIn 𝒮 (φ c))
    (hopen : ∀ c, ∀ C ∈ 𝒮.W, IsOpen (φ c ⁻¹' C.oppᶜ))
    (hmeet : ∀ c c', c ≠ c' → (segClosure h𝒮 (φ c) ∩ segClosure h𝒮 (φ c')).Subsingleton) :
    IsLineSystem (oldCarriers h𝒮 hφ hmeet).lines ∧
      IsLineSystem (closedCarriers h𝒮 hφ hopen hmeet).lines ∧
      (∀ c, range ((closedCarriers h𝒮 hφ hopen hmeet).γ c) = segClosure h𝒮 (φ c)) ∧
      (∀ c i, (closedCarriers h𝒮 hφ hopen hmeet).γ c (Doubled.oldEmb 𝒮 (φ c) i) =
        h𝒮.old (φ c i)) ∧
      ∀ l ∈ (closedCarriers h𝒮 hφ hopen hmeet).lines, ∀ x,
        RelP (Ivl (closedCarriers h𝒮 hφ hopen hmeet).lines l) x → ∃ p, {p} ∈ x :=
  ⟨OrdCarriers.isLineSystem, OrdCarriers.isLineSystem,
    fun c => Doubled.lim_range_segments h𝒮 (hφ c) (hopen c), fun c i => Doubled.lim_old h𝒮 (hφ c) i,
    fun _ hl _ hx => OrdCarriers.gapFree (fun _ => Doubled.exists_isLUB) hl hx⟩

/-- Corollary 8.10, the traces.  This needs that a carrier contains every old point in the closure
of one of its closed segments; `trace_fails` shows that it is not automatic. -/
theorem abstract_traces (h𝒮 : Good 𝒮) {φ : ∀ c, J c → S} (hφ : ∀ c, SegIn 𝒮 (φ c))
    (hopen : ∀ c, ∀ C ∈ 𝒮.W, IsOpen (φ c ⁻¹' C.oppᶜ))
    (hmeet : ∀ c c', c ≠ c' → (segClosure h𝒮 (φ c) ∩ segClosure h𝒮 (φ c')).Subsingleton)
    (hold : ∀ c p, h𝒮.old p ∈ segClosure h𝒮 (φ c) → p ∈ range (φ c)) :
    (∀ L ∈ (closedCarriers h𝒮 hφ hopen hmeet).lines, (h𝒮.old ⁻¹' L).Nontrivial →
      h𝒮.old ⁻¹' L ∈ (oldCarriers h𝒮 hφ hmeet).lines) ∧
      ∀ l ∈ (oldCarriers h𝒮 hφ hmeet).lines, ∃ L ∈ (closedCarriers h𝒮 hφ hopen hmeet).lines,
        l = h𝒮.old ⁻¹' L := by
  refine OrdCarriers.trace_iff (fun c => Doubled.oldEmb 𝒮 (φ c))
    (fun c i => (Doubled.lim_old h𝒮 (hφ c) i).symm) fun c p t e => ?_
  have e : h𝒮.old p = Doubled.lim h𝒮 (hφ c) t := e
  obtain ⟨i, rfl⟩ := hold c p (by
    rw [e, segClosure, ← Doubled.lim_range_segments h𝒮 (hφ c) (hopen c)]; exact ⟨t, rfl⟩)
  exact ⟨i, Doubled.lim_injective h𝒮 (hφ c) ((Doubled.lim_old h𝒮 (hφ c) i).trans e), rfl⟩

end Abstract

end Walls

end LinearStructures
