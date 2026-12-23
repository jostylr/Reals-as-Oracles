import LinearStructures.WallReach
import LinearStructures.Systems

/-!
# Line systems given by carriers

A carrier is a line drawn in a set `X`: a set `T` of real parameters with a map to `X`.  When two
carriers share at most one point, the convex pieces of the carriers form a line system.  This
covers Examples 2.2, 2.3 and 2.4 and the completed lines of Theorem 9.
-/

namespace LinearStructures

open Set Topology

variable {X κ : Type*}

/-- Carriers sharing pairwise at most one point. -/
structure Carriers (X κ : Type*) where
  T : κ → Set ℝ
  γ : κ → ℝ → X
  inj : ∀ c, InjOn (γ c) (T c)
  meet : ∀ c c', c ≠ c' → (γ c '' T c ∩ γ c' '' T c').Subsingleton

namespace Carriers

variable (P : Carriers X κ)

/-- `M` is a convex set of parameters of the carrier `c` with at least two points. -/
structure IsPiece (c : κ) (M : Set ℝ) : Prop where
  sub : M ⊆ P.T c
  two : M.Nontrivial
  conv : ∀ a ∈ M, ∀ b ∈ M, ∀ t ∈ P.T c, a ≤ t → t ≤ b → t ∈ M

/-- The lines: the convex pieces of the carriers. -/
def lines : Set (Set X) := {l | ∃ c M, P.IsPiece c M ∧ l = P.γ c '' M}

variable {P}

theorem IsPiece.image_two {c : κ} {M : Set ℝ} (h : P.IsPiece c M) : (P.γ c '' M).Nontrivial :=
  h.two.image_of_injOn ((P.inj c).mono h.sub)

theorem mem_of_image {c : κ} {M : Set ℝ} (hM : M ⊆ P.T c) {t : ℝ} (ht : t ∈ P.T c)
    (h : P.γ c t ∈ P.γ c '' M) : t ∈ M := by
  obtain ⟨s, hs, e⟩ := h
  rwa [← P.inj c (hM hs) ht e]

/-- A line inside a piece of a carrier is a convex part of the piece. -/
theorem line_sub {c : κ} {M : Set ℝ} (hM : P.IsPiece c M) {m : Set X} (hm : m ∈ P.lines)
    (hs : m ⊆ P.γ c '' M) : ∃ N, P.IsPiece c N ∧ N ⊆ M ∧ m = P.γ c '' N := by
  obtain ⟨c', N, hN, rfl⟩ := hm
  have hc : c = c' := by
    by_contra hne
    exact (hN.image_two.not_subsingleton) ((P.meet c c' hne).anti fun p hp =>
      ⟨image_mono hM.sub (hs hp), image_mono hN.sub hp⟩)
  subst hc
  exact ⟨N, hN, fun t ht => mem_of_image hM.sub (hN.sub ht) (hs ⟨t, ht, rfl⟩), rfl⟩

/-- The convex pieces of the carriers form a line system. -/
theorem isLineSystem : IsLineSystem P.lines where
  two := by rintro _ ⟨c, M, h, rfl⟩; exact h.image_two
  seg := by
    rintro _ ⟨c, M, hM, rfl⟩
    refine ⟨fun x y => ∃ s ∈ M, ∃ t ∈ M, x = P.γ c s ∧ y = P.γ c t ∧ s ≤ t, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · rintro _ ⟨s, hs, rfl⟩; exact ⟨s, hs, s, hs, rfl, rfl, le_rfl⟩
    · rintro _ - _ - _ - ⟨s, hs, t, ht, rfl, rfl, h⟩ ⟨s', hs', t', ht', e, rfl, h'⟩
      have := P.inj c (hM.sub ht) (hM.sub hs') e
      subst this
      exact ⟨s, hs, t', ht', rfl, rfl, h.trans h'⟩
    · rintro _ - _ - ⟨s, hs, t, ht, rfl, rfl, h⟩ ⟨s', hs', t', ht', e, e', h'⟩
      have e1 := P.inj c (hM.sub ht) (hM.sub hs') e
      have e2 := P.inj c (hM.sub hs) (hM.sub ht') e'
      rw [le_antisymm h (by rw [e1, e2]; exact h')]
    · rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
      rcases le_total s t with h | h
      · exact Or.inl ⟨s, hs, t, ht, rfl, rfl, h⟩
      · exact Or.inr ⟨t, ht, s, hs, rfl, rfl, h⟩
    · intro m hml hm2
      constructor
      · intro hm
        obtain ⟨N, hN, hNM, rfl⟩ := line_sub hM hm hml
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨t, ht, rfl⟩ ⟨s, hs, s', hs', e1, e2, h1⟩
          ⟨r, hr, r', hr', e3, e4, h2⟩
        have e1 := P.inj c (hN.sub ha) (hM.sub hs) e1
        have e2 := P.inj c (hM.sub ht) (hM.sub hs') e2
        have e3 := P.inj c (hM.sub ht) (hM.sub hr) e3
        have e4 := P.inj c (hN.sub hb) (hM.sub hr') e4
        subst e1; subst e2; subst e3; subst e4
        exact ⟨_, hN.conv _ ha _ hb _ (hM.sub ht) h1 h2, rfl⟩
      · intro h
        let N : Set ℝ := {t | t ∈ M ∧ P.γ c t ∈ m}
        have e : m = P.γ c '' N := by
          ext p
          constructor
          · intro hp
            obtain ⟨t, ht, rfl⟩ := hml hp
            exact ⟨t, ⟨ht, hp⟩, rfl⟩
          · rintro ⟨t, ht, rfl⟩; exact ht.2
        refine ⟨c, N, ⟨fun t ht => hM.sub ht.1, ?_, ?_⟩, e⟩
        · rw [e] at hm2; exact nontrivial_of_image _ _ hm2
        · rintro a ⟨ha, ham⟩ b ⟨hb, hbm⟩ t ht hat htb
          have htM := hM.conv a ha b hb t ht hat htb
          exact ⟨htM, h _ ham _ hbm _ ⟨t, htM, rfl⟩ ⟨a, ha, t, htM, rfl, rfl, hat⟩
            ⟨t, htM, b, hb, rfl, rfl, htb⟩⟩

theorem IsPiece.icc {c : κ} {M : Set ℝ} (hM : P.IsPiece c M) {s t : ℝ} (hs : s ∈ M) (ht : t ∈ M)
    (hst : s < t) : P.IsPiece c (Icc s t ∩ M) :=
  ⟨inter_subset_right.trans hM.sub,
    ⟨s, ⟨⟨le_rfl, hst.le⟩, hs⟩, t, ⟨⟨hst.le, le_rfl⟩, ht⟩, hst.ne⟩,
    fun a ha b hb r hr h1 h2 => ⟨⟨ha.1.1.trans h1, h2.trans hb.1.2⟩, hM.conv a ha.2 b hb.2 r hr h1 h2⟩⟩

/-- The interval between two points of a line. -/
theorem between_eq {c : κ} {M : Set ℝ} (hM : P.IsPiece c M) {s t : ℝ} (hs : s ∈ M) (ht : t ∈ M)
    (hst : s < t) : between P.lines (P.γ c '' M) (P.γ c s) (P.γ c t) = P.γ c '' (Icc s t ∩ M) := by
  apply Subset.antisymm
  · rintro p ⟨_, h⟩
    exact h _ ⟨c, _, hM.icc hs ht hst, rfl⟩ (image_mono inter_subset_right)
      ⟨s, ⟨⟨le_rfl, hst.le⟩, hs⟩, rfl⟩ ⟨t, ⟨⟨hst.le, le_rfl⟩, ht⟩, rfl⟩
  · rintro _ ⟨r, ⟨hr, hrM⟩, rfl⟩
    refine ⟨⟨r, hrM, rfl⟩, fun m hm hml h1 h2 => ?_⟩
    obtain ⟨N, hN, _, rfl⟩ := line_sub hM hm hml
    exact ⟨r, hN.conv s (mem_of_image hN.sub (hM.sub hs) h1) t (mem_of_image hN.sub (hM.sub ht) h2)
      r (hM.sub hrM) hr.1 hr.2, rfl⟩

theorem ivl_iff {c : κ} {M : Set ℝ} (hM : P.IsPiece c M) {I : Set X} :
    Ivl P.lines (P.γ c '' M) I ↔ ∃ s ∈ M, ∃ t ∈ M, s ≤ t ∧ I = P.γ c '' (Icc s t ∩ M) := by
  constructor
  · rintro (⟨_, ⟨s, hs, rfl⟩, rfl⟩ | ⟨_, ⟨s, hs, rfl⟩, _, ⟨t, ht, rfl⟩, hne, rfl⟩)
    · refine ⟨s, hs, s, hs, le_rfl, ?_⟩
      rw [Icc_self, inter_eq_left.2 (singleton_subset_iff.2 hs), image_singleton]
    · rcases lt_trichotomy s t with h | rfl | h
      · exact ⟨s, hs, t, ht, h.le, between_eq hM hs ht h⟩
      · exact (hne rfl).elim
      · exact ⟨t, ht, s, hs, h.le, by rw [between_comm]; exact between_eq hM ht hs h⟩
  · rintro ⟨s, hs, t, ht, hst, rfl⟩
    rcases hst.eq_or_lt with rfl | hst
    · left
      refine ⟨_, ⟨s, hs, rfl⟩, ?_⟩
      rw [Icc_self, inter_eq_left.2 (singleton_subset_iff.2 hs), image_singleton]
    · exact Or.inr ⟨_, ⟨s, hs, rfl⟩, _, ⟨t, ht, rfl⟩,
        fun e => hst.ne (P.inj c (hM.sub hs) (hM.sub ht) e), (between_eq hM hs ht hst).symm⟩

/-- When the parameter sets are closed, every relation on a line is rooted. -/
theorem gapFree (hT : ∀ c, IsClosed (P.T c)) {l : Set X} (hl : l ∈ P.lines) {x : Set (Set X)}
    (hx : RelP (Ivl P.lines l) x) : ∃ p, {p} ∈ x := by
  obtain ⟨c, M, hM, rfl⟩ := hl
  let A : Set ℝ := {s | s ∈ M ∧ ∃ t ∈ M, s ≤ t ∧ P.γ c '' (Icc s t ∩ M) ∈ x}
  have hform : ∀ I ∈ x, ∃ s ∈ A, ∃ t ∈ M, s ≤ t ∧ I = P.γ c '' (Icc s t ∩ M) := fun I hI => by
    obtain ⟨s, hs, t, ht, hst, rfl⟩ := (ivl_iff hM).1 (hx.ivl I hI)
    exact ⟨s, ⟨hs, t, ht, hst, hI⟩, t, ht, hst, rfl⟩
  obtain ⟨I₀, hI₀⟩ := hx.nonempty
  obtain ⟨s₀, hs₀, t₀, ht₀, _, e₀⟩ := hform I₀ hI₀
  have hub : ∀ s ∈ A, ∀ s' t', t' ∈ M → P.γ c '' (Icc s' t' ∩ M) ∈ x → s ≤ t' := by
    rintro s ⟨_, t, _, _, h1⟩ s' t' _ h2
    obtain ⟨p, ⟨r, hr, rfl⟩, ⟨r', hr', e⟩⟩ :=
      (LinearStructures.IvSys.nonempty (isLineSystem.ivSys ⟨c, M, hM, rfl⟩) _
        (hx.ivl _ (hx.inter _ h1 _ h2)))
    have := P.inj c (hM.sub hr'.2) (hM.sub hr.2) e
    subst this
    exact hr.1.1.trans hr'.1.2
  have hbd : BddAbove A := ⟨t₀, fun s hs => hub s hs s₀ t₀ ht₀ (e₀ ▸ hI₀)⟩
  have hσT : sSup A ∈ P.T c := (hT c).closure_subset_iff.2 (fun s (hs : s ∈ A) => hM.sub hs.1)
    (csSup_mem_closure ⟨s₀, hs₀⟩ hbd)
  have hσM : sSup A ∈ M := hM.conv s₀ hs₀.1 t₀ ht₀ _ hσT (le_csSup hbd hs₀)
    (csSup_le ⟨s₀, hs₀⟩ fun s hs => hub s hs s₀ t₀ ht₀ (e₀ ▸ hI₀))
  refine ⟨P.γ c (sSup A), hx.closed _ (Or.inl ⟨_, ⟨_, hσM, rfl⟩, rfl⟩) fun I hI => ?_⟩
  obtain ⟨s, hs, t, ht, _, rfl⟩ := hform I hI
  exact ⟨_, rfl, _, ⟨⟨le_csSup hbd hs, csSup_le ⟨s₀, hs₀⟩ fun s' hs' => hub s' hs' s t ht hI⟩, hσM⟩,
    rfl⟩

/-- The system is dense exactly when no carrier has two points with nothing between them. -/
theorem isDense_iff : IsDense P.lines ↔
    ∀ c, ∀ a ∈ P.T c, ∀ b ∈ P.T c, a < b → ∃ t ∈ P.T c, a < t ∧ t < b := by
  constructor
  · intro h c a ha b hb hab
    have hM : P.IsPiece c (P.T c) := ⟨le_rfl, ⟨a, ha, b, hb, hab.ne⟩, fun _ _ _ _ _ ht _ _ => ht⟩
    obtain ⟨p, hp, h1, h2⟩ := h _ ⟨c, _, hM, rfl⟩ _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      fun e => hab.ne (P.inj c ha hb e)
    rw [between_eq hM ha hb hab] at hp
    obtain ⟨t, ⟨ht, htT⟩, rfl⟩ := hp
    exact ⟨t, htT, lt_of_le_of_ne ht.1 fun e => h1 (by rw [e]),
      lt_of_le_of_ne ht.2 fun e => h2 (by rw [e])⟩
  · rintro h _ ⟨c, M, hM, rfl⟩ _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
    have key : ∀ a ∈ M, ∀ b ∈ M, a < b →
        ∃ p ∈ between P.lines (P.γ c '' M) (P.γ c a) (P.γ c b), p ≠ P.γ c a ∧ p ≠ P.γ c b := by
      intro a ha b hb hab
      obtain ⟨t, ht, h1, h2⟩ := h c a (hM.sub ha) b (hM.sub hb) hab
      refine ⟨P.γ c t, ?_, fun e => h1.ne' (P.inj c ht (hM.sub ha) e),
        fun e => h2.ne (P.inj c ht (hM.sub hb) e)⟩
      rw [between_eq hM ha hb hab]
      exact ⟨t, ⟨⟨h1.le, h2.le⟩, hM.conv a ha b hb t ht h1.le h2.le⟩, rfl⟩
    rcases lt_trichotomy a b with hab | rfl | hab
    · exact key a ha b hb hab
    · exact (hne rfl).elim
    · obtain ⟨p, h1, h2, h3⟩ := key b hb a ha hab
      exact ⟨p, by rwa [between_comm], h3, h2⟩

/-- Smaller parameter sets: the lines of the smaller system are the traces of the lines of the
larger one with at least two points. -/
theorem trace_iff {P₀ : Carriers X κ} (hγ : P₀.γ = P.γ) (hT : ∀ c, P₀.T c ⊆ P.T c) {S : Set X}
    (hS : ∀ c, ∀ t ∈ P.T c, P.γ c t ∈ S ↔ t ∈ P₀.T c) :
    (∀ L ∈ P.lines, (L ∩ S).Nontrivial → L ∩ S ∈ P₀.lines) ∧
      ∀ l ∈ P₀.lines, ∃ L ∈ P.lines, l = L ∩ S := by
  have himg : ∀ c M, M ⊆ P.T c → P.γ c '' M ∩ S = P₀.γ c '' (M ∩ P₀.T c) := by
    intro c M hM
    rw [hγ]
    ext p
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, h⟩; exact ⟨t, ⟨ht, (hS c t (hM ht)).1 h⟩, rfl⟩
    · rintro ⟨t, ⟨ht, ht'⟩, rfl⟩; exact ⟨⟨t, ht, rfl⟩, (hS c t (hM ht)).2 ht'⟩
  constructor
  · rintro _ ⟨c, M, hM, rfl⟩ h2
    rw [himg c M hM.sub] at h2 ⊢
    exact ⟨c, _, ⟨inter_subset_right, nontrivial_of_image _ _ h2, fun a ha b hb t ht h1 h2 =>
      ⟨hM.conv a ha.1 b hb.1 t (hT c ht) h1 h2, ht⟩⟩, rfl⟩
  · rintro _ ⟨c, M, hM, rfl⟩
    let N : Set ℝ := {t | t ∈ P.T c ∧ ∃ a ∈ M, ∃ b ∈ M, a ≤ t ∧ t ≤ b}
    have hMN : M ⊆ N := fun t ht => ⟨hT c (hM.sub ht), t, ht, t, ht, le_rfl, le_rfl⟩
    refine ⟨P.γ c '' N, ⟨c, N, ⟨fun t ht => ht.1, hM.two.mono hMN, ?_⟩, rfl⟩, ?_⟩
    · rintro s ⟨_, a, ha, _, _, h1, _⟩ s' ⟨_, _, _, b, hb, _, h2⟩ t ht h3 h4
      exact ⟨ht, a, ha, b, hb, h1.trans h3, h4.trans h2⟩
    · rw [himg c N fun t ht => ht.1]
      congr 1
      ext t
      constructor
      · exact fun ht => ⟨hMN ht, hM.sub ht⟩
      · rintro ⟨⟨_, a, ha, b, hb, h1, h2⟩, ht⟩; exact hM.conv a ha b hb t ht h1 h2

end Carriers

/-! ### Two small examples of Section 2 -/

/-- Example 2.4: the rationals with the lines on either side of `√2`. -/
noncomputable def cutCarriers : Carriers ℝ Bool where
  T := fun c => {t | (∃ q : ℚ, t = q) ∧ if c then √2 < t else t < √2}
  γ := fun _ t => t
  inj := fun _ _ _ _ _ h => h
  meet := by
    intro c c' h p hp
    exfalso
    obtain ⟨⟨s, ⟨_, hs⟩, rfl⟩, ⟨t, ⟨_, ht⟩, rfl⟩⟩ := hp
    cases c <;> cases c' <;> simp_all <;> linarith

/-- Example 2.3: the rational axis and the rational parabola. -/
noncomputable def parabolaCarriers : Carriers (ℝ × ℝ) Bool where
  T := fun _ => {t | ∃ q : ℚ, t = q}
  γ := fun c t => (t, if c then t ^ 2 - 2 else 0)
  inj := fun _ _ _ _ _ h => (Prod.ext_iff.1 h).1
  meet := by
    have key : ∀ q : ℚ, (q : ℝ) ^ 2 - 2 ≠ 0 := fun q h => by
      have h1 : (q : ℝ) ^ 2 = 2 := by linarith
      have h2 := irrational_sqrt_two
      refine h2 ⟨|q|, ?_⟩
      push_cast
      rw [← Real.sqrt_sq_eq_abs, h1]
    intro c c' h p hp
    exfalso
    obtain ⟨⟨s, ⟨q, rfl⟩, rfl⟩, ⟨t, ⟨q', rfl⟩, e⟩⟩ := hp
    simp only [Prod.mk.injEq] at e
    obtain ⟨e1, e2⟩ := e
    rw [e1] at e2
    cases c <;> cases c'
    · exact h rfl
    · exact key q (by simpa using e2)
    · exact key q (by simpa using e2.symm)
    · exact h rfl

theorem dense_rat {a b : ℝ} (h : a < b) : ∃ t : ℝ, (∃ q : ℚ, t = q) ∧ a < t ∧ t < b :=
  let ⟨q, h1, h2⟩ := exists_rat_btwn h; ⟨q, ⟨q, rfl⟩, h1, h2⟩

/-- Examples 2.3 and 2.4 are dense line systems. -/
theorem examples_dense : IsLineSystem cutCarriers.lines ∧ IsDense cutCarriers.lines ∧
    IsLineSystem parabolaCarriers.lines ∧ IsDense parabolaCarriers.lines := by
  refine ⟨Carriers.isLineSystem, Carriers.isDense_iff.2 ?_, Carriers.isLineSystem,
    Carriers.isDense_iff.2 fun c a _ b _ h => dense_rat h⟩
  rintro c a ⟨_, ha⟩ b ⟨_, hb⟩ h
  obtain ⟨t, h1, h2, h3⟩ := dense_rat h
  refine ⟨t, ⟨h1, ?_⟩, h2, h3⟩
  cases c <;> simp_all <;> linarith

/-! ### Rational straight lines -/

namespace Walls

variable {ι : Type*} [Fintype ι]

/-- A full rational straight line of `ι → ℝ`. -/
def FullLine (ι : Type*) : Type _ :=
  {ℓ : Set (ι → ℝ) // ∃ q d : ι → ℚ, d ≠ 0 ∧ ℓ = range fun t : ℝ => rat q + t • rat d}

/-- A chosen rational point of the line. -/
noncomputable def FullLine.q (ℓ : FullLine ι) : ι → ℚ := ℓ.2.choose

/-- A chosen rational direction of the line. -/
noncomputable def FullLine.d (ℓ : FullLine ι) : ι → ℚ := ℓ.2.choose_spec.choose

omit [Fintype ι] in
theorem FullLine.d_ne (ℓ : FullLine ι) : ℓ.d ≠ 0 := ℓ.2.choose_spec.choose_spec.1

/-- The parametrization of the line. -/
noncomputable def FullLine.γ (ℓ : FullLine ι) (t : ℝ) : ι → ℝ := rat ℓ.q + t • rat ℓ.d

omit [Fintype ι] in
theorem FullLine.eq_range (ℓ : FullLine ι) : ℓ.1 = range ℓ.γ := ℓ.2.choose_spec.choose_spec.2

theorem FullLine.closedEmbedding (ℓ : FullLine ι) : IsClosedEmbedding ℓ.γ :=
  (Homeomorph.addLeft (rat ℓ.q)).isClosedEmbedding.comp
    (isClosedEmbedding_smul_left (norm_pos_iff.1 (norm_rat_pos ℓ.d_ne)))

theorem FullLine.injective (ℓ : FullLine ι) : Function.Injective ℓ.γ :=
  ℓ.closedEmbedding.injective

/-- Two full lines with two common points are equal. -/
theorem FullLine.meet {ℓ ℓ' : FullLine ι} (h : ℓ ≠ ℓ') : (range ℓ.γ ∩ range ℓ'.γ).Subsingleton := by
  rintro _ ⟨⟨s, rfl⟩, ⟨s', e⟩⟩ _ ⟨⟨t, rfl⟩, ⟨t', e'⟩⟩
  by_contra hne
  have hst : s ≠ t := fun e => hne (by rw [e])
  refine h (Subtype.ext ?_)
  rw [ℓ.eq_range, ℓ'.eq_range]
  have e : rat ℓ'.q + s' • rat ℓ'.d = rat ℓ.q + s • rat ℓ.d := e
  have e' : rat ℓ'.q + t' • rat ℓ'.d = rat ℓ.q + t • rat ℓ.d := e'
  have h1 : (s' - t') • rat ℓ'.d = (s - t) • rat ℓ.d := by
    rw [sub_smul, sub_smul]
    linear_combination (exp := 1) e - e'
  have hst' : s - t ≠ 0 := sub_ne_zero.2 hst
  have hst'' : s' - t' ≠ 0 := fun h0 => by
    rw [h0, zero_smul] at h1
    exact (smul_ne_zero hst' (norm_pos_iff.1 (norm_rat_pos ℓ.d_ne))) h1.symm
  have h2 : rat ℓ.d = ((s - t)⁻¹ * (s' - t')) • rat ℓ'.d := by
    rw [mul_smul, h1, smul_smul, inv_mul_cancel₀ hst', one_smul]
  have h3 : rat ℓ'.d = ((s' - t')⁻¹ * (s - t)) • rat ℓ.d := by
    rw [mul_smul, ← h1, smul_smul, inv_mul_cancel₀ hst'', one_smul]
  ext p
  constructor
  · rintro ⟨r, rfl⟩
    refine ⟨s' + (r - s) * ((s - t)⁻¹ * (s' - t')), ?_⟩
    change rat ℓ'.q + _ = rat ℓ.q + r • rat ℓ.d
    have : r • rat ℓ.d = s • rat ℓ.d + (r - s) • rat ℓ.d := by rw [← add_smul]; congr 1; ring
    rw [add_smul, ← add_assoc, e, this, mul_smul, ← h2, add_assoc]
  · rintro ⟨r, rfl⟩
    refine ⟨s + (r - s') * ((s' - t')⁻¹ * (s - t)), ?_⟩
    change rat ℓ.q + _ = rat ℓ'.q + r • rat ℓ'.d
    have : r • rat ℓ'.d = s' • rat ℓ'.d + (r - s') • rat ℓ'.d := by rw [← add_smul]; congr 1; ring
    rw [add_smul, ← add_assoc, ← e, this, mul_smul, ← h3, add_assoc]

/-- The carriers with given parameter sets on the rational straight lines. -/
noncomputable def straight (T : FullLine ι → Set ℝ) : Carriers (ι → ℝ) (FullLine ι) where
  T := T
  γ := FullLine.γ
  inj := fun ℓ => ℓ.injective.injOn
  meet := fun _ _ h => (FullLine.meet h).anti
    (inter_subset_inter (image_subset_range _ _) (image_subset_range _ _))

/-- The parameters of the points of `S` on a line. -/
def tr (S : Set (ι → ℝ)) (ℓ : FullLine ι) : Set ℝ := {t | ℓ.γ t ∈ S}

/-- The rational straight lines traced on `S` (Section 9; Example 2.2 is `S = ratIn univ`). -/
noncomputable def oldLines (S : Set (ι → ℝ)) : Set (Set (ι → ℝ)) := (straight (tr S)).lines

/-- The completed lines of Theorem 9: the parameter sets are closed up in each line. -/
noncomputable def newLines (S : Set (ι → ℝ)) : Set (Set (ι → ℝ)) :=
  (straight fun ℓ => closure (tr S ℓ)).lines

/-- The closure of the trace of `S` on a line, seen in the space. -/
theorem image_closure_tr (S : Set (ι → ℝ)) (ℓ : FullLine ι) :
    ℓ.γ '' closure (tr S ℓ) = closure (ℓ.γ '' tr S ℓ) := ℓ.closedEmbedding.closure_image_eq _ |>.symm

/-- A rational point of the line has a rational parameter. -/
theorem FullLine.rat_param (ℓ : FullLine ι) {t : ℝ} {w : ι → ℚ} (h : ℓ.γ t = rat w) :
    ∃ r : ℚ, t = r := by
  obtain ⟨i, hi⟩ : ∃ i, ℓ.d i ≠ 0 := by
    by_contra hc; push Not at hc; exact ℓ.d_ne (funext hc)
  have h1 := congrFun h i
  simp only [FullLine.γ, rat, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
  have hi' : (ℓ.d i : ℝ) ≠ 0 := by exact_mod_cast hi
  refine ⟨(w i - ℓ.q i) / ℓ.d i, ?_⟩
  push_cast
  rw [eq_div_iff hi']; linarith

/-- On an old line, near an old point there are old points on both sides. -/
theorem tr_near {O : Set (ι → ℝ)} (hO : IsOpen O) (ℓ : FullLine ι) {t : ℝ}
    (ht : t ∈ tr (ratIn O) ℓ) {ε : ℝ} (hε : 0 < ε) :
    (∃ s ∈ tr (ratIn O) ℓ, t < s ∧ s < t + ε) ∧ ∃ s ∈ tr (ratIn O) ℓ, t - ε < s ∧ s < t := by
  obtain ⟨h1, w, hw⟩ := ht
  obtain ⟨r, rfl⟩ := ℓ.rat_param hw
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 (hO.preimage ℓ.closedEmbedding.continuous) (r : ℝ) h1
  have hin : ∀ s : ℚ, |(s : ℝ) - r| < δ → (s : ℝ) ∈ tr (ratIn O) ℓ := fun s hs =>
    ⟨hb (by rwa [Metric.mem_ball, Real.dist_eq]), _, rat_add_smul _ _ s⟩
  constructor
  · obtain ⟨s, h2, h3⟩ := exists_rat_btwn (show (r : ℝ) < r + min ε δ by linarith [lt_min hε hδ])
    refine ⟨s, hin s ?_, h2, by linarith [min_le_left ε δ]⟩
    rw [abs_lt]; constructor <;> linarith [min_le_right ε δ]
  · obtain ⟨s, h2, h3⟩ := exists_rat_btwn (show (r : ℝ) - min ε δ < r by linarith [lt_min hε hδ])
    refine ⟨s, hin s ?_, by linarith [min_le_left ε δ], h3⟩
    rw [abs_lt]; constructor <;> linarith [min_le_right ε δ]

/-- Theorem 9.  For the rational points of an open set `O`: the old and the completed lines are
line systems, every relation on a completed line is rooted, the traces of the completed lines are
the old lines, a full line reaches exactly the points of its completed carrier, and the new
system is dense exactly when no carrier has a link. -/
theorem lines_after_completion {O : Set (ι → ℝ)} (hO : IsOpen O) :
    IsLineSystem (oldLines (ratIn O)) ∧ IsLineSystem (newLines (ratIn O)) ∧
    (∀ l ∈ newLines (ratIn O), ∀ x, RelP (Ivl (newLines (ratIn O)) l) x → ∃ p, {p} ∈ x) ∧
    (∀ L ∈ newLines (ratIn O), (L ∩ ratIn O).Nontrivial → L ∩ ratIn O ∈ oldLines (ratIn O)) ∧
    (∀ l ∈ oldLines (ratIn O), ∃ L ∈ newLines (ratIn O), l = L ∩ ratIn O) ∧
    (∀ (ℓ : FullLine ι), ∀ u ∈ closure (ratIn O),
      (∀ K, Roomy (affSpace (ratIn O)) (F (ratIn O) u) K →
        ({p : ratIn O | p.1 ∈ range ℓ.γ} ∩ K).Nonempty) ↔
        u ∈ ℓ.γ '' closure (tr (ratIn O) ℓ)) ∧
    (IsDense (newLines (ratIn O)) ↔ ∀ ℓ : FullLine ι, ∀ a ∈ closure (tr (ratIn O) ℓ),
      ∀ b ∈ closure (tr (ratIn O) ℓ), a < b → ∃ t ∈ closure (tr (ratIn O) ℓ), a < t ∧ t < b) := by
  have h := Carriers.trace_iff (P := straight fun ℓ => closure (tr (ratIn O) ℓ))
    (P₀ := straight (tr (ratIn O))) rfl (fun ℓ => subset_closure) (S := ratIn O)
    fun ℓ t _ => Iff.rfl
  refine ⟨Carriers.isLineSystem, Carriers.isLineSystem, fun l hl x hx =>
    Carriers.gapFree (fun _ => isClosed_closure) hl hx, h.1, h.2, fun ℓ u hu => ?_,
    Carriers.isDense_iff⟩
  rw [reaches_iff hO hu, image_closure_tr]
  have : Subtype.val '' {p : ratIn O | p.1 ∈ range ℓ.γ} = ℓ.γ '' tr (ratIn O) ℓ := by
    ext z
    constructor
    · rintro ⟨p, ⟨t, ht⟩, rfl⟩
      exact ⟨t, by rw [tr, mem_ofPred_eq, ht]; exact p.2, ht⟩
    · rintro ⟨t, ht, rfl⟩; exact ⟨⟨_, ht⟩, ⟨t, rfl⟩, rfl⟩
  rw [this]

/-- Example 2.2: the rational points with the rational straight lines form a dense line system. -/
theorem straight_dense : IsLineSystem (oldLines (ratIn (univ : Set (ι → ℝ)))) ∧
    IsDense (oldLines (ratIn (univ : Set (ι → ℝ)))) := by
  refine ⟨Carriers.isLineSystem, Carriers.isDense_iff.2 fun ℓ a _ b _ hab => ?_⟩
  obtain ⟨r, h1, h2⟩ := exists_rat_btwn hab
  exact ⟨r, ⟨mem_univ _, _, rat_add_smul _ _ r⟩, h1, h2⟩

/-! ### Two approaches to a gap (Corollary 9.6) -/

/-- A bounded set of parameters approaches, along its later parts, exactly its supremum. -/
theorem approach_sup (ℓ : FullLine ι) {A : Set ℝ} (hne : A.Nonempty) (hb : BddAbove A)
    {u : ι → ℝ} :
    (∀ a ∈ A, u ∈ closure (ℓ.γ '' (A ∩ Ici a))) ↔ u = ℓ.γ (sSup A) := by
  have hcl : ∀ a, closure (ℓ.γ '' (A ∩ Ici a)) = ℓ.γ '' closure (A ∩ Ici a) := fun a =>
    ℓ.closedEmbedding.closure_image_eq _
  constructor
  · intro h
    obtain ⟨a₀, ha₀⟩ := hne
    have h1 := h a₀ ha₀
    rw [hcl] at h1
    obtain ⟨r, hr, rfl⟩ := h1
    congr 1
    have hrA : ∀ a ∈ A, a ≤ r := fun a ha => by
      have h2 := h a ha
      rw [hcl, ℓ.injective.mem_set_image] at h2
      exact closure_minimal inter_subset_right isClosed_Ici h2
    refine le_antisymm ?_ (csSup_le ⟨a₀, ha₀⟩ hrA)
    exact closure_minimal (fun a (ha : a ∈ A ∩ Ici a₀) => le_csSup hb ha.1) isClosed_Iic hr
  · rintro rfl a ha
    rw [hcl]
    refine ⟨_, Metric.mem_closure_iff.2 fun ε hε => ?_, rfl⟩
    obtain ⟨b, hbA, hb1⟩ := exists_lt_of_lt_csSup hne (show sSup A - ε < sSup A by linarith)
    rcases le_total a b with h | h
    · exact ⟨b, ⟨hbA, h⟩, by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [le_csSup hb hbA]⟩
    · exact ⟨a, ⟨ha, le_refl a⟩, by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [le_csSup hb ha]⟩

/-- Corollary 9.6: for a cut of the old points of a full line into a lower part `A` and an upper
part `B`, the lower side approaches exactly `sup A` and the upper exactly `inf B`;
both are points of the completed carrier and nothing of it lies strictly between. -/
theorem two_approaches {S : Set (ι → ℝ)} (ℓ : FullLine ι) {A B : Set ℝ}
    (hA : A.Nonempty) (hB : B.Nonempty) (hAB : A ∪ B = tr S ℓ) (hlt : ∀ a ∈ A, ∀ b ∈ B, a < b) :
    (∀ u, (∀ a ∈ A, u ∈ closure (ℓ.γ '' (A ∩ Ici a))) ↔ u = ℓ.γ (sSup A)) ∧
    (∀ u, (∀ b ∈ B, u ∈ closure (ℓ.γ '' (B ∩ Iic b))) ↔ u = ℓ.γ (sInf B)) ∧
    sSup A ∈ closure (tr S ℓ) ∧ sInf B ∈ closure (tr S ℓ) ∧ sSup A ≤ sInf B ∧
    ∀ t ∈ closure (tr S ℓ), ¬ (sSup A < t ∧ t < sInf B) := by
  obtain ⟨a₀, ha₀⟩ := hA
  obtain ⟨b₀, hb₀⟩ := hB
  have hbA : BddAbove A := ⟨b₀, fun a ha => (hlt a ha b₀ hb₀).le⟩
  have hbB : BddBelow B := ⟨a₀, fun b hb => (hlt a₀ ha₀ b hb).le⟩
  refine ⟨fun u => approach_sup ℓ ⟨a₀, ha₀⟩ hbA, fun u => ?_, ?_, ?_, ?_, ?_⟩
  · have hcl : ∀ a, closure (ℓ.γ '' (B ∩ Iic a)) = ℓ.γ '' closure (B ∩ Iic a) := fun a =>
      ℓ.closedEmbedding.closure_image_eq _
    constructor
    · intro h
      have h1 := h b₀ hb₀
      rw [hcl] at h1
      obtain ⟨r, hr, rfl⟩ := h1
      congr 1
      have hrB : ∀ b ∈ B, r ≤ b := fun a ha => by
        have h2 := h a ha
        rw [hcl, ℓ.injective.mem_set_image] at h2
        exact closure_minimal inter_subset_right isClosed_Iic h2
      exact le_antisymm (le_csInf ⟨b₀, hb₀⟩ hrB)
        (closure_minimal (fun a (ha : a ∈ B ∩ Iic b₀) => csInf_le hbB ha.1) isClosed_Ici hr)
    · rintro rfl a ha
      rw [hcl]
      refine ⟨_, Metric.mem_closure_iff.2 fun ε hε => ?_, rfl⟩
      obtain ⟨b, hb, hb1⟩ := exists_lt_of_csInf_lt ⟨b₀, hb₀⟩
        (show sInf B < sInf B + ε by linarith)
      rcases le_total a b with h | h
      · exact ⟨a, ⟨ha, le_refl a⟩, by
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith [csInf_le hbB ha]⟩
      · exact ⟨b, ⟨hb, h⟩, by
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith [csInf_le hbB hb]⟩
  · exact closure_mono (hAB ▸ subset_union_left) (csSup_mem_closure ⟨a₀, ha₀⟩ hbA)
  · exact closure_mono (hAB ▸ subset_union_right) (csInf_mem_closure ⟨b₀, hb₀⟩ hbB)
  · exact csSup_le ⟨a₀, ha₀⟩ fun a ha => le_csInf ⟨b₀, hb₀⟩ fun b hb => (hlt a ha b hb).le
  · rintro t ht ⟨h1, h2⟩
    obtain ⟨s, ⟨hs1, hs2⟩, hs⟩ := mem_closure_iff_nhds.1 ht _ (Ioo_mem_nhds h1 h2)
    rw [← hAB] at hs
    rcases hs with hs | hs
    · exact (le_csSup hbA hs).not_gt hs1
    · exact (csInf_le hbB hs).not_gt hs2

/-- Corollary 9.6, converse: every new point of the completed carrier is a limit of one side of
such a gap. -/
theorem new_point_arises {O : Set (ι → ℝ)} (hO : IsOpen O) (hS : Tails (ratIn O))
    (ℓ : FullLine ι) {t : ℝ} (ht : t ∈ closure (tr (ratIn O) ℓ)) (hn : t ∉ tr (ratIn O) ℓ) :
    ∃ A B : Set ℝ, A.Nonempty ∧ B.Nonempty ∧ A ∪ B = tr (ratIn O) ℓ ∧ (∀ a ∈ A, ∀ b ∈ B, a < b) ∧
      (∀ a ∈ A, ∃ b ∈ A, a < b) ∧ (∀ b ∈ B, ∃ a ∈ B, a < b) ∧ (t = sSup A ∨ t = sInf B) := by
  let A : Set ℝ := {s | s ∈ tr (ratIn O) ℓ ∧ s < t}
  let B : Set ℝ := {s | s ∈ tr (ratIn O) ℓ ∧ t < s}
  obtain ⟨m, hm⟩ := hS.far ℓ.q ℓ.d_ne
  have hA : A.Nonempty := by
    obtain ⟨n, hn⟩ := exists_rat_lt (min t (-|m|))
    have h1 := hn.trans_le (min_le_right _ _)
    refine ⟨n, hm n ?_, hn.trans_le (min_le_left _ _)⟩
    rw [abs_of_neg (h1.trans_le (neg_nonpos.2 (abs_nonneg _)))]
    linarith [le_abs_self m]
  have hB : B.Nonempty := by
    obtain ⟨n, hn⟩ := exists_rat_gt (max t |m|)
    have h1 := (le_max_right _ _).trans_lt hn
    refine ⟨n, hm n ?_, (le_max_left _ _).trans_lt hn⟩
    rw [abs_of_pos ((abs_nonneg _).trans_lt h1)]
    linarith [le_abs_self m]
  have hbA : BddAbove A := ⟨t, fun s hs => hs.2.le⟩
  have hbB : BddBelow B := ⟨t, fun s hs => hs.2.le⟩
  refine ⟨A, B, hA, hB, ?_, fun a ha b hb => ha.2.trans hb.2, ?_, ?_, ?_⟩
  · ext s
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hs
      rcases lt_trichotomy s t with h | rfl | h
      · exact Or.inl ⟨hs, h⟩
      · exact (hn hs).elim
      · exact Or.inr ⟨hs, h⟩
  · rintro a ⟨ha, hat⟩
    obtain ⟨s, hs, h1, h2⟩ := (tr_near hO ℓ ha (sub_pos.2 hat)).1
    exact ⟨s, ⟨hs, by linarith⟩, h1⟩
  · rintro b ⟨hb, hbt⟩
    obtain ⟨s, hs, h1, h2⟩ := (tr_near hO ℓ hb (sub_pos.2 hbt)).2
    exact ⟨s, ⟨hs, by linarith⟩, h2⟩
  · by_contra hcon
    push Not at hcon
    have h1 : sSup A < t := lt_of_le_of_ne (csSup_le hA fun s hs => hs.2.le) hcon.1.symm
    have h2 : t < sInf B := lt_of_le_of_ne (le_csInf hB fun s hs => hs.2.le) hcon.2
    obtain ⟨s, ⟨hs1, hs2⟩, hs⟩ := mem_closure_iff_nhds.1 ht _ (Ioo_mem_nhds h1 h2)
    rcases lt_trichotomy s t with h | rfl | h
    · exact (le_csSup hbA ⟨hs, h⟩).not_gt hs1
    · exact hn hs
    · exact (csInf_le hbB ⟨hs, h⟩).not_gt hs2

end Walls

end LinearStructures
