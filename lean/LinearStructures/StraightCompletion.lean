import LinearStructures.Recognize
import LinearStructures.HullAffine

/-!
# Completing the rational straight lines (Example 2.2 and Proposition 5.1)

The completion along lines of `ℚⁿ` with the rational straight lines is the set of real points on
at least one rational straight line, and the completed lines are the convex subsets of the real
lines through two rational points.  For `n ≥ 2` the original system fails (L3).
-/

namespace LinearStructures

open Set Topology Walls

variable {ι : Type*} [Fintype ι]

/-- The convex subsets with at least two points of the real lines through two rational points. -/
noncomputable def realLines (ι : Type*) [Fintype ι] : Set (Set (ι → ℝ)) :=
  (straight fun _ : FullLine ι => univ).lines

/-- The rational straight lines of `ℚⁿ`. -/
noncomputable def ratLines (ι : Type*) [Fintype ι] : Set (Set (univ : Set (ι → ℚ))) :=
  affLines univ

omit [Fintype ι] in
theorem FullLine.apply_rat (ℓ : FullLine ι) (r : ℚ) : ℓ.γ r = rat (ℓ.q + r • ℓ.d) := rat_add_smul _ _ r

/-- Two different rational lines meet at most in a rational point. -/
theorem FullLine.meet_rat {ℓ ℓ' : FullLine ι} (h : ℓ ≠ ℓ') {s s' : ℝ} (e : ℓ.γ s = ℓ'.γ s') :
    ∃ r : ℚ, s = r := by
  have e1 : ∀ i, (ℓ.q i : ℝ) + s * ℓ.d i = ℓ'.q i + s' * ℓ'.d i := fun i => by
    simpa [FullLine.γ, rat] using congrFun e i
  by_cases hp : ∃ i j, ℓ.d i * ℓ'.d j - ℓ.d j * ℓ'.d i ≠ 0
  · obtain ⟨i, j, hij⟩ := hp
    refine ⟨((ℓ'.q i - ℓ.q i) * ℓ'.d j - (ℓ'.q j - ℓ.q j) * ℓ'.d i) /
      (ℓ.d i * ℓ'.d j - ℓ.d j * ℓ'.d i), ?_⟩
    have hij' : (ℓ.d i * ℓ'.d j - ℓ.d j * ℓ'.d i : ℝ) ≠ 0 := by exact_mod_cast hij
    push_cast
    rw [eq_div_iff hij']
    linear_combination (ℓ'.d j : ℝ) * e1 i - (ℓ'.d i : ℝ) * e1 j
  · push Not at hp
    exfalso
    obtain ⟨i, hi⟩ : ∃ i, ℓ'.d i ≠ 0 := by
      by_contra hc; push Not at hc; exact ℓ'.d_ne (funext hc)
    have hi' : (ℓ'.d i : ℝ) ≠ 0 := by exact_mod_cast hi
    have h2 : ℓ.γ (s + 1) = ℓ'.γ (s' + ℓ.d i / ℓ'.d i) := by
      ext j
      have h3 : (ℓ.d i * ℓ'.d j - ℓ.d j * ℓ'.d i : ℝ) = 0 := by exact_mod_cast hp i j
      have h4 : (ℓ.d i / ℓ'.d i : ℝ) * ℓ'.d j = ℓ.d j := by
        field_simp; linear_combination h3
      simp only [FullLine.γ, rat, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination e1 j - h4
    have := ℓ.injective (FullLine.meet h ⟨⟨s, rfl⟩, ⟨s', e.symm⟩⟩ ⟨⟨s + 1, rfl⟩, ⟨_, h2.symm⟩⟩)
    linarith

/-- The inclusion of the rational points. -/
def incl (p : (univ : Set (ι → ℚ))) : ι → ℝ := rat p.1

/-- The closed lines with rational endpoints, in parameters. -/
theorem frame_straight {K : Set (ι → ℝ)} (hK : Frame (realLines ι) incl K) :
    ∃ (ℓ : FullLine ι) (s t : ℚ), s < t ∧ K = ℓ.γ '' Icc (s : ℝ) t := by
  obtain ⟨⟨ℓ, M, hM, rfl⟩, a, b, hab, ⟨s, hs, ha⟩, ⟨t, ht, hb⟩, e⟩ := hK
  change ℓ.γ s = rat a.1 at ha
  change ℓ.γ t = rat b.1 at hb
  obtain ⟨s, rfl⟩ := ℓ.rat_param ha
  obtain ⟨t, rfl⟩ := ℓ.rat_param hb
  have key : ∀ {s t : ℚ} {a b : (univ : Set (ι → ℚ))}, (s : ℝ) ∈ M → (t : ℝ) ∈ M → ℓ.γ s = rat a.1 →
      ℓ.γ t = rat b.1 → s < t →
      between (realLines ι) (ℓ.γ '' M) (incl a) (incl b) = ℓ.γ '' Icc (s : ℝ) t := by
    intro s t a b hs ht ha hb hst
    have hst' : (s : ℝ) < t := by exact_mod_cast hst
    have h1 := Carriers.between_eq (P := straight fun _ : FullLine ι => univ) hM hs ht hst'
    have h2 : Icc (s : ℝ) t ∩ M = Icc (s : ℝ) t :=
      inter_eq_left.2 fun r hr => hM.conv _ hs _ ht r (mem_univ _) hr.1 hr.2
    rw [h2] at h1
    change between _ _ (rat a.1) (rat b.1) = _
    rw [← ha, ← hb]; exact h1
  rcases lt_trichotomy s t with h | rfl | h
  · exact ⟨ℓ, s, t, h, by rw [← key hs ht ha hb h]; exact e.symm⟩
  · exact (hab (Subtype.ext (rat_injective (ha.symm.trans hb)))).elim
  · exact ⟨ℓ, t, s, h, by rw [← key ht hs hb ha h, between_comm]; exact e.symm⟩

theorem frame_of_straight (ℓ : FullLine ι) {s t : ℚ} (h : s < t) :
    Frame (realLines ι) incl (ℓ.γ '' Icc (s : ℝ) t) := by
  have h' : (s : ℝ) < t := by exact_mod_cast h
  have hM : (straight fun _ : FullLine ι => univ).IsPiece ℓ (Icc (s : ℝ) t) :=
    ⟨subset_univ _, ⟨_, ⟨le_rfl, h'.le⟩, _, ⟨h'.le, le_rfl⟩, h'.ne⟩, fun a ha b hb r _ h1 h2 =>
      ⟨ha.1.trans h1, h2.trans hb.2⟩⟩
  have hs : (s : ℝ) ∈ Icc (s : ℝ) t := ⟨le_rfl, h'.le⟩
  have ht : (t : ℝ) ∈ Icc (s : ℝ) t := ⟨h'.le, le_rfl⟩
  refine ⟨⟨ℓ, _, hM, rfl⟩, ⟨_, mem_univ (ℓ.q + s • ℓ.d)⟩, ⟨_, mem_univ (ℓ.q + t • ℓ.d)⟩, ?_, ?_, ?_, ?_⟩
  · intro e
    have : ℓ.γ s = ℓ.γ t := by rw [FullLine.apply_rat ℓ, FullLine.apply_rat ℓ]; exact congrArg (fun p => rat p.1) e
    exact h'.ne (ℓ.injective this)
  · exact ⟨s, hs, FullLine.apply_rat ℓ s⟩
  · exact ⟨t, ht, FullLine.apply_rat ℓ t⟩
  · have h1 := Carriers.between_eq (P := straight fun _ : FullLine ι => univ) hM hs ht h'
    rw [inter_self] at h1
    change between _ _ (rat _) (rat _) = _
    rw [← FullLine.apply_rat ℓ, ← FullLine.apply_rat ℓ]; exact h1

/-- The trace on the rational points of a set of parameters of a line. -/
theorem trace_param (ℓ : FullLine ι) (M : Set ℝ) :
    incl ⁻¹' (ℓ.γ '' M) = (affC univ).γ ℓ '' (M ∩ (affC (univ : Set (ι → ℚ))).T ℓ) := by
  ext p
  constructor
  · rintro ⟨t, ht, e⟩
    obtain ⟨h1, h2⟩ := affC_eq (S := univ) (p := p) e.symm
    exact ⟨t, ⟨ht, h1⟩, h2⟩
  · rintro ⟨t, ⟨ht, h1⟩, rfl⟩
    exact ⟨t, ht, (affC_spec h1).symm⟩

theorem rat_mem_T (ℓ : FullLine ι) (r : ℚ) : (r : ℝ) ∈ (affC (univ : Set (ι → ℚ))).T ℓ :=
  ⟨⟨_, mem_univ (ℓ.q + r • ℓ.d)⟩, (FullLine.apply_rat ℓ r).symm⟩

theorem exists_rat_mem {M : Set ℝ} (h2 : M.Nontrivial) (hc : ∀ a ∈ M, ∀ b ∈ M, ∀ t, a ≤ t → t ≤ b →
    t ∈ M) : ∃ r r' : ℚ, r < r' ∧ (r : ℝ) ∈ M ∧ (r' : ℝ) ∈ M := by
  obtain ⟨a, ha, b, hb, hab⟩ := h2.exists_lt
  obtain ⟨r, h1, h2⟩ := exists_rat_btwn hab
  obtain ⟨r', h3, h4⟩ := exists_rat_btwn h2
  exact ⟨r, r', by exact_mod_cast h3, hc a ha b hb _ h1.le h2.le,
    hc a ha b hb _ (h1.trans h3).le h4.le⟩

/-- The real lines through rational points complete the rational lines. -/
theorem completes_straight : Completes (ratLines ι) (realLines ι) incl where
  inj := fun _ _ h => Subtype.ext (rat_injective h)
  sys := Carriers.isLineSystem
  sys' := Carriers.isLineSystem
  dense := by
    rintro _ ⟨ℓ, M, hM, rfl⟩ _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
    have key : ∀ a ∈ M, ∀ b ∈ M, a < b → ∃ s, incl s ∈ between (realLines ι) (ℓ.γ '' M) (ℓ.γ a) (ℓ.γ b)
        ∧ incl s ≠ ℓ.γ a ∧ incl s ≠ ℓ.γ b := by
      intro a ha b hb hab
      obtain ⟨r, h1, h2⟩ := exists_rat_btwn hab
      have e : incl ⟨_, mem_univ (ℓ.q + r • ℓ.d)⟩ = ℓ.γ r := (FullLine.apply_rat ℓ r).symm
      have h3 := Carriers.between_eq (P := straight fun _ : FullLine ι => univ) hM ha hb hab
      refine ⟨⟨_, mem_univ (ℓ.q + r • ℓ.d)⟩, ?_, ?_, ?_⟩
      · rw [e]
        exact h3.symm ▸ ⟨r, ⟨⟨h1.le, h2.le⟩, hM.conv a ha b hb r (mem_univ _) h1.le h2.le⟩, rfl⟩
      · rw [e]; exact fun h => h1.ne' (ℓ.injective h)
      · rw [e]; exact fun h => h2.ne (ℓ.injective h)
    rcases lt_trichotomy a b with h | rfl | h
    · exact key a ha b hb h
    · exact (hne rfl).elim
    · obtain ⟨s, h1, h2, h3⟩ := key b hb a ha h
      exact ⟨s, by rw [between_comm]; exact h1, h3, h2⟩
  rooted := fun _ hL _ hx => Carriers.gapFree (fun _ => isClosed_univ) hL hx
  trace := by
    rintro _ ⟨ℓ, M, hM, rfl⟩
    change incl ⁻¹' (ℓ.γ '' M) ∈ _
    rw [trace_param]
    obtain ⟨r, r', h1, h2, h3⟩ := exists_rat_mem hM.two fun a ha b hb t =>
      hM.conv a ha b hb t (mem_univ _)
    exact ⟨ℓ, _, ⟨inter_subset_right, ⟨r, ⟨h2, rat_mem_T ℓ r⟩, r', ⟨h3, rat_mem_T ℓ r'⟩,
      by exact_mod_cast h1.ne⟩, fun a ha b hb t ht h1 h2 =>
        ⟨hM.conv a ha.1 b hb.1 t (mem_univ _) h1 h2, ht⟩⟩, rfl⟩
  lift := by
    rintro _ ⟨ℓ, N, hN, rfl⟩
    let M : Set ℝ := {t | ∃ a ∈ N, ∃ b ∈ N, a ≤ t ∧ t ≤ b}
    have hNM : N ⊆ M := fun t ht => ⟨t, ht, t, ht, le_rfl, le_rfl⟩
    refine ⟨ℓ.γ '' M, ⟨ℓ, M, ⟨subset_univ _, hN.two.mono hNM, ?_⟩, rfl⟩, ?_⟩
    · rintro s ⟨a, ha, _, _, h1, _⟩ s' ⟨_, _, b, hb, _, h2⟩ t _ h3 h4
      exact ⟨a, ha, b, hb, h1.trans h3, h4.trans h2⟩
    · rw [trace_param]
      congr 1
      ext t
      constructor
      · exact fun ht => ⟨hNM ht, hN.sub ht⟩
      · rintro ⟨⟨a, ha, b, hb, h1, h2⟩, ht⟩; exact hN.conv a ha b hb t ht h1 h2
  seg_unique := by
    intro K K' hK hK' e
    obtain ⟨ℓ, s, t, hst, rfl⟩ := frame_straight hK
    obtain ⟨ℓ', s', t', hst', rfl⟩ := frame_straight hK'
    have hmem : ∀ {ℓ : FullLine ι} {M : Set ℝ} {r : ℚ}, (r : ℝ) ∈ M →
        (⟨_, mem_univ (ℓ.q + r • ℓ.d)⟩ : (univ : Set (ι → ℚ))) ∈ incl ⁻¹' (ℓ.γ '' M) :=
      fun {ℓ M r} hr => ⟨r, hr, FullLine.apply_rat ℓ r⟩
    have h1 : (s : ℝ) < t := by exact_mod_cast hst
    have h1' : (s' : ℝ) < t' := by exact_mod_cast hst'
    have g1 := hmem (ℓ := ℓ) (M := Icc (s : ℝ) t) ⟨le_rfl, h1.le⟩
    have g2 := hmem (ℓ := ℓ) (M := Icc (s : ℝ) t) ⟨h1.le, le_rfl⟩
    have g3 := hmem (ℓ := ℓ') (M := Icc (s' : ℝ) t') ⟨le_rfl, h1'.le⟩
    have g4 := hmem (ℓ := ℓ') (M := Icc (s' : ℝ) t') ⟨h1'.le, le_rfl⟩
    rw [e] at g1 g2
    rw [← e] at g3 g4
    have hl : ℓ = ℓ' := by
      by_contra hne
      obtain ⟨u, _, hu⟩ := g1
      obtain ⟨v, _, hv⟩ := g2
      have := FullLine.meet hne ⟨⟨s, FullLine.apply_rat ℓ s⟩, ⟨u, hu⟩⟩ ⟨⟨t, FullLine.apply_rat ℓ t⟩, ⟨v, hv⟩⟩
      refine h1.ne (ℓ.injective ?_)
      rw [FullLine.apply_rat ℓ, FullLine.apply_rat ℓ]; exact this
    subst hl
    have hpar : ∀ {r : ℚ} {M : Set ℝ}, (⟨_, mem_univ (ℓ.q + r • ℓ.d)⟩ : (univ : Set (ι → ℚ))) ∈
        incl ⁻¹' (ℓ.γ '' M) → (r : ℝ) ∈ M := by
      rintro r M ⟨u, hu, hu'⟩
      rwa [← ℓ.injective (hu'.trans (FullLine.apply_rat ℓ r).symm)]
    have k1 := hpar g1; have k2 := hpar g2; have k3 := hpar g3; have k4 := hpar g4
    rw [le_antisymm k3.1 k1.1, le_antisymm k2.2 k4.2]
  common := by
    intro x hx K K' hK hK' hxK hxK'
    obtain ⟨ℓ, s, t, hst, rfl⟩ := frame_straight hK
    obtain ⟨ℓ', s', t', hst', rfl⟩ := frame_straight hK'
    obtain ⟨u, hu, rfl⟩ := hxK
    obtain ⟨u', hu', e⟩ := hxK'
    have hirr : ∀ r : ℚ, u ≠ r := by
      rintro r rfl; exact hx ⟨⟨_, mem_univ (ℓ.q + r • ℓ.d)⟩, (FullLine.apply_rat ℓ r).symm⟩
    have hl : ℓ = ℓ' := by
      by_contra hne
      obtain ⟨r, hr⟩ := FullLine.meet_rat hne e.symm
      exact hirr r hr
    subst hl
    obtain rfl : u' = u := ℓ.injective e
    have k1 := lt_of_le_of_ne hu.1 (hirr s).symm
    have k2 := lt_of_le_of_ne hu.2 (hirr t)
    have k3 := lt_of_le_of_ne hu'.1 (hirr s').symm
    have k4 := lt_of_le_of_ne hu'.2 (hirr t')
    have hlt : max s s' < min t t' := by
      have : ((max s s' : ℚ) : ℝ) < (min t t' : ℚ) := by
        push_cast; exact (max_lt k1 k3).trans (lt_min k2 k4)
      exact_mod_cast this
    refine ⟨_, frame_of_straight ℓ hlt, ⟨u', ?_, rfl⟩, subset_inter (image_mono ?_) (image_mono ?_)⟩
    · push_cast; exact ⟨(max_lt k1 k3).le, (lt_min k2 k4).le⟩
    · push_cast; exact Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
    · push_cast; exact Icc_subset_Icc (le_max_right _ _) (min_le_right _ _)
  wide := by
    rintro _ ⟨ℓ, M, hM, rfl⟩
    have hU : (straight fun _ : FullLine ι => univ).IsPiece ℓ univ :=
      ⟨Subset.rfl, ⟨0, mem_univ _, 1, mem_univ _, zero_ne_one⟩, fun _ _ _ _ _ _ _ _ => mem_univ _⟩
    refine ⟨ℓ.γ '' univ, ⟨ℓ, _, hU, rfl⟩, image_mono (subset_univ _), ?_⟩
    rintro _ ⟨u, _, rfl⟩ _
    obtain ⟨r, h1⟩ := exists_rat_lt u
    obtain ⟨r', h2⟩ := exists_rat_gt u
    have h3 := Carriers.between_eq (P := straight fun _ : FullLine ι => univ) hU (mem_univ (r : ℝ))
      (mem_univ (r' : ℝ)) (h1.trans h2)
    refine ⟨⟨_, mem_univ (ℓ.q + r • ℓ.d)⟩, ⟨_, mem_univ (ℓ.q + r' • ℓ.d)⟩, ?_, ⟨r, mem_univ _, FullLine.apply_rat ℓ r⟩,
      ⟨r', mem_univ _, FullLine.apply_rat ℓ r'⟩, ?_⟩
    · intro e
      have : ℓ.γ r = ℓ.γ r' := by rw [FullLine.apply_rat ℓ, FullLine.apply_rat ℓ]; exact congrArg (fun p => rat p.1) e
      exact (h1.trans h2).ne (ℓ.injective this)
    · change _ ∈ between _ _ (rat _) (rat _)
      rw [← FullLine.apply_rat ℓ, ← FullLine.apply_rat ℓ]
      exact h3.symm ▸ ⟨u, ⟨⟨h1.le, h2.le⟩, mem_univ _⟩, rfl⟩

/-- Proposition 5.1 (for `n ≥ 1`, so that there are lines): the completion along lines of `ℚⁿ` is
the set of points of `ℝⁿ` on at least one rational straight line, by a bijection that is the
inclusion on the old points and carries the completed lines to the convex subsets, with at least
two points, of the real lines through two rational points. -/
theorem completion_straight [Nonempty ι] : ∃ f : Comp (ratLines ι) → (ι → ℝ),
    Function.Injective f ∧ range f = {u | ∃ ℓ : FullLine ι, u ∈ ℓ.1} ∧
      (∀ p, f (Sum.inl p) = rat p.1) ∧ ∀ A, A ∈ CLines (ratLines ι) ↔ f '' A ∈ realLines ι := by
  have h := completes_straight (ι := ι)
  refine ⟨h.toSpace, h.toSpace_injective, ?_, h.toSpace_inl, h.image_mem_iff⟩
  rw [h.range_toSpace]
  ext u
  constructor
  · rintro (⟨p, rfl⟩ | ⟨_, ⟨ℓ, M, _, rfl⟩, ⟨t, _, rfl⟩⟩)
    · obtain ⟨i⟩ := ‹Nonempty ι›
      exact ⟨⟨_, p.1, fun _ => 1, fun h => one_ne_zero (congrFun h i), rfl⟩, 0, by simp [incl]⟩
    · refine ⟨ℓ, ?_⟩
      rw [ℓ.eq_range]; exact ⟨t, rfl⟩
  · rintro ⟨ℓ, hu⟩
    rw [ℓ.eq_range] at hu
    obtain ⟨t, rfl⟩ := hu
    exact Or.inr ⟨ℓ.γ '' univ, ⟨ℓ, univ, ⟨Subset.rfl, ⟨0, mem_univ _, 1, mem_univ _, zero_ne_one⟩,
      fun _ _ _ _ _ _ _ _ => mem_univ _⟩, rfl⟩, t, mem_univ _, rfl⟩

end LinearStructures
