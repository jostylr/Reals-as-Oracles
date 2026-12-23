import LinearStructures.HullAffine
import LinearStructures.WallLattice

/-!
# The lattice paths and sets between points (Example 2.5 and Section 7)

The induced nearest-neighbor paths of the lattice form a line system, and Proposition 7.1: with
the inductive definition of Section 7, rational space and the lattice have dimension one.
-/

namespace LinearStructures

open Set Walls

/-! ### The lattice paths -/

section Lattice

variable {ι : Type*} [Fintype ι]

/-- `f` on the integers of `D` is a path of lattice neighbors in which two vertices coincide or
are neighbors only as consecutive vertices. -/
def IsPath (D : Set ℤ) (f : ℤ → ι → ℤ) : Prop :=
  (∀ i ∈ D, i + 1 ∈ D → Nbr (f i) (f (i + 1))) ∧
    ∀ i ∈ D, ∀ j ∈ D, i + 1 < j → f i ≠ f j ∧ ¬ Nbr (f i) (f j)

/-- Example 2.5: the vertex sets of finite or infinite paths of this kind. -/
def pathLines (ι : Type*) [Fintype ι] : Set (Set (ι → ℤ)) :=
  {l | ∃ D f, D.OrdConnected ∧ D.Nontrivial ∧ IsPath D f ∧ l = f '' D}

theorem ell_self (p : ι → ℤ) : ell p p = 0 := by simp [ell]

theorem nbr_ne {p q : ι → ℤ} (h : Nbr p q) : p ≠ q := by
  rintro rfl
  rw [Nbr, ell_self] at h
  exact absurd h (by norm_num)

theorem nbr_symm {p q : ι → ℤ} (h : Nbr p q) : Nbr q p := by rw [Nbr, ell_comm]; exact h

theorem IsPath.injOn {D : Set ℤ} {f : ℤ → ι → ℤ} (h : IsPath D f) : InjOn f D := by
  have key : ∀ i ∈ D, ∀ j ∈ D, i < j → f i ≠ f j := by
    intro i hi j hj hij
    rcases (show i + 1 ≤ j by omega).eq_or_lt with rfl | h1
    · exact nbr_ne (h.1 i hi hj)
    · exact (h.2 i hi j hj h1).1
  intro i hi j hj e
  rcases lt_trichotomy i j with h1 | h1 | h1
  · exact (key i hi j hj h1 e).elim
  · exact h1
  · exact (key j hj i hi h1 e.symm).elim

/-- Neighbors on a path are consecutive. -/
theorem IsPath.consecutive {D : Set ℤ} {f : ℤ → ι → ℤ} (h : IsPath D f) {i j : ℤ} (hi : i ∈ D)
    (hj : j ∈ D) (hn : Nbr (f i) (f j)) : j = i + 1 ∨ i = j + 1 := by
  rcases lt_trichotomy i j with h1 | rfl | h1
  · rcases (show i + 1 ≤ j by omega).eq_or_lt with h2 | h2
    · exact Or.inl h2.symm
    · exact ((h.2 i hi j hj h2).2 hn).elim
  · exact (nbr_ne hn rfl).elim
  · rcases (show j + 1 ≤ i by omega).eq_or_lt with h2 | h2
    · exact Or.inr h2.symm
    · exact ((h.2 j hj i hi h2).2 (nbr_symm hn)).elim

/-- A walk on the integers with unit steps passes through every intermediate integer. -/
theorem exists_step (φ : ℤ → ℤ) (e : ℤ) (n : ℕ)
    (h : ∀ i, e ≤ i → i < e + n → φ (i + 1) = φ i + 1 ∨ φ i = φ (i + 1) + 1) {k : ℤ}
    (hk : φ e ≤ k ∧ k ≤ φ (e + n) ∨ φ (e + n) ≤ k ∧ k ≤ φ e) : ∃ i, e ≤ i ∧ i ≤ e + n ∧ φ i = k := by
  induction n with
  | zero => exact ⟨e, le_rfl, by simp, by simp only [Nat.cast_zero, add_zero] at hk; omega⟩
  | succ n ih =>
    have h1 := h (e + n) (by omega) (by push_cast; omega)
    push_cast at hk ⊢
    rw [← add_assoc] at hk ⊢
    by_cases h2 : φ e ≤ k ∧ k ≤ φ (e + n) ∨ φ (e + n) ≤ k ∧ k ≤ φ e
    · obtain ⟨i, h3, h4, h5⟩ := ih (fun i hi hi' => h i hi (by push_cast; omega)) h2
      exact ⟨i, h3, by omega, h5⟩
    · exact ⟨e + n + 1, by omega, le_rfl, by omega⟩

/-- Example 2.5: the lattice paths form a line system. -/
theorem isLineSystem_pathLines : IsLineSystem (pathLines ι) where
  two := by rintro _ ⟨D, f, _, h2, h3, rfl⟩; exact h2.image_of_injOn h3.injOn
  seg := by
    rintro _ ⟨D, f, hD, hD2, hf, rfl⟩
    have hle : ∀ i ∈ D, ∀ j ∈ D, (∃ i' ∈ D, ∃ j' ∈ D, f i = f i' ∧ f j = f j' ∧ i' ≤ j') → i ≤ j := by
      rintro i hi j hj ⟨i', hi', j', hj', e, e', h⟩
      rw [hf.injOn hi hi' e, hf.injOn hj hj' e']; exact h
    refine ⟨fun x y => ∃ i ∈ D, ∃ j ∈ D, x = f i ∧ y = f j ∧ i ≤ j, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · rintro _ ⟨i, hi, rfl⟩; exact ⟨i, hi, i, hi, rfl, rfl, le_rfl⟩
    · rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ _ ⟨k, hk, rfl⟩ h h'
      exact ⟨i, hi, k, hk, rfl, rfl, (hle i hi j hj h).trans (hle j hj k hk h')⟩
    · rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ h h'
      rw [le_antisymm (hle i hi j hj h) (hle j hj i hi h')]
    · rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
      rcases le_total i j with h | h
      · exact Or.inl ⟨i, hi, j, hj, rfl, rfl, h⟩
      · exact Or.inr ⟨j, hj, i, hi, rfl, rfl, h⟩
    · intro m hml hm2
      constructor
      · rintro ⟨E, g, hE, _, hg, rfl⟩
        choose! φ hφ hφ' using fun e (he : e ∈ E) => hml ⟨e, he, rfl⟩
        have hstep : ∀ i ∈ E, i + 1 ∈ E → φ (i + 1) = φ i + 1 ∨ φ i = φ (i + 1) + 1 :=
          fun i hi hi' => hf.consecutive (hφ i hi) (hφ _ hi') (by
            rw [hφ' i hi, hφ' _ hi']; exact hg.1 i hi hi')
        have key : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≤ e₂ → ∀ k,
            (φ e₁ ≤ k ∧ k ≤ φ e₂ ∨ φ e₂ ≤ k ∧ k ≤ φ e₁) → f k ∈ g '' E := by
          intro e₁ h1 e₂ h2 h12 k hk
          obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 h12)
          obtain rfl : e₂ = e₁ + n := by omega
          have hin : ∀ i, e₁ ≤ i → i ≤ e₁ + n → i ∈ E := fun i h h' => hE.out h1 h2 ⟨h, h'⟩
          obtain ⟨i, h3, h4, h5⟩ := exists_step φ e₁ n (fun i h h' =>
            hstep i (hin i h h'.le) (hin _ (by omega) (by omega))) hk
          exact ⟨i, hin i h3 h4, by rw [← hφ' i (hin i h3 h4), h5]⟩
        rintro _ ⟨e₁, h1, rfl⟩ _ ⟨e₂, h2, rfl⟩ _ ⟨k, hk, rfl⟩ hac hcb
        rw [← hφ' e₁ h1] at hac
        rw [← hφ' e₂ h2] at hcb
        have h3 := hle _ (hφ e₁ h1) k hk hac
        have h4 := hle k hk _ (hφ e₂ h2) hcb
        rcases le_total e₁ e₂ with h5 | h5
        · exact key e₁ h1 e₂ h2 h5 k (Or.inl ⟨h3, h4⟩)
        · exact key e₂ h2 e₁ h1 h5 k (Or.inr ⟨h3, h4⟩)
      · intro h
        let N : Set ℤ := {i | i ∈ D ∧ f i ∈ m}
        have e : m = f '' N := by
          ext p
          constructor
          · intro hp
            obtain ⟨i, hi, rfl⟩ := hml hp
            exact ⟨i, ⟨hi, hp⟩, rfl⟩
          · rintro ⟨i, hi, rfl⟩; exact hi.2
        refine ⟨N, f, ⟨fun i hi j hj k hk => ?_⟩, ?_, ⟨fun i hi hi' => hf.1 i hi.1 hi'.1,
          fun i hi j hj => hf.2 i hi.1 j hj.1⟩, e⟩
        · have hkD := hD.out hi.1 hj.1 hk
          exact ⟨hkD, h _ hi.2 _ hj.2 _ ⟨k, hkD, rfl⟩ ⟨i, hi.1, k, hkD, rfl, rfl, hk.1⟩
            ⟨k, hkD, j, hj.1, rfl, rfl, hk.2⟩⟩
        · rw [e] at hm2; exact nontrivial_of_image _ _ hm2

/-- The links are the pairs of lattice neighbors. -/
theorem pair_mem_pathLines {p q : ι → ℤ} (h : Nbr p q) : {p, q} ∈ pathLines ι := by
  refine ⟨Icc 0 1, fun i => if i = 0 then p else q, ordConnected_Icc, ⟨0, by simp, 1, by simp,
    by norm_num⟩, ⟨fun i hi hi' => ?_, fun i hi j hj hij => ?_⟩, ?_⟩
  · obtain rfl : i = 0 := by have := hi.1; have := hi'.2; omega
    simpa using h
  · have := hi.1; have := hj.2; omega
  · ext z
    constructor
    · rintro (rfl | rfl)
      exacts [⟨0, by simp, by simp⟩, ⟨1, by simp, by simp⟩]
    · rintro ⟨i, hi, rfl⟩
      by_cases h : i = 0 <;> simp [h]

/-- The lattice has no triangles. -/
theorem no_triangle {a p q : ι → ℤ} (h1 : Nbr a p) (h2 : Nbr a q) : ¬ Nbr p q := by
  intro h3
  have par : ∀ p q : ι → ℤ, (2 : ℤ) ∣ ell p q - ∑ i, (p i - q i) := by
    intro p q
    rw [ell, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun i _ => ?_
    rcases abs_cases (p i - q i) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> omega
  have e : ∑ i, (a i - q i) = ∑ i, (a i - p i) + ∑ i, (p i - q i) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  have a1 := par a p
  have a2 := par a q
  have a3 := par p q
  rw [Nbr] at h1 h2 h3
  rw [h1] at a1; rw [h2, e] at a2; rw [h3] at a3
  omega

end Lattice

/-! ### Dimension -/

variable {S : Type*} {Λ : Set (Set S)}

/-- `D` is between `a` and `c` in `B`: every closed line in `B` with these ends meets it. -/
def SetBetween (Λ : Set (Set S)) (B D : Set S) (a c : S) : Prop :=
  D ⊆ B ∧ a ∉ D ∧ c ∉ D ∧ ∀ r ⊆ B, Joins Λ r a c → (r ∩ D).Nonempty

/-- The inductive notion of dimension of Section 7, for a subset with the lines it contains. -/
def DimLe (Λ : Set (Set S)) : ℕ → Set S → Prop
  | 0, B => ∀ l ∈ Λ, ¬ l ⊆ B
  | n + 1, B => ∀ a ∈ B, ∀ c ∈ B, a ≠ c → {a, c} ∉ Λ → ∃ D, SetBetween Λ B D a c ∧ DimLe Λ n D

/-- The whole space has dimension one. -/
def DimOne (Λ : Set (Set S)) : Prop := DimLe Λ 1 univ ∧ ¬ DimLe Λ 0 univ

theorem dimLe_zero_singleton (h : ∀ l ∈ Λ, l.Nontrivial) (b : S) : DimLe Λ 0 {b} := fun l hl hb =>
  (h l hl).not_subsingleton (subsingleton_singleton.anti hb)

/-- A single line has dimension one. -/
theorem dimOne_line {Q : Type*} [LinearOrder Q] [Nontrivial Q] : DimOne (convexLines Q) := by
  constructor
  · intro a _ c _ hac hl
    wlog h : a < c generalizing a c
    · obtain ⟨D, ⟨h1, h2, h3, h4⟩, h5⟩ := this c (mem_univ _) a (mem_univ _) hac.symm
        (by rwa [pair_comm]) (lt_of_le_of_ne (not_lt.1 h) hac.symm)
      exact ⟨D, ⟨h1, h3, h2, fun r hr hj => h4 r hr hj.symm⟩, h5⟩
    have : ∃ b, a < b ∧ b < c := by
      by_contra hcon
      push Not at hcon
      refine hl ⟨⟨a, by simp, c, by simp, hac⟩, ⟨?_⟩⟩
      have key : ∀ d, a ≤ d → d ≤ c → d ∈ ({a, c} : Set Q) := by
        intro d h1 h2
        rcases h1.eq_or_lt with rfl | h1
        · simp
        · rw [le_antisymm h2 (hcon d h1)]; simp
      rintro x (rfl | rfl) y (rfl | rfl) d ⟨h1, h2⟩
      · exact key d h1 (h2.trans h.le)
      · exact key d h1 h2
      · exact (h.not_ge (h1.trans h2)).elim
      · exact key d (h.le.trans h1) h2
    obtain ⟨b, h1, h2⟩ := this
    refine ⟨{b}, ⟨subset_univ _, h1.ne, h2.ne', fun r _ hr => ⟨b, ?_, rfl⟩⟩,
      dimLe_zero_singleton (fun l (hl : l ∈ convexLines Q) => hl.1) b⟩
    rw [(joins_line_iff h).1 hr]; exact ⟨h1.le, h2.le⟩
  · intro h
    obtain ⟨a, b, hab⟩ := exists_pair_ne Q
    exact h univ ⟨⟨a, mem_univ _, b, mem_univ _, hab⟩, ordConnected_univ⟩ (subset_univ _)

/-- Proposition 7.1: with this definition `ℚⁿ` with the straight lines has dimension one. -/
theorem dimOne_rat {ι : Type*} [Fintype ι] [Nonempty ι] :
    DimOne (affLines (univ : Set (ι → ℚ))) := by
  constructor
  · intro a _ c _ hac _
    let b : (univ : Set (ι → ℚ)) := ⟨(1 / 2 : ℚ) • a.1 + (1 / 2 : ℚ) • c.1, mem_univ _⟩
    have hb : b.1 ∈ segment ℚ a.1 c.1 := ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
    have hne : ∀ i, a.1 i ≠ c.1 i → b.1 i ≠ a.1 i ∧ b.1 i ≠ c.1 i := by
      intro i hi
      have e : b.1 i = 1 / 2 * a.1 i + 1 / 2 * c.1 i := by simp [b]
      rw [e]
      constructor <;> intro h <;> exact hi (by linarith)
    obtain ⟨i, hi⟩ := Function.ne_iff.1 fun h => hac (Subtype.ext h)
    refine ⟨{b}, ⟨subset_univ _, fun h => (hne i hi).1 (by rw [← mem_singleton_iff.1 h]),
      fun h => (hne i hi).2 (by rw [← mem_singleton_iff.1 h]), fun r _ hr => ⟨b, ?_, rfl⟩⟩,
      dimLe_zero_singleton Carriers.isLineSystem.two b⟩
    rw [(joins_aff_iff hac).1 hr]
    exact rat_segment hb
  · intro h
    have hne : (⟨0, mem_univ _⟩ : (univ : Set (ι → ℚ))) ≠ ⟨1, mem_univ _⟩ := fun e =>
      zero_ne_one (congrFun (congrArg Subtype.val e) (Classical.arbitrary ι))
    exact h _ ((joins_aff_iff hne).2 rfl).1 (subset_univ _)

/-- Proposition 7.1: with this definition the lattice has dimension one. -/
theorem dimOne_lattice {ι : Type*} [Fintype ι] [Nonempty ι] : DimOne (pathLines ι) := by
  classical
  constructor
  · intro a _ c _ hac hl
    have hn : ¬ Nbr a c := fun h => hl (pair_mem_pathLines h)
    refine ⟨{p | Nbr a p}, ⟨subset_univ _, fun h => nbr_ne h rfl, hn, ?_⟩, ?_⟩
    · rintro r _ ⟨⟨D, f, hD, _, hf, rfl⟩, ⟨i, hi, rfl⟩, ⟨j, hj, rfl⟩, hne, -⟩
      rcases lt_trichotomy i j with h | rfl | h
      · have h1 : i + 1 ∈ D := hD.out hi hj ⟨by omega, by omega⟩
        exact ⟨_, ⟨_, h1, rfl⟩, hf.1 i hi h1⟩
      · exact (hne rfl).elim
      · have h1 : i - 1 ∈ D := hD.out hj hi ⟨by omega, by omega⟩
        refine ⟨_, ⟨_, h1, rfl⟩, ?_⟩
        have h2 := hf.1 (i - 1) h1 (by rwa [sub_add_cancel])
        rw [sub_add_cancel] at h2
        exact nbr_symm h2
    · rintro _ ⟨D, f, hD, hD2, hf, rfl⟩ hsub
      obtain ⟨i, hi, j, hj, hij⟩ := hD2.exists_lt
      have h1 : i + 1 ∈ D := hD.out hi hj ⟨by omega, by omega⟩
      exact no_triangle (hsub ⟨i, hi, rfl⟩) (hsub ⟨_, h1, rfl⟩) (hf.1 i hi h1)
  · intro h
    refine h _ (pair_mem_pathLines (p := 0) (q := Pi.single (Classical.arbitrary ι) 1) ?_)
      (subset_univ _)
    rw [Nbr, ell, Finset.sum_eq_single (Classical.arbitrary ι) (fun j _ h => by simp [h]) (by simp)]
    simp

end LinearStructures
