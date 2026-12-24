import Mathlib

/-!
# Polytopes and hyperplanes, abstractly (Part II of `median-convex.tex`)

Part II of the paper works with rational polytopes in `ℚⁿ` and quotes five standard facts
(P1) to (P5) about them.  The proofs of the Generation Theorem, of the properties of relations
and of the first two paragraphs of Hyperplane Separation use only (P1), (P2), (P3).  They are
carried out here for any family of "polytopes" with a family of "linear forms" that satisfies
those three facts (`ContainerSpace`).  That the rational polytopes of `ℚⁿ` satisfy them is not
proved here; the case `n = 1` (intervals of `ℚ`) is (`ratLine`).
-/

namespace MedianConvex

open Set

set_option linter.unusedVariables false

/-- A set of points with a family of nonempty "polytopes" and a family of "linear forms" with
values in a dense linear order, satisfying the facts (P1), (P2), (P3) of the paper.  The
hyperplane `{ℓ = t}` is the set of points where the form `ℓ` takes the value `t`; two
hyperplanes of the same form with different values are disjoint. -/
structure ContainerSpace (P L V : Type*) [LinearOrder V] where
  /-- The polytopes. -/
  poly : Set (Set P)
  poly_nonempty : ∀ A ∈ poly, A.Nonempty
  /-- The value of a form at a point. -/
  form : L → P → V
  /-- (P1) for two polytopes. -/
  inter_mem : ∀ A ∈ poly, ∀ B ∈ poly, (A ∩ B).Nonempty → A ∩ B ∈ poly
  /-- (P1) for a polytope and a closed side `{ℓ ≤ t}`. -/
  lower_mem : ∀ A ∈ poly, ∀ ℓ t, (A ∩ {p | form ℓ p ≤ t}).Nonempty → A ∩ {p | form ℓ p ≤ t} ∈ poly
  /-- (P1) for a polytope and a closed side `{ℓ ≥ t}`. -/
  upper_mem : ∀ A ∈ poly, ∀ ℓ t, (A ∩ {p | t ≤ form ℓ p}).Nonempty → A ∩ {p | t ≤ form ℓ p} ∈ poly
  /-- (P2) -/
  side : ∀ A ∈ poly, ∀ ℓ t, (∀ p ∈ A, form ℓ p ≠ t) →
    (∀ p ∈ A, form ℓ p < t) ∨ (∀ p ∈ A, t < form ℓ p)
  /-- (P3) -/
  separate : ∀ A ∈ poly, ∀ B ∈ poly, A ∩ B = ∅ →
    ∃ ℓ s t, s < t ∧ (∀ p ∈ A, form ℓ p ≤ s) ∧ (∀ p ∈ B, t ≤ form ℓ p)

namespace ContainerSpace

variable {P L V : Type*} [LinearOrder V] (C : ContainerSpace P L V)

/-- Every finite subfamily has a common point. -/
def Centered (F : Set (Set P)) : Prop :=
  ∀ S : Finset (Set P), S.Nonempty → (↑S : Set (Set P)) ⊆ F → (⋂₀ (↑S : Set (Set P))).Nonempty

/-- `F^∩`: the intersections of finitely many members of `F`. -/
def cap (F : Set (Set P)) : Set (Set P) :=
  {G | ∃ S : Finset (Set P), S.Nonempty ∧ (↑S : Set (Set P)) ⊆ F ∧ G = ⋂₀ (↑S : Set (Set P))}

/-- The set `G` does not meet the hyperplane `{ℓ = t}`. -/
def Misses (G : Set P) (ℓ : L) (t : V) : Prop := ∀ p ∈ G, C.form ℓ p ≠ t

/-- A bracketing family of polytopes. -/
structure IsBracketing (F : Set (Set P)) : Prop where
  nonempty : F.Nonempty
  poly : F ⊆ C.poly
  centered : Centered F
  /-- No two disjoint hyperplanes both meet every member. -/
  narrow : ∀ (ℓ : L) (s t : V), s ≠ t → ∃ G ∈ F, C.Misses G ℓ s ∨ C.Misses G ℓ t

/-- `x_F`: the polytopes that meet every member of `F^∩`. -/
def gen (F : Set (Set P)) : Set (Set P) := {A | A ∈ C.poly ∧ ∀ G ∈ cap F, (A ∩ G).Nonempty}

/-- A relation: a maximal bracketing family. -/
def IsRelation (x : Set (Set P)) : Prop :=
  C.IsBracketing x ∧ ∀ G, C.IsBracketing G → x ⊆ G → G ⊆ x

variable {C} {F G x : Set (Set P)}

omit [LinearOrder V] in
theorem subset_cap (F : Set (Set P)) : F ⊆ cap F := fun A hA =>
  ⟨{A}, Finset.singleton_nonempty A, by simpa using hA, by simp⟩

omit [LinearOrder V] in
theorem cap_mono (h : F ⊆ G) : cap F ⊆ cap G := by
  rintro _ ⟨S, hS, hSF, rfl⟩
  exact ⟨S, hS, hSF.trans h, rfl⟩

omit [LinearOrder V] in
theorem cap_inter {A B : Set P} (hA : A ∈ cap F) (hB : B ∈ cap F) : A ∩ B ∈ cap F := by
  classical
  obtain ⟨S, hS, hSF, rfl⟩ := hA
  obtain ⟨T, hT, hTF, rfl⟩ := hB
  refine ⟨S ∪ T, hS.mono Finset.subset_union_left, ?_, ?_⟩
  · rw [Finset.coe_union]; exact union_subset hSF hTF
  · rw [Finset.coe_union, sInter_union]

omit [LinearOrder V] in
theorem Centered.cap_nonempty (hF : Centered F) {A : Set P} (hA : A ∈ cap F) : A.Nonempty := by
  obtain ⟨S, hS, hSF, rfl⟩ := hA
  exact hF S hS hSF

omit [LinearOrder V] in
theorem Centered.mono (hG : Centered G) (h : F ⊆ G) : Centered F :=
  fun S hS hSF => hG S hS (hSF.trans h)

/-- If `F` is centered, the members of `F^∩` are polytopes, by (P1). -/
theorem cap_subset_poly (hF : Centered F) (hp : F ⊆ C.poly) : cap F ⊆ C.poly := by
  classical
  rintro _ ⟨S, hS, hSF, rfl⟩
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hp (hSF (by simp))
  | cons a s ha hs ih =>
    have hsF : (↑s : Set (Set P)) ⊆ F := fun b hb => hSF (by simp [Finset.mem_coe.1 hb])
    have haF : a ∈ F := hSF (by simp)
    have hne := hF (Finset.cons a s ha) (Finset.cons_nonempty ha) hSF
    rw [Finset.coe_cons, sInter_insert] at hne ⊢
    exact C.inter_mem a (hp haF) _ (ih hsF) hne

/-- Theorem 3 (Generation): `x_F` contains `F`. -/
theorem subset_gen (hF : C.IsBracketing F) : F ⊆ C.gen F := fun A hA =>
  ⟨hF.poly hA, fun _ hG => hF.centered.cap_nonempty (cap_inter (subset_cap F hA) hG)⟩

/-- Theorem 3 (Generation): `x_F` contains every centered family of polytopes containing
`F`. -/
theorem subset_gen_of_centered (hG : Centered G) (hp : G ⊆ C.poly) (h : F ⊆ G) :
    G ⊆ C.gen F := fun A hA =>
  ⟨hp hA, fun _ hK => hG.cap_nonempty (cap_inter (subset_cap G hA) (cap_mono h hK))⟩

/-- Theorem 3 (Generation), the main step: `x_F` is closed under intersection. -/
theorem gen_inter [DenselyOrdered V] (hF : C.IsBracketing F) {A A' : Set P}
    (hA : A ∈ C.gen F) (hA' : A' ∈ C.gen F) : A ∩ A' ∈ C.gen F := by
  have hcp := cap_subset_poly hF.centered hF.poly
  have key : ∀ K ∈ cap F, (A ∩ A' ∩ K).Nonempty := by
    intro K hK
    by_contra hcon
    rw [not_nonempty_iff_eq_empty] at hcon
    have hX := C.inter_mem A hA.1 K (hcp hK) (hA.2 K hK)
    have hY := C.inter_mem A' hA'.1 K (hcp hK) (hA'.2 K hK)
    have hdis : (A ∩ K) ∩ (A' ∩ K) = ∅ := by
      rw [← hcon]; ext p; simp only [mem_inter_iff]; tauto
    obtain ⟨ℓ, s, t, hst, hs, ht⟩ := C.separate _ hX _ hY hdis
    obtain ⟨s', hss', hs't⟩ := exists_between hst
    obtain ⟨t', hs't', ht't⟩ := exists_between hs't
    obtain ⟨K', hK', hmiss⟩ := hF.narrow ℓ s' t' hs't'.ne
    have hK'' : K ∩ K' ∈ cap F := cap_inter hK (subset_cap F hK')
    obtain ⟨p, hpA, hpK, hpK'⟩ := hA.2 _ hK''
    obtain ⟨q, hqA', hqK, hqK'⟩ := hA'.2 _ hK''
    have hp := hs p ⟨hpA, hpK⟩
    have hq := ht q ⟨hqA', hqK⟩
    rcases hmiss with hm | hm
    · rcases C.side _ (hcp hK'') ℓ s' (fun r hr => hm r hr.2) with hlt | hgt
      · exact absurd (hlt q ⟨hqK, hqK'⟩) (not_lt.2 ((hs't.le).trans hq))
      · exact absurd (hgt p ⟨hpK, hpK'⟩) (not_lt.2 (hp.trans hss'.le))
    · rcases C.side _ (hcp hK'') ℓ t' (fun r hr => hm r hr.2) with hlt | hgt
      · exact absurd (hlt q ⟨hqK, hqK'⟩) (not_lt.2 (ht't.le.trans hq))
      · exact absurd (hgt p ⟨hpK, hpK'⟩) (not_lt.2 (hp.trans (hss'.le.trans hs't'.le)))
  obtain ⟨K₀, hK₀⟩ := hF.nonempty
  have hne : (A ∩ A').Nonempty := (key K₀ (subset_cap F hK₀)).mono inter_subset_left
  exact ⟨C.inter_mem A hA.1 A' hA'.1 hne, key⟩

/-- Finite intersections of members of `x_F` are members of `x_F`. -/
theorem cap_gen_subset [DenselyOrdered V] (hF : C.IsBracketing F) : cap (C.gen F) ⊆ C.gen F := by
  classical
  rintro _ ⟨S, hS, hSF, rfl⟩
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hSF (by simp)
  | cons a s ha hs ih =>
    have hsF : (↑s : Set (Set P)) ⊆ C.gen F := fun b hb => hSF (by simp [Finset.mem_coe.1 hb])
    rw [Finset.coe_cons, sInter_insert]
    exact gen_inter hF (hSF (by simp)) (ih hsF)

/-- Theorem 3 (Generation): `x_F` is a bracketing family. -/
theorem gen_isBracketing [DenselyOrdered V] (hF : C.IsBracketing F) :
    C.IsBracketing (C.gen F) where
  nonempty := hF.nonempty.mono (subset_gen hF)
  poly := fun _ hA => hA.1
  centered := fun S hS hSF => C.poly_nonempty _ (cap_gen_subset hF ⟨S, hS, hSF, rfl⟩).1
  narrow := fun ℓ s t hst => by
    obtain ⟨K, hK, h⟩ := hF.narrow ℓ s t hst
    exact ⟨K, subset_gen hF hK, h⟩

/-- Theorem 3 (Generation): `x_F` is a maximal bracketing family. -/
theorem gen_isRelation [DenselyOrdered V] (hF : C.IsBracketing F) : C.IsRelation (C.gen F) :=
  ⟨gen_isBracketing hF, fun _ hG h =>
    subset_gen_of_centered hG.centered hG.poly ((subset_gen hF).trans h)⟩

/-- Theorem 3 (Generation): `x_F` is the only maximal bracketing family containing `F`. -/
theorem IsRelation.eq_gen [DenselyOrdered V] (hx : C.IsRelation x) (hF : C.IsBracketing F)
    (h : F ⊆ x) : x = C.gen F := by
  have h1 : x ⊆ C.gen F := subset_gen_of_centered hx.1.centered hx.1.poly h
  exact Subset.antisymm h1 (hx.2 _ (gen_isBracketing hF) h1)

theorem IsRelation.gen_self [DenselyOrdered V] (hx : C.IsRelation x) : C.gen x = x :=
  (hx.eq_gen hx.1 subset_rfl).symm

/-- (c) Intersection. -/
theorem IsRelation.inter [DenselyOrdered V] (hx : C.IsRelation x) {A B : Set P} (hA : A ∈ x)
    (hB : B ∈ x) : A ∩ B ∈ x := by
  rw [← hx.gen_self] at hA hB ⊢
  exact gen_inter hx.1 hA hB

theorem IsRelation.cap_eq [DenselyOrdered V] (hx : C.IsRelation x) : cap x = x := by
  apply Subset.antisymm _ (subset_cap x)
  have := cap_gen_subset hx.1
  rwa [hx.gen_self] at this

/-- (a) Closed: a polytope is an `x`-polytope iff it meets every `x`-polytope. -/
theorem IsRelation.mem_iff [DenselyOrdered V] (hx : C.IsRelation x) {A : Set P} :
    A ∈ x ↔ A ∈ C.poly ∧ ∀ B ∈ x, (A ∩ B).Nonempty := by
  conv_lhs => rw [← hx.gen_self]
  unfold gen
  rw [hx.cap_eq]
  rfl

/-- (b) Consistency. -/
theorem IsRelation.consistency [DenselyOrdered V] (hx : C.IsRelation x) {A B : Set P}
    (hA : A ∈ x) (hB : B ∈ C.poly) (h : A ⊆ B) : B ∈ x := by
  rw [hx.mem_iff]
  refine ⟨hB, fun K hK => ?_⟩
  exact (C.poly_nonempty _ (hx.1.poly (hx.inter hA hK))).mono (inter_subset_inter_left K h)

/-- (e): two bracketing families generate the same relation iff their union is centered. -/
theorem gen_eq_iff [DenselyOrdered V] (hF : C.IsBracketing F) (hG : C.IsBracketing G) :
    C.gen F = C.gen G ↔ Centered (F ∪ G) := by
  constructor
  · intro h
    apply (gen_isBracketing hF).centered.mono
    exact union_subset (subset_gen hF) (h ▸ subset_gen hG)
  · intro h
    have hU : C.IsBracketing (F ∪ G) :=
      { nonempty := hF.nonempty.mono subset_union_left
        poly := union_subset hF.poly hG.poly
        centered := h
        narrow := fun ℓ s t hst => by
          obtain ⟨K, hK, hm⟩ := hF.narrow ℓ s t hst
          exact ⟨K, Or.inl hK, hm⟩ }
    have h1 := (gen_isRelation hU).eq_gen hF (subset_union_left.trans (subset_gen hU))
    have h2 := (gen_isRelation hU).eq_gen hG (subset_union_right.trans (subset_gen hU))
    rw [← h1, ← h2]

/-- Proposition 7.1. Crosswise intersection of the original members suffices,
even though pairwise intersection alone need not imply centeredness. -/
theorem gen_eq_iff_cross [DenselyOrdered V] (hF : C.IsBracketing F) (hG : C.IsBracketing G) :
    C.gen F = C.gen G ↔ ∀ A ∈ F, ∀ B ∈ G, (A ∩ B).Nonempty := by
  constructor
  · intro h A hA B hB
    have hU := (gen_eq_iff hF hG).mp h
    exact hU.cap_nonempty (cap_inter (subset_cap (F ∪ G) (Or.inl hA))
      (subset_cap (F ∪ G) (Or.inr hB)))
  · intro hcross
    apply (gen_isRelation hF).eq_gen hG
    intro B hB
    refine ⟨hG.poly hB, ?_⟩
    intro K hK
    by_contra hempty
    rw [not_nonempty_iff_eq_empty] at hempty
    obtain ⟨ℓ, s, t, hst, hs, ht⟩ :=
      C.separate B (hG.poly hB) K (cap_subset_poly hF.centered hF.poly hK) hempty
    obtain ⟨a, hsa, hat⟩ := exists_between hst
    obtain ⟨b, hab, hbt⟩ := exists_between hat
    obtain ⟨A, hA, hm⟩ := hF.narrow ℓ a b hab.ne
    obtain ⟨p, hpA, hpB⟩ := hcross A hA B hB
    obtain ⟨q, hqA, hqK⟩ := hF.centered.cap_nonempty (cap_inter (subset_cap F hA) hK)
    have hits : ∀ u, s < u → u < t → ¬ C.Misses A ℓ u := by
      intro u hsu hut hmiss
      rcases C.side A (hF.poly hA) ℓ u hmiss with hlt | hgt
      · exact absurd (hlt q hqA) (not_lt.2 (hut.le.trans (ht q hqK)))
      · exact absurd (hgt p hpA) (not_lt.2 ((hs p hpB).trans hsu.le))
    exact hm.elim (hits a hsa hat) (hits b (hsa.trans hab) hbt)

/-- (d) Roots: if the single point `p` is a polytope, the polytopes containing `p` form a
relation, and it is the only relation that has `{p}` as a member. -/
theorem isRelation_point [DenselyOrdered V] {p : P} (hp : {p} ∈ C.poly) :
    C.IsRelation {A | A ∈ C.poly ∧ p ∈ A} ∧
      ∀ x, C.IsRelation x → ({p} ∈ x ↔ x = {A | A ∈ C.poly ∧ p ∈ A}) := by
  have hb : C.IsBracketing ({{p}} : Set (Set P)) :=
    { nonempty := ⟨_, rfl⟩
      poly := by rintro _ rfl; exact hp
      centered := by
        intro S _ hS
        refine ⟨p, fun A hA => ?_⟩
        rw [mem_singleton_iff.1 (hS hA)]; rfl
      narrow := fun ℓ s t hst => by
        refine ⟨{p}, rfl, ?_⟩
        by_cases h : C.form ℓ p = s
        · right; rintro q rfl; rw [h]; exact hst
        · left; rintro q rfl; exact h }
  have hgen : C.gen ({{p}} : Set (Set P)) = {A | A ∈ C.poly ∧ p ∈ A} := by
    ext A
    constructor
    · rintro ⟨hA, h⟩
      obtain ⟨q, hqA, hq⟩ := h {p} (subset_cap _ rfl)
      rw [mem_singleton_iff] at hq
      exact ⟨hA, hq ▸ hqA⟩
    · rintro ⟨hA, hpA⟩
      refine ⟨hA, ?_⟩
      rintro _ ⟨S, hS, hSF, rfl⟩
      refine ⟨p, hpA, fun B hB => ?_⟩
      rw [mem_singleton_iff.1 (hSF hB)]; rfl
  rw [← hgen]
  refine ⟨gen_isRelation hb, fun x hx => ⟨fun h => hx.eq_gen hb (by rintro _ rfl; exact h), ?_⟩⟩
  rintro rfl
  rw [hgen]
  exact ⟨hp, rfl⟩

/-! ### Hyperplane Separation (Theorem 5), first two paragraphs of the proof -/

/-- Theorem 5 (Hyperplane Separation): for an `x`-polytope `A` and a hyperplane `{ℓ = t}`, at
least one of `A ∩ H⁻` and `A ∩ H⁺` is an `x`-polytope. -/
theorem IsRelation.side_mem [DenselyOrdered V] (hx : C.IsRelation x) {A : Set P} (hA : A ∈ x)
    (ℓ : L) (t : V) : A ∩ {p | C.form ℓ p ≤ t} ∈ x ∨ A ∩ {p | t ≤ C.form ℓ p} ∈ x := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  have hAp := hx.1.poly hA
  -- a set that is empty is not an `x`-polytope; a nonempty part is a polytope by (P1)
  have aux : ∀ B : Set P, B ⊆ A → (B.Nonempty → B ∈ C.poly) → B ∉ x →
      ∃ K ∈ x, B ∩ K = ∅ := by
    intro B hBA hBp hB
    by_cases hne : B.Nonempty
    · rw [hx.mem_iff] at hB
      push Not at hB
      obtain ⟨K, hK, hBK⟩ := hB (hBp hne)
      exact ⟨K, hK, by simpa [not_nonempty_iff_eq_empty] using hBK⟩
    · exact ⟨A, hA, by rw [not_nonempty_iff_eq_empty.1 hne, empty_inter]⟩
  obtain ⟨K₁, hK₁, hd₁⟩ := aux _ inter_subset_left (C.lower_mem A hAp ℓ t) h1
  obtain ⟨K₂, hK₂, hd₂⟩ := aux _ inter_subset_left (C.upper_mem A hAp ℓ t) h2
  obtain ⟨p, ⟨hp₁, hp₂⟩, hpA⟩ := C.poly_nonempty _ (hx.1.poly (hx.inter (hx.inter hK₁ hK₂) hA))
  rcases le_total (C.form ℓ p) t with h | h
  · exact (eq_empty_iff_forall_notMem.1 hd₁ p) ⟨⟨hpA, h⟩, hp₁⟩
  · exact (eq_empty_iff_forall_notMem.1 hd₂ p) ⟨⟨hpA, h⟩, hp₂⟩

/-- Theorem 5: both parts are `x`-polytopes exactly when `A ∩ H` is. -/
theorem IsRelation.both_sides_iff [DenselyOrdered V] (hx : C.IsRelation x) {A : Set P}
    (hA : A ∈ x) (ℓ : L) (t : V) :
    (A ∩ {p | C.form ℓ p ≤ t} ∈ x ∧ A ∩ {p | t ≤ C.form ℓ p} ∈ x) ↔
      A ∩ {p | C.form ℓ p = t} ∈ x := by
  have hAp := hx.1.poly hA
  have heq : A ∩ {p | C.form ℓ p = t} =
      (A ∩ {p | C.form ℓ p ≤ t}) ∩ (A ∩ {p | t ≤ C.form ℓ p}) := by
    ext p
    simp only [mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨hp, h⟩; exact ⟨⟨hp, h.le⟩, hp, h.ge⟩
    · rintro ⟨⟨hp, h1⟩, -, h2⟩; exact ⟨hp, le_antisymm h1 h2⟩
  constructor
  · rintro ⟨h1, h2⟩
    rw [heq]; exact hx.inter h1 h2
  · intro h
    have hne := C.poly_nonempty _ (hx.1.poly h)
    constructor
    · apply hx.consistency h (C.lower_mem A hAp ℓ t (hne.mono _))
      all_goals exact fun p hp => ⟨hp.1, (show C.form ℓ p = t from hp.2).le⟩
    · apply hx.consistency h (C.upper_mem A hAp ℓ t (hne.mono _))
      all_goals exact fun p hp => ⟨hp.1, (show C.form ℓ p = t from hp.2).ge⟩

/-- Theorem 5: which case holds does not depend on the `x`-polytope (lower side). -/
theorem IsRelation.lower_indep [DenselyOrdered V] (hx : C.IsRelation x) {A B : Set P}
    (hA : A ∈ x) (hB : B ∈ x) (ℓ : L) (t : V) (h : A ∩ {p | C.form ℓ p ≤ t} ∈ x) :
    B ∩ {p | C.form ℓ p ≤ t} ∈ x := by
  have h1 := hx.inter h hB
  have hsub : A ∩ {p | C.form ℓ p ≤ t} ∩ B ⊆ B ∩ {p | C.form ℓ p ≤ t} :=
    fun p hp => ⟨hp.2, hp.1.2⟩
  exact hx.consistency h1
    (C.lower_mem B (hx.1.poly hB) ℓ t ((C.poly_nonempty _ (hx.1.poly h1)).mono hsub)) hsub

/-- Theorem 5: which case holds does not depend on the `x`-polytope (upper side). -/
theorem IsRelation.upper_indep [DenselyOrdered V] (hx : C.IsRelation x) {A B : Set P}
    (hA : A ∈ x) (hB : B ∈ x) (ℓ : L) (t : V) (h : A ∩ {p | t ≤ C.form ℓ p} ∈ x) :
    B ∩ {p | t ≤ C.form ℓ p} ∈ x := by
  have h1 := hx.inter h hB
  have hsub : A ∩ {p | t ≤ C.form ℓ p} ∩ B ⊆ B ∩ {p | t ≤ C.form ℓ p} :=
    fun p hp => ⟨hp.2, hp.1.2⟩
  exact hx.consistency h1
    (C.upper_mem B (hx.1.poly hB) ℓ t ((C.poly_nonempty _ (hx.1.poly h1)).mono hsub)) hsub

end ContainerSpace

/-! ### The case `n = 1` -/

/-- The rational line: polytopes are the inclusive intervals, and the two forms are `p ↦ p`
and `p ↦ -p`.  This shows that the assumptions of `ContainerSpace` can be met. -/
def ratLine : ContainerSpace ℚ Bool ℚ where
  poly := {A | ∃ a b : ℚ, a ≤ b ∧ A = Icc a b}
  poly_nonempty := by rintro _ ⟨a, b, hab, rfl⟩; exact nonempty_Icc.2 hab
  form ℓ p := if ℓ then p else -p
  inter_mem := by
    rintro _ ⟨a, b, hab, rfl⟩ _ ⟨c, d, hcd, rfl⟩ h
    rw [Icc_inter_Icc] at h ⊢
    exact ⟨_, _, nonempty_Icc.1 h, rfl⟩
  lower_mem := by
    rintro _ ⟨a, b, hab, rfl⟩ ℓ t ⟨p, hp, hpt⟩
    cases ℓ
    · refine ⟨max a (-t), b, ?_, ?_⟩
      · simp only [Bool.false_eq_true, ite_false, mem_ofPred_eq] at hpt
        exact max_le hab (by linarith [hp.2])
      · ext q; simp only [mem_inter_iff, mem_Icc, mem_ofPred_eq, Bool.false_eq_true, ite_false,
          max_le_iff]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, by linarith⟩, h2⟩
        · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h3⟩, by linarith⟩
    · refine ⟨a, min b t, ?_, ?_⟩
      · simp only [ite_true, mem_ofPred_eq] at hpt
        exact le_min hab (by linarith [hp.1])
      · ext q; simp only [mem_inter_iff, mem_Icc, mem_ofPred_eq, ite_true, le_min_iff]
        tauto
  upper_mem := by
    rintro _ ⟨a, b, hab, rfl⟩ ℓ t ⟨p, hp, hpt⟩
    cases ℓ
    · refine ⟨a, min b (-t), ?_, ?_⟩
      · simp only [Bool.false_eq_true, ite_false, mem_ofPred_eq] at hpt
        exact le_min hab (by linarith [hp.1])
      · ext q; simp only [mem_inter_iff, mem_Icc, mem_ofPred_eq, Bool.false_eq_true, ite_false,
          le_min_iff]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, by linarith⟩
        · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, by linarith⟩
    · refine ⟨max a t, b, ?_, ?_⟩
      · simp only [ite_true, mem_ofPred_eq] at hpt
        exact max_le hab (by linarith [hp.2])
      · ext q; simp only [mem_inter_iff, mem_Icc, mem_ofPred_eq, ite_true, max_le_iff]
        tauto
  side := by
    rintro _ ⟨a, b, hab, rfl⟩ ℓ t h
    cases ℓ
    · simp only [Bool.false_eq_true, ite_false, mem_Icc] at h ⊢
      rcases lt_or_ge (-t) a with h1 | h1
      · left; intro p hp; linarith [hp.1]
      · rcases lt_or_ge b (-t) with h2 | h2
        · right; intro p hp; linarith [hp.2]
        · exact absurd (by ring) (h (-t) ⟨h1, h2⟩)
    · simp only [ite_true, mem_Icc] at h ⊢
      rcases lt_or_ge t a with h1 | h1
      · right; intro p hp; linarith [hp.1]
      · rcases lt_or_ge b t with h2 | h2
        · left; intro p hp; linarith [hp.2]
        · exact absurd rfl (h t ⟨h1, h2⟩)
  separate := by
    rintro _ ⟨a, b, hab, rfl⟩ _ ⟨c, d, hcd, rfl⟩ h
    rw [Icc_inter_Icc, Icc_eq_empty_iff, not_le] at h
    rcases lt_or_ge b c with h1 | h1
    · exact ⟨true, b, c, h1, fun p hp => by simpa using hp.2, fun p hp => by simpa using hp.1⟩
    · have h2 : d < a := by grind
      exact ⟨false, -a, -d, by linarith, fun p hp => by simpa using hp.1,
        fun p hp => by simpa using hp.2⟩

end MedianConvex
