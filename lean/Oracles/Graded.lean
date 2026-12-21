import Oracles.CoarseWork

/-!
# Graded oracles (Section 8 of `oracles_short.tex`) and the measurement and budget examples
of Section 9
-/

namespace Oracles

open Classical DedekindRelations OrderedFieldBase
open DedekindRelations.Relation (ofPoint)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- The prophecies of a graded procedure, over all grades. -/
def GPro (D : Set F) (out : F → Proc F) : Set (Ivl F) := {J | ∃ η > 0, J ∈ Proc.Pro D (out η)}

/-- A graded oracle: a procedure `R(I, δ; η)` with an extra input, the grade `η > 0`.  Each
grade satisfies Range, `η`-Separation and `η`-Disjointness with respect to the prophecies of
all grades, and Existence holds at some grade. -/
structure GradedOracle (D : Set F) where
  /-- The procedure at grade `η`. -/
  out : F → Proc F
  nonempty : ∀ η > 0, ∀ I δ, I.In D → 0 < δ → (out η I δ).Nonempty
  pro_in : ∀ J ∈ GPro D out, J.In D
  range : ∀ η > 0, ∀ I δ, I.In D → 0 < δ → Proc.RangeAt (out η) (GPro D out) I δ
  existence : ∃ η > 0, ∃ I δ, I.In D ∧ 0 < δ ∧ ∃ o ∈ out η I δ, o.IsYes
  separation : ∀ η > 0, ∀ δ ≥ η, Proc.SepAt D (out η) (GPro D out) δ
  disjointness : ∀ η > 0, ∀ δ ≥ η, Proc.DisjAt D (out η) (GPro D out) δ

theorem Proc.RangeAt.mono {R : Proc F} {S S' : Set (Ivl F)} {I : Ivl F} {δ : F}
    (h : Proc.RangeAt R S I δ) (hS : S' ⊆ S) : Proc.RangeAt R S' I δ :=
  ⟨h.1, h.2.1, fun hb => by
    obtain ⟨δ', hδ', hr⟩ := h.2.2 hb
    exact ⟨δ', hδ', fun P hP => hr P (hS hP)⟩⟩

namespace GradedOracle

variable {D : Set F} (G : GradedOracle D)

/-- The set of prophecies over all grades. -/
def Pro : Set (Ivl F) := GPro D G.out

theorem pro_grade_subset {η : F} (hη : 0 < η) : Proc.Pro D (G.out η) ⊆ G.Pro :=
  fun J hJ => ⟨η, hη, hJ⟩

theorem exists_pro : ∃ P, P ∈ G.Pro := by
  obtain ⟨η, hη, I, δ, hI, hδ, o, ho, hy⟩ := G.existence
  obtain ⟨J, rfl⟩ := hy.exists
  exact ⟨J, η, hη, I, δ, hI, hδ, Or.inl ho⟩

/-- Theorem 8.1(a).  Any two prophecies, from any grades, intersect. -/
theorem pmeet : PMeet G.Pro := by
  intro P hP Q hQ
  by_contra hcon
  have hpos : 0 < P.dist Q :=
    lt_of_le_of_ne (Ivl.dist_nonneg P Q) (fun h0 => hcon (Ivl.dist_eq_zero_iff.1 h0.symm))
  have hpos2 : 0 < P.dist Q / 2 := by linarith
  have := Proc.dist_le (D := D) (R := G.out (P.dist Q / 2)) (S := G.Pro) (δ := P.dist Q / 2)
    hpos2.le (fun I hI => G.nonempty _ hpos2 I _ hI hpos2) G.pro_in
    (G.separation _ hpos2 _ le_rfl) (G.disjointness _ hpos2 _ le_rfl) hP hQ
  linarith

/-- At every grade and tolerance `δ ≥ η` some run returns a Yes. -/
theorem exists_yes {η δ : F} (hη : 0 < η) (hδ : η ≤ δ) :
    ∃ I : Ivl F, I.In D ∧ ∃ J, Out.yes J ∈ G.out η I δ := by
  obtain ⟨P, hP⟩ := G.exists_pro
  have hPD := G.pro_in P hP
  have hle := P.le
  have hδ' : 0 < δ := hη.trans_le hδ
  rcases G.separation η hη δ hδ P hP P.lo hPD.1 (by ivl) with h | h
  · have hI : (Ivl.of P.lo P.lo).In D := by ivl
    obtain ⟨o, ho⟩ := G.nonempty η hη _ δ hI hδ'
    obtain ⟨J, rfl⟩ := (h o ho).exists
    exact ⟨_, hI, J, ho⟩
  · have hI : (Ivl.of P.lo P.hi).In D := by ivl
    obtain ⟨o, ho⟩ := G.nonempty η hη _ δ hI hδ'
    obtain ⟨J, rfl⟩ := (h o ho).exists
    exact ⟨_, hI, J, ho⟩

/-- The procedure `R(·, ·; η)` at a fixed grade, as an oracle-type. -/
def grade (η : F) (hη : 0 < η) : OracleType D where
  out := G.out η
  nonempty := G.nonempty η hη
  pro_in J hJ := G.pro_in J (G.pro_grade_subset hη hJ)
  range I δ hI hδ := (G.range η hη I δ hI hδ).mono (G.pro_grade_subset hη)

theorem grade_pro_subset {η : F} (hη : 0 < η) : (G.grade η hη).Pro ⊆ G.Pro :=
  G.pro_grade_subset hη

/-- Theorem 8.1(b).  For each `η`, `R(·, ·; η)` is an `η`-coarse oracle. -/
theorem grade_coarse {η : F} (hη : 0 < η) : (G.grade η hη).Coarse η where
  pos := hη
  existence := by
    obtain ⟨I, hI, J, hJ⟩ := G.exists_yes hη le_rfl
    exact ⟨I, η, hI, hη, _, hJ, trivial⟩
  separation δ hδ P hP := G.separation η hη δ hδ P (G.grade_pro_subset hη hP)
  disjointness δ hδ J hJ := G.disjointness η hη δ hδ J (G.grade_pro_subset hη hJ)

/-- Theorem 8.1(b).  It is coherent. -/
theorem grade_coherent {η : F} (hη : 0 < η) : (G.grade η hη).Coherent :=
  fun P hP Q hQ => G.pmeet P (G.grade_pro_subset hη hP) Q (G.grade_pro_subset hη hQ)

/-- The diagonal `R^∞(I, δ) = R(I, δ; δ)`. -/
def diag : OracleType D where
  out I δ := G.out δ I δ
  nonempty I δ hI hδ := G.nonempty δ hδ I δ hI hδ
  pro_in := by
    rintro J ⟨I, δ, hI, hδ, h⟩
    exact G.pro_in J ⟨δ, hδ, I, δ, hI, hδ, h⟩
  range I δ hI hδ := (G.range δ hδ I δ hI hδ).mono (by
    rintro J ⟨I', δ', hI', hδ', h⟩
    exact ⟨δ', hδ', I', δ', hI', hδ', h⟩)

theorem diag_pro_subset : G.diag.Pro ⊆ G.Pro := by
  rintro J ⟨I', δ', hI', hδ', h⟩
  exact ⟨δ', hδ', I', δ', hI', hδ', h⟩

/-- Theorem 8.1(c).  The diagonal is a proto-oracle. -/
theorem diag_isProto : G.diag.IsProto where
  existence := by
    obtain ⟨I, hI, J, hJ⟩ := G.exists_yes one_pos le_rfl
    exact ⟨I, 1, hI, one_pos, _, hJ, trivial⟩
  separation δ hδ P hP := G.separation δ hδ δ le_rfl P (G.diag_pro_subset hP)
  disjointness δ hδ J hJ := G.disjointness δ hδ δ le_rfl J (G.diag_pro_subset hJ)

variable [IsBase D] [Archimedean F]

/-- Theorem 8.1(c).  The set of prophecies of all grades is a fine family. -/
theorem fine : Fine G.Pro :=
  ⟨G.pmeet, fun ε hε => by
    obtain ⟨P, hP, hlen⟩ := G.diag_isProto.exists_short hε
    exact ⟨P, G.diag_pro_subset hP, hlen⟩⟩

/-- The relation generated by the prophecies of all grades. -/
noncomputable def rel : Relation F := gen G.Pro G.fine.bracketing

/-- Theorem 8.1(c).  The relation of the diagonal is the one generated by all the
prophecies. -/
theorem diag_rel : G.diag.rel G.diag_isProto = G.rel :=
  (OracleType.rel_unique _ fun P hP => mem_gen _ (G.diag_pro_subset hP)).symm

/-- Theorem 8.1(d).  For every `η`, `x` lies in the common set of grade `η`. -/
theorem rel_mem_common {η : F} (hη : 0 < η) : G.rel ∈ (G.grade η hη).Common :=
  fun P hP => mem_gen _ (G.grade_pro_subset hη hP)

/-- Theorem 8.1(d).  The intersection of the compatibility sets of all grades is `{x}`. -/
theorem iInter_comp :
    {y : Relation F | ∀ η, ∀ hη : 0 < η, y ∈ (G.grade η hη).Comp η} = {G.rel} := by
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · intro hy
    have key : ∀ η > 0, y - G.rel ≤ ofPoint (5 * η) ∧ G.rel - y ≤ ofPoint (5 * η) := by
      intro η hη
      obtain ⟨α, β, -, hset, -, hlen⟩ := (G.grade_coarse hη).comp
      have h1 : y ∈ Set.Icc α β := hset ▸ hy η hη
      have h2 : G.rel ∈ Set.Icc α β :=
        hset ▸ OracleType.common_subset_comp hη (G.rel_mem_common hη)
      exact ⟨(sub_le_sub h1.2 h2.1).trans hlen, (sub_le_sub h2.2 h1.1).trans hlen⟩
    have h1 : y - G.rel ≤ ofPoint 0 := le_ofPoint_of_forall fun ε hε => by
      have := (key (ε / 5) (by linarith)).1
      rwa [show 5 * (ε / 5) = 0 + ε by ring] at this
    have h2 : G.rel - y ≤ ofPoint 0 := le_ofPoint_of_forall fun ε hε => by
      have := (key (ε / 5) (by linarith)).2
      rwa [show 5 * (ε / 5) = 0 + ε by ring] at this
    rw [← Relation.zero_def] at h1 h2
    exact le_antisymm (sub_nonpos.1 h1) (sub_nonpos.1 h2)
  · rintro rfl η hη
    exact OracleType.common_subset_comp hη (G.rel_mem_common hη)

end GradedOracle

/-- After Theorem 8.1.  Every proto-oracle is the diagonal of a graded oracle, namely itself
with the grade ignored. -/
def GradedOracle.ofProto {D : Set F} (R : OracleType D) (h : R.IsProto) : GradedOracle D where
  out _ := R.out
  nonempty η _ := R.nonempty
  pro_in := by rintro J ⟨η, -, hJ⟩; exact R.pro_in J hJ
  range η hη I δ hI hδ := by
    have e : GPro D (fun _ : F => R.out) = R.Pro := by
      ext J; exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨1, one_pos, h⟩⟩
    rw [e]; exact R.range I δ hI hδ
  existence := by
    obtain ⟨I, δ, hI, hδ, o, ho, hy⟩ := h.existence
    exact ⟨1, one_pos, I, δ, hI, hδ, o, ho, hy⟩
  separation η hη δ hδ := by
    have e : GPro D (fun _ : F => R.out) = R.Pro := by
      ext J; exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨1, one_pos, h⟩⟩
    rw [e]; exact h.separation δ (hη.trans_le hδ)
  disjointness η hη δ hδ := by
    have e : GPro D (fun _ : F => R.out) = R.Pro := by
      ext J; exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨1, one_pos, h⟩⟩
    rw [e]; exact h.disjointness δ (hη.trans_le hδ)

theorem GradedOracle.ofProto_diag {D : Set F} (R : OracleType D) (h : R.IsProto) :
    (GradedOracle.ofProto R h).diag.out = R.out := rfl

/-! ## Section 9: a computation with a budget -/

/-- A computation with a budget, in abstract form: for each grade `η` an interval `J η` shorter
than `η`, all of them pairwise intersecting (for instance because all contain the number being
computed).  At grade `η` the procedure is the single-interval oracle of `J η`. -/
def budgetGraded {D : Set F} (J : F → Ivl F) (hD : ∀ η > 0, (J η).In D)
    (hlen : ∀ η > 0, (J η).len < η) (hmeet : ∀ η > 0, ∀ η' > 0, (J η).Meets (J η')) :
    GradedOracle D :=
  have hpro : ∀ P, P ∈ GPro D (fun η => familyProc {J η}) ↔ ∃ η > 0, P = J η := by
    intro P
    constructor
    · rintro ⟨η, hη, I, δ, hI, hδ, h | h⟩
      · exact ⟨η, hη, (yes_mem_familyProc.1 h).1⟩
      · exact ⟨η, hη, (no_mem_familyProc.1 h).1⟩
    · rintro ⟨η, hη, rfl⟩
      have := (J η).le
      exact ⟨η, hη, J η, 1, hD η hη, one_pos,
        Or.inl (yes_mem_familyProc.2 ⟨rfl, by ivl, by ivl⟩)⟩
  { out := fun η => familyProc {J η}
    nonempty := fun η hη I δ hI hδ => by
      by_cases h : (J η).Meets I
      · by_cases h' : (J η).InHalo I δ
        · exact ⟨_, J η, rfl, Or.inl ⟨h, h', rfl⟩⟩
        · exact ⟨_, J η, rfl, Or.inr (Or.inr ⟨h, h', rfl⟩)⟩
      · exact ⟨_, J η, rfl, Or.inr (Or.inl ⟨h, rfl⟩)⟩
    pro_in := fun P hP => by
      obtain ⟨η, hη, rfl⟩ := (hpro P).1 hP
      exact hD η hη
    range := fun η hη I δ hI hδ =>
      ⟨fun P hP => (yes_mem_familyProc.1 hP).2, fun P hP => (no_mem_familyProc.1 hP).2,
        fun hb => by simp [familyProc] at hb⟩
    existence := by
      have := (J 1).le
      exact ⟨1, one_pos, J 1, 1, hD 1 one_pos, one_pos, _,
        yes_mem_familyProc.2 ⟨rfl, by ivl, by ivl⟩, trivial⟩
    separation := fun η hη δ hδ P hP m hm hmP => by
      obtain ⟨η', hη', rfl⟩ := (hpro P).1 hP
      have hm' := hmeet η hη η' hη'
      have hl := hlen η hη
      have hle := (J η).le
      by_cases hside : (J η).Meets (Ivl.of (J η').lo m)
      · left
        rintro o ⟨K, rfl, ⟨-, -, rfl⟩ | ⟨h', -⟩ | ⟨-, h', -⟩⟩
        · trivial
        · exact absurd hside h'
        · exact absurd (Ivl.inHalo_of_meets hside (hl.trans_le hδ)) h'
      · right
        have hside' : (J η).Meets (Ivl.of m (J η').hi) := by ivl
        rintro o ⟨K, rfl, ⟨-, -, rfl⟩ | ⟨h', -⟩ | ⟨-, h', -⟩⟩
        · trivial
        · exact absurd hside' h'
        · exact absurd (Ivl.inHalo_of_meets hside' (hl.trans_le hδ)) h'
    disjointness := fun η hη δ hδ P hP I hI hd => by
      obtain ⟨η', hη', rfl⟩ := (hpro P).1 hP
      have hm' := hmeet η hη η' hη'
      have hl := hlen η hη
      rw [Ivl.lt_dist_iff (by linarith)] at hd
      have hn : ¬ (J η).Meets I := by ivl
      rintro o ⟨K, rfl, ⟨h', -, -⟩ | ⟨-, rfl⟩ | ⟨h', -, -⟩⟩
      · exact absurd h' hn
      · trivial
      · exact absurd h' hn }

/-- Section 9.  The relation of the budget oracle has every `J η` as an interval. -/
theorem budgetGraded_rel [Archimedean F] {D : Set F} [IsBase D] (J : F → Ivl F)
    (hD : ∀ η > 0, (J η).In D) (hlen : ∀ η > 0, (J η).len < η)
    (hmeet : ∀ η > 0, ∀ η' > 0, (J η).Meets (J η')) {η : F} (hη : 0 < η) :
    (budgetGraded J hD hlen hmeet).rel.rel (J η).lo (J η).hi := by
  refine mem_gen _ ⟨η, hη, J η, 1, hD η hη, one_pos, Or.inl (yes_mem_familyProc.2 ⟨rfl, ?_, ?_⟩)⟩ <;>
    · have := (J η).le; ivl

/-! ## Section 9: measurement -/

/-- The reading intervals of a device with accuracy `e`: the inclusive `e`-halos of the
readings. -/
def readings (Rd : Set F) (e : F) : Set (Ivl F) := {J | ∃ r ∈ Rd, J = (Ivl.pt r).pad e}

/-- Section 9 (Measurement).  A device returns readings `r` with guaranteed accuracy `e`, so
that the measured `x` lies in the inclusive `e`-halo of every reading.  For every `η > 2e` the
measurement oracle is a certain, coherent `η`-coarse oracle, and `x` is in its common set. -/
theorem measurement [Archimedean F] {Rd : Set F} (hne : Rd.Nonempty) {e : F} (he : 0 ≤ e)
    {x : Relation F} (hx : ∀ r ∈ Rd, x.rel (r - e) (r + e)) {η : F} (hη : 2 * e < η) :
    ∃ hne' : (readings Rd e).Nonempty,
      (familyOracle (D := Set.univ) (readings Rd e) hne' fun J _ => J.in_univ).Coarse η ∧
      (familyOracle (D := Set.univ) (readings Rd e) hne' fun J _ => J.in_univ).Certain η ∧
      (familyOracle (D := Set.univ) (readings Rd e) hne' fun J _ => J.in_univ).Coherent ∧
      x ∈ (familyOracle (D := Set.univ) (readings Rd e) hne' fun J _ => J.in_univ).Common := by
  have hne' : (readings Rd e).Nonempty := by
    obtain ⟨r, hr⟩ := hne; exact ⟨_, r, hr, rfl⟩
  have hrel : ∀ J ∈ readings Rd e, x.rel J.lo J.hi := by
    rintro _ ⟨r, hr, rfl⟩
    simpa [Ivl.pad, Ivl.pt, max_eq_left he] using hx r hr
  have hmeet : PMeet (readings Rd e) := fun P hP Q hQ => rel_meets (hrel P hP) (hrel Q hQ)
  have hlen : ∀ J ∈ readings Rd e, J.len < η := by
    rintro _ ⟨r, hr, rfl⟩
    rw [Ivl.pad_len _ he]
    simp only [Ivl.len, Ivl.pt_lo, Ivl.pt_hi]
    linarith
  have hη' : 0 < η := by linarith
  refine ⟨hne', familyOracle_coarse _ _ hη' hmeet hlen, familyOracle_certain _ _ hη' hmeet hlen,
    familyOracle_coherent _ _ hmeet, ?_⟩
  rw [familyOracle_common]
  exact hrel

end Oracles
