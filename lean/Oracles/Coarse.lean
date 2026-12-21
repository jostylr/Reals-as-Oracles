import Oracles.Arith

/-!
# Coarse oracles and compatibility (Sections 5 and 6 of `oracles_short.tex`)
-/

namespace Oracles

open Classical DedekindRelations OrderedFieldBase
open DedekindRelations.Relation (ofPoint)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

namespace OracleType

variable {D : Set F} (R : OracleType D)

/-- An `η`-coarse oracle: Existence, `η`-Separation and `η`-Disjointness. -/
structure Coarse (η : F) : Prop where
  pos : 0 < η
  existence : R.Existence
  separation : ∀ δ ≥ η, Proc.SepAt D R.out R.Pro δ
  disjointness : ∀ δ ≥ η, Proc.DisjAt D R.out R.Pro δ

/-- Certain: `η`-Certainty and `η`-Consistency. -/
structure Certain (η : F) : Prop where
  certainty : ∀ δ ≥ η, Proc.CertAt D R.out δ
  consistency : ∀ δ ≥ η, Proc.ConsAt D R.out R.Pro δ

/-- Coherent: any two prophecies intersect. -/
def Coherent : Prop := PMeet R.Pro

variable {R}

/-! ## Levels (Proposition 5.1) -/

/-- Proposition 5.1(a). -/
theorem Coarse.mono {η η' : F} (h : R.Coarse η) (hη : η ≤ η') : R.Coarse η' :=
  ⟨h.pos.trans_le hη, h.existence, fun δ hδ => h.separation δ (hη.trans hδ),
    fun δ hδ => h.disjointness δ (hη.trans hδ)⟩

/-- Proposition 5.1(a), for certain oracles. -/
theorem Certain.mono {η η' : F} (h : R.Certain η) (hη : η ≤ η') : R.Certain η' :=
  ⟨fun δ hδ => h.certainty δ (hη.trans hδ), fun δ hδ => h.consistency δ (hη.trans hδ)⟩

/-- Proposition 5.1(b).  A proto-oracle is an oracle-type that is `η`-coarse for every `η`. -/
theorem isProto_iff_coarse : R.IsProto ↔ ∀ η > 0, R.Coarse η := by
  constructor
  · intro h η hη
    exact ⟨hη, h.existence, fun δ hδ => h.separation δ (hη.trans_le hδ),
      fun δ hδ => h.disjointness δ (hη.trans_le hδ)⟩
  · intro h
    exact ⟨(h 1 one_pos).existence, fun δ hδ => (h δ hδ).separation δ le_rfl,
      fun δ hδ => (h δ hδ).disjointness δ le_rfl⟩

/-- Proposition 5.1(c).  A complete oracle is an oracle-type that is a certain `η`-coarse
oracle for every `η` and satisfies Closed. -/
theorem isComplete_iff_coarse :
    R.IsComplete ↔ (∀ η > 0, R.Coarse η ∧ R.Certain η) ∧ R.Closed := by
  constructor
  · intro h
    refine ⟨fun η hη => ⟨isProto_iff_coarse.1 h.toIsProto η hη,
      fun δ hδ => h.certainty δ (hη.trans_le hδ),
      fun δ hδ => h.consistency δ (hη.trans_le hδ)⟩, h.closed⟩
  · rintro ⟨h, hc⟩
    exact { toIsProto := isProto_iff_coarse.2 fun η hη => (h η hη).1
            certainty := fun δ hδ => (h δ hδ).2.certainty δ le_rfl
            consistency := fun δ hδ => (h δ hδ).2.consistency δ le_rfl
            closed := hc }

theorem IsProto.coherent (h : R.IsProto) : R.Coherent := h.pmeet

/-! ## Near intersection and coarse bisection -/

/-- Proposition 5.2 (Near Intersection).  Any two prophecies of an `η`-coarse oracle are at
distance at most `η`. -/
theorem Coarse.dist_le {η : F} (h : R.Coarse η) {P Q : Ivl F} (hP : P ∈ R.Pro)
    (hQ : Q ∈ R.Pro) : P.dist Q ≤ η :=
  Proc.dist_le h.pos.le (fun I hI => R.nonempty I η hI h.pos) R.pro_in (h.separation η le_rfl)
    (h.disjointness η le_rfl) hP hQ

/-- Proposition 5.3 (Coarse Bisection), as stated: running the Bisection Algorithm with
tolerance `η` and midpoints gives prophecies with `|P n| < |P 0| / 2ⁿ + 4η`. -/
theorem Coarse.bisection {η : F} (h : R.Coarse η) (P : ℕ → Ivl F) (n : ℕ) (hP0 : P 0 ∈ R.Pro)
    (hstep : ∀ i < n, ((P i).lo + (P i).hi) / 2 ∈ D ∧
      R.BisStep (((P i).lo + (P i).hi) / 2) η (P i) (P (i + 1))) :
    ∀ i ≤ n, P i ∈ R.Pro ∧ (P i).len < (P 0).len / 2 ^ i + 4 * η := by
  have hη := h.pos
  intro i
  induction i with
  | zero => intro _; exact ⟨hP0, by simp; linarith⟩
  | succ i ih =>
    intro hi
    obtain ⟨hPi, hlen⟩ := ih (by omega)
    obtain ⟨hmD, hs⟩ := hstep i (by omega)
    have hle := (P i).le
    obtain ⟨h1, -, h3⟩ := hs.spec hPi hmD (by ivl) hη
    refine ⟨h1, ?_⟩
    have e : (P 0).len / 2 ^ (i + 1) = (P 0).len / 2 ^ i / 2 := by
      rw [pow_succ]; field_simp
    have h4 : (P (i + 1)).len < (P i).len / 2 + 2 * η := by ivl
    rw [e]; linarith

/-- A coarse bisection step with a split point of `D` within `s` of the midpoint. -/
theorem Coarse.exists_shorter [IsBase D] {η : F} (h : R.Coarse η) {P : Ivl F} (hP : P ∈ R.Pro)
    {s : F} (hs : 0 < s) (hlen : 2 * s < P.len) :
    ∃ P' ∈ R.Pro, P'.len < P.len / 2 + s + 2 * η := by
  have hle := P.le
  obtain ⟨m, hmD, hm1, hm2⟩ := exists_base_between D
    (a := (P.lo + P.hi) / 2 - s) (b := (P.lo + P.hi) / 2 + s) (by linarith)
  have hmP : m ∈ P := by ivl
  obtain ⟨P', hstep⟩ := exists_bisStep hP hmD hmP h.pos (h.separation η le_rfl)
  obtain ⟨h1, -, h3⟩ := hstep.spec hP hmD hmP h.pos
  exact ⟨P', h1, by ivl⟩

/-- Proposition 5.3 (Coarse Bisection).  An `η`-coarse oracle has prophecies shorter than
`4η + ε` for every `ε > 0`.  This holds over any base `D`: the split point is taken in `D`
within `ε / 8` of the midpoint. -/
theorem Coarse.exists_short [IsBase D] [Archimedean F] {η : F} (h : R.Coarse η) {ε : F}
    (hε : 0 < ε) : ∃ P ∈ R.Pro, P.len < 4 * η + ε := by
  have hη := h.pos
  obtain ⟨P0, hP0⟩ := h.existence.exists_pro
  have key : ∀ n : ℕ, ∃ P ∈ R.Pro, P.len < 4 * η + ε / 2 ∨
      P.len - (4 * η + ε / 4) ≤ (1 / 2) ^ n * (P0.len - (4 * η + ε / 4)) := by
    intro n
    induction n with
    | zero => exact ⟨P0, hP0, Or.inr (by simp)⟩
    | succ n ih =>
      obtain ⟨P, hP, hcase⟩ := ih
      by_cases hsmall : P.len < 4 * η + ε / 2
      · exact ⟨P, hP, Or.inl hsmall⟩
      · have hcase' := hcase.resolve_left hsmall
        obtain ⟨P', hP', hlen'⟩ := h.exists_shorter hP (s := ε / 8) (by linarith) (by linarith)
        refine ⟨P', hP', Or.inr ?_⟩
        rw [pow_succ]
        linarith
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one
    (show (0 : F) < ε / 4 / (|P0.len - (4 * η + ε / 4)| + 1) by positivity)
    (show (1 / 2 : F) < 1 by norm_num)
  obtain ⟨P, hP, hcase⟩ := key n
  refine ⟨P, hP, ?_⟩
  rcases hcase with hc | hc
  · linarith
  · rw [lt_div_iff₀ (by positivity)] at hn
    have h0 : (0 : F) ≤ (1 / 2) ^ n := by positivity
    have h1 : (1 / 2 : F) ^ n * (P0.len - (4 * η + ε / 4)) ≤
        (1 / 2) ^ n * (|P0.len - (4 * η + ε / 4)| + 1) :=
      mul_le_mul_of_nonneg_left (by linarith [le_abs_self (P0.len - (4 * η + ε / 4))]) h0
    linarith

end OracleType

/-! ## The two-reading device -/

/-- The device that sometimes reads `0` and sometimes reads `c`: `(1, 0 ∣ 0)` if `0 ∈ I`, else
`(1, c ∣ c)` if `c ∈ I`, else `(0, 0 ∣ 0)`. -/
def twoReadingProc (c : F) : Proc F := fun I _ =>
  {o | ((0 : F) ∈ I ∧ o = Out.yes (Ivl.pt 0)) ∨ ((0 : F) ∉ I ∧ c ∈ I ∧ o = Out.yes (Ivl.pt c)) ∨
    ((0 : F) ∉ I ∧ c ∉ I ∧ o = Out.no (Ivl.pt 0))}

theorem twoReadingProc_pro {c : F} (hc : 0 < c) (J : Ivl F) :
    J ∈ Proc.Pro Set.univ (twoReadingProc c) ↔ J = Ivl.pt 0 ∨ J = Ivl.pt c := by
  constructor
  · rintro ⟨I, δ, hI, hδ, h | h⟩ <;>
      simp only [twoReadingProc, Set.mem_ofPred_eq, Out.yes.injEq, Out.no.injEq, reduceCtorEq,
        and_false, or_false, false_or] at h <;> tauto
  · rintro (rfl | rfl)
    · exact ⟨Ivl.pt 0, 1, Ivl.in_univ _, one_pos, Or.inl (Or.inl ⟨by ivl, rfl⟩)⟩
    · exact ⟨Ivl.pt c, 1, Ivl.in_univ _, one_pos, Or.inl (Or.inr (Or.inl ⟨by ivl, by ivl, rfl⟩))⟩

/-- The two-reading device as an oracle-type. -/
def twoReading {c : F} (hc : 0 < c) : OracleType (Set.univ : Set F) where
  out := twoReadingProc c
  nonempty I δ _ _ := by
    by_cases h0 : (0 : F) ∈ I
    · exact ⟨_, Or.inl ⟨h0, rfl⟩⟩
    · by_cases h1 : c ∈ I
      · exact ⟨_, Or.inr (Or.inl ⟨h0, h1, rfl⟩)⟩
      · exact ⟨_, Or.inr (Or.inr ⟨h0, h1, rfl⟩)⟩
  pro_in J _ := Ivl.in_univ J
  range I δ hI hδ := by
    refine ⟨fun J hJ => ?_, fun J hJ => ?_, fun hb => ?_⟩
    · simp only [twoReadingProc, Set.mem_ofPred_eq, Out.yes.injEq, reduceCtorEq, and_false,
        or_false] at hJ
      rcases hJ with ⟨h, rfl⟩ | ⟨-, h, rfl⟩ <;> ivl
    · simp only [twoReadingProc, Set.mem_ofPred_eq, Out.no.injEq, reduceCtorEq, and_false,
        false_or] at hJ
      obtain ⟨h, -, rfl⟩ := hJ
      ivl
    · simp [twoReadingProc] at hb

section TwoReading

variable {c η : F} (hc : 0 < c)

theorem twoReading_pro (J : Ivl F) : J ∈ (twoReading hc).Pro ↔ J = Ivl.pt 0 ∨ J = Ivl.pt c :=
  twoReadingProc_pro hc J

theorem twoReading_allYes {I : Ivl F} {δ : F} (h : (0 : F) ∈ I ∨ c ∈ I) :
    Proc.AllYes (twoReading hc).out I δ := by
  rintro o (⟨-, rfl⟩ | ⟨-, -, rfl⟩ | ⟨h0, h1, -⟩)
  · trivial
  · trivial
  · exact absurd h (by tauto)

/-- After Proposition 5.2.  The two-reading device is an `η`-coarse oracle for `c ≤ η`. -/
theorem twoReading_coarse (hη : c ≤ η) : (twoReading hc).Coarse η where
  pos := hc.trans_le hη
  existence := ⟨Ivl.pt 0, 1, Ivl.in_univ _, one_pos, _, Or.inl ⟨by ivl, rfl⟩, trivial⟩
  separation δ hδ P hP m _ hmP := by
    rcases (twoReading_pro hc P).1 hP with rfl | rfl
    · exact Or.inl (twoReading_allYes hc (Or.inl (by ivl)))
    · exact Or.inl (twoReading_allYes hc (Or.inr (by ivl)))
  disjointness δ hδ J hJ I _ hd := by
    rw [Ivl.lt_dist_iff (by linarith)] at hd
    have hle := I.le
    have h0 : (0 : F) ∉ I := by rcases (twoReading_pro hc J).1 hJ with rfl | rfl <;> ivl
    have h1 : c ∉ I := by rcases (twoReading_pro hc J).1 hJ with rfl | rfl <;> ivl
    rintro o (⟨h, -⟩ | ⟨-, h, -⟩ | ⟨-, -, rfl⟩)
    · exact absurd h h0
    · exact absurd h h1
    · trivial

/-- It is certain. -/
theorem twoReading_certain : (twoReading hc).Certain η where
  certainty δ hδ I _ := by simp [twoReading, twoReadingProc]
  consistency δ hδ I _ := by
    rintro ⟨P, hP, hPI⟩ ⟨o, ho, hn⟩
    refine Out.not_yes_no (twoReading_allYes hc ?_ o ho) hn
    rcases (twoReading_pro hc P).1 hP with rfl | rfl
    · exact Or.inl (by ivl)
    · exact Or.inr (by ivl)

/-- It has two disjoint prophecies, so it is not coherent. -/
theorem twoReading_not_coherent : ¬ (twoReading hc).Coherent := by
  intro h
  have := h _ ((twoReading_pro hc _).2 (Or.inl rfl)) _ ((twoReading_pro hc _).2 (Or.inr rfl))
  ivl

/-- It is not a proto-oracle. -/
theorem twoReading_not_isProto : ¬ (twoReading hc).IsProto :=
  fun h => twoReading_not_coherent hc h.coherent

/-- The violation named in the text: `R(c ∣ c, δ) = (1, c ∣ c)` for `δ < c` violates
Disjointness for the prophecy `0 ∣ 0`. -/
theorem twoReading_violation {δ : F} (hδ : 0 < δ) (hδc : δ < c) :
    Out.yes (Ivl.pt c) ∈ (twoReading hc).out (Ivl.pt c) δ ∧ δ < (Ivl.pt c).dist (Ivl.pt 0) ∧
      ¬ Proc.DisjAt Set.univ (twoReading hc).out (twoReading hc).Pro δ := by
  have h1 : Out.yes (Ivl.pt c) ∈ (twoReading hc).out (Ivl.pt c) δ :=
    Or.inr (Or.inl ⟨by ivl, by ivl, rfl⟩)
  have h2 : δ < (Ivl.pt c).dist (Ivl.pt 0) := by ivl
  exact ⟨h1, h2, fun hd =>
    hd _ ((twoReading_pro hc _).2 (Or.inl rfl)) _ (Ivl.in_univ _) h2 _ h1⟩

end TwoReading

/-! ## Compatibility (Section 6) -/

section Compat

variable [Archimedean F]

theorem ofPoint_sub (a b : F) : ofPoint a - ofPoint b = ofPoint (a - b) :=
  (map_sub (Relation.ofPointHom (F := F)) a b).symm

/-- If `z ≤ ofPoint (c + ε)` for every `ε > 0`, then `z ≤ ofPoint c`. -/
theorem le_ofPoint_of_forall {z : Relation F} {c : F} (h : ∀ ε > 0, z ≤ ofPoint (c + ε)) :
    z ≤ ofPoint c := by
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨q, hq1, hq2⟩ := Relation.exists_ofPoint_between hcon
  have := h (q - c) (by have := ofPoint_lt.1 hq1; linarith)
  rw [show c + (q - c) = q by ring] at this
  exact absurd hq2 (not_lt.2 this)

/-- If `ofPoint (c - ε) ≤ z` for every `ε > 0`, then `ofPoint c ≤ z`. -/
theorem ofPoint_le_of_forall {z : Relation F} {c : F} (h : ∀ ε > 0, ofPoint (c - ε) ≤ z) :
    ofPoint c ≤ z := by
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨q, hq1, hq2⟩ := Relation.exists_ofPoint_between hcon
  have := h (c - q) (by have := ofPoint_lt.1 hq2; linarith)
  rw [show c - (c - q) = q by ring] at this
  exact absurd hq1 (not_lt.2 this)

/-- The common core of Theorem 6.1: for a nonempty family of intervals whose `r`-paddings
pairwise intersect, the relations lying in every padded member form a nonempty interval
`α ∣ β` of relations, and `β - α ≤ |P| + 2r` for every member `P`. -/
theorem exists_Icc_of_family {S : Set (Ivl F)} (hne : S.Nonempty) {r : F}
    (hS : ∀ P ∈ S, ∀ Q ∈ S, P.lo - r ≤ Q.hi + r) :
    ∃ α β : Relation F, α ≤ β ∧
      {x : Relation F | ∀ P ∈ S, ofPoint (P.lo - r) ≤ x ∧ x ≤ ofPoint (P.hi + r)} = Set.Icc α β ∧
      ∀ P ∈ S, β - α ≤ ofPoint (P.len + 2 * r) := by
  obtain ⟨P0, hP0⟩ := hne
  set A : Set (Relation F) := (fun P : Ivl F => ofPoint (P.lo - r)) '' S with hA
  set B : Set (Relation F) := (fun P : Ivl F => ofPoint (P.hi + r)) '' S with hB
  have hAB : ∀ a ∈ A, ∀ b ∈ B, a ≤ b := by
    rintro _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩
    exact ofPoint_le.2 (hS P hP Q hQ)
  obtain ⟨α, hα⟩ := Relation.exists_isLUB_of_bddAbove (S := A) ⟨_, P0, hP0, rfl⟩
    ⟨ofPoint (P0.hi + r), fun a ha => hAB a ha _ ⟨P0, hP0, rfl⟩⟩
  obtain ⟨β, hβ'⟩ := Relation.exists_isLUB_of_bddAbove (S := lowerBounds B)
    ⟨ofPoint (P0.lo - r), fun b hb => hAB _ ⟨P0, hP0, rfl⟩ b hb⟩
    ⟨ofPoint (P0.hi + r), fun l hl => hl ⟨P0, hP0, rfl⟩⟩
  have hβ : IsGLB B β := isLUB_lowerBounds.1 hβ'
  refine ⟨α, β, hα.2 fun a ha => hβ.2 fun b hb => hAB a ha b hb, ?_, fun P hP => ?_⟩
  · ext x
    constructor
    · intro h
      exact ⟨hα.2 (by rintro _ ⟨P, hP, rfl⟩; exact (h P hP).1),
        hβ.2 (by rintro _ ⟨P, hP, rfl⟩; exact (h P hP).2)⟩
    · rintro ⟨h1, h2⟩ P hP
      exact ⟨(hα.1 ⟨P, hP, rfl⟩).trans h1, h2.trans (hβ.1 ⟨P, hP, rfl⟩)⟩
  · have h1 : β ≤ ofPoint (P.hi + r) := hβ.1 ⟨P, hP, rfl⟩
    have h2 : ofPoint (P.lo - r) ≤ α := hα.1 ⟨P, hP, rfl⟩
    calc β - α ≤ ofPoint (P.hi + r) - ofPoint (P.lo - r) := sub_le_sub h1 h2
      _ = ofPoint (P.len + 2 * r) := by rw [ofPoint_sub]; congr 1; simp only [Ivl.len]; ring

namespace OracleType

variable {D : Set F} (R : OracleType D)

/-- The compatibility set `𝒞_η(R)`: the relations `x` such that the inclusive `η/2`-halo of
every prophecy is an `x`-interval. -/
def Comp (η : F) : Set (Relation F) :=
  {x | ∀ P ∈ R.Pro, x.rel (P.pad (η / 2)).lo (P.pad (η / 2)).hi}

/-- The common set `𝒦(R)`: the relations for which every prophecy is an interval. -/
def Common : Set (Relation F) := {x | ∀ P ∈ R.Pro, x.rel P.lo P.hi}

variable {R}

/-- `x` is compatible exactly when it lies within `η / 2` of every prophecy. -/
theorem mem_comp_iff {η : F} (hη : 0 < η) {x : Relation F} :
    x ∈ R.Comp η ↔ ∀ P ∈ R.Pro, ofPoint (P.lo - η / 2) ≤ x ∧ x ≤ ofPoint (P.hi + η / 2) := by
  have e : max (η / 2) 0 = η / 2 := max_eq_left (by linarith)
  simp only [Comp, Set.mem_ofPred_eq]
  refine forall₂_congr fun P _ => ?_
  rw [Oracles.rel_iff, Ivl.pad_lo, Ivl.pad_hi, e]

theorem mem_common_iff {x : Relation F} :
    x ∈ R.Common ↔ ∀ P ∈ R.Pro, ofPoint (P.lo - 0) ≤ x ∧ x ≤ ofPoint (P.hi + 0) := by
  simp only [Common, Set.mem_ofPred_eq, Oracles.rel_iff, sub_zero, add_zero]

/-- The common set lies in every compatibility set. -/
theorem common_subset_comp {η : F} (hη : 0 < η) : R.Common ⊆ R.Comp η := by
  intro x hx P hP
  exact rel_mono (hx P hP) (by have : 0 < η / 2 := by linarith
                               ivl)

variable [IsBase D]

/-- Theorem 6.1(a), (b) (Compatibility).  For an `η`-coarse oracle, `𝒞_η(R)` is a nonempty
interval `α ∣ β` of relations, `β - α ≤ |P| + η` for every prophecy `P`, and
`β - α ≤ 5η`. -/
theorem Coarse.comp {η : F} (h : R.Coarse η) :
    ∃ α β : Relation F, α ≤ β ∧ R.Comp η = Set.Icc α β ∧
      (∀ P ∈ R.Pro, β - α ≤ ofPoint (P.len + η)) ∧ β - α ≤ ofPoint (5 * η) := by
  have hη := h.pos
  obtain ⟨α, β, hαβ, hset, hlen⟩ := exists_Icc_of_family (S := R.Pro) (r := η / 2)
    h.existence.exists_pro (fun P hP Q hQ => by
      have := h.dist_le hP hQ
      have := P.le; have := Q.le
      ivl)
  have hlen' : ∀ P ∈ R.Pro, β - α ≤ ofPoint (P.len + η) := by
    intro P hP
    have := hlen P hP
    rwa [show P.len + 2 * (η / 2) = P.len + η by ring] at this
  refine ⟨α, β, hαβ, ?_, hlen', le_ofPoint_of_forall fun ε hε => ?_⟩
  · rw [← hset]; ext x; exact mem_comp_iff hη
  · obtain ⟨P, hP, hPl⟩ := h.exists_short hε
    exact (hlen' P hP).trans (ofPoint_le.2 (by linarith))

/-- Theorem 6.1(c).  For a coherent `η`-coarse oracle, `𝒦(R)` is a nonempty interval of
relations contained in `𝒞_η(R)`, of length at most `|P|` for every prophecy `P`, and at most
`4η`. -/
theorem Coarse.common {η : F} (h : R.Coarse η) (hcoh : R.Coherent) :
    ∃ α β : Relation F, α ≤ β ∧ R.Common = Set.Icc α β ∧ R.Common ⊆ R.Comp η ∧
      (∀ P ∈ R.Pro, β - α ≤ ofPoint P.len) ∧ β - α ≤ ofPoint (4 * η) := by
  have hη := h.pos
  obtain ⟨α, β, hαβ, hset, hlen⟩ := exists_Icc_of_family (S := R.Pro) (r := 0)
    h.existence.exists_pro (fun P hP Q hQ => by
      have := hcoh P hP Q hQ
      ivl)
  have hlen' : ∀ P ∈ R.Pro, β - α ≤ ofPoint P.len := by
    intro P hP
    have := hlen P hP
    rwa [show P.len + 2 * 0 = P.len by ring] at this
  refine ⟨α, β, hαβ, ?_, common_subset_comp hη, hlen', le_ofPoint_of_forall fun ε hε => ?_⟩
  · rw [← hset]; ext x; exact mem_common_iff
  · obtain ⟨P, hP, hPl⟩ := h.exists_short hε
    exact (hlen' P hP).trans (ofPoint_le.2 (by linarith))

/-- Proposition 6.1 (Coherent coarse oracles).  The prophecies of a coherent `η`-coarse oracle
form a bracketing family exactly when `𝒦(R)` is a single relation. -/
theorem Coarse.bracketing_iff {η : F} (h : R.Coarse η) (hcoh : R.Coherent) :
    Bracketing R.Pro ↔ ∃ x, R.Common = {x} := by
  constructor
  · intro hb
    refine ⟨gen R.Pro hb, Set.eq_singleton_iff_unique_mem.2 ⟨fun P hP => mem_gen hb hP,
      fun y hy => gen_unique hb hy⟩⟩
  · rintro ⟨x, hx⟩
    refine ⟨h.existence.exists_pro, hcoh, fun c d hcd => ?_⟩
    by_contra hcon
    push Not at hcon
    have hc : ofPoint c ∈ R.Common := fun P hP => by
      rw [Relation.ofPoint_rel]; exact Ivl.mem_iff_bet.1 (hcon P hP).1
    have hd : ofPoint d ∈ R.Common := fun P hP => by
      rw [Relation.ofPoint_rel]; exact Ivl.mem_iff_bet.1 (hcon P hP).2
    rw [hx, Set.mem_singleton_iff] at hc hd
    exact hcd (Relation.ofPoint_injective (hc.trans hd.symm))

/-- Proposition 6.1.  In that case the single relation is the one generated by the
prophecies. -/
theorem Coarse.common_eq_gen (hb : Bracketing R.Pro) : R.Common = {gen R.Pro hb} :=
  Set.eq_singleton_iff_unique_mem.2 ⟨fun P hP => mem_gen hb hP, fun y hy => gen_unique hb hy⟩

/-- Proposition 6.1.  Otherwise the prophecies form a coarse family. -/
theorem Coarse.coarseFam_of_not_bracketing {η : F} (h : R.Coarse η) (hcoh : R.Coherent)
    (hb : ¬ Bracketing R.Pro) : CoarseFam R.Pro := by
  rw [← isCoarse_pairs]
  by_contra hc
  exact hb (isBracketing_pairs.1 ((isBracketing_iff_not_isCoarse
    (by obtain ⟨P, hP⟩ := h.existence.exists_pro; exact ⟨_, P, hP, rfl⟩)
    (pairwiseMeet_pairs.2 hcoh)).2 hc))

/-- Proposition 6.1, the first half of the proof: if `𝒦(R)` contains `α < β`, there are
rationals `c < d` lying in every prophecy. -/
theorem exists_common_points {α β : Relation F} (hα : α ∈ R.Common) (hβ : β ∈ R.Common)
    (hαβ : α < β) : ∃ c d : F, c < d ∧ ∀ P ∈ R.Pro, c ∈ P ∧ d ∈ P := by
  obtain ⟨c, hc1, hc2⟩ := Relation.exists_ofPoint_between hαβ
  obtain ⟨d, hd1, hd2⟩ := Relation.exists_ofPoint_between hc2
  refine ⟨c, d, ofPoint_lt.1 hd1, fun P hP => ?_⟩
  have h1 := (Oracles.rel_iff P).1 (hα P hP)
  have h2 := (Oracles.rel_iff P).1 (hβ P hP)
  exact ⟨⟨ofPoint_le.1 (h1.1.trans hc1.le), ofPoint_le.1 (hc2.le.trans h2.2)⟩,
    ⟨ofPoint_le.1 (h1.1.trans (hc1.trans hd1).le), ofPoint_le.1 (hd2.le.trans h2.2)⟩⟩

/-- Corollary 6.1.  For a proto-oracle, `𝒦(R) = {x_R}`. -/
theorem IsProto.common (h : R.IsProto) : R.Common = {R.rel h} :=
  Coarse.common_eq_gen _

/-- Corollary 6.1.  For a proto-oracle and every `η`, `𝒞_η(R)` is an interval of relations of
length at most `η` containing `x_R`. -/
theorem IsProto.comp (h : R.IsProto) {η : F} (hη : 0 < η) :
    ∃ α β : Relation F, R.Comp η = Set.Icc α β ∧ R.rel h ∈ R.Comp η ∧ β - α ≤ ofPoint η := by
  obtain ⟨α, β, -, hset, hlen, -⟩ := (isProto_iff_coarse.1 h η hη).comp
  refine ⟨α, β, hset, common_subset_comp hη (by rw [h.common]; rfl),
    le_ofPoint_of_forall fun ε hε => ?_⟩
  obtain ⟨P, hP, hPl⟩ := h.exists_short hε
  exact (hlen P hP).trans (ofPoint_le.2 (by linarith))

/-- Corollary 6.1.  The intersection of the sets `𝒞_η(R)` over all `η > 0` is `{x_R}`. -/
theorem IsProto.iInter_comp (h : R.IsProto) :
    {x : Relation F | ∀ η > 0, x ∈ R.Comp η} = {R.rel h} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · intro hx
    refine rel_unique h fun P hP => ?_
    rw [Oracles.rel_iff]
    constructor
    · refine ofPoint_le_of_forall fun ε hε => ?_
      have := ((mem_comp_iff (R := R) (η := 2 * ε) (by linarith)).1 (hx _ (by linarith)) P hP).1
      rwa [show 2 * ε / 2 = ε by ring] at this
    · refine le_ofPoint_of_forall fun ε hε => ?_
      have := ((mem_comp_iff (R := R) (η := 2 * ε) (by linarith)).1 (hx _ (by linarith)) P hP).2
      rwa [show 2 * ε / 2 = ε by ring] at this
  · rintro rfl η hη
    exact common_subset_comp hη (by rw [h.common]; rfl)

end OracleType

/-- After Theorem 6.1.  For the two-reading device, `𝒞_η(R)` is the interval from `c - η/2`
to `η/2`: the values within `η / 2` of both readings. -/
theorem twoReading_comp {c η : F} (hc : 0 < c) (hη : c ≤ η) :
    (twoReading hc).Comp η = Set.Icc (ofPoint (c - η / 2)) (ofPoint (η / 2)) := by
  have hη' : 0 < η := hc.trans_le hη
  ext x
  rw [OracleType.mem_comp_iff hη', Set.mem_Icc]
  constructor
  · intro h
    have h0 := h _ ((twoReading_pro hc _).2 (Or.inl rfl))
    have h1 := h _ ((twoReading_pro hc _).2 (Or.inr rfl))
    simp only [Ivl.pt_lo, Ivl.pt_hi, zero_add] at h0 h1
    exact ⟨h1.1, h0.2⟩
  · rintro ⟨h1, h2⟩ P hP
    rcases (twoReading_pro hc P).1 hP with rfl | rfl
    · simp only [Ivl.pt_lo, Ivl.pt_hi, zero_add]
      exact ⟨(ofPoint_le.2 (by linarith)).trans h1, h2⟩
    · simp only [Ivl.pt_lo, Ivl.pt_hi]
      exact ⟨h1, h2.trans (ofPoint_le.2 (by linarith))⟩

end Compat

end Oracles
