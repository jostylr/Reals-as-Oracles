import Oracles.Intervals

/-!
# Oracles and complete oracles (Section 3 of `oracles_short.tex`)

A procedure is a function from inputs to a *set* of possible outputs.  An oracle-type over a
base `D` is a procedure on intervals with ends in `D` and positive tolerances that always has an
output, whose prophecies have ends in `D`, and that has the Range property.  Taking `D` to be
the whole field gives the oracles of Section 3; a general `D` gives the `D`-oracles of
Section 10.

The properties are first stated for a bare procedure and a reference set `S` of prophecies, at a
single tolerance `δ`.  This lets the same lemmas serve proto-oracles (every `δ > 0`), coarse
oracles (every `δ ≥ η`) and graded oracles (where `S` is the set of prophecies of all grades).
-/

namespace Oracles

open Classical DedekindRelations OrderedFieldBase
open DedekindRelations.Relation (ofPoint)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- The core outputs of an oracle-type: `(1, J)`, `(0, J)`, `(0)` and `(-1)`. -/
inductive Out (F : Type*) [LE F] where
  | yes (J : Ivl F)
  | no (J : Ivl F)
  | bare
  | decline

namespace Out

/-- The first entry is `1`. -/
def IsYes : Out F → Prop
  | yes _ => True
  | _ => False

/-- The first entry is `0`. -/
def IsNo : Out F → Prop
  | no _ => True
  | bare => True
  | _ => False

theorem IsYes.exists {o : Out F} (h : o.IsYes) : ∃ J, o = yes J := by
  cases o <;> simp [IsYes] at h; exact ⟨_, rfl⟩

theorem IsNo.cases {o : Out F} (h : o.IsNo) : (∃ J, o = no J) ∨ o = bare := by
  cases o <;> simp [IsNo] at h
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr rfl

theorem not_yes_no {o : Out F} (h : o.IsYes) (h' : o.IsNo) : False := by
  cases o <;> simp [IsYes, IsNo] at h h'

theorem isYes_of {o : Out F} (h : ¬ o.IsNo) (h' : o ≠ decline) : o.IsYes := by
  cases o <;> simp [IsYes, IsNo] at h h' ⊢

@[simp] theorem isYes_yes (J : Ivl F) : (yes J).IsYes := trivial
@[simp] theorem isNo_no (J : Ivl F) : (no J).IsNo := trivial
@[simp] theorem isNo_bare : (bare : Out F).IsNo := trivial
@[simp] theorem not_isYes_no (J : Ivl F) : ¬ (no J).IsYes := fun h => h
@[simp] theorem not_isYes_bare : ¬ (bare : Out F).IsYes := fun h => h
@[simp] theorem not_isYes_decline : ¬ (decline : Out F).IsYes := fun h => h
@[simp] theorem not_isNo_yes (J : Ivl F) : ¬ (yes J).IsNo := fun h => h
@[simp] theorem not_isNo_decline : ¬ (decline : Out F).IsNo := fun h => h

end Out

/-- A procedure: for an interval and a tolerance, the set of possible outputs. -/
abbrev Proc (F : Type*) [LE F] := Ivl F → F → Set (Out F)

namespace Proc

variable (D : Set F) (R : Proc F) (S : Set (Ivl F))

/-- The prophecies: the intervals appearing in an output `(1, J)` or `(0, J)`, over all inputs
with ends in `D`, all positive tolerances, and all runs. -/
def Pro : Set (Ivl F) :=
  {J | ∃ I δ, I.In D ∧ 0 < δ ∧ (Out.yes J ∈ R I δ ∨ Out.no J ∈ R I δ)}

/-- `R(I, δ) ≡ 1`: every possible output has first entry `1`. -/
def AllYes (I : Ivl F) (δ : F) : Prop := ∀ o ∈ R I δ, o.IsYes

/-- `R(I, δ) ≡ 0`. -/
def AllNo (I : Ivl F) (δ : F) : Prop := ∀ o ∈ R I δ, o.IsNo

/-- `R(I, δ) = 0`: some possible output has first entry `0`. -/
def SomeNo (I : Ivl F) (δ : F) : Prop := ∃ o ∈ R I δ, o.IsNo

/-- The Range property at one input, with `S` the set of prophecies referred to by the
condition for the output `(0)`. -/
def RangeAt (I : Ivl F) (δ : F) : Prop :=
  (∀ J, Out.yes J ∈ R I δ → J.Meets I ∧ J.InHalo I δ) ∧
  (∀ J, Out.no J ∈ R I δ → ¬ J.Meets I) ∧
  (Out.bare ∈ R I δ → ∃ δ' > 0, ∀ P ∈ S, ¬ (P.Meets I ∧ P.InHalo I δ'))

/-- Separation at tolerance `δ`: a prophecy split at a point gets `≡ 1` on one side. -/
def SepAt (δ : F) : Prop :=
  ∀ P ∈ S, ∀ m ∈ D, m ∈ P → AllYes R (Ivl.of P.lo m) δ ∨ AllYes R (Ivl.of m P.hi) δ

/-- Disjointness at tolerance `δ`: an interval farther than `δ` from a prophecy gets `≡ 0`. -/
def DisjAt (δ : F) : Prop := ∀ J ∈ S, ∀ I : Ivl F, I.In D → δ < I.dist J → AllNo R I δ

/-- Certainty at tolerance `δ`. -/
def CertAt (δ : F) : Prop := ∀ I : Ivl F, I.In D → Out.decline ∉ R I δ

/-- Consistency at tolerance `δ`. -/
def ConsAt (δ : F) : Prop := ∀ I : Ivl F, I.In D → (∃ P ∈ S, P ⊆ I) → ¬ SomeNo R I δ

/-- `q` is a root: every halo of `q` contains a prophecy. -/
def IsRootOf (q : F) : Prop := ∀ δ > 0, ∃ P ∈ S, P.InHalo (Ivl.pt q) δ

/-- Closed. -/
def ClosedProp : Prop :=
  ∀ q ∈ D, IsRootOf S q → ∀ b ∈ D, ∀ δ > 0, ¬ SomeNo R (Ivl.of q b) δ

variable {D R S}

/-- The form of Separation in the text: whenever both halves are run, at least one of the two
runs returns a Yes. -/
theorem sepAt_iff_runs {δ : F} :
    SepAt D R S δ ↔ ∀ P ∈ S, ∀ m ∈ D, m ∈ P →
      ∀ o₁ ∈ R (Ivl.of P.lo m) δ, ∀ o₂ ∈ R (Ivl.of m P.hi) δ, o₁.IsYes ∨ o₂.IsYes := by
  constructor
  · intro h P hP m hm hmP o₁ h₁ o₂ h₂
    rcases h P hP m hm hmP with h | h
    · exact Or.inl (h o₁ h₁)
    · exact Or.inr (h o₂ h₂)
  · intro h P hP m hm hmP
    by_contra hcon
    simp only [AllYes, not_or, not_forall] at hcon
    obtain ⟨⟨o₁, h₁, n₁⟩, ⟨o₂, h₂, n₂⟩⟩ := hcon
    rcases h P hP m hm hmP o₁ h₁ o₂ h₂ with h | h
    · exact n₁ h
    · exact n₂ h

/-- The common core of Prophetic Intersection, Near Intersection and the graded version: two
prophecies cannot be farther apart than a tolerance at which Separation and Disjointness hold. -/
theorem dist_le {δ : F} (hδ : 0 ≤ δ) (hne : ∀ I : Ivl F, I.In D → (R I δ).Nonempty)
    (hS : ∀ J ∈ S, J.In D) (hsep : SepAt D R S δ) (hdis : DisjAt D R S δ) {P Q : Ivl F}
    (hP : P ∈ S) (hQ : Q ∈ S) : P.dist Q ≤ δ := by
  by_contra hcon
  rw [not_le, Ivl.lt_dist_iff hδ] at hcon
  have hQD := hS Q hQ
  have hle := Q.le
  have hI1 : (Ivl.of Q.lo Q.lo).In D := by ivl
  have hI2 : (Ivl.of Q.lo Q.hi).In D := by ivl
  have hd1 := hdis P hP _ hI1 (by rw [Ivl.lt_dist_iff hδ]; ivl)
  have hd2 := hdis P hP _ hI2 (by rw [Ivl.lt_dist_iff hδ]; ivl)
  obtain ⟨o1, ho1⟩ := hne _ hI1
  obtain ⟨o2, ho2⟩ := hne _ hI2
  rcases hsep Q hQ Q.lo hQD.1 (by ivl) with h | h
  · exact Out.not_yes_no (h o1 ho1) (hd1 o1 ho1)
  · exact Out.not_yes_no (h o2 ho2) (hd2 o2 ho2)

/-- One bisection step at a tolerance where Separation holds: splitting a prophecy `P` at `m`
and running both sides produces a Yes with an interval `J` near one side. -/
theorem step {δ : F} (hne : ∀ I : Ivl F, I.In D → (R I δ).Nonempty)
    (hrange : ∀ I : Ivl F, I.In D → RangeAt R S I δ) (hsep : SepAt D R S δ) {P : Ivl F}
    (hP : P ∈ S) (hPD : P.In D) {m : F} (hmD : m ∈ D) (hm : m ∈ P) :
    ∃ J, (Out.yes J ∈ R (Ivl.of P.lo m) δ ∧ (Ivl.of P.lo m).In D ∨
        Out.yes J ∈ R (Ivl.of m P.hi) δ ∧ (Ivl.of m P.hi).In D) ∧
      J.len < max (m - P.lo) (P.hi - m) + 2 * δ ∧ J.Meets P := by
  have hI1 : (Ivl.of P.lo m).In D := by ivl
  have hI2 : (Ivl.of m P.hi).In D := by ivl
  rcases hsep P hP m hmD hm with h | h
  · obtain ⟨o, ho⟩ := hne _ hI1
    obtain ⟨J, rfl⟩ := (h o ho).exists
    obtain ⟨h1, h2⟩ := (hrange _ hI1).1 J ho
    exact ⟨J, Or.inl ⟨ho, hI1⟩, by ivl, by ivl⟩
  · obtain ⟨o, ho⟩ := hne _ hI2
    obtain ⟨J, rfl⟩ := (h o ho).exists
    obtain ⟨h1, h2⟩ := (hrange _ hI2).1 J ho
    exact ⟨J, Or.inr ⟨ho, hI2⟩, by ivl, by ivl⟩

end Proc

/-- An oracle-type over the base `D`: a procedure that always has an output on inputs with ends
in `D` and positive tolerance, whose prophecies have ends in `D`, with the Range property. -/
structure OracleType (D : Set F) where
  /-- The possible outputs. -/
  out : Proc F
  nonempty : ∀ I δ, I.In D → 0 < δ → (out I δ).Nonempty
  pro_in : ∀ J ∈ Proc.Pro D out, J.In D
  range : ∀ I δ, I.In D → 0 < δ → Proc.RangeAt out (Proc.Pro D out) I δ

namespace OracleType

variable {D : Set F} (R : OracleType D)

/-- The set `𝒫(R)` of prophecies. -/
def Pro : Set (Ivl F) := Proc.Pro D R.out

/-- Existence. -/
def Existence : Prop := ∃ I δ, I.In D ∧ 0 < δ ∧ ∃ o ∈ R.out I δ, o.IsYes

/-- Separation. -/
def Separation : Prop := ∀ δ > 0, Proc.SepAt D R.out R.Pro δ

/-- Disjointness. -/
def Disjointness : Prop := ∀ δ > 0, Proc.DisjAt D R.out R.Pro δ

/-- Certainty. -/
def Certainty : Prop := ∀ δ > 0, Proc.CertAt D R.out δ

/-- Consistency. -/
def Consistency : Prop := ∀ δ > 0, Proc.ConsAt D R.out R.Pro δ

/-- `q` is a root of `R`. -/
def IsRoot (q : F) : Prop := Proc.IsRootOf R.Pro q

/-- Closed. -/
def Closed : Prop := Proc.ClosedProp D R.out R.Pro

/-- A proto-oracle. -/
structure IsProto : Prop where
  existence : R.Existence
  separation : R.Separation
  disjointness : R.Disjointness

/-- A complete oracle. -/
structure IsComplete : Prop extends R.IsProto where
  certainty : R.Certainty
  consistency : R.Consistency
  closed : R.Closed

/-- `I` is a Yes interval: `R(I) ≡ 1`. -/
def IsYesIvl (I : Ivl F) : Prop := ∀ δ > 0, Proc.AllYes R.out I δ

/-- `I` is a No interval: `R(I, δ) = 0` for some `δ`. -/
def IsNoIvl (I : Ivl F) : Prop := ∃ δ > 0, Proc.SomeNo R.out I δ

variable {R}

theorem mem_pro_of_yes {I J : Ivl F} {δ : F} (hI : I.In D) (hδ : 0 < δ)
    (h : Out.yes J ∈ R.out I δ) : J ∈ R.Pro := ⟨I, δ, hI, hδ, Or.inl h⟩

theorem mem_pro_of_no {I J : Ivl F} {δ : F} (hI : I.In D) (hδ : 0 < δ)
    (h : Out.no J ∈ R.out I δ) : J ∈ R.Pro := ⟨I, δ, hI, hδ, Or.inr h⟩

theorem Existence.exists_pro (h : R.Existence) : ∃ P, P ∈ R.Pro := by
  obtain ⟨I, δ, hI, hδ, o, ho, hy⟩ := h
  obtain ⟨J, rfl⟩ := hy.exists
  exact ⟨J, mem_pro_of_yes hI hδ ho⟩

/-- No interval is both a Yes interval and a No interval. -/
theorem not_yes_and_no {I : Ivl F} (h : R.IsYesIvl I) (h' : R.IsNoIvl I) : False := by
  obtain ⟨δ, hδ, o, ho, hn⟩ := h'
  exact Out.not_yes_no (h δ hδ o ho) hn

/-! ## The basic results -/

/-- Proposition 3.1 (Prophetic Intersection).  Any two prophecies of a proto-oracle
intersect. -/
theorem IsProto.pmeet (h : R.IsProto) : PMeet R.Pro := by
  intro P hP Q hQ
  by_contra hcon
  have hpos : 0 < P.dist Q :=
    lt_of_le_of_ne (Ivl.dist_nonneg P Q) (fun h0 => hcon (Ivl.dist_eq_zero_iff.1 h0.symm))
  have := Proc.dist_le (D := D) (R := R.out) (S := R.Pro) (δ := P.dist Q / 2) (by linarith)
    (fun I hI => R.nonempty I _ hI (by linarith)) R.pro_in (h.separation _ (by linarith))
    (h.disjointness _ (by linarith)) hP hQ
  linarith

/-- One step of the Bisection Algorithm: `P'` is returned with a Yes when one of the two halves
of `P`, split at `m`, is run with tolerance `δ`. -/
def BisStep (R : OracleType D) (m δ : F) (P P' : Ivl F) : Prop :=
  Out.yes P' ∈ R.out (Ivl.of P.lo m) δ ∨ Out.yes P' ∈ R.out (Ivl.of m P.hi) δ

/-- A bisection step is an algorithm: of the two runs, at least one returns a Yes. -/
theorem IsProto.bisStep_runs (h : R.IsProto) {P : Ivl F} (hP : P ∈ R.Pro) {m δ : F}
    (hm : m ∈ D) (hmP : m ∈ P) (hδ : 0 < δ) :
    ∀ o₁ ∈ R.out (Ivl.of P.lo m) δ, ∀ o₂ ∈ R.out (Ivl.of m P.hi) δ, o₁.IsYes ∨ o₂.IsYes :=
  Proc.sepAt_iff_runs.1 (h.separation δ hδ) P hP m hm hmP

/-- A bisection step can always be taken. -/
theorem exists_bisStep {P : Ivl F} (hP : P ∈ R.Pro) {m δ : F} (hm : m ∈ D) (hmP : m ∈ P)
    (hδ : 0 < δ) (hsep : Proc.SepAt D R.out R.Pro δ) : ∃ P', R.BisStep m δ P P' := by
  obtain ⟨J, hJ, -⟩ := Proc.step (fun I hI => R.nonempty I δ hI hδ)
    (fun I hI => R.range I δ hI hδ) hsep hP (R.pro_in P hP) hm hmP
  exact ⟨J, hJ.imp And.left And.left⟩

/-- The result of a bisection step is a prophecy, it meets `P`, and its length is bounded by the
longer side plus twice the tolerance. -/
theorem BisStep.spec {P P' : Ivl F} {m δ : F} (hs : R.BisStep m δ P P') (hP : P ∈ R.Pro)
    (hm : m ∈ D) (hmP : m ∈ P) (hδ : 0 < δ) :
    P' ∈ R.Pro ∧ P'.Meets P ∧ P'.len < max (m - P.lo) (P.hi - m) + 2 * δ := by
  have hPD := R.pro_in P hP
  have hI1 : (Ivl.of P.lo m).In D := by ivl
  have hI2 : (Ivl.of m P.hi).In D := by ivl
  rcases hs with hs | hs
  · obtain ⟨h1, h2⟩ := (R.range _ δ hI1 hδ).1 P' hs
    exact ⟨mem_pro_of_yes hI1 hδ hs, by ivl, by ivl⟩
  · obtain ⟨h1, h2⟩ := (R.range _ δ hI2 hδ).1 P' hs
    exact ⟨mem_pro_of_yes hI2 hδ hs, by ivl, by ivl⟩

/-- A proto-oracle shortens any prophecy of positive length by the factor `5/6`, splitting at a
point of `D` in the middle third (Section 10; over the whole field the midpoint gives `2/3`). -/
theorem IsProto.exists_shorter [IsBase D] (h : R.IsProto) {P : Ivl F} (hP : P ∈ R.Pro)
    (hpos : 0 < P.len) : ∃ P' ∈ R.Pro, P'.len < 5 / 6 * P.len ∧ P'.Meets P := by
  obtain ⟨m, hmD, hm1, hm2⟩ := exists_base_between D
    (a := P.lo + P.len / 3) (b := P.hi - P.len / 3) (by ivl)
  have hmP : m ∈ P := by ivl
  have hδ : 0 < P.len / 12 := by linarith
  obtain ⟨P', hs⟩ := exists_bisStep hP hmD hmP hδ (h.separation _ hδ)
  obtain ⟨h1, h2, h3⟩ := hs.spec hP hmD hmP hδ
  exact ⟨P', h1, by ivl, h2⟩

/-- Proposition 3.2 (Bisection Algorithm), existence part.  A proto-oracle has prophecies
shorter than any `ε > 0`. -/
theorem IsProto.exists_short [IsBase D] [Archimedean F] (h : R.IsProto) {ε : F} (hε : 0 < ε) :
    ∃ P ∈ R.Pro, P.len < ε := by
  obtain ⟨P0, hP0⟩ := h.existence.exists_pro
  have key : ∀ n : ℕ, ∃ P ∈ R.Pro, P.len ≤ (5 / 6) ^ n * P0.len := by
    intro n
    induction n with
    | zero => exact ⟨P0, hP0, by simp⟩
    | succ n ih =>
      obtain ⟨P, hP, hlen⟩ := ih
      rcases (Ivl.len_nonneg P).eq_or_lt with h0 | hpos
      · refine ⟨P, hP, ?_⟩
        rw [← h0]
        have := Ivl.len_nonneg P0
        positivity
      · obtain ⟨P', hP', hlen', -⟩ := h.exists_shorter hP hpos
        refine ⟨P', hP', ?_⟩
        rw [pow_succ]
        nlinarith
  have hl0 := Ivl.len_nonneg P0
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show (0 : F) < ε / (P0.len + 1) by positivity)
    (show (5 / 6 : F) < 1 by norm_num)
  obtain ⟨P, hP, hlen⟩ := key n
  refine ⟨P, hP, hlen.trans_lt ?_⟩
  rw [lt_div_iff₀ (by linarith)] at hn
  have : (0 : F) ≤ (5 / 6) ^ n := by positivity
  nlinarith

/-- Corollary 3.1.  The prophecies of a proto-oracle form a fine family. -/
theorem IsProto.fine [IsBase D] [Archimedean F] (h : R.IsProto) : Fine R.Pro :=
  ⟨h.pmeet, fun _ hε => h.exists_short hε⟩

variable [IsBase D] [Archimedean F]

/-- The relation `x_R` of a proto-oracle: the relation generated by its prophecies. -/
noncomputable def rel (R : OracleType D) (h : R.IsProto) : Relation F :=
  gen R.Pro h.fine.bracketing

/-- Corollary 3.1.  The intervals of `x_R` are the intervals meeting every prophecy. -/
theorem rel_iff (h : R.IsProto) {I : Ivl F} :
    (R.rel h).rel I.lo I.hi ↔ ∀ P ∈ R.Pro, I.Meets P := gen_rel _

/-- Corollary 3.1.  Every prophecy is an `x_R`-interval. -/
theorem pro_rel (h : R.IsProto) {P : Ivl F} (hP : P ∈ R.Pro) : (R.rel h).rel P.lo P.hi :=
  mem_gen _ hP

/-- `x_R` is the only relation that has every prophecy as an interval. -/
theorem rel_unique (h : R.IsProto) {y : Relation F} (hy : ∀ P ∈ R.Pro, y.rel P.lo P.hi) :
    y = R.rel h := gen_unique _ hy

/-- Lemma 3.1, first part.  An interval with a No answer is not an `x_R`-interval. -/
theorem not_rel_of_someNo (h : R.IsProto) {I : Ivl F} (hI : I.In D) {δ : F} (hδ : 0 < δ)
    (hno : Proc.SomeNo R.out I δ) : ¬ (R.rel h).rel I.lo I.hi := by
  obtain ⟨o, ho, hn⟩ := hno
  rw [rel_iff]
  push Not
  rcases hn.cases with ⟨J, rfl⟩ | rfl
  · exact ⟨J, mem_pro_of_no hI hδ ho, fun hm => (R.range I δ hI hδ).2.1 J ho (by ivl)⟩
  · obtain ⟨δ', hδ', hr⟩ := (R.range I δ hI hδ).2.2 ho
    obtain ⟨P, hP, hlen⟩ := h.exists_short hδ'
    exact ⟨P, hP, fun hm => hr P hP ⟨by ivl, Ivl.inHalo_of_meets (by ivl) hlen⟩⟩

/-- Lemma 3.1, second part.  An interval containing a prophecy is an `x_R`-interval. -/
theorem rel_of_pro_subset (h : R.IsProto) {I P : Ivl F} (hP : P ∈ R.Pro) (hPI : P ⊆ I) :
    (R.rel h).rel I.lo I.hi := rel_mono (pro_rel h hP) hPI

/-- The root of `x_R` is a root of `R`. -/
theorem isRoot_of_rel_isRoot (h : R.IsProto) {q : F} (hq : (R.rel h).IsRoot q) : R.IsRoot q := by
  intro δ hδ
  obtain ⟨P, hP, hlen⟩ := h.exists_short hδ
  have := root_mem hq (pro_rel h hP)
  exact ⟨P, hP, by ivl⟩

/-- A root of `R` is the root of `x_R`. -/
theorem rel_isRoot_of_isRoot (h : R.IsProto) {q : F} (hq : R.IsRoot q) : (R.rel h).IsRoot q := by
  have hmem : ∀ P ∈ R.Pro, q ∈ P := by
    intro P hP
    by_contra hqP
    have hd : 0 < (Ivl.pt q).dist P := by have := P.le; ivl
    obtain ⟨P', hP', hh⟩ := hq _ hd
    have := h.pmeet P hP P' hP'
    have := P'.le
    ivl
  show (R.rel h).rel (Ivl.pt q).lo (Ivl.pt q).hi
  rw [rel_iff]
  intro P hP
  have := hmem P hP
  ivl

/-- Theorem 3.1, roots.  The roots of a proto-oracle are exactly the root of its relation. -/
theorem isRoot_iff (h : R.IsProto) {q : F} : R.IsRoot q ↔ (R.rel h).IsRoot q :=
  ⟨rel_isRoot_of_isRoot h, isRoot_of_rel_isRoot h⟩

theorem Ivl.of_lo_hi (I : Ivl F) : Ivl.of I.lo I.hi = I := by
  have := I.le
  ext <;> simp [Ivl.of, this]

theorem Ivl.of_hi_lo (I : Ivl F) : Ivl.of I.hi I.lo = I := by
  have := I.le
  ext <;> simp [Ivl.of, this]

/-- Theorem 3.1.  For a complete oracle, an interval that is not an `x_R`-interval is a No
interval. -/
theorem IsProto.isNoIvl_of_not_rel (h : R.IsProto) {I : Ivl F} (hI : I.In D)
    (hrel : ¬ (R.rel h).rel I.lo I.hi) : R.IsNoIvl I := by
  rw [rel_iff] at hrel
  push Not at hrel
  obtain ⟨P, hP, hPI⟩ := hrel
  have hd : 0 < I.dist P :=
    lt_of_le_of_ne (Ivl.dist_nonneg I P) (fun h0 => hPI (Ivl.dist_eq_zero_iff.1 h0.symm))
  obtain ⟨o, ho⟩ := R.nonempty I (I.dist P / 2) hI (by linarith)
  exact ⟨_, by linarith, o, ho, h.disjointness _ (by linarith) P hP I hI (by linarith) o ho⟩

/-- Theorem 3.1.  For a complete oracle, every `x_R`-interval is a Yes interval. -/
theorem IsComplete.isYesIvl_of_rel (h : R.IsComplete) {I : Ivl F} (hI : I.In D)
    (hrel : (R.rel h.toIsProto).rel I.lo I.hi) : R.IsYesIvl I := by
  have hp := h.toIsProto
  intro δ hδ o ho
  refine Out.isYes_of (fun hn => ?_) (fun hd => h.certainty δ hδ I hI (hd ▸ ho))
  have hno : Proc.SomeNo R.out I δ := ⟨o, ho, hn⟩
  by_cases hin : ∃ P ∈ R.Pro, P ⊆ I
  · exact h.consistency δ hδ I hI hin hno
  · -- no prophecy inside `I`: an end of `I` is the root
    have hroot : (R.rel hp).IsRoot I.lo ∨ (R.rel hp).IsRoot I.hi := by
      by_contra hcon
      rw [not_or] at hcon
      obtain ⟨K, -, hK, hKI, -⟩ := exists_rel_strictIn (Set.univ) hrel hcon.1 hcon.2
      obtain ⟨P, hP, hlen⟩ := hp.exists_short
        (ε := min (K.lo - I.lo) (I.hi - K.hi)) (by ivl)
      have := rel_meets (pro_rel hp hP) hK
      exact hin ⟨P, hP, by ivl⟩
    rcases hroot with hr | hr
    · have := h.closed I.lo hI.1 (isRoot_of_rel_isRoot hp hr) I.hi hI.2 δ hδ
      rw [Ivl.of_lo_hi] at this
      exact this hno
    · have := h.closed I.hi hI.2 (isRoot_of_rel_isRoot hp hr) I.lo hI.1 δ hδ
      rw [Ivl.of_hi_lo] at this
      exact this hno

/-- Theorem 3.1.  The Yes intervals of a complete oracle are exactly the `x_R`-intervals. -/
theorem IsComplete.isYesIvl_iff (h : R.IsComplete) {I : Ivl F} (hI : I.In D) :
    R.IsYesIvl I ↔ (R.rel h.toIsProto).rel I.lo I.hi :=
  ⟨fun hy => by
    by_contra hrel
    exact not_yes_and_no hy (h.toIsProto.isNoIvl_of_not_rel hI hrel),
   h.isYesIvl_of_rel hI⟩

/-- Theorem 3.1.  The No intervals of a complete oracle are the intervals that are not
`x_R`-intervals. -/
theorem IsComplete.isNoIvl_iff (h : R.IsComplete) {I : Ivl F} (hI : I.In D) :
    R.IsNoIvl I ↔ ¬ (R.rel h.toIsProto).rel I.lo I.hi :=
  ⟨fun hn hrel => not_yes_and_no (h.isYesIvl_of_rel hI hrel) hn,
   h.toIsProto.isNoIvl_of_not_rel hI⟩

/-- Theorem 3.1.  Every interval is a Yes interval or a No interval. -/
theorem IsComplete.yes_or_no (h : R.IsComplete) {I : Ivl F} (hI : I.In D) :
    R.IsYesIvl I ∨ R.IsNoIvl I := by
  by_cases hrel : (R.rel h.toIsProto).rel I.lo I.hi
  · exact Or.inl (h.isYesIvl_of_rel hI hrel)
  · exact Or.inr (h.toIsProto.isNoIvl_of_not_rel hI hrel)

/-! ## Equivalence -/

/-- Two oracles are equivalent if every prophecy of one meets every prophecy of the other. -/
def Equiv (R R' : OracleType D) : Prop := ∀ P ∈ R.Pro, ∀ Q ∈ R'.Pro, P.Meets Q

/-- Proto-oracles are equivalent exactly when they have the same relation. -/
theorem equiv_iff {R R' : OracleType D} (h : R.IsProto) (h' : R'.IsProto) :
    Equiv R R' ↔ R.rel h = R'.rel h' := by
  constructor
  · intro he; exact gen_eq_of_meets _ _ he
  · intro he P hP Q hQ
    exact rel_meets (pro_rel h hP) (he ▸ pro_rel h' hQ)

/-- Complete oracles are equivalent exactly when they have the same Yes intervals. -/
theorem equiv_iff_yes {R R' : OracleType D} (h : R.IsComplete) (h' : R'.IsComplete) :
    Equiv R R' ↔ ∀ I : Ivl F, I.In D → (R.IsYesIvl I ↔ R'.IsYesIvl I) := by
  rw [equiv_iff h.toIsProto h'.toIsProto]
  constructor
  · intro he I hI
    rw [h.isYesIvl_iff hI, h'.isYesIvl_iff hI, he]
  · intro hy
    refine eq_of_forall_rel D fun K hK hrel => ?_
    rw [← h'.isYesIvl_iff hK, ← hy K hK, h.isYesIvl_iff hK]
    exact hrel

/-! ## Certification -/

/-- Theorem 3.2 (Certification), soundness of a Yes report. -/
theorem rel_of_pro_strictIn (h : R.IsProto) {I P : Ivl F} (hP : P ∈ R.Pro) (hPI : P.StrictIn I) :
    (R.rel h).rel I.lo I.hi := rel_of_pro_subset h hP (by ivl)

/-- Theorem 3.2 (Certification), soundness of a No report. -/
theorem not_rel_of_pro_not_meets (h : R.IsProto) {I P : Ivl F} (hP : P ∈ R.Pro)
    (hPI : ¬ P.Meets I) : ¬ (R.rel h).rel I.lo I.hi :=
  fun hrel => hPI (rel_meets (pro_rel h hP) hrel)

/-- Theorem 3.2 (Certification).  Let `P 0, P 1, …` be prophecies with `|P n| < 1/(n+1)`, as
produced by the Bisection Algorithm.  The certification search for `I` stops (some `P n` lies
strictly inside `I` or is disjoint from `I`) if and only if neither end of `I` is the root. -/
theorem certification (h : R.IsProto) (I : Ivl F) {P : ℕ → Ivl F}
    (hP : ∀ n, P n ∈ R.Pro) (hlen : ∀ n, (P n).len < 1 / (n + 1)) :
    (∃ n, (P n).StrictIn I ∨ ¬ (P n).Meets I) ↔
      ¬ (R.rel h).IsRoot I.lo ∧ ¬ (R.rel h).IsRoot I.hi := by
  constructor
  · rintro ⟨n, hn⟩
    constructor <;> intro hr <;> have := root_mem hr (pro_rel h (hP n)) <;>
      have := I.le <;> ivl
  · rintro ⟨ha, hb⟩
    by_cases hrel : (R.rel h).rel I.lo I.hi
    · obtain ⟨K, -, hK, hKI, -⟩ := exists_rel_strictIn (Set.univ) hrel ha hb
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt
        (show (0 : F) < min (K.lo - I.lo) (I.hi - K.hi) by ivl)
      have := rel_meets (pro_rel h (hP n)) hK
      have := hlen n
      exact ⟨n, Or.inl (by ivl)⟩
    · obtain ⟨K, -, hK, hKI⟩ := exists_rel_not_meets (Set.univ) hrel
      have hd : 0 < I.dist K :=
        lt_of_le_of_ne (Ivl.dist_nonneg I K)
          (fun h0 => hKI (by have := Ivl.dist_eq_zero_iff.1 h0.symm; ivl))
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hd
      have := rel_meets (pro_rel h (hP n)) hK
      have := hlen n
      have hlt : (P n).len < I.dist K := by linarith
      refine ⟨n, Or.inr ?_⟩
      have := (P n).le; have := K.le; have := I.le
      ivl

/-- After Theorem 3.2.  `x ≠ q̄` is confirmed by the search for `q ∣ q` exactly when it is
true. -/
theorem certification_pt (h : R.IsProto) (q : F) {P : ℕ → Ivl F}
    (hP : ∀ n, P n ∈ R.Pro) (hlen : ∀ n, (P n).len < 1 / (n + 1)) :
    (∃ n, q ∉ P n) ↔ ¬ (R.rel h).IsRoot q := by
  have := certification h (Ivl.pt q) hP hlen
  simp only [Ivl.pt_lo, Ivl.pt_hi, and_self] at this
  rw [← this]
  refine exists_congr fun n => ?_
  have := (P n).le
  ivl

end OracleType

end Oracles
