import Oracles.Oracle

/-!
# The Bisection count, the reflexive oracle, fine generators and Completion
(Sections 3 and 4 of `oracles_short.tex`)
-/

namespace Oracles

open Classical DedekindRelations OrderedFieldBase
open DedekindRelations.Relation (ofPoint)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-! ## Counting the steps of the Bisection Algorithm -/

/-- If each step multiplies the length by at most `r`, and `r (1 + a) ≤ 1`, then `n ≥ ℓ / (a ε)`
steps bring the length `ℓ` below `ε`.  This is the estimate `(1/r)ⁿ ≥ 1 + n a`. -/
theorem geom_lt {r a ℓ ε : F} (hr : 0 < r) (ha : 0 < a) (hra : r * (1 + a) ≤ 1) (hℓ : 0 ≤ ℓ)
    (hε : 0 < ε) {n : ℕ} (hn : ℓ / (a * ε) ≤ n) : r ^ n * ℓ < ε := by
  have h1 : r ^ n * (1 + n * a) ≤ 1 := by
    calc r ^ n * (1 + n * a) ≤ r ^ n * (1 + a) ^ n :=
          mul_le_mul_of_nonneg_left (one_add_mul_le_pow (by linarith) n) (by positivity)
      _ = (r * (1 + a)) ^ n := (mul_pow _ _ _).symm
      _ ≤ 1 := pow_le_one₀ (by positivity) hra
  have hrn : 0 < r ^ n := by positivity
  rw [div_le_iff₀ (by positivity)] at hn
  have h2 : r ^ n * ℓ ≤ r ^ n * (n * (a * ε)) := mul_le_mul_of_nonneg_left hn hrn.le
  have h3 : r ^ n * (n * (a * ε)) = (r ^ n * (1 + n * a) - r ^ n) * ε := by ring
  have h4 : (r ^ n * (1 + n * a) - r ^ n) * ε ≤ (1 - r ^ n) * ε :=
    mul_le_mul_of_nonneg_right (by linarith) hε.le
  have h5 : (1 - r ^ n) * ε < ε := by nlinarith
  linarith

namespace OracleType

variable {D : Set F} {R : OracleType D}

/-- Proposition 3.2 (Bisection Algorithm), the count in general form.  Start from a prophecy
`P 0`.  At step `i`, split `P i` at a point `m i` of `D` whose longer side is at most
`c |P i|`, and run both sides with tolerance `|P i| / 12`.  Then every `P i` is a prophecy
and `|P i| ≤ (c + 1/6)ⁱ |P 0|`. -/
theorem bisection_count {c : F} (hc : 0 ≤ c) (P : ℕ → Ivl F) (m : ℕ → F) (n : ℕ)
    (hP0 : P 0 ∈ R.Pro)
    (hstep : ∀ i < n, m i ∈ D ∧ m i ∈ P i ∧
      max (m i - (P i).lo) ((P i).hi - m i) ≤ c * (P i).len ∧ 0 < (P i).len ∧
      R.BisStep (m i) ((P i).len / 12) (P i) (P (i + 1))) :
    ∀ i ≤ n, P i ∈ R.Pro ∧ (P i).len ≤ (c + 1 / 6) ^ i * (P 0).len := by
  intro i
  induction i with
  | zero => intro _; exact ⟨hP0, by simp⟩
  | succ i ih =>
    intro hi
    obtain ⟨hPi, hlen⟩ := ih (by omega)
    obtain ⟨hmD, hmP, hmax, hpos, hs⟩ := hstep i (by omega)
    obtain ⟨h1, -, h3⟩ := hs.spec hPi hmD hmP (by linarith)
    refine ⟨h1, ?_⟩
    have h4 : (P (i + 1)).len ≤ (c + 1 / 6) * (P i).len := by linarith
    calc (P (i + 1)).len ≤ (c + 1 / 6) * (P i).len := h4
      _ ≤ (c + 1 / 6) * ((c + 1 / 6) ^ i * (P 0).len) :=
          mul_le_mul_of_nonneg_left hlen (by linarith)
      _ = (c + 1 / 6) ^ (i + 1) * (P 0).len := by ring

/-- Proposition 3.2 (Bisection Algorithm), as stated: splitting at midpoints with tolerance
`ℓᵢ / 12`, the `n`-th prophecy is shorter than `ε` once `n ≥ 2 |P₀| / ε`. -/
theorem bisection_count_mid (P : ℕ → Ivl F) (n : ℕ) (hP0 : P 0 ∈ R.Pro)
    (hstep : ∀ i < n, ((P i).lo + (P i).hi) / 2 ∈ D ∧ 0 < (P i).len ∧
      R.BisStep (((P i).lo + (P i).hi) / 2) ((P i).len / 12) (P i) (P (i + 1)))
    {ε : F} (hε : 0 < ε) (hn : 2 * (P 0).len / ε ≤ n) :
    P n ∈ R.Pro ∧ (P n).len ≤ (2 / 3) ^ n * (P 0).len ∧ (P n).len < ε := by
  have := bisection_count (R := R) (c := 1 / 2) (by norm_num) P
    (fun i => ((P i).lo + (P i).hi) / 2) n hP0 (fun i hi => by
      obtain ⟨h1, h2, h3⟩ := hstep i hi
      have := (P i).le
      exact ⟨h1, by ivl, by ivl, h2, h3⟩) n le_rfl
  have e : (1 / 2 + 1 / 6 : F) = 2 / 3 := by norm_num
  rw [e] at this
  refine ⟨this.1, this.2, this.2.trans_lt ?_⟩
  refine geom_lt (a := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (Ivl.len_nonneg _) hε ?_
  convert hn using 1
  field_simp

/-- Section 10: the same with split points of `D` in the middle third.  The `n`-th prophecy is
shorter than `ε` once `n ≥ 5 |P₀| / ε`. -/
theorem bisection_count_third (P : ℕ → Ivl F) (m : ℕ → F) (n : ℕ) (hP0 : P 0 ∈ R.Pro)
    (hstep : ∀ i < n, m i ∈ D ∧ (P i).lo + (P i).len / 3 ≤ m i ∧
      m i ≤ (P i).hi - (P i).len / 3 ∧ 0 < (P i).len ∧
      R.BisStep (m i) ((P i).len / 12) (P i) (P (i + 1)))
    {ε : F} (hε : 0 < ε) (hn : 5 * (P 0).len / ε ≤ n) :
    P n ∈ R.Pro ∧ (P n).len ≤ (5 / 6) ^ n * (P 0).len ∧ (P n).len < ε := by
  have := bisection_count (R := R) (c := 2 / 3) (by norm_num) P m n hP0 (fun i hi => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := hstep i hi
      have := (P i).le
      exact ⟨h1, by ivl, by ivl, h4, h5⟩) n le_rfl
  have e : (2 / 3 + 1 / 6 : F) = 5 / 6 := by norm_num
  rw [e] at this
  refine ⟨this.1, this.2, this.2.trans_lt ?_⟩
  refine geom_lt (a := 1 / 5) (by norm_num) (by norm_num) (by norm_num) (Ivl.len_nonneg _) hε ?_
  convert hn using 1
  field_simp

end OracleType

/-! ## The reflexive oracle -/

/-- The reflexive procedure of a relation: `(1, I)` if `I` is an `x`-interval, `(0)` if not. -/
def reflexiveProc (x : Relation F) : Proc F := fun I _ =>
  {o | (x.rel I.lo I.hi ∧ o = Out.yes I) ∨ (¬ x.rel I.lo I.hi ∧ o = Out.bare)}

theorem reflexiveProc_pro (D : Set F) [IsBase D] (x : Relation F) (J : Ivl F) :
    J ∈ Proc.Pro D (reflexiveProc x) ↔ J.In D ∧ x.rel J.lo J.hi := by
  constructor
  · rintro ⟨I, δ, hI, hδ, h | h⟩
    · simp only [reflexiveProc, Set.mem_ofPred_eq, Out.yes.injEq, reduceCtorEq, and_false,
        or_false] at h
      obtain ⟨h1, rfl⟩ := h
      exact ⟨hI, h1⟩
    · simp [reflexiveProc] at h
  · rintro ⟨hJ, h⟩
    exact ⟨J, 1, hJ, one_pos, Or.inl (Or.inl ⟨h, rfl⟩)⟩

/-- Proposition 3.3.  The reflexive oracle of a relation. -/
def reflexive (D : Set F) [IsBase D] (x : Relation F) : OracleType D where
  out := reflexiveProc x
  nonempty I δ _ _ := by
    by_cases h : x.rel I.lo I.hi
    · exact ⟨Out.yes I, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨Out.bare, Or.inr ⟨h, rfl⟩⟩
  pro_in J hJ := ((reflexiveProc_pro D x J).1 hJ).1
  range I δ hI hδ := by
    refine ⟨fun J hJ => ?_, fun J hJ => ?_, fun hb => ?_⟩
    · simp only [reflexiveProc, Set.mem_ofPred_eq, Out.yes.injEq, reduceCtorEq, and_false,
        or_false] at hJ
      obtain ⟨-, rfl⟩ := hJ
      have := J.le
      ivl
    · simp [reflexiveProc] at hJ
    · simp only [reflexiveProc, Set.mem_ofPred_eq, reduceCtorEq, and_false, and_true,
        false_or] at hb
      obtain ⟨K, -, hK, hKI⟩ := exists_rel_not_meets (Set.univ) hb
      have hd : 0 < I.dist K :=
        lt_of_le_of_ne (Ivl.dist_nonneg I K)
          (fun h0 => hKI (by have := Ivl.dist_eq_zero_iff.1 h0.symm; ivl))
      refine ⟨I.dist K, hd, fun P hP hc => ?_⟩
      have := rel_meets ((reflexiveProc_pro D x P).1 hP).2 hK
      have := P.le; have := K.le; have := I.le
      ivl

section Reflexive

variable (D : Set F) [IsBase D] (x : Relation F)

/-- Proposition 3.3.  The prophecies of the reflexive oracle are the `x`-intervals. -/
theorem reflexive_pro (J : Ivl F) : J ∈ (reflexive D x).Pro ↔ J.In D ∧ x.rel J.lo J.hi :=
  reflexiveProc_pro D x J

theorem reflexive_allYes {I : Ivl F} {δ : F} (h : x.rel I.lo I.hi) :
    Proc.AllYes (reflexive D x).out I δ := by
  rintro o (⟨-, rfl⟩ | ⟨h', -⟩)
  · trivial
  · exact absurd h h'

theorem reflexive_allNo {I : Ivl F} {δ : F} (h : ¬ x.rel I.lo I.hi) :
    Proc.AllNo (reflexive D x).out I δ := by
  rintro o (⟨h', -⟩ | ⟨-, rfl⟩)
  · exact absurd h' h
  · trivial

theorem reflexive_not_someNo {I : Ivl F} {δ : F} (h : x.rel I.lo I.hi) :
    ¬ Proc.SomeNo (reflexive D x).out I δ := by
  rintro ⟨o, ho, hn⟩
  exact Out.not_yes_no (reflexive_allYes D x h o ho) hn

/-- Proposition 3.3.  The reflexive oracle is a complete oracle. -/
theorem reflexive_isComplete : (reflexive D x).IsComplete where
  existence := by
    obtain ⟨c, hc⟩ := exists_ofPoint_lt x
    obtain ⟨d, hd⟩ := exists_lt_ofPoint x
    obtain ⟨K, hKD, hK, -⟩ := exists_rel_between D hc hd
    exact ⟨K, 1, hKD, one_pos, Out.yes K, Or.inl ⟨hK, rfl⟩, trivial⟩
  separation δ hδ P hP m hm hmP := by
    rcases rel_split ((reflexive_pro D x P).1 hP).2 hmP with h | h
    · exact Or.inl (reflexive_allYes D x h)
    · exact Or.inr (reflexive_allYes D x h)
  disjointness δ hδ J hJ I hI hd := by
    refine reflexive_allNo D x fun hrel => ?_
    have := rel_meets hrel ((reflexive_pro D x J).1 hJ).2
    rw [Ivl.lt_dist_iff hδ.le] at hd
    ivl
  certainty δ hδ I hI := by simp [reflexive, reflexiveProc]
  consistency δ hδ I hI := by
    rintro ⟨P, hP, hPI⟩
    exact reflexive_not_someNo D x (rel_mono ((reflexive_pro D x P).1 hP).2 hPI)
  closed q hq hroot b hb δ hδ := by
    have hr : x.IsRoot q := by
      by_contra hn
      obtain ⟨K, -, hK, hqK⟩ := exists_rel_not_mem (Set.univ) hn
      have hd : 0 < (Ivl.pt q).dist K := by have := K.le; ivl
      obtain ⟨P, hP, hh⟩ := hroot _ hd
      have := rel_meets ((reflexive_pro D x P).1 hP).2 hK
      have := P.le; have := K.le
      ivl
    refine reflexive_not_someNo D x (rel_mono (I := Ivl.pt q) hr ?_)
    ivl

/-- Proposition 3.3.  The relation of the reflexive oracle is `x`. -/
theorem reflexive_rel [Archimedean F] :
    (reflexive D x).rel (reflexive_isComplete D x).toIsProto = x :=
  (OracleType.rel_unique _ fun P hP => ((reflexive_pro D x P).1 hP).2).symm

/-- Proposition 3.3.  The Yes intervals of the reflexive oracle are the `x`-intervals. -/
theorem reflexive_isYesIvl [Archimedean F] {I : Ivl F} (hI : I.In D) :
    (reflexive D x).IsYesIvl I ↔ x.rel I.lo I.hi := by
  rw [(reflexive_isComplete D x).isYesIvl_iff hI, reflexive_rel]

/-- Every relation is the relation of a complete oracle. -/
theorem exists_complete_oracle [Archimedean F] :
    ∃ (R : OracleType D) (h : R.IsComplete), R.rel h.toIsProto = x :=
  ⟨reflexive D x, reflexive_isComplete D x, reflexive_rel D x⟩

end Reflexive

/-! ## Fine generators and Completion -/

/-- A fine generator: given `ε > 0` it returns an interval shorter than `ε`, and any two
outputs, for any inputs and runs, intersect. -/
structure FineGen (F : Type*) [Field F] [LinearOrder F] where
  /-- The possible outputs for a given `ε`. -/
  out : F → Set (Ivl F)
  nonempty : ∀ ε > 0, (out ε).Nonempty
  short : ∀ ε > 0, ∀ J ∈ out ε, J.len < ε
  meets : ∀ ε > 0, ∀ ε' > 0, ∀ J ∈ out ε, ∀ J' ∈ out ε', J.Meets J'

namespace FineGen

variable (G : FineGen F)

/-- The set of all outputs. -/
def outputs : Set (Ivl F) := {J | ∃ ε > 0, J ∈ G.out ε}

/-- The outputs of a fine generator form a fine family. -/
theorem fine : Fine G.outputs := by
  refine ⟨?_, fun ε hε => ?_⟩
  · rintro J ⟨ε, hε, hJ⟩ J' ⟨ε', hε', hJ'⟩
    exact G.meets ε hε ε' hε' J hJ J' hJ'
  · obtain ⟨J, hJ⟩ := G.nonempty ε hε
    exact ⟨J, ⟨ε, hε, hJ⟩, G.short ε hε J hJ⟩

/-- The relation generated by the outputs. -/
noncomputable def rel : Relation F := gen G.outputs G.fine.bracketing

theorem rel_out {J : Ivl F} (hJ : J ∈ G.outputs) : G.rel.rel J.lo J.hi := mem_gen _ hJ

theorem rel_unique {y : Relation F} (hy : ∀ J ∈ G.outputs, y.rel J.lo J.hi) : y = G.rel :=
  gen_unique _ hy

/-- A procedure whose outputs are short intervals of one relation is a fine generator. -/
def ofRel (x : Relation F) (out : F → Set (Ivl F)) (nonempty : ∀ ε > 0, (out ε).Nonempty)
    (short : ∀ ε > 0, ∀ J ∈ out ε, J.len < ε)
    (hrel : ∀ ε > 0, ∀ J ∈ out ε, x.rel J.lo J.hi) : FineGen F where
  out := out
  nonempty := nonempty
  short := short
  meets ε hε ε' hε' J hJ J' hJ' := rel_meets (hrel ε hε J hJ) (hrel ε' hε' J' hJ')

theorem ofRel_rel (x : Relation F) (out : F → Set (Ivl F)) (nonempty : ∀ ε > 0, (out ε).Nonempty)
    (short : ∀ ε > 0, ∀ J ∈ out ε, J.len < ε)
    (hrel : ∀ ε > 0, ∀ J ∈ out ε, x.rel J.lo J.hi) :
    (ofRel x out nonempty short hrel).rel = x := by
  symm
  refine rel_unique _ ?_
  rintro J ⟨ε, hε, hJ⟩
  exact hrel ε hε J hJ

/-- The procedure `R_G`: run `J = G(δ)` and return `(1, J)` if `J` meets `I`, else `(0, J)`. -/
def proc : Proc F := fun I δ =>
  {o | ∃ J ∈ G.out δ, (J.Meets I ∧ o = Out.yes J) ∨ (¬ J.Meets I ∧ o = Out.no J)}

theorem yes_mem_proc {I J : Ivl F} {δ : F} :
    Out.yes J ∈ G.proc I δ ↔ J ∈ G.out δ ∧ J.Meets I := by
  simp only [proc, Set.mem_ofPred_eq, Out.yes.injEq, reduceCtorEq, and_false, or_false]
  constructor
  · rintro ⟨J', h1, h2, rfl⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨J, h1, h2, rfl⟩

theorem no_mem_proc {I J : Ivl F} {δ : F} :
    Out.no J ∈ G.proc I δ ↔ J ∈ G.out δ ∧ ¬ J.Meets I := by
  simp only [proc, Set.mem_ofPred_eq, Out.no.injEq, reduceCtorEq, and_false, false_or]
  constructor
  · rintro ⟨J', h1, h2, rfl⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨J, h1, h2, rfl⟩

theorem proc_pro_subset (D : Set F) : Proc.Pro D G.proc ⊆ G.outputs := by
  rintro J ⟨I, δ, hI, hδ, h | h⟩
  · exact ⟨δ, hδ, (G.yes_mem_proc.1 h).1⟩
  · exact ⟨δ, hδ, (G.no_mem_proc.1 h).1⟩

/-- The outputs have ends in `D`. -/
def In (D : Set F) : Prop := ∀ J ∈ G.outputs, J.In D

variable {G}

/-- The oracle `R_G` of Theorem 4.1(a). -/
def oracle {D : Set F} (hD : G.In D) : OracleType D where
  out := G.proc
  nonempty I δ _ hδ := by
    obtain ⟨J, hJ⟩ := G.nonempty δ hδ
    by_cases h : J.Meets I
    · exact ⟨Out.yes J, J, hJ, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨Out.no J, J, hJ, Or.inr ⟨h, rfl⟩⟩
  pro_in J hJ := hD J (G.proc_pro_subset D hJ)
  range I δ hI hδ := by
    refine ⟨fun J hJ => ?_, fun J hJ => ?_, fun hb => ?_⟩
    · obtain ⟨h1, h2⟩ := G.yes_mem_proc.1 hJ
      exact ⟨h2, Ivl.inHalo_of_meets h2 (G.short δ hδ J h1)⟩
    · exact (G.no_mem_proc.1 hJ).2
    · simp [proc] at hb

variable {D : Set F} (hD : G.In D)

/-- Theorem 4.1(a).  The prophecies of `R_G` are the outputs of `G`. -/
theorem oracle_pro : (oracle hD).Pro = G.outputs := by
  refine Set.Subset.antisymm (G.proc_pro_subset D) ?_
  rintro J ⟨ε, hε, hJ⟩
  have := J.le
  exact ⟨J, ε, hD J ⟨ε, hε, hJ⟩, hε, Or.inl (G.yes_mem_proc.2 ⟨hJ, by ivl⟩)⟩

theorem oracle_out_cases {I : Ivl F} {δ : F} {o : Out F} (ho : o ∈ (oracle hD).out I δ) :
    ∃ J ∈ G.out δ, (J.Meets I ∧ o = Out.yes J) ∨ (¬ J.Meets I ∧ o = Out.no J) := ho

theorem oracle_allYes {I : Ivl F} {δ : F} (h : ∀ J ∈ G.out δ, J.Meets I) :
    Proc.AllYes (oracle hD).out I δ := by
  rintro o ⟨J, hJ, ⟨-, rfl⟩ | ⟨h', -⟩⟩
  · trivial
  · exact absurd (h J hJ) h'

theorem oracle_allNo {I : Ivl F} {δ : F} (h : ∀ J ∈ G.out δ, ¬ J.Meets I) :
    Proc.AllNo (oracle hD).out I δ := by
  rintro o ⟨J, hJ, ⟨h', -⟩ | ⟨-, rfl⟩⟩
  · exact absurd h' (h J hJ)
  · trivial

/-- Theorem 4.1(a) (Completion).  `R_G` is a complete oracle. -/
theorem oracle_isComplete : (oracle hD).IsComplete where
  existence := by
    obtain ⟨J, hJ⟩ := G.nonempty 1 one_pos
    have := J.le
    exact ⟨J, 1, hD J ⟨1, one_pos, hJ⟩, one_pos, Out.yes J,
      G.yes_mem_proc.2 ⟨hJ, by ivl⟩, trivial⟩
  separation δ hδ P hP m hm hmP := by
    rw [oracle_pro] at hP
    obtain ⟨ε, hε, hPε⟩ := hP
    by_contra hcon
    rw [not_or] at hcon
    obtain ⟨h1, h2⟩ := hcon
    have e1 : ∃ J ∈ G.out δ, ¬ J.Meets (Ivl.of P.lo m) := by
      by_contra hc; push Not at hc; exact h1 (oracle_allYes hD hc)
    have e2 : ∃ J ∈ G.out δ, ¬ J.Meets (Ivl.of m P.hi) := by
      by_contra hc; push Not at hc; exact h2 (oracle_allYes hD hc)
    obtain ⟨J1, hJ1, hn1⟩ := e1
    obtain ⟨J2, hJ2, hn2⟩ := e2
    have m1 := G.meets δ hδ ε hε J1 hJ1 P hPε
    have m2 := G.meets δ hδ ε hε J2 hJ2 P hPε
    have m3 := G.meets δ hδ δ hδ J1 hJ1 J2 hJ2
    have := J1.le; have := J2.le; have := P.le
    ivl
  disjointness δ hδ P hP I hI hd := by
    rw [oracle_pro] at hP
    obtain ⟨ε, hε, hPε⟩ := hP
    refine oracle_allNo hD fun J hJ hm => ?_
    have m1 := G.meets δ hδ ε hε J hJ P hPε
    have := G.short δ hδ J hJ
    rw [Ivl.lt_dist_iff hδ.le] at hd
    ivl
  certainty δ hδ I hI := by simp [oracle, proc]
  consistency δ hδ I hI := by
    rintro ⟨P, hP, hPI⟩ ⟨o, ho, hn⟩
    rw [oracle_pro] at hP
    obtain ⟨ε, hε, hPε⟩ := hP
    refine Out.not_yes_no (oracle_allYes hD (fun J hJ => ?_) o ho) hn
    have m1 := G.meets δ hδ ε hε J hJ P hPε
    ivl
  closed q hq hroot b hb δ hδ := by
    rintro ⟨o, ho, hn⟩
    refine Out.not_yes_no (oracle_allYes hD (fun J hJ => ?_) o ho) hn
    have hqJ : q ∈ J := by
      by_contra hqJ
      have hd : 0 < (Ivl.pt q).dist J := by have := J.le; ivl
      obtain ⟨P, hP, hh⟩ := hroot _ hd
      rw [show (oracle hD).Pro = G.outputs from oracle_pro hD] at hP
      obtain ⟨ε, hε, hPε⟩ := hP
      have m1 := G.meets δ hδ ε hε J hJ P hPε
      have := P.le; have := J.le
      ivl
    ivl

/-- Theorem 4.1(a).  The relation of `R_G` is the one generated by the outputs of `G`. -/
theorem oracle_rel [IsBase D] [Archimedean F] :
    (oracle hD).rel (oracle_isComplete hD).toIsProto = G.rel := by
  refine G.rel_unique fun J hJ => ?_
  rw [← oracle_pro hD] at hJ
  exact OracleType.pro_rel _ hJ

/-- Theorem 4.1(c).  A fine family, produced on demand: return any member shorter than `ε`. -/
def ofFine (S : Set (Ivl F)) (hS : Fine S) : FineGen F where
  out ε := {J | J ∈ S ∧ J.len < ε}
  nonempty ε hε := by obtain ⟨J, hJ, hlen⟩ := hS.2 ε hε; exact ⟨J, hJ, hlen⟩
  short ε hε J hJ := hJ.2
  meets ε hε ε' hε' J hJ J' hJ' := hS.1 J hJ.1 J' hJ'.1

theorem ofFine_outputs (S : Set (Ivl F)) (hS : Fine S) : (ofFine S hS).outputs = S := by
  ext J
  constructor
  · rintro ⟨ε, hε, hJ⟩; exact hJ.1
  · intro hJ
    exact ⟨J.len + 1, by have := J.len_nonneg; linarith, hJ, by linarith⟩

/-- Theorem 4.1(c).  Every fine family is the set of prophecies of some complete oracle. -/
theorem exists_complete_of_fine {S : Set (Ivl F)} (hS : Fine S) (hSD : ∀ J ∈ S, J.In D) :
    ∃ R : OracleType D, R.IsComplete ∧ R.Pro = S := by
  have hD' : (ofFine S hS).In D := by rw [In, ofFine_outputs]; exact hSD
  exact ⟨oracle hD', oracle_isComplete hD', by rw [oracle_pro, ofFine_outputs]⟩

end FineGen

namespace OracleType

variable {D : Set F} [IsBase D] [Archimedean F] {R : OracleType D}

/-- Theorem 4.1(b).  The Bisection Algorithm of a proto-oracle as a fine generator: on input
`ε` it returns a prophecy shorter than `ε`. -/
def bisGen (R : OracleType D) (h : R.IsProto) : FineGen F := FineGen.ofFine R.Pro h.fine

theorem bisGen_outputs (h : R.IsProto) : (R.bisGen h).outputs = R.Pro :=
  FineGen.ofFine_outputs _ _

theorem bisGen_in (h : R.IsProto) : (R.bisGen h).In D := by
  rw [FineGen.In, bisGen_outputs]; exact R.pro_in

/-- Theorem 4.1(b).  A fine generator whose outputs are prophecies of a proto-oracle `R` gives
a complete oracle equivalent to `R`. -/
theorem completion_equiv (h : R.IsProto) {G : FineGen F} (hG : G.outputs ⊆ R.Pro) :
    ∃ hD : G.In D, (FineGen.oracle hD).IsComplete ∧ Equiv (FineGen.oracle hD) R := by
  have hD : G.In D := fun J hJ => R.pro_in J (hG hJ)
  refine ⟨hD, FineGen.oracle_isComplete hD, fun P hP Q hQ => ?_⟩
  rw [FineGen.oracle_pro] at hP
  exact h.pmeet P (hG hP) Q hQ

/-- Theorem 4.1(b).  Every proto-oracle is equivalent to a complete oracle with the same
prophecies. -/
theorem exists_completion (h : R.IsProto) :
    ∃ R' : OracleType D, R'.IsComplete ∧ R'.Pro = R.Pro ∧ Equiv R' R := by
  refine ⟨FineGen.oracle (bisGen_in h), FineGen.oracle_isComplete _, ?_, ?_⟩
  · rw [FineGen.oracle_pro, bisGen_outputs]
  · intro P hP Q hQ
    rw [FineGen.oracle_pro, bisGen_outputs] at hP
    exact h.pmeet P hP Q hQ

end OracleType

/-! ## What the `-1` answer is for (Section 4.2) -/

/-- The procedure that insists on an exact test "is `q` in `I`?": `(1, I)` if `q ∈ I`, `(0)` if
`q` is not in the `δ`-halo of `I`, and `(-1)` otherwise. -/
def exactTestProc (q : F) : Proc F := fun I δ =>
  {o | (q ∈ I ∧ o = Out.yes I) ∨ (¬ (Ivl.pt q).InHalo I δ ∧ o = Out.bare) ∨
    (q ∉ I ∧ (Ivl.pt q).InHalo I δ ∧ o = Out.decline)}

theorem exactTestProc_pro (D : Set F) (q : F) (J : Ivl F) :
    J ∈ Proc.Pro D (exactTestProc q) ↔ J.In D ∧ q ∈ J := by
  constructor
  · rintro ⟨I, δ, hI, hδ, h | h⟩
    · simp only [exactTestProc, Set.mem_ofPred_eq, Out.yes.injEq, reduceCtorEq, and_false,
        or_false] at h
      obtain ⟨h1, rfl⟩ := h
      exact ⟨hI, h1⟩
    · simp [exactTestProc] at h
  · rintro ⟨hJ, h⟩
    exact ⟨J, 1, hJ, one_pos, Or.inl (Or.inl ⟨h, rfl⟩)⟩

/-- The exact-test oracle of Section 4.2. -/
def exactTest (D : Set F) (q : F) : OracleType D where
  out := exactTestProc q
  nonempty I δ _ hδ := by
    by_cases h : q ∈ I
    · exact ⟨Out.yes I, Or.inl ⟨h, rfl⟩⟩
    · by_cases h' : (Ivl.pt q).InHalo I δ
      · exact ⟨Out.decline, Or.inr (Or.inr ⟨h, h', rfl⟩)⟩
      · exact ⟨Out.bare, Or.inr (Or.inl ⟨h', rfl⟩)⟩
  pro_in J hJ := ((exactTestProc_pro D q J).1 hJ).1
  range I δ hI hδ := by
    refine ⟨fun J hJ => ?_, fun J hJ => ?_, fun hb => ?_⟩
    · simp only [exactTestProc, Set.mem_ofPred_eq, Out.yes.injEq, reduceCtorEq, and_false,
        or_false] at hJ
      obtain ⟨-, rfl⟩ := hJ
      have := J.le
      ivl
    · simp [exactTestProc] at hJ
    · simp only [exactTestProc, Set.mem_ofPred_eq, reduceCtorEq, and_false, and_true,
        false_or, or_false] at hb
      refine ⟨δ, hδ, fun P hP hc => ?_⟩
      have := ((exactTestProc_pro D q P).1 hP).2
      ivl

section ExactTest

variable (D : Set F) [IsBase D] (q : F)

theorem exactTest_pro (J : Ivl F) : J ∈ (exactTest D q).Pro ↔ J.In D ∧ q ∈ J :=
  exactTestProc_pro D q J

theorem exactTest_allYes {I : Ivl F} {δ : F} (hδ : 0 < δ) (h : q ∈ I) :
    Proc.AllYes (exactTest D q).out I δ := by
  rintro o (⟨-, rfl⟩ | ⟨h', -⟩ | ⟨h', -⟩)
  · trivial
  · exact absurd (by ivl) h'
  · exact absurd h h'

/-- Section 4.2.  The exact-test procedure is a proto-oracle. -/
theorem exactTest_isProto : (exactTest D q).IsProto where
  existence := by
    obtain ⟨u, hu, v, hv, huv⟩ := IsBase.cover (D := D) q
    rw [bet_iff_le] at huv
    exact ⟨Ivl.of u v, 1, ⟨by ivl, by ivl⟩, one_pos, Out.yes _, Or.inl ⟨by ivl, rfl⟩, trivial⟩
  separation δ hδ P hP m hm hmP := by
    have hq := ((exactTest_pro D q P).1 hP).2
    rcases le_total q m with h | h
    · exact Or.inl (exactTest_allYes D q hδ (by ivl))
    · exact Or.inr (exactTest_allYes D q hδ (by ivl))
  disjointness δ hδ J hJ I hI hd := by
    have hq := ((exactTest_pro D q J).1 hJ).2
    rw [Ivl.lt_dist_iff hδ.le] at hd
    rintro o (⟨h, -⟩ | ⟨-, rfl⟩ | ⟨-, h, -⟩)
    · exact absurd h (by ivl)
    · trivial
    · exact absurd h (by ivl)

/-- Section 4.2.  It satisfies Consistency. -/
theorem exactTest_consistency : (exactTest D q).Consistency := by
  rintro δ hδ I hI ⟨P, hP, hPI⟩ ⟨o, ho, hn⟩
  have hq := ((exactTest_pro D q P).1 hP).2
  exact Out.not_yes_no (exactTest_allYes D q hδ (by ivl) o ho) hn

/-- Section 4.2.  It satisfies Closed. -/
theorem exactTest_closed : (exactTest D q).Closed := by
  rintro q' hq' hroot b hb δ hδ ⟨o, ho, hn⟩
  have e : q' = q := by
    by_contra hne
    obtain ⟨P, hP, hh⟩ := hroot |q' - q| (abs_pos.2 (sub_ne_zero.2 hne))
    have hq := ((exactTest_pro D q P).1 hP).2
    rcases abs_cases (q' - q) with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] at hh <;> ivl
  subst e
  exact Out.not_yes_no (exactTest_allYes D q' hδ (by ivl) o ho) hn

/-- Section 4.2.  It does not satisfy Certainty: it returns `(-1)` when `q` is within `δ` of
`I` but not in it. -/
theorem exactTest_not_certainty : ¬ (exactTest D q).Certainty := by
  intro hc
  obtain ⟨s, hs, hs1, hs2⟩ := exists_base_between D (show q < q + 1 by linarith)
  refine hc 1 one_pos (Ivl.pt s) ⟨hs, hs⟩ (Or.inr (Or.inr ⟨?_, ?_, rfl⟩)) <;> ivl

end ExactTest

/-! ## Order (Proposition 4.1) -/

namespace OracleType

variable {D : Set F} [IsBase D] [Archimedean F] {R S : OracleType D}

/-- Proposition 4.1(a).  `x < y` exactly when some prophecy of `R` lies entirely below some
prophecy of `S`. -/
theorem lt_iff_pro (hR : R.IsProto) (hS : S.IsProto) :
    R.rel hR < S.rel hS ↔ ∃ P ∈ R.Pro, ∃ Q ∈ S.Pro, P.hi < Q.lo := by
  constructor
  · intro hlt
    obtain ⟨I, J, -, -, hI, hJ, hIJ⟩ := (lt_iff_exists_rel (Set.univ)).1 hlt
    obtain ⟨P, hP, hPl⟩ := hR.exists_short (ε := (J.lo - I.hi) / 2) (by linarith)
    obtain ⟨Q, hQ, hQl⟩ := hS.exists_short (ε := (J.lo - I.hi) / 2) (by linarith)
    have := rel_meets (pro_rel hR hP) hI
    have := rel_meets (pro_rel hS hQ) hJ
    exact ⟨P, hP, Q, hQ, by ivl⟩
  · rintro ⟨P, hP, Q, hQ, h⟩
    exact (lt_iff_exists_rel (Set.univ)).2
      ⟨P, Q, Ivl.in_univ P, Ivl.in_univ Q, pro_rel hR hP, pro_rel hS hQ, h⟩

/-- Proposition 4.1(b) (`ε`-Trichotomy).  Prophecies `P` of `R` and `Q` of `S` shorter than
`ε / 2` either are disjoint, which shows `x < y` or `y < x`, or their hull is shorter than `ε`
and is an interval of both `x` and `y`. -/
theorem eps_trichotomy (hR : R.IsProto) (hS : S.IsProto) {P Q : Ivl F} (hP : P ∈ R.Pro)
    (hQ : Q ∈ S.Pro) {ε : F} (hPl : P.len < ε / 2) (hQl : Q.len < ε / 2) :
    (P.hi < Q.lo ∧ R.rel hR < S.rel hS) ∨ (Q.hi < P.lo ∧ S.rel hS < R.rel hR) ∨
      (P.Meets Q ∧ (P.hull Q).len < ε ∧ (R.rel hR).rel (P.hull Q).lo (P.hull Q).hi ∧
        (S.rel hS).rel (P.hull Q).lo (P.hull Q).hi) := by
  have := P.le; have := Q.le
  by_cases h1 : P.hi < Q.lo
  · exact Or.inl ⟨h1, (lt_iff_pro hR hS).2 ⟨P, hP, Q, hQ, h1⟩⟩
  by_cases h2 : Q.hi < P.lo
  · exact Or.inr (Or.inl ⟨h2, (lt_iff_pro hS hR).2 ⟨Q, hQ, P, hP, h2⟩⟩)
  refine Or.inr (Or.inr ⟨by ivl, by ivl, rel_mono (pro_rel hR hP) (by ivl),
    rel_mono (pro_rel hS hQ) (by ivl)⟩)

/-- Section 4.2.  The overlapping comparison "is `x < q + δ`, or is `x > q`?" is settled by any
prophecy shorter than `δ`. -/
theorem fuzzy_compare (hR : R.IsProto) (q : F) {δ : F} {P : Ivl F} (hP : P ∈ R.Pro)
    (hlen : P.len < δ) :
    (P.hi < q + δ ∧ R.rel hR < ofPoint (q + δ)) ∨ (q < P.lo ∧ ofPoint q < R.rel hR) := by
  have h := (Oracles.rel_iff P).1 (pro_rel hR hP)
  by_cases h1 : P.hi < q + δ
  · exact Or.inl ⟨h1, h.2.trans_lt (ofPoint_lt.2 h1)⟩
  · have h2 : q < P.lo := by ivl
    exact Or.inr ⟨h2, (ofPoint_lt.2 h2).trans_le h.1⟩

end OracleType

end Oracles
