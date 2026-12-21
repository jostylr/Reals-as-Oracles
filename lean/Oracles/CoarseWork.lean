import Oracles.Coarse

/-!
# Working with coarse oracles (Section 7 of `oracles_short.tex`)

Single-interval oracles, comparison, arithmetic, and functions with a modulus.
-/

namespace Oracles

open Classical DedekindRelations OrderedFieldBase
open DedekindRelations.Relation (ofPoint)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-! ## Oracles that know a family of intervals -/

/-- The procedure that picks a member `J` of a family and returns `(1, J)` if `J` meets `I` and
lies in the `δ`-halo of `I`, `(0, J)` if `J` is disjoint from `I`, and `(-1)` otherwise.  For a
one-member family this is the single-interval oracle `S_J`; for the family of reading intervals
it is the measurement oracle of Section 9. -/
def familyProc (S : Set (Ivl F)) : Proc F := fun I δ =>
  {o | ∃ J ∈ S, (J.Meets I ∧ J.InHalo I δ ∧ o = Out.yes J) ∨ (¬ J.Meets I ∧ o = Out.no J) ∨
    (J.Meets I ∧ ¬ J.InHalo I δ ∧ o = Out.decline)}

theorem yes_mem_familyProc {S : Set (Ivl F)} {I J : Ivl F} {δ : F} :
    Out.yes J ∈ familyProc S I δ ↔ J ∈ S ∧ J.Meets I ∧ J.InHalo I δ := by
  simp only [familyProc, Set.mem_ofPred_eq, Out.yes.injEq, reduceCtorEq, and_false, or_false]
  constructor
  · rintro ⟨J', h1, h2, h3, rfl⟩; exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨J, h1, h2, h3, rfl⟩

theorem no_mem_familyProc {S : Set (Ivl F)} {I J : Ivl F} {δ : F} :
    Out.no J ∈ familyProc S I δ ↔ J ∈ S ∧ ¬ J.Meets I := by
  simp only [familyProc, Set.mem_ofPred_eq, Out.no.injEq, reduceCtorEq, and_false, or_false,
    false_or]
  constructor
  · rintro ⟨J', h1, h2, rfl⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨J, h1, h2, rfl⟩

theorem familyProc_pro {D : Set F} {S : Set (Ivl F)} (hD : ∀ J ∈ S, J.In D) :
    Proc.Pro D (familyProc S) = S := by
  ext J
  constructor
  · rintro ⟨I, δ, hI, hδ, h | h⟩
    · exact (yes_mem_familyProc.1 h).1
    · exact (no_mem_familyProc.1 h).1
  · intro hJ
    have := J.le
    exact ⟨J, 1, hD J hJ, one_pos, Or.inl (yes_mem_familyProc.2 ⟨hJ, by ivl, by ivl⟩)⟩

/-- The oracle-type of a nonempty family of intervals with ends in `D`. -/
def familyOracle {D : Set F} (S : Set (Ivl F)) (hne : S.Nonempty) (hD : ∀ J ∈ S, J.In D) :
    OracleType D where
  out := familyProc S
  nonempty I δ _ _ := by
    obtain ⟨J, hJ⟩ := hne
    by_cases h : J.Meets I
    · by_cases h' : J.InHalo I δ
      · exact ⟨_, J, hJ, Or.inl ⟨h, h', rfl⟩⟩
      · exact ⟨_, J, hJ, Or.inr (Or.inr ⟨h, h', rfl⟩)⟩
    · exact ⟨_, J, hJ, Or.inr (Or.inl ⟨h, rfl⟩)⟩
  pro_in J hJ := hD J (by rwa [familyProc_pro hD] at hJ)
  range I δ hI hδ := by
    refine ⟨fun J hJ => (yes_mem_familyProc.1 hJ).2, fun J hJ => (no_mem_familyProc.1 hJ).2,
      fun hb => ?_⟩
    simp [familyProc] at hb

section Family

variable {D : Set F} {S : Set (Ivl F)} (hne : S.Nonempty) (hD : ∀ J ∈ S, J.In D)

theorem familyOracle_pro : (familyOracle S hne hD).Pro = S := familyProc_pro hD

theorem familyOracle_allYes {I : Ivl F} {δ : F}
    (h : ∀ J ∈ S, J.Meets I ∧ J.InHalo I δ) : Proc.AllYes (familyOracle S hne hD).out I δ := by
  rintro o ⟨J, hJ, ⟨-, -, rfl⟩ | ⟨h', -⟩ | ⟨-, h', -⟩⟩
  · trivial
  · exact absurd (h J hJ).1 h'
  · exact absurd (h J hJ).2 h'

theorem familyOracle_allNo {I : Ivl F} {δ : F} (h : ∀ J ∈ S, ¬ J.Meets I) :
    Proc.AllNo (familyOracle S hne hD).out I δ := by
  rintro o ⟨J, hJ, ⟨h', -, -⟩ | ⟨-, rfl⟩ | ⟨h', -, -⟩⟩
  · exact absurd h' (h J hJ)
  · trivial
  · exact absurd h' (h J hJ)

variable {η : F} (hη : 0 < η) (hmeet : PMeet S) (hlen : ∀ J ∈ S, J.len < η)

include hη hmeet hlen in
/-- A pairwise intersecting family of intervals shorter than `η` gives an `η`-coarse oracle. -/
theorem familyOracle_coarse : (familyOracle S hne hD).Coarse η where
  pos := hη
  existence := by
    obtain ⟨J, hJ⟩ := hne
    have := J.le
    exact ⟨J, 1, hD J hJ, one_pos, _, yes_mem_familyProc.2 ⟨hJ, by ivl, by ivl⟩, trivial⟩
  separation δ hδ P hP m hm hmP := by
    rw [familyOracle_pro] at hP
    by_contra hcon
    rw [not_or] at hcon
    obtain ⟨h1, h2⟩ := hcon
    have e1 : ∃ J ∈ S, ¬ J.Meets (Ivl.of P.lo m) := by
      by_contra hc; push Not at hc
      exact h1 (familyOracle_allYes hne hD fun J hJ =>
        ⟨hc J hJ, Ivl.inHalo_of_meets (hc J hJ) ((hlen J hJ).trans_le hδ)⟩)
    have e2 : ∃ J ∈ S, ¬ J.Meets (Ivl.of m P.hi) := by
      by_contra hc; push Not at hc
      exact h2 (familyOracle_allYes hne hD fun J hJ =>
        ⟨hc J hJ, Ivl.inHalo_of_meets (hc J hJ) ((hlen J hJ).trans_le hδ)⟩)
    obtain ⟨J1, hJ1, hn1⟩ := e1
    obtain ⟨J2, hJ2, hn2⟩ := e2
    have m1 := hmeet J1 hJ1 P hP
    have m2 := hmeet J2 hJ2 P hP
    have m3 := hmeet J1 hJ1 J2 hJ2
    have := J1.le; have := J2.le; have := P.le
    ivl
  disjointness δ hδ P hP I hI hd := by
    rw [familyOracle_pro] at hP
    refine familyOracle_allNo hne hD fun J hJ hm => ?_
    have m1 := hmeet J hJ P hP
    have := hlen J hJ
    rw [Ivl.lt_dist_iff (by linarith)] at hd
    ivl

include hη hmeet hlen in
/-- It is certain. -/
theorem familyOracle_certain : (familyOracle S hne hD).Certain η where
  certainty δ hδ I hI := by
    rintro ⟨J, hJ, ⟨-, -, h⟩ | ⟨-, h⟩ | ⟨h1, h2, -⟩⟩
    · cases h
    · cases h
    · exact h2 (Ivl.inHalo_of_meets h1 ((hlen J hJ).trans_le hδ))
  consistency δ hδ I hI := by
    rintro ⟨P, hP, hPI⟩ ⟨o, ho, hn⟩
    rw [familyOracle_pro] at hP
    refine Out.not_yes_no (familyOracle_allYes hne hD (fun J hJ => ?_) o ho) hn
    have m1 := hmeet J hJ P hP
    have hm : J.Meets I := by ivl
    exact ⟨hm, Ivl.inHalo_of_meets hm ((hlen J hJ).trans_le hδ)⟩

include hmeet in
/-- It is coherent. -/
theorem familyOracle_coherent : (familyOracle S hne hD).Coherent := by
  intro P hP Q hQ
  rw [familyOracle_pro] at hP hQ
  exact hmeet P hP Q hQ

/-- Its common set consists of the relations having every member as an interval. -/
theorem familyOracle_common [Archimedean F] :
    (familyOracle S hne hD).Common = {x | ∀ J ∈ S, x.rel J.lo J.hi} := by
  simp only [OracleType.Common, familyOracle_pro]

end Family

/-! ## Single-interval oracles (Proposition 7.1) -/

/-- The single-interval oracle `S_J`. -/
def single {D : Set F} (J : Ivl F) (hJ : J.In D) : OracleType D :=
  familyOracle {J} ⟨J, rfl⟩ (by rintro _ rfl; exact hJ)

section Single

variable {D : Set F} (J : Ivl F) (hJ : J.In D)

/-- `S_J` as described in the text. -/
theorem single_out (I : Ivl F) (δ : F) (o : Out F) :
    o ∈ (single J hJ).out I δ ↔ (J.Meets I ∧ J.InHalo I δ ∧ o = Out.yes J) ∨
      (¬ J.Meets I ∧ o = Out.no J) ∨ (J.Meets I ∧ ¬ J.InHalo I δ ∧ o = Out.decline) := by
  simp [single, familyOracle, familyProc]

/-- Proposition 7.1.  `S_J` has the single prophecy `J`. -/
theorem single_pro : (single J hJ).Pro = {J} := familyOracle_pro _ _

variable {η : F} (hη : J.len < η)

include hη in
/-- Proposition 7.1.  For every `η > |J|`, `S_J` is an `η`-coarse oracle. -/
theorem single_coarse : (single J hJ).Coarse η :=
  familyOracle_coarse _ _ (J.len_nonneg.trans_lt hη)
    (by intro P hP Q hQ; rw [Set.mem_singleton_iff.1 hP, Set.mem_singleton_iff.1 hQ]; have := J.le; ivl) (by rintro _ rfl; exact hη)

include hη in
/-- Proposition 7.1.  It is certain. -/
theorem single_certain : (single J hJ).Certain η :=
  familyOracle_certain _ _ (J.len_nonneg.trans_lt hη)
    (by intro P hP Q hQ; rw [Set.mem_singleton_iff.1 hP, Set.mem_singleton_iff.1 hQ]; have := J.le; ivl) (by rintro _ rfl; exact hη)

/-- Proposition 7.1.  It is coherent. -/
theorem single_coherent : (single J hJ).Coherent :=
  familyOracle_coherent _ _ (by intro P hP Q hQ; rw [Set.mem_singleton_iff.1 hP, Set.mem_singleton_iff.1 hQ]; have := J.le; ivl)

/-- Proposition 7.1.  Its common set consists of the relations `x` for which `J` is an
`x`-interval. -/
theorem single_common [Archimedean F] : (single J hJ).Common = {x | x.rel J.lo J.hi} := by
  ext x
  simp only [OracleType.Common, single_pro, Set.mem_ofPred_eq, Set.mem_singleton_iff, forall_eq]

end Single

/-- After Proposition 7.1.  For any prophecy `P` of an oracle, every compatible value lies in
the inclusive `η/2`-halo of `P`. -/
theorem OracleType.comp_rel_pad [Archimedean F] {D : Set F} {R : OracleType D} {η : F}
    {x : Relation F} (hx : x ∈ R.Comp η) {P : Ivl F} (hP : P ∈ R.Pro) :
    x.rel (P.pad (η / 2)).lo (P.pad (η / 2)).hi := hx P hP

/-! ## Comparison (Proposition 7.2) -/

section Compare

variable [Archimedean F] {D : Set F} {R S : OracleType D} {η η' : F} {P Q : Ivl F}

/-- Proposition 7.2.  The three cases are exclusive and exhaustive, and are decided by
comparing `P` and `Q`. -/
theorem compare_cases (hη : 0 < η) (hη' : 0 < η') (P Q : Ivl F) :
    ((η + η') / 2 < P.dist Q ∧ P.hi < Q.lo ∧ ¬ Q.hi < P.lo) ∨
    ((η + η') / 2 < P.dist Q ∧ Q.hi < P.lo ∧ ¬ P.hi < Q.lo) ∨
    (P.dist Q ≤ (η + η') / 2 ∧ ¬ ((η + η') / 2 < P.dist Q)) := by
  have := P.le; have := Q.le
  by_cases h : (η + η') / 2 < P.dist Q
  · have h' := h
    rw [Ivl.lt_dist_iff (by linarith)] at h'
    rcases h' with h' | h'
    · exact Or.inl ⟨h, by linarith, by linarith⟩
    · exact Or.inr (Or.inl ⟨h, by linarith, by linarith⟩)
  · exact Or.inr (Or.inr ⟨not_lt.1 h, h⟩)

/-- Proposition 7.2(a).  If `P` lies below `Q` at distance more than `(η + η')/2`, then
`x < y` for all compatible `x` and `y`. -/
theorem compare_lt (hη : 0 < η) (hη' : 0 < η') (hP : P ∈ R.Pro) (hQ : Q ∈ S.Pro)
    (hd : (η + η') / 2 < P.dist Q) (hPQ : P.hi < Q.lo) {x y : Relation F} (hx : x ∈ R.Comp η)
    (hy : y ∈ S.Comp η') : x < y := by
  have h1 := ((OracleType.mem_comp_iff hη).1 hx P hP).2
  have h2 := ((OracleType.mem_comp_iff hη').1 hy Q hQ).1
  rw [Ivl.lt_dist_iff (by linarith)] at hd
  have := P.le; have := Q.le
  exact h1.trans_lt ((ofPoint_lt.2 (by rcases hd with h | h <;> linarith)).trans_le h2)

/-- Proposition 7.2(c).  If `P` and `Q` are within `(η + η')/2`, there is a rational interval
of length at most `|P| + |Q| + η + η'` that is an interval of every compatible `x` and `y`. -/
theorem compare_close (hη : 0 < η) (hη' : 0 < η') (hP : P ∈ R.Pro) (hQ : Q ∈ S.Pro)
    (hd : P.dist Q ≤ (η + η') / 2) :
    ∃ K : Ivl F, K.len ≤ P.len + Q.len + η + η' ∧
      ∀ x ∈ R.Comp η, ∀ y ∈ S.Comp η', x.rel K.lo K.hi ∧ y.rel K.lo K.hi := by
  have := P.le; have := Q.le
  have h2 : 0 < η / 2 := by linarith
  have h2' : 0 < η' / 2 := by linarith
  refine ⟨(P.pad (η / 2)).hull (Q.pad (η' / 2)), by ivl, fun x hx y hy => ?_⟩
  exact ⟨rel_mono (hx P hP) (by ivl), rel_mono (hy Q hQ) (by ivl)⟩

/-- Proposition 7.2, last sentence.  With `P` and `Q` from Coarse Bisection, the length in (c)
is less than `5(η + η') + ε`. -/
theorem compare_close_bisection [IsBase D] (hR : R.Coarse η) (hS : S.Coarse η') {ε : F}
    (hε : 0 < ε) : ∃ P ∈ R.Pro, ∃ Q ∈ S.Pro, P.len + Q.len + η + η' < 5 * (η + η') + ε := by
  obtain ⟨P, hP, hPl⟩ := hR.exists_short (ε := ε / 2) (by linarith)
  obtain ⟨Q, hQ, hQl⟩ := hS.exists_short (ε := ε / 2) (by linarith)
  exact ⟨P, hP, Q, hQ, by linarith⟩

end Compare

/-! ## Arithmetic (Lemma 7.1 by induction, and Theorem 7.1) -/

section CoarseArith

variable [Archimedean F] {ι : Type*}

/-- Interval evaluation of an expression.  It is undefined when a reciprocal of an interval
containing `0` arises. -/
noncomputable def evalI : Expr F ι → (ι → Ivl F) → Option (Ivl F)
  | Expr.var i, I => some (I i)
  | Expr.const c, _ => some (Ivl.pt c)
  | Expr.add a b, I =>
    match evalI a I, evalI b I with
    | some A, some B => some (A.add B)
    | _, _ => none
  | Expr.neg a, I =>
    match evalI a I with
    | some A => some A.neg
    | none => none
  | Expr.mul a b, I =>
    match evalI a I, evalI b I with
    | some A, some B => some (A.mul B)
    | _, _ => none
  | Expr.inv a, I =>
    match evalI a I with
    | some A => if (0 : F) ∈ A then none else some A.inv
    | none => none

/-- After Lemma 7.1.  If the interval evaluation `e(I₁, …, Iₙ)` is defined and each `Iᵢ` is an
`xᵢ`-interval, then `e(x₁, …, xₙ)` is defined and `e(I₁, …, Iₙ)` is one of its intervals. -/
theorem evalI_sound (e : Expr F ι) (x : ι → Relation F) (I : ι → Ivl F)
    (hI : ∀ i, (x i).rel (I i).lo (I i).hi) :
    ∀ J, evalI e I = some J → e.DefR x ∧ (e.evalR x).rel J.lo J.hi := by
  induction e with
  | var i =>
    intro J h
    simp only [evalI, Option.some.injEq] at h
    subst h
    exact ⟨trivial, hI i⟩
  | const c =>
    intro J h
    simp only [evalI, Option.some.injEq] at h
    subst h
    exact ⟨trivial, Relation.ofPoint_isRoot c⟩
  | add a b iha ihb =>
    intro J h
    simp only [evalI] at h
    split at h
    · rename_i A B hA hB
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨⟨(iha A hA).1, (ihb B hB).1⟩, rel_add (iha A hA).2 (ihb B hB).2⟩
    · cases h
  | neg a iha =>
    intro J h
    simp only [evalI] at h
    split at h
    · rename_i A hA
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨(iha A hA).1, rel_neg (iha A hA).2⟩
    · cases h
  | mul a b iha ihb =>
    intro J h
    simp only [evalI] at h
    split at h
    · rename_i A B hA hB
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨⟨(iha A hA).1, (ihb B hB).1⟩, rel_mul (iha A hA).2 (ihb B hB).2⟩
    · cases h
  | inv a iha =>
    intro J h
    simp only [evalI] at h
    split at h
    · rename_i A hA
      split at h
      · cases h
      · rename_i h0
        simp only [Option.some.injEq] at h
        subst h
        exact ⟨⟨(iha A hA).1, ne_zero_of_rel (iha A hA).2 h0⟩, rel_inv (iha A hA).2 h0⟩
    · cases h

variable {D : Set F}

/-- Theorem 7.1 (Coarse arithmetic).  Let `Rᵢ` have a prophecy `Pᵢ`, and let `P'ᵢ` be its
inclusive `ηᵢ/2`-halo.  If `J = e(P'₁, …, P'ₙ)` is defined, then for all compatible values
`xᵢ` the relation `e(x₁, …, xₙ)` is defined and `J` is one of its intervals. -/
theorem coarse_arith (R : ι → OracleType D) (η : ι → F) (P : ι → Ivl F)
    (hP : ∀ i, P i ∈ (R i).Pro) (e : Expr F ι) {J : Ivl F}
    (hJ : evalI e (fun i => (P i).pad (η i / 2)) = some J) (x : ι → Relation F)
    (hx : ∀ i, x i ∈ (R i).Comp (η i)) : e.DefR x ∧ (e.evalR x).rel J.lo J.hi :=
  evalI_sound e x _ (fun i => hx i (P i) (hP i)) J hJ

/-- Theorem 7.1, consequence.  For every `η > |J|`, the single-interval oracle `S_J` is a
certain `η`-coarse oracle whose common set contains every value `e(x₁, …, xₙ)` with compatible
inputs. -/
theorem coarse_arith_single (R : ι → OracleType D) (η : ι → F) (P : ι → Ivl F)
    (hP : ∀ i, P i ∈ (R i).Pro) (e : Expr F ι) {J : Ivl F}
    (hJ : evalI e (fun i => (P i).pad (η i / 2)) = some J) {η₀ : F} (hη₀ : J.len < η₀) :
    (single (D := Set.univ) J J.in_univ).Coarse η₀ ∧
    (single (D := Set.univ) J J.in_univ).Certain η₀ ∧
    ∀ x : ι → Relation F, (∀ i, x i ∈ (R i).Comp (η i)) →
      e.evalR x ∈ (single (D := Set.univ) J J.in_univ).Common := by
  refine ⟨single_coarse J _ hη₀, single_certain J _ hη₀, fun x hx => ?_⟩
  rw [single_common]
  exact (coarse_arith R η P hP e hJ x hx).2

/-- Theorem 7.1, coherent case.  The same holds with `Pᵢ` in place of `P'ᵢ` and common sets in
place of compatibility sets. -/
theorem coarse_arith_common (R : ι → OracleType D) (P : ι → Ivl F)
    (hP : ∀ i, P i ∈ (R i).Pro) (e : Expr F ι) {J : Ivl F} (hJ : evalI e P = some J)
    (x : ι → Relation F) (hx : ∀ i, x i ∈ (R i).Common) :
    e.DefR x ∧ (e.evalR x).rel J.lo J.hi :=
  evalI_sound e x _ (fun i => hx i (P i) (hP i)) J hJ

/-- Section 10.  The result `J` may be replaced by an outward rounding with ends in `D`. -/
theorem coarse_arith_round [IsBase D] (R : ι → OracleType D) (η : ι → F) (P : ι → Ivl F)
    (hP : ∀ i, P i ∈ (R i).Pro) (e : Expr F ι) {J : Ivl F}
    (hJ : evalI e (fun i => (P i).pad (η i / 2)) = some J) {ε : F} (hε : 0 < ε) :
    ∃ K : Ivl F, K.In D ∧ K.len < J.len + 2 * ε ∧
      ∀ x : ι → Relation F, (∀ i, x i ∈ (R i).Comp (η i)) → (e.evalR x).rel K.lo K.hi := by
  obtain ⟨K, hK, h1, h2⟩ := exists_round D J hε
  exact ⟨K, hK, h2, fun x hx => rel_mono (coarse_arith R η P hP e hJ x hx).2 h1⟩

/-- After Theorem 7.1.  `|P' + Q'| = |P| + |Q| + η + η'`. -/
theorem pad_add_len (P Q : Ivl F) {η η' : F} (hη : 0 < η) (hη' : 0 < η') :
    ((P.pad (η / 2)).add (Q.pad (η' / 2))).len = P.len + Q.len + η + η' := by
  have : 0 < η / 2 := by linarith
  have : 0 < η' / 2 := by linarith
  ivl

end CoarseArith

/-! ## Functions (Section 7.4) -/

/-- A modulus: nondecreasing on the nonnegative rationals, with arbitrarily small values at
positive arguments. -/
structure IsModulus (ω : F → F) : Prop where
  mono : ∀ s t, 0 ≤ s → s ≤ t → ω s ≤ ω t
  small : ∀ ε > 0, ∃ t > 0, ω t < ε

/-- An interval extension of `f` with modulus `ω` on `U`. -/
structure IsIntervalExt (f : F → F) (U : Ivl F) (ω : F → F) (Fx : Ivl F → Ivl F) : Prop where
  mem : ∀ I : Ivl F, I ⊆ U → ∀ p ∈ I, f p ∈ Fx I
  len : ∀ I : Ivl F, I ⊆ U → (Fx I).len ≤ ω I.len

/-- The example in the text: if `|f(p) - f(p')| ≤ L |p - p'|` on `U`, then
`F(I) = f(c) ∣ f(c)` padded by `L |I| / 2`, with `c` the midpoint of `I`, is an interval
extension with modulus `ω(t) = L t`. -/
theorem lipschitz_intervalExt {f : F → F} {U : Ivl F} {L : F} (hL : 0 ≤ L)
    (hf : ∀ p ∈ U, ∀ p' ∈ U, |f p - f p'| ≤ L * |p - p'|) :
    IsModulus (fun t => L * t) ∧
    IsIntervalExt f U (fun t => L * t)
      (fun I => (Ivl.pt (f ((I.lo + I.hi) / 2))).pad (L * I.len / 2)) := by
  refine ⟨⟨fun s t _ hst => mul_le_mul_of_nonneg_left hst hL, fun ε hε => ?_⟩, ⟨?_, ?_⟩⟩
  · refine ⟨ε / (L + 1), by positivity, ?_⟩
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith
  · intro I hI p hp
    have hle := I.le
    have hlen : 0 ≤ L * I.len / 2 := by have := I.len_nonneg; positivity
    have h1 := hf p (by ivl) ((I.lo + I.hi) / 2) (by ivl)
    have h2 : |p - (I.lo + I.hi) / 2| ≤ I.len / 2 := by rw [abs_le]; constructor <;> ivl
    have h3 : L * |p - (I.lo + I.hi) / 2| ≤ L * (I.len / 2) := mul_le_mul_of_nonneg_left h2 hL
    rw [abs_le] at h1
    simp only [Ivl.mem_def, Ivl.pad_lo, Ivl.pad_hi, Ivl.pt_lo, Ivl.pt_hi, max_eq_left hlen]
    constructor <;> linarith
  · intro I hI
    have hlen : 0 ≤ L * I.len / 2 := by have := I.len_nonneg; positivity
    rw [Ivl.pad_len _ hlen]
    simp only [Ivl.len, Ivl.pt_lo, Ivl.pt_hi]
    linarith

section Functions

variable [Archimedean F]

/-- A function of one variable, as a function on tuples indexed by `Unit`. -/
def unary (f : F → F) : (Unit → F) → F := fun p => f (p ())

/-- `f` is compatible at `x` in the sense of the relations paper. -/
def CompatAt (f : F → F) (x : Relation F) : Prop := Compatible (unary f) (fun _ : Unit => x)

/-- The extension `f̄(x)`. -/
noncomputable def fbar (f : F → F) (x : Relation F) (h : CompatAt f x) : Relation F :=
  ext (unary f) (fun _ : Unit => x) h

variable {f : F → F} {U : Ivl F} {ω : F → F} {Fx : Ivl F → Ivl F}

/-- Lemma 7.2.  Let `F` be an interval extension of `f` with modulus `ω`.  If some
`x`-interval lies in `U`, then `f` is compatible at `x`. -/
theorem compatAt_of_intervalExt (hω : IsModulus ω) (hF : IsIntervalExt f U ω Fx)
    {x : Relation F} {K : Ivl F} (hK : x.rel K.lo K.hi) (hKU : K ⊆ U) : CompatAt f x := by
  set S : Set (Ivl F) := {J | ∃ I : Ivl F, I ⊆ U ∧ x.rel I.lo I.hi ∧ J = Fx I} with hS
  have hfine : Fine S := by
    constructor
    · rintro _ ⟨I, hIU, hI, rfl⟩ _ ⟨I', hIU', hI', rfl⟩
      have hm := rel_meets hI hI'
      have := I.le; have := I'.le
      have h1 := hF.mem I hIU (max I.lo I'.lo) (by ivl)
      have h2 := hF.mem I' hIU' (max I.lo I'.lo) (by ivl)
      exact Ivl.meets_iff.2 ⟨_, h1, h2⟩
    · intro ε hε
      obtain ⟨t, ht, hωt⟩ := hω.small ε hε
      obtain ⟨I0, -, hI0, hlen0⟩ := exists_rel_short (Set.univ) x ht
      have hm := rel_meets hI0 hK
      have hsub := Ivl.inter_subset_right hm
      have hsub' := Ivl.inter_subset_left hm
      have hIU : I0.inter K ⊆ U := by ivl
      refine ⟨Fx (I0.inter K), ⟨_, hIU, rel_inter' hI0 hK, rfl⟩, ?_⟩
      have h1 := hF.len _ hIU
      have h2 := hω.mono (I0.inter K).len t (Ivl.len_nonneg _) (by ivl)
      linarith
  refine compatible_of_subset (isBracketing_pairs.2 hfine.bracketing) ?_
  rintro _ ⟨_, ⟨I, hIU, hI, rfl⟩, rfl⟩
  refine ⟨fun _ => (I.lo, I.hi), fun _ => hI, fun p hp => ?_⟩
  exact Ivl.mem_iff_bet.1 (hF.mem I hIU (p ()) (Ivl.mem_iff_bet.2 (hp ())))

/-- Lemma 7.2.  Moreover `F(I)` is an `f̄(x)`-interval for every `x`-interval `I ⊆ U`. -/
theorem fbar_rel_of_intervalExt (hF : IsIntervalExt f U ω Fx) {x : Relation F}
    (hc : CompatAt f x) {I : Ivl F} (hI : x.rel I.lo I.hi) (hIU : I ⊆ U) :
    (fbar f x hc).rel (Fx I).lo (Fx I).hi :=
  ext_rel_of_box hc (I := fun _ => (I.lo, I.hi)) (fun _ => hI) fun p hp =>
    Ivl.mem_iff_bet.1 (hF.mem I hIU (p ()) (Ivl.mem_iff_bet.2 (hp ())))

variable {D : Set F}

/-- Theorem 7.2(a) (Coarse functions).  Let `R` have a prophecy `P` whose inclusive
`η/2`-halo `P'` lies in `U`.  Then for every compatible `x`, `f` is compatible at `x`,
`F(P')` is an `f̄(x)`-interval, and its length is at most `ω(|P| + η)`. -/
theorem coarse_fn (hω : IsModulus ω) (hF : IsIntervalExt f U ω Fx) {R : OracleType D} {η : F}
    (hη : 0 < η) {P : Ivl F} (hP : P ∈ R.Pro) (hPU : P.pad (η / 2) ⊆ U) :
    (Fx (P.pad (η / 2))).len ≤ ω (P.len + η) ∧
    ∀ x ∈ R.Comp η, ∃ hc : CompatAt f x,
      (fbar f x hc).rel (Fx (P.pad (η / 2))).lo (Fx (P.pad (η / 2))).hi := by
  constructor
  · have := hF.len _ hPU
    rwa [Ivl.pad_len _ (by linarith), show P.len + 2 * (η / 2) = P.len + η by ring] at this
  · intro x hx
    have hc := compatAt_of_intervalExt hω hF (hx P hP) hPU
    exact ⟨hc, fbar_rel_of_intervalExt hF hc (hx P hP) hPU⟩

/-- Theorem 7.2(a), consequence.  For every `η'' > |F(P')|`, the oracle `S_{F(P')}` is a certain
`η''`-coarse oracle whose common set contains `f̄(x)` for every compatible `x`. -/
theorem coarse_fn_single (hω : IsModulus ω) (hF : IsIntervalExt f U ω Fx) {R : OracleType D}
    {η : F} (hη : 0 < η) {P : Ivl F} (hP : P ∈ R.Pro) (hPU : P.pad (η / 2) ⊆ U) {η₀ : F}
    (hη₀ : (Fx (P.pad (η / 2))).len < η₀) :
    (single (D := Set.univ) (Fx (P.pad (η / 2))) (Ivl.in_univ _)).Coarse η₀ ∧
    (single (D := Set.univ) (Fx (P.pad (η / 2))) (Ivl.in_univ _)).Certain η₀ ∧
    ∀ x ∈ R.Comp η, ∃ hc : CompatAt f x,
      fbar f x hc ∈ (single (D := Set.univ) (Fx (P.pad (η / 2))) (Ivl.in_univ _)).Common := by
  refine ⟨single_coarse _ _ hη₀, single_certain _ _ hη₀, fun x hx => ?_⟩
  obtain ⟨hc, h⟩ := (coarse_fn hω hF hη hP hPU).2 x hx
  exact ⟨hc, by rw [single_common]; exact h⟩

variable [IsBase D]

/-- Theorem 7.2(b).  Let `R` be a proto-oracle with a prophecy `P₀` strictly inside `U`, at
distance at least `g > 0` from the ends of `U`.  Then `f` is compatible at `x_R`. -/
theorem compatAt_of_proto (hω : IsModulus ω) (hF : IsIntervalExt f U ω Fx) {R : OracleType D}
    (h : R.IsProto) {P0 : Ivl F} (hP0 : P0 ∈ R.Pro) {g : F} (hg : 0 < g)
    (h1 : U.lo + g ≤ P0.lo) (h2 : P0.hi + g ≤ U.hi) : CompatAt f (R.rel h) :=
  compatAt_of_intervalExt hω hF (OracleType.pro_rel h hP0) (by ivl)

/-- Theorem 7.2(b).  `G_f(ε) = F(G_x(t))`, with `t ≤ g` chosen so that `ω(t) < ε`, where `G_x`
returns prophecies of `R` shorter than `t`. -/
noncomputable def fnGen (hω : IsModulus ω) (hF : IsIntervalExt f U ω Fx) {R : OracleType D}
    (h : R.IsProto) {P0 : Ivl F} (hP0 : P0 ∈ R.Pro) {g : F} (hg : 0 < g)
    (h1 : U.lo + g ≤ P0.lo) (h2 : P0.hi + g ≤ U.hi) : FineGen F :=
  FineGen.ofRel (fbar f (R.rel h) (compatAt_of_proto hω hF h hP0 hg h1 h2))
    (fun ε => {K | ∃ t, 0 < t ∧ t ≤ g ∧ ω t < ε ∧ ∃ J ∈ R.Pro, J.len < t ∧ K = Fx J})
    (fun ε hε => by
      obtain ⟨t, ht, hωt⟩ := hω.small ε hε
      have hmin : 0 < min t g := lt_min ht hg
      obtain ⟨J, hJ, hJl⟩ := h.exists_short hmin
      exact ⟨_, min t g, hmin, min_le_right _ _,
        (hω.mono _ _ hmin.le (min_le_left _ _)).trans_lt hωt, J, hJ, hJl, rfl⟩)
    (fun ε hε K hK => by
      obtain ⟨t, ht, htg, hωt, J, hJ, hJl, rfl⟩ := hK
      have hm := h.pmeet J hJ P0 hP0
      have hJU : J ⊆ U := by have := J.le; have := P0.le; ivl
      have := hF.len J hJU
      have := hω.mono J.len t J.len_nonneg hJl.le
      linarith)
    (fun ε hε K hK => by
      obtain ⟨t, ht, htg, hωt, J, hJ, hJl, rfl⟩ := hK
      have hm := h.pmeet J hJ P0 hP0
      have hJU : J ⊆ U := by have := J.le; have := P0.le; ivl
      exact fbar_rel_of_intervalExt hF _ (OracleType.pro_rel h hJ) hJU)

/-- Theorem 7.2(b).  `G_f` is a fine generator of `f̄(x_R)`. -/
theorem fnGen_rel (hω : IsModulus ω) (hF : IsIntervalExt f U ω Fx) {R : OracleType D}
    (h : R.IsProto) {P0 : Ivl F} (hP0 : P0 ∈ R.Pro) {g : F} (hg : 0 < g)
    (h1 : U.lo + g ≤ P0.lo) (h2 : P0.hi + g ≤ U.hi) :
    (fnGen hω hF h hP0 hg h1 h2).rel =
      fbar f (R.rel h) (compatAt_of_proto hω hF h hP0 hg h1 h2) :=
  FineGen.ofRel_rel _ _ _ _ _

end Functions

end Oracles
