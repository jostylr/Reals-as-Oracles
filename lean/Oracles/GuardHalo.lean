import Oracles.Guarded

/-!
# Guards and halos (Proposition 11.1 of `oracles.tex`)

Over an ordered field, guarded oracles and the oracles of Part I describe the same relations.

* `FineGen.guarded` is the guarded oracle of Proposition 11.1(b), built from any fine generator;
  it is complete and has the relation of the generator.
* `GuardedType.haloOracle` is the oracle `R'(I, δ) = R(I, I_{δ/2})` of Proposition 11.1(a); it is
  a proto-oracle with the same relation, and complete when `R` is.

Two points where the formal statement differs from the text are recorded in the README: the
prophecies of `R'` are prophecies of `R`, but `R` may have more; and (a) needs `R` to answer the
same for `(a, b)` and `(b, a)`, which the text takes for granted since `a ∣ b = b ∣ a`.
-/

namespace Oracles

open Classical DedekindRelations OrderedFieldBase
open DedekindRelations.Relation (ofPoint)
open Guarded

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-! ## (b) From a fine generator to a guarded oracle -/

/-- The smaller of the distances from the ends of `I` to the ends of the guard `G`. -/
def margin (I G : F × F) : F := min (min I.1 I.2 - min G.1 G.2) (max G.1 G.2 - max I.1 I.2)

theorem margin_pos {I G : F × F} (h : IsGuard G I) : 0 < margin I G := by
  rw [isGuard_iff] at h
  unfold margin
  grind

namespace FineGen

variable (G : FineGen F)

/-- The procedure of Proposition 11.1(b): run `J = G(δ)` with `δ` the margin of the guard, and
return `(1, J)` if `J` meets `I` and `(0, J)` otherwise. -/
def gproc : GProc F := fun I K =>
  {o | ∃ J ∈ G.out (margin I K), (PMeets (J.lo, J.hi) I ∧ o = GOut.yes (J.lo, J.hi)) ∨
    (¬ PMeets (J.lo, J.hi) I ∧ o = GOut.no (J.lo, J.hi))}

theorem gproc_pro {P : F × F} (hP : P ∈ GProc.Pro G.gproc) :
    ∃ J ∈ G.outputs, P = (J.lo, J.hi) := by
  obtain ⟨I, K, hK, h | h⟩ := hP
  · obtain ⟨J, hJ, ⟨-, e⟩ | ⟨-, e⟩⟩ := h
    · exact ⟨J, ⟨_, margin_pos hK, hJ⟩, GOut.yes.inj e⟩
    · cases e
  · obtain ⟨J, hJ, ⟨-, e⟩ | ⟨-, e⟩⟩ := h
    · cases e
    · exact ⟨J, ⟨_, margin_pos hK, hJ⟩, GOut.no.inj e⟩

/-- The guarded oracle of Proposition 11.1(b). -/
def guarded : GuardedType F where
  out := G.gproc
  nonempty I K hK := by
    obtain ⟨J, hJ⟩ := G.nonempty _ (margin_pos hK)
    by_cases h : PMeets (J.lo, J.hi) I
    · exact ⟨GOut.yes (J.lo, J.hi), J, hJ, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨GOut.no (J.lo, J.hi), J, hJ, Or.inr ⟨h, rfl⟩⟩
  range_yes I K P hK h := by
    obtain ⟨J, hJ, ⟨hm, e⟩ | ⟨-, e⟩⟩ := h
    · cases e
      refine ⟨hm, ?_⟩
      have hs := G.short _ (margin_pos hK) J hJ
      have := J.le
      rw [isGuard_iff] at hK
      rw [pmeets_iff] at hm
      rw [psub_iff]
      simp only [margin, Ivl.len] at hs
      grind
    · cases e
  range_no I K P hK h := by
    obtain ⟨J, hJ, ⟨-, e⟩ | ⟨hm, e⟩⟩ := h
    · cases e
    · cases e; exact hm
  range_bare I K hK h := by
    obtain ⟨J, hJ, ⟨-, e⟩ | ⟨-, e⟩⟩ := h <;> cases e

theorem guarded_pro_iff {P : F × F} : P ∈ G.guarded.Pro ↔ ∃ J ∈ G.outputs, P = (J.lo, J.hi) := by
  refine ⟨G.gproc_pro, ?_⟩
  rintro ⟨J, ⟨ε, hε, hJ⟩, rfl⟩
  have := J.le
  have e : margin (J.lo, J.hi) (J.lo - ε, J.hi + ε) = ε := by
    simp only [margin]; grind
  refine ⟨(J.lo, J.hi), (J.lo - ε, J.hi + ε), by rw [isGuard_iff]; grind, Or.inl ?_⟩
  refine ⟨J, ?_, Or.inl ⟨by rw [pmeets_iff]; grind, rfl⟩⟩
  rw [e]; exact hJ

theorem guarded_allYes {I K : F × F}
    (h : ∀ J ∈ G.out (margin I K), PMeets (J.lo, J.hi) I) : G.guarded.AllYes I K := by
  rintro o ⟨J, hJ, ⟨-, rfl⟩ | ⟨h', -⟩⟩
  · trivial
  · exact absurd (h J hJ) h'

theorem guarded_allNo {I K : F × F}
    (h : ∀ J ∈ G.out (margin I K), ¬ PMeets (J.lo, J.hi) I) : G.guarded.AllNo I K := by
  rintro o ⟨J, hJ, ⟨h', -⟩ | ⟨-, rfl⟩⟩
  · exact absurd h' (h J hJ)
  · trivial

/-- Proposition 11.1(b).  The guarded oracle of a fine generator is complete. -/
theorem guarded_isComplete : G.guarded.IsComplete where
  existence := by
    obtain ⟨J, hJ⟩ := G.nonempty 1 one_pos
    obtain ⟨P, hP⟩ : ∃ P, P ∈ G.guarded.Pro := ⟨_, G.guarded_pro_iff.2 ⟨J, ⟨1, one_pos, hJ⟩, rfl⟩⟩
    obtain ⟨I, K, hK, h | h⟩ := hP
    · exact ⟨I, K, hK, _, h, trivial⟩
    · obtain ⟨J', hJ', ⟨-, e⟩ | ⟨hm, e⟩⟩ := h
      · cases e
      · -- the same run on its own output with any guard gives a Yes
        obtain ⟨K', hK'⟩ := exists_guard (J.lo, J.hi)
        obtain ⟨J'', hJ''⟩ := G.nonempty _ (margin_pos hK')
        have hm := G.meets _ (margin_pos hK') 1 one_pos J'' hJ'' J hJ
        have := J.le; have := J''.le
        exact ⟨(J.lo, J.hi), K', hK', GOut.yes (J''.lo, J''.hi),
          ⟨J'', hJ'', Or.inl ⟨by rw [pmeets_iff]; ivl, rfl⟩⟩, trivial⟩
  separation P hP m hm G₁ G₂ hG₁ hG₂ := by
    obtain ⟨J₀, ⟨ε, hε, hJ₀⟩, rfl⟩ := G.guarded_pro_iff.1 hP
    by_contra hcon
    rw [not_or] at hcon
    obtain ⟨h1, h2⟩ := hcon
    have e1 : ∃ J ∈ G.out (margin (J₀.lo, m) G₁), ¬ PMeets (J.lo, J.hi) (J₀.lo, m) := by
      by_contra hc; push Not at hc; exact h1 (G.guarded_allYes hc)
    have e2 : ∃ J ∈ G.out (margin (m, J₀.hi) G₂), ¬ PMeets (J.lo, J.hi) (m, J₀.hi) := by
      by_contra hc; push Not at hc; exact h2 (G.guarded_allYes hc)
    obtain ⟨J1, hJ1, hn1⟩ := e1
    obtain ⟨J2, hJ2, hn2⟩ := e2
    have m1 := G.meets _ (margin_pos hG₁) ε hε J1 hJ1 J₀ hJ₀
    have m2 := G.meets _ (margin_pos hG₂) ε hε J2 hJ2 J₀ hJ₀
    have m3 := G.meets _ (margin_pos hG₁) _ (margin_pos hG₂) J1 hJ1 J2 hJ2
    have := J1.le; have := J2.le; have := J₀.le
    rw [bet_iff_min_le_max] at hm
    rw [pmeets_iff] at hn1 hn2
    ivl
  disjointness P hP I K hIP hK hKP := by
    obtain ⟨J₀, ⟨ε, hε, hJ₀⟩, rfl⟩ := G.guarded_pro_iff.1 hP
    refine G.guarded_allNo fun J hJ hm => ?_
    have m1 := G.meets _ (margin_pos hK) ε hε J hJ J₀ hJ₀
    have hs := G.short _ (margin_pos hK) J hJ
    have := J.le; have := J₀.le
    rw [isGuard_iff] at hK
    rw [pmeets_iff] at hm hKP hIP
    simp only [margin, Ivl.len] at hs
    ivl
  certainty I K hK := by
    rintro ⟨J, hJ, ⟨-, e⟩ | ⟨-, e⟩⟩ <;> cases e
  consistency I K hK := by
    rintro ⟨P, hP, hPI⟩ ⟨o, ho, hn⟩
    obtain ⟨J₀, ⟨ε, hε, hJ₀⟩, rfl⟩ := G.guarded_pro_iff.1 hP
    refine GOut.not_yes_no (G.guarded_allYes (fun J hJ => ?_) o ho) hn
    have m1 := G.meets _ (margin_pos hK) ε hε J hJ J₀ hJ₀
    have := J.le; have := J₀.le
    rw [psub_iff] at hPI
    rw [pmeets_iff]
    ivl
  closed q hroot I hq K hK := by
    rintro ⟨o, ho, hn⟩
    refine GOut.not_yes_no (G.guarded_allYes (fun J hJ => ?_) o ho) hn
    have hqJ : PMeets (q, q) (J.lo, J.hi) := by
      by_contra hqJ
      obtain ⟨K', hK', hK'J⟩ := exists_guard_disjoint hqJ
      obtain ⟨P, hP, hPK⟩ := hroot K' hK'
      obtain ⟨J₀, ⟨ε, hε, hJ₀⟩, rfl⟩ := G.guarded_pro_iff.1 hP
      have m1 := G.meets _ (margin_pos hK) ε hε J hJ J₀ hJ₀
      have := J.le; have := J₀.le
      rw [psub_iff] at hPK
      rw [pmeets_iff] at hK'J
      ivl
    have := J.le
    rw [pmeets_iff] at hqJ ⊢
    rcases hq with rfl | rfl <;> grind

/-- Proposition 11.1(b).  The relation of the guarded oracle is the relation of the generator;
so for the Bisection generator of a proto-oracle `R` it is `x_R`. -/
theorem guarded_rel : G.guarded.rel G.guarded_isComplete.toIsProto = G.rel := by
  symm
  refine generate_unique _ ?_
  intro P hP
  obtain ⟨J, hJ, rfl⟩ := G.guarded_pro_iff.1 hP
  exact G.rel_out hJ

end FineGen

/-- Proposition 11.1(b), for the Bisection generator of a proto-oracle: a complete guarded
oracle with the relation `x_R`. -/
theorem OracleType.exists_guarded [Archimedean F] (R : OracleType (Set.univ : Set F))
    (h : R.IsProto) :
    ∃ (S : GuardedType F) (hS : S.IsComplete), S.rel hS.toIsProto = R.rel h := by
  refine ⟨(R.bisGen h).guarded, (R.bisGen h).guarded_isComplete, ?_⟩
  rw [FineGen.guarded_rel]
  symm
  refine FineGen.rel_unique _ fun J hJ => ?_
  rw [OracleType.bisGen_outputs] at hJ
  exact OracleType.pro_rel h hJ

/-! ## (a) From a guarded oracle to a halo oracle -/

/-- Read a guarded output as an output of Part I. -/
def conv : GOut F → Out F
  | GOut.yes J => Out.yes (Ivl.of J.1 J.2)
  | GOut.no J => Out.no (Ivl.of J.1 J.2)
  | GOut.bare => Out.bare
  | GOut.decline => Out.decline

theorem conv_isYes {g : GOut F} : (conv g).IsYes ↔ g.IsYes := by cases g <;> rfl

theorem conv_isNo {g : GOut F} : (conv g).IsNo ↔ g.IsNo := by cases g <;> rfl

/-- The inclusive `δ/2`-halo of `I`, as a guard. -/
def haloGuard (I : Ivl F) (δ : F) : F × F := (I.lo - δ / 2, I.hi + δ / 2)

theorem isGuard_halo (I : Ivl F) {δ : F} (hδ : 0 < δ) : IsGuard (haloGuard I δ) (I.lo, I.hi) := by
  have := I.le
  rw [isGuard_iff]
  simp only [haloGuard]
  grind

theorem isGuard_halo_of (a b : F) {δ : F} (hδ : 0 < δ) :
    IsGuard (haloGuard (Ivl.of a b) δ) (a, b) := by
  rw [isGuard_iff]
  simp only [haloGuard, Ivl.of_lo, Ivl.of_hi]
  grind

theorem Ivl.of_comm (a b : F) : Ivl.of a b = Ivl.of b a := by
  ext <;> simp [Ivl.of, min_comm, max_comm]

namespace Guarded.GuardedType

variable (R : GuardedType F)

/-- The procedure `R'(I, δ) = R(I, I_{δ/2})`. -/
def haloProc : Proc F := fun I δ => conv '' R.out (I.lo, I.hi) (haloGuard I δ)

variable {R}

theorem yes_mem_haloProc {I J' : Ivl F} {δ : F} (h : Out.yes J' ∈ R.haloProc I δ) :
    ∃ J, GOut.yes J ∈ R.out (I.lo, I.hi) (haloGuard I δ) ∧ J' = Ivl.of J.1 J.2 := by
  obtain ⟨g, hg, e⟩ := h
  cases g <;> simp only [conv, Out.yes.injEq, reduceCtorEq] at e
  exact ⟨_, hg, e.symm⟩

theorem no_mem_haloProc {I J' : Ivl F} {δ : F} (h : Out.no J' ∈ R.haloProc I δ) :
    ∃ J, GOut.no J ∈ R.out (I.lo, I.hi) (haloGuard I δ) ∧ J' = Ivl.of J.1 J.2 := by
  obtain ⟨g, hg, e⟩ := h
  cases g <;> simp only [conv, Out.no.injEq, reduceCtorEq] at e
  exact ⟨_, hg, e.symm⟩

/-- Every prophecy of `R'` is a prophecy of `R`. -/
theorem haloProc_pro {P : Ivl F} (hP : P ∈ Proc.Pro Set.univ R.haloProc) :
    ∃ J ∈ R.Pro, P = Ivl.of J.1 J.2 := by
  obtain ⟨I, δ, -, hδ, h | h⟩ := hP
  · obtain ⟨J, hJ, rfl⟩ := yes_mem_haloProc h
    exact ⟨J, ⟨_, _, isGuard_halo I hδ, Or.inl hJ⟩, rfl⟩
  · obtain ⟨J, hJ, rfl⟩ := no_mem_haloProc h
    exact ⟨J, ⟨_, _, isGuard_halo I hδ, Or.inr hJ⟩, rfl⟩

variable (R)

/-- The oracle-type `R'` of Proposition 11.1(a). -/
def haloOracle : OracleType (Set.univ : Set F) where
  out := R.haloProc
  nonempty I δ _ hδ := by
    obtain ⟨g, hg⟩ := R.nonempty _ _ (isGuard_halo I hδ)
    exact ⟨conv g, g, hg, rfl⟩
  pro_in J _ := ⟨Set.mem_univ _, Set.mem_univ _⟩
  range I δ _ hδ := by
    have hI := I.le
    refine ⟨fun J' h => ?_, fun J' h => ?_, fun h => ?_⟩
    · obtain ⟨J, hJ, rfl⟩ := yes_mem_haloProc h
      obtain ⟨h1, h2⟩ := R.range_yes _ _ J (isGuard_halo I hδ) hJ
      rw [pmeets_iff] at h1
      rw [psub_iff] at h2
      simp only [haloGuard] at h2
      constructor <;> ivl
    · obtain ⟨J, hJ, rfl⟩ := no_mem_haloProc h
      have h1 := R.range_no _ _ J (isGuard_halo I hδ) hJ
      rw [pmeets_iff] at h1
      ivl
    · obtain ⟨g, hg, e⟩ := h
      cases g <;> simp only [conv, reduceCtorEq] at e
      obtain ⟨G', hG', hno⟩ := R.range_bare _ _ (isGuard_halo I hδ) hg
      refine ⟨margin (I.lo, I.hi) G', margin_pos hG', fun P hP hh => ?_⟩
      obtain ⟨J, hJ, rfl⟩ := haloProc_pro hP
      refine hno J hJ ⟨?_, ?_⟩
      · rw [pmeets_iff]; ivl
      · rw [isGuard_iff] at hG'
        rw [psub_iff]
        obtain ⟨-, hh⟩ := hh
        simp only [margin] at hh
        ivl

variable {R}

theorem haloOracle_pro {P : Ivl F} (hP : P ∈ R.haloOracle.Pro) :
    ∃ J ∈ R.Pro, P = Ivl.of J.1 J.2 := haloProc_pro hP

/-- Running `R'` on `a ∣ b` is running `R` on the pair `(a, b)`, when `R` does not depend on the
order in which the ends of the input are given. -/
theorem haloProc_of (hsym : ∀ a b G, R.out (a, b) G = R.out (b, a) G) (a b δ : F) :
    R.haloProc (Ivl.of a b) δ = conv '' R.out (a, b) (haloGuard (Ivl.of a b) δ) := by
  unfold haloProc
  rcases le_total a b with h | h
  · rw [Ivl.of_lo, Ivl.of_hi, min_eq_left h, max_eq_right h]
  · rw [Ivl.of_lo, Ivl.of_hi, min_eq_right h, max_eq_left h, hsym]

theorem haloProc_allYes (hsym : ∀ a b G, R.out (a, b) G = R.out (b, a) G) {a b δ : F}
    (h : R.AllYes (a, b) (haloGuard (Ivl.of a b) δ)) : Proc.AllYes R.haloProc (Ivl.of a b) δ := by
  rw [Proc.AllYes, haloProc_of hsym]
  rintro _ ⟨g, hg, rfl⟩
  exact conv_isYes.2 (h g hg)

theorem haloProc_not_someNo (hsym : ∀ a b G, R.out (a, b) G = R.out (b, a) G) {a b δ : F}
    (h : ¬ R.SomeNo (a, b) (haloGuard (Ivl.of a b) δ)) :
    ¬ Proc.SomeNo R.haloProc (Ivl.of a b) δ := by
  rw [Proc.SomeNo, haloProc_of hsym]
  rintro ⟨_, ⟨g, hg, rfl⟩, hn⟩
  exact h ⟨g, hg, conv_isNo.1 hn⟩

/-- Proposition 11.1(a).  `R'` is a proto-oracle. -/
theorem IsProto.haloOracle (h : R.IsProto) (hsym : ∀ a b G, R.out (a, b) G = R.out (b, a) G) :
    R.haloOracle.IsProto where
  existence := by
    obtain ⟨P, hP⟩ := h.existence.exists_pro
    have h1 := isGuard_halo_of P.1 P.1 (δ := 1) one_pos
    have h2 := isGuard_halo_of P.1 P.2 (δ := 1) one_pos
    rcases h.separation P hP P.1 (bet_left _ _) _ _ h1 h2 with hy | hy
    · obtain ⟨g, hg⟩ := R.nonempty _ _ h1
      refine ⟨Ivl.of P.1 P.1, 1, ⟨Set.mem_univ _, Set.mem_univ _⟩, one_pos, conv g, ?_,
        conv_isYes.2 (hy g hg)⟩
      show conv g ∈ R.haloProc _ _
      rw [haloProc_of hsym]; exact ⟨g, hg, rfl⟩
    · obtain ⟨g, hg⟩ := R.nonempty _ _ h2
      refine ⟨Ivl.of P.1 P.2, 1, ⟨Set.mem_univ _, Set.mem_univ _⟩, one_pos, conv g, ?_,
        conv_isYes.2 (hy g hg)⟩
      show conv g ∈ R.haloProc _ _
      rw [haloProc_of hsym]; exact ⟨g, hg, rfl⟩
  separation δ hδ P' hP' m _ hm := by
    obtain ⟨J, hJ, rfl⟩ := haloOracle_pro hP'
    have hbet : Bet J.1 m J.2 := by rw [bet_iff_min_le_max]; ivl
    have key := h.separation J hJ m hbet _ _ (isGuard_halo_of J.1 m hδ) (isGuard_halo_of m J.2 hδ)
    show Proc.AllYes R.haloProc _ δ ∨ Proc.AllYes R.haloProc _ δ
    rcases le_total J.1 J.2 with hle | hle
    · rw [Ivl.of_lo, Ivl.of_hi, min_eq_left hle, max_eq_right hle]
      exact key.imp (haloProc_allYes hsym) (haloProc_allYes hsym)
    · rw [Ivl.of_lo, Ivl.of_hi, min_eq_right hle, max_eq_left hle, Ivl.of_comm J.2 m,
        Ivl.of_comm m J.1]
      exact key.symm.imp (haloProc_allYes hsym) (haloProc_allYes hsym)
  disjointness δ hδ P' hP' I _ hd := by
    obtain ⟨J, hJ, rfl⟩ := haloOracle_pro hP'
    have hI := I.le
    rw [Ivl.lt_dist_iff hδ.le] at hd
    have := h.disjointness J hJ (I.lo, I.hi) (haloGuard I δ)
      (by rw [pmeets_iff]; ivl) (isGuard_halo I hδ)
      (by rw [pmeets_iff]; simp only [haloGuard]; ivl)
    rintro _ ⟨g, hg, rfl⟩
    exact conv_isNo.2 (this g hg)

/-- A root of `R'` is a root of `R`. -/
theorem isRoot_of_haloOracle {q : F} (hq : R.haloOracle.IsRoot q) : R.IsRoot q := by
  intro G hG
  obtain ⟨P, hP, hh⟩ := hq (margin (q, q) G) (margin_pos hG)
  obtain ⟨J, hJ, rfl⟩ := haloOracle_pro hP
  refine ⟨J, hJ, ?_⟩
  rw [isGuard_iff] at hG
  rw [psub_iff]
  simp only [margin] at hh
  ivl

/-- Proposition 11.1(a).  If `R` is complete, so is `R'`. -/
theorem IsComplete.haloOracle (h : R.IsComplete)
    (hsym : ∀ a b G, R.out (a, b) G = R.out (b, a) G) : R.haloOracle.IsComplete where
  toIsProto := h.toIsProto.haloOracle hsym
  certainty δ hδ I _ := by
    rintro ⟨g, hg, e⟩
    cases g <;> simp only [conv, reduceCtorEq] at e
    exact h.certainty _ _ (isGuard_halo I hδ) hg
  consistency δ hδ I _ := by
    rintro ⟨P', hP', hsub⟩
    obtain ⟨J, hJ, rfl⟩ := haloOracle_pro hP'
    have hI := I.le
    have := h.consistency (I.lo, I.hi) (haloGuard I δ) (isGuard_halo I hδ)
      ⟨J, hJ, by rw [psub_iff]; ivl⟩
    rintro ⟨_, ⟨g, hg, rfl⟩, hn⟩
    exact this ⟨g, hg, conv_isNo.1 hn⟩
  closed q _ hroot b _ δ hδ :=
    haloProc_not_someNo hsym
      (h.closed q (isRoot_of_haloOracle hroot) (q, b) (Or.inl rfl) _ (isGuard_halo_of q b hδ))

/-- Proposition 11.1(a).  `R'` and `R` have the same relation. -/
theorem haloOracle_rel [Archimedean F] (h : R.IsProto)
    (hsym : ∀ a b G, R.out (a, b) G = R.out (b, a) G) :
    R.haloOracle.rel (h.haloOracle hsym) = R.rel h := by
  symm
  refine OracleType.rel_unique _ fun P hP => ?_
  obtain ⟨J, hJ, rfl⟩ := haloOracle_pro hP
  have hrel := pro_rel h hJ
  rcases le_total J.1 J.2 with hle | hle
  · rw [Ivl.of_lo, Ivl.of_hi, min_eq_left hle, max_eq_right hle]; exact hrel
  · rw [Ivl.of_lo, Ivl.of_hi, min_eq_right hle, max_eq_left hle]
    exact (R.rel h).isBetRel.symm hrel

end Guarded.GuardedType

/-! ## The prophecies of `R'` can be fewer than those of `R`

Proposition 11.1(a) says `R'` has "the same prophecies" as `R`.  The following guarded
proto-oracle of `0` returns `0 ∣ 0` when the guard is a symmetric halo of the input and a longer
interval otherwise, so `R'` only ever sees `0 ∣ 0`. -/

/-- The upper end of the prophecy returned by `lopsided`. -/
noncomputable def lopT (I G : F × F) : F :=
  if min I.1 I.2 - min G.1 G.2 = max G.1 G.2 - max I.1 I.2 then 0 else max G.1 G.2 / 2

/-- A guarded oracle of `0` whose answer depends on whether the guard is symmetric. -/
noncomputable def lopsided : GuardedType F where
  out I G := if min I.1 I.2 ≤ 0 ∧ 0 ≤ max I.1 I.2 then {GOut.yes (0, lopT I G)}
    else {GOut.no (0, 0)}
  nonempty I G _ := by split_ifs <;> exact Set.singleton_nonempty _
  range_yes I G J hG h := by
    rw [isGuard_iff] at hG
    split_ifs at h with hc
    · cases Set.mem_singleton_iff.1 h
      rw [pmeets_iff, psub_iff]
      simp only [lopT]
      split_ifs <;> grind
    · cases Set.mem_singleton_iff.1 h
  range_no I G J hG h := by
    split_ifs at h with hc
    · cases Set.mem_singleton_iff.1 h
    · cases Set.mem_singleton_iff.1 h
      rw [pmeets_iff]; grind
  range_bare I G hG h := by
    split_ifs at h <;> cases Set.mem_singleton_iff.1 h

theorem lopsided_pro {P : F × F} (hP : P ∈ (lopsided (F := F)).Pro) : P.1 = 0 ∧ 0 ≤ P.2 := by
  obtain ⟨I, G, hG, h | h⟩ := hP
  · change GOut.yes P ∈ (if _ then _ else _) at h
    rw [isGuard_iff] at hG
    split_ifs at h with hc
    · cases Set.mem_singleton_iff.1 h
      simp only [lopT]
      split_ifs <;> grind
    · cases Set.mem_singleton_iff.1 h
  · change GOut.no P ∈ (if _ then _ else _) at h
    split_ifs at h with hc
    · cases Set.mem_singleton_iff.1 h
    · cases Set.mem_singleton_iff.1 h; simp

theorem lopsided_isProto : (lopsided (F := F)).IsProto where
  existence := by
    refine ⟨(0, 0), (-1, 1), by rw [isGuard_iff]; grind, GOut.yes (0, lopT (0, 0) (-1, 1)), ?_,
      trivial⟩
    show _ ∈ (if _ then _ else _)
    rw [ite_eq_left (by simp)]; rfl
  separation P hP m hm G₁ G₂ hG₁ hG₂ := by
    obtain ⟨h1, h2⟩ := lopsided_pro hP
    rw [bet_iff_min_le_max] at hm
    left
    intro o ho
    change o ∈ (if _ then _ else _) at ho
    rw [ite_eq_left (by grind)] at ho
    cases Set.mem_singleton_iff.1 ho; trivial
  disjointness J hJ I G hIJ hG hGJ := by
    obtain ⟨h1, h2⟩ := lopsided_pro hJ
    rw [pmeets_iff] at hIJ
    intro o ho
    change o ∈ (if _ then _ else _) at ho
    rw [ite_eq_right (by grind)] at ho
    cases Set.mem_singleton_iff.1 ho; trivial

theorem lopsided_sym (a b : F) (G : F × F) :
    (lopsided (F := F)).out (a, b) G = lopsided.out (b, a) G := by
  simp only [lopsided, lopT, min_comm a b, max_comm a b]

/-- `0 ∣ 1` is a prophecy of `lopsided`, but every prophecy of its `R'` is `0 ∣ 0`. -/
theorem lopsided_counterexample :
    ((0 : F), (1 : F)) ∈ (lopsided (F := F)).Pro ∧
      ∀ P ∈ (lopsided (F := F)).haloOracle.Pro, P = Ivl.pt 0 := by
  constructor
  · refine ⟨(0, 0), (-1, 2), by rw [isGuard_iff]; grind, Or.inl ?_⟩
    show _ ∈ (if _ then _ else _)
    rw [ite_eq_left (by simp)]
    have : lopT ((0 : F), (0 : F)) (-1, 2) = 1 := by
      simp only [lopT]; rw [ite_eq_right (by grind)]; grind
    rw [this]; rfl
  · rintro P ⟨I, δ, -, hδ, h | h⟩
    · obtain ⟨J, hJ, rfl⟩ := Guarded.GuardedType.yes_mem_haloProc h
      change GOut.yes J ∈ (if _ then _ else _) at hJ
      split_ifs at hJ with hc
      · cases Set.mem_singleton_iff.1 hJ
        have hI := I.le
        have : lopT (I.lo, I.hi) (haloGuard I δ) = 0 := by
          unfold lopT; exact ite_eq_left (by simp only [haloGuard]; grind)
        ext <;> simp [Ivl.of, Ivl.pt, this]
      · cases Set.mem_singleton_iff.1 hJ
    · obtain ⟨J, hJ, rfl⟩ := Guarded.GuardedType.no_mem_haloProc h
      change GOut.no J ∈ (if _ then _ else _) at hJ
      split_ifs at hJ with hc
      · cases Set.mem_singleton_iff.1 hJ
      · cases Set.mem_singleton_iff.1 hJ
        ext <;> simp [Ivl.of, Ivl.pt]

end Oracles
