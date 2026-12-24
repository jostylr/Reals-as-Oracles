import Oracles.Bases

/-!
# Examples of oracles (Sections 3.5 and 4.4 of `oracles.tex`)

* The singular, halo and random halo oracles of a rational.
* Testing oracles: a sign test on an interval, and the `n`-th root as an instance.
* The Goldbach constant: a fine family whose relation is rooted at `0` exactly when a given set
  of numbers is empty.

Newton's method and the series for `e` are in `Newton.lean`, the Collatz bounds in `Revision.lean`.
-/

namespace Oracles

open Classical DedekindRelations OrderedFieldBase
open DedekindRelations.Relation (ofPoint)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

theorem ofPoint_rel_iff {q : F} {I : Ivl F} : (ofPoint q).rel I.lo I.hi ↔ q ∈ I := by
  rw [rel_iff I, ofPoint_le, ofPoint_le]; rfl

/-! ## Rationals -/

/-- The singular oracle of `q`, as a fine generator: it always returns `q ∣ q`. -/
noncomputable def singular (q : F) : FineGen F :=
  FineGen.ofRel (ofPoint q) (fun _ => {Ivl.pt q}) (fun _ _ => ⟨_, rfl⟩)
    (fun ε hε J hJ => by rw [Set.mem_singleton_iff.1 hJ]; ivl)
    (fun ε hε J hJ => by rw [Set.mem_singleton_iff.1 hJ]; exact ofPoint_rel_iff.2 (by ivl))

/-- The halo oracle of `q`: it returns the inclusive `δ/3`-halo of `q`. -/
noncomputable def haloGen (q : F) : FineGen F :=
  FineGen.ofRel (ofPoint q) (fun ε => {Ivl.of (q - ε / 3) (q + ε / 3)}) (fun _ _ => ⟨_, rfl⟩)
    (fun ε hε J hJ => by rw [Set.mem_singleton_iff.1 hJ]; ivl)
    (fun ε hε J hJ => by rw [Set.mem_singleton_iff.1 hJ]; exact ofPoint_rel_iff.2 (by ivl))

/-- The random halo oracle of `q`: it returns the inclusive `r`-halo of `q` for some
`0 < r < δ/3`. -/
noncomputable def randomHalo (q : F) : FineGen F :=
  FineGen.ofRel (ofPoint q) (fun ε => {K | ∃ r, 0 < r ∧ r < ε / 3 ∧ K = Ivl.of (q - r) (q + r)})
    (fun ε hε => ⟨_, ε / 6, by linarith, by linarith, rfl⟩)
    (fun ε hε J hJ => by obtain ⟨r, h1, h2, rfl⟩ := hJ; ivl)
    (fun ε hε J hJ => by obtain ⟨r, h1, h2, rfl⟩ := hJ; exact ofPoint_rel_iff.2 (by ivl))

theorem singular_rel (q : F) : (singular q).rel = ofPoint q := FineGen.ofRel_rel _ _ _ _ _

theorem haloGen_rel (q : F) : (haloGen q).rel = ofPoint q := FineGen.ofRel_rel _ _ _ _ _

theorem randomHalo_rel (q : F) : (randomHalo q).rel = ofPoint q := FineGen.ofRel_rel _ _ _ _ _

/-- The only prophecy of the singular oracle is `q ∣ q`. -/
theorem singular_outputs (q : F) : (singular q).outputs = {Ivl.pt q} := by
  ext J
  constructor
  · rintro ⟨ε, hε, hJ⟩; exact hJ
  · intro hJ; exact ⟨1, one_pos, hJ⟩

/-- No prophecy of the halo oracle has `q` as an end. -/
theorem haloGen_not_end (q : F) {J : Ivl F} (hJ : J ∈ (haloGen q).outputs) :
    J.lo ≠ q ∧ J.hi ≠ q := by
  obtain ⟨ε, hε, hJ⟩ := hJ
  rw [Set.mem_singleton_iff.1 hJ]
  constructor <;> ivl

theorem in_univ (G : FineGen F) : G.In (Set.univ : Set F) := fun J _ => J.in_univ

/-- The singular, halo and random halo oracles are complete oracles of `q`, with relation
`q̄`; so is the reflexive oracle (`reflexive_isComplete`, `reflexive_rel`). -/
theorem rational_examples [Archimedean F] (q : F) :
    (FineGen.oracle (in_univ (singular q))).IsComplete ∧
    (FineGen.oracle (in_univ (haloGen q))).IsComplete ∧
    (FineGen.oracle (in_univ (randomHalo q))).IsComplete ∧
    (FineGen.oracle (in_univ (singular q))).rel (FineGen.oracle_isComplete _).toIsProto
      = ofPoint q ∧
    (FineGen.oracle (in_univ (haloGen q))).rel (FineGen.oracle_isComplete _).toIsProto
      = ofPoint q ∧
    (FineGen.oracle (in_univ (randomHalo q))).rel (FineGen.oracle_isComplete _).toIsProto
      = ofPoint q :=
  ⟨FineGen.oracle_isComplete _, FineGen.oracle_isComplete _, FineGen.oracle_isComplete _,
    (FineGen.oracle_rel _).trans (singular_rel q), (FineGen.oracle_rel _).trans (haloGen_rel q),
    (FineGen.oracle_rel _).trans (randomHalo_rel q)⟩

/-- For the random halo oracle the same input can produce both a Yes and a No. -/
theorem randomHalo_yes_and_no (q : F) :
    ∃ (I : Ivl F) (o₁ o₂ : Out F),
      o₁ ∈ (FineGen.oracle (in_univ (randomHalo q))).out I 1 ∧
      o₂ ∈ (FineGen.oracle (in_univ (randomHalo q))).out I 1 ∧ o₁.IsYes ∧ o₂.IsNo := by
  refine ⟨Ivl.pt (q + 1 / 6), Out.yes (Ivl.of (q - 1 / 4) (q + 1 / 4)),
    Out.no (Ivl.of (q - 1 / 12) (q + 1 / 12)), ?_, ?_, trivial, trivial⟩
  · exact (FineGen.yes_mem_proc _).2 ⟨⟨1 / 4, by norm_num, by norm_num, rfl⟩, by ivl⟩
  · exact (FineGen.no_mem_proc _).2 ⟨⟨1 / 12, by norm_num, by norm_num, rfl⟩, by ivl⟩

/-! ## Testing oracles -/

section Testing

variable (f : F → F) (AB : Ivl F)

/-- An `f`-zero interval: the values of `f` at its ends have opposite signs, or one is zero. -/
def ZeroIvl (I : Ivl F) : Prop := f I.lo * f I.hi ≤ 0

/-- The intersection of the inclusive `δ/2`-halo of `I` with `A ∣ B` (when they intersect). -/
def testK (I : Ivl F) (δ : F) : Ivl F :=
  if h : max (I.lo - δ / 2) AB.lo ≤ min (I.hi + δ / 2) AB.hi then ⟨_, _, h⟩ else AB

/-- The testing procedure. -/
noncomputable def testProc : Proc F := fun I δ =>
  if I.Meets AB ∧ ZeroIvl f (testK AB I δ) then {Out.yes (testK AB I δ)} else {Out.bare}

/-- The assumptions on `f` and `A ∣ B`. -/
structure TestHyp : Prop where
  start : ZeroIvl f AB
  disjoint : ∀ I J : Ivl F, I ⊆ AB → J ⊆ AB → ZeroIvl f I → ZeroIvl f J → I.Meets J
  mono : ∀ I J : Ivl F, I ⊆ J → J ⊆ AB → ZeroIvl f I → ZeroIvl f J

variable {f AB}

theorem testK_spec {I : Ivl F} {δ : F} (hδ : 0 < δ) (hm : I.Meets AB) :
    (testK AB I δ).lo = max (I.lo - δ / 2) AB.lo ∧
      (testK AB I δ).hi = min (I.hi + δ / 2) AB.hi := by
  have hI := I.le; have hAB := AB.le
  have h : max (I.lo - δ / 2) AB.lo ≤ min (I.hi + δ / 2) AB.hi := by ivl
  unfold testK
  rw [dite_eq_left h]
  exact ⟨rfl, rfl⟩

theorem zero_split {a m b : F} (h : f a * f b ≤ 0) : f a * f m ≤ 0 ∨ f m * f b ≤ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  have h3 := mul_pos h1 h2
  have h4 := mul_nonpos_of_nonpos_of_nonneg h (mul_self_nonneg (f m))
  nlinarith

theorem testProc_pro {P : Ivl F} (hP : P ∈ Proc.Pro Set.univ (testProc f AB)) :
    ZeroIvl f P ∧ P ⊆ AB := by
  obtain ⟨I, δ, -, hδ, h | h⟩ := hP
  · simp only [testProc] at h
    split_ifs at h with hc
    · cases Set.mem_singleton_iff.1 h
      obtain ⟨h1, h2⟩ := testK_spec hδ hc.1
      exact ⟨hc.2, by ivl⟩
    · cases Set.mem_singleton_iff.1 h
  · simp only [testProc] at h
    split_ifs at h <;> cases Set.mem_singleton_iff.1 h

theorem testProc_yes (H : TestHyp f AB) {I J : Ivl F} {δ : F} (hδ : 0 < δ) (hJ : ZeroIvl f J)
    (hJAB : J ⊆ AB) (hJI : J ⊆ I.pad (δ / 2)) (hm : I.Meets AB) :
    testProc f AB I δ = {Out.yes (testK AB I δ)} := by
  obtain ⟨h1, h2⟩ := testK_spec hδ hm
  have hJ' := J.le
  have : ZeroIvl f (testK AB I δ) := H.mono J _ (by ivl) (by ivl) hJ
  simp only [testProc, ite_eq_left (And.intro hm this)]

/-- The testing oracle. -/
noncomputable def testOracle (H : TestHyp f AB) : OracleType (Set.univ : Set F) where
  out := testProc f AB
  nonempty I δ _ _ := by
    simp only [testProc]; split_ifs <;> exact Set.singleton_nonempty _
  pro_in J _ := J.in_univ
  range I δ _ hδ := by
    refine ⟨fun J h => ?_, fun J h => ?_, fun h => ?_⟩
    · simp only [testProc] at h
      split_ifs at h with hc
      · cases Set.mem_singleton_iff.1 h
        obtain ⟨h1, h2⟩ := testK_spec hδ hc.1
        have := I.le; have := AB.le
        constructor <;> ivl
      · cases Set.mem_singleton_iff.1 h
    · simp only [testProc] at h
      split_ifs at h <;> cases Set.mem_singleton_iff.1 h
    · by_cases hm : I.Meets AB
      · refine ⟨δ / 2, by linarith, fun P hP hh => ?_⟩
        obtain ⟨hZ, hPAB⟩ := testProc_pro hP
        have hP' := P.le
        rw [testProc_yes H hδ hZ hPAB (by ivl) hm] at h
        cases Set.mem_singleton_iff.1 h
      · refine ⟨1, one_pos, fun P hP hh => ?_⟩
        obtain ⟨hZ, hPAB⟩ := testProc_pro hP
        exact hm (by ivl)

theorem testOracle_pro (H : TestHyp f AB) {P : Ivl F} (hP : P ∈ (testOracle H).Pro) :
    ZeroIvl f P ∧ P ⊆ AB := testProc_pro hP

theorem testOracle_allYes (H : TestHyp f AB) {I J : Ivl F} {δ : F} (hδ : 0 < δ)
    (hJ : ZeroIvl f J) (hJAB : J ⊆ AB) (hJI : J ⊆ I.pad (δ / 2)) (hm : I.Meets AB) :
    Proc.AllYes (testOracle H).out I δ := by
  intro o ho
  change o ∈ testProc f AB I δ at ho
  rw [testProc_yes H hδ hJ hJAB hJI hm] at ho
  cases Set.mem_singleton_iff.1 ho; trivial

/-- Section 4.4, testing oracles.  The testing procedure is a complete oracle. -/
theorem testOracle_isComplete (H : TestHyp f AB) : (testOracle H).IsComplete where
  existence := by
    have hAB := AB.le
    have hm : AB.Meets AB := by ivl
    obtain ⟨o, ho⟩ := (testOracle H).nonempty AB 1 AB.in_univ one_pos
    exact ⟨AB, 1, AB.in_univ, one_pos, o, ho,
      testOracle_allYes H one_pos H.start (by ivl) (by ivl) hm o ho⟩
  separation δ hδ P hP m _ hm := by
    obtain ⟨hZ, hPAB⟩ := testOracle_pro H hP
    have hP' := P.le
    have e1 : Ivl.of P.lo m = ⟨P.lo, m, hm.1⟩ := by ext <;> simp [Ivl.of, hm.1]
    have e2 : Ivl.of m P.hi = ⟨m, P.hi, hm.2⟩ := by ext <;> simp [Ivl.of, hm.2]
    rw [e1, e2]
    rcases zero_split (m := m) hZ with h | h
    · left
      exact testOracle_allYes H hδ (J := ⟨P.lo, m, hm.1⟩) h (by ivl) (by ivl) (by ivl)
    · right
      exact testOracle_allYes H hδ (J := ⟨m, P.hi, hm.2⟩) h (by ivl) (by ivl) (by ivl)
  disjointness δ hδ P hP I _ hd := by
    obtain ⟨hZ, hPAB⟩ := testOracle_pro H hP
    rw [Ivl.lt_dist_iff hδ.le] at hd
    intro o ho
    change o ∈ testProc f AB I δ at ho
    simp only [testProc] at ho
    split_ifs at ho with hc
    · exfalso
      obtain ⟨h1, h2⟩ := testK_spec hδ hc.1
      have hK := (testK AB I δ).le
      have := H.disjoint _ P (by ivl) hPAB hc.2 hZ
      have := I.le; have := P.le
      ivl
    · cases Set.mem_singleton_iff.1 ho; trivial
  certainty δ hδ I _ := by
    intro h
    change _ ∈ testProc f AB I δ at h
    simp only [testProc] at h
    split_ifs at h <;> cases Set.mem_singleton_iff.1 h
  consistency δ hδ I _ := by
    rintro ⟨P, hP, hPI⟩ ⟨o, ho, hn⟩
    obtain ⟨hZ, hPAB⟩ := testOracle_pro H hP
    have := P.le
    exact Out.not_yes_no
      (testOracle_allYes H hδ hZ hPAB (by ivl) (by ivl) o ho) hn
  closed q _ hroot b _ δ hδ := by
    rintro ⟨o, ho, hn⟩
    obtain ⟨P, hP, hh⟩ := hroot (δ / 2) (by linarith)
    obtain ⟨hZ, hPAB⟩ := testOracle_pro H hP
    have hP' := P.le
    have hq : q ∈ AB := by
      by_contra hq
      have hd : 0 < (Ivl.pt q).dist AB := by have := AB.le; ivl
      obtain ⟨P', hP', hh'⟩ := hroot _ hd
      obtain ⟨-, hP'AB⟩ := testOracle_pro H hP'
      have := P'.le; have := AB.le
      ivl
    exact Out.not_yes_no
      (testOracle_allYes H hδ hZ hPAB (by ivl) (by ivl) o ho) hn

/-- A function that is strictly increasing on `A ∣ B` with `f(A) ≤ 0 ≤ f(B)` satisfies the
assumptions. -/
theorem testHyp_of_strictMono (hf : ∀ s t, s ∈ AB → t ∈ AB → s < t → f s < f t)
    (h0 : f AB.lo ≤ 0) (h1 : 0 ≤ f AB.hi) : TestHyp f AB := by
  have hle : ∀ s t, s ∈ AB → t ∈ AB → s ≤ t → f s ≤ f t := by
    intro s t hs ht hst
    rcases eq_or_lt_of_le hst with rfl | h
    · exact le_rfl
    · exact (hf s t hs ht h).le
  have key : ∀ I : Ivl F, I ⊆ AB → (ZeroIvl f I ↔ f I.lo ≤ 0 ∧ 0 ≤ f I.hi) := by
    intro I hI
    have hI' := I.le
    have := hle I.lo I.hi (by ivl) (by ivl) hI'
    constructor
    · intro hZ
      unfold ZeroIvl at hZ
      constructor
      · by_contra hc; push Not at hc
        have := mul_pos hc (hc.trans_le this); linarith
      · by_contra hc; push Not at hc
        have := mul_pos_of_neg_of_neg (this.trans_lt hc) hc; linarith
    · rintro ⟨ha, hb⟩; exact mul_nonpos_of_nonpos_of_nonneg ha hb
  have hAB := AB.le
  refine ⟨(key AB (by ivl)).2 ⟨h0, h1⟩, fun I J hI hJ hZI hZJ => ?_, fun I J hIJ hJ hZ => ?_⟩
  · have hI' := I.le; have hJ' := J.le
    obtain ⟨a1, a2⟩ := (key I hI).1 hZI
    obtain ⟨b1, b2⟩ := (key J hJ).1 hZJ
    by_contra hm
    have hm' : I.hi < J.lo ∨ J.hi < I.lo := by ivl
    rcases hm' with h | h
    · have := hf I.hi J.lo (by ivl) (by ivl) h; linarith
    · have := hf J.hi I.lo (by ivl) (by ivl) h; linarith
  · have hI' := I.le; have hJ' := J.le
    have hIAB : I ⊆ AB := by ivl
    obtain ⟨a1, a2⟩ := (key I hIAB).1 hZ
    refine (key J hJ).2 ⟨?_, ?_⟩
    · have := hle J.lo I.lo (by ivl) (by ivl) (by ivl); linarith
    · have := hle I.hi J.hi (by ivl) (by ivl) (by ivl); linarith

/-- The `n`-th root test: `f(t) = t^n - q` on `0 ∣ max(q, 1)`. -/
theorem testHyp_root {n : ℕ} (hn : n ≠ 0) {q : F} (hq : 0 ≤ q) :
    TestHyp (fun t => t ^ n - q) ⟨0, max q 1, le_max_of_le_right zero_le_one⟩ := by
  refine testHyp_of_strictMono (fun s t hs ht hst => ?_) ?_ ?_
  · have : s ^ n < t ^ n := pow_lt_pow_left₀ hst hs.1 hn
    linarith
  · simp [hn, hq]
  · have h1 : (1 : F) ≤ max q 1 := le_max_right _ _
    have := le_self_pow₀ h1 hn
    have := le_max_left q 1
    show 0 ≤ max q 1 ^ n - q
    linarith

end Testing

/-- The relation of the `n`-th root testing oracle is the `n`-th root of `q`. -/
theorem testOracle_root_rel {n : ℕ} (hn : n ≠ 0) {q : ℚ} (hq : 0 < q) :
    (testOracle (testHyp_root hn hq.le)).rel (testOracle_isComplete _).toIsProto = nthRoot n q := by
  symm
  refine OracleType.rel_unique _ fun P hP => ?_
  obtain ⟨hZ, hPAB⟩ := testOracle_pro _ hP
  have hP' := P.le
  have h0 : 0 ≤ P.lo := hPAB.1
  have hpow : P.lo ^ n ≤ P.hi ^ n := pow_le_pow_left₀ h0 hP' n
  rw [nthRoot_rel hn hq, max_eq_right h0, max_eq_right (h0.trans hP'), bet_iff_le]
  left
  unfold ZeroIvl at hZ
  constructor
  · by_contra hc; push Not at hc
    have := mul_pos (show 0 < P.lo ^ n - q by linarith) (show 0 < P.hi ^ n - q by linarith)
    linarith
  · by_contra hc; push Not at hc
    have := mul_pos_of_neg_of_neg (show P.lo ^ n - q < 0 by linarith)
      (show P.hi ^ n - q < 0 by linarith)
    linarith

/-! ## The Goldbach constant -/

section Goldbach

variable (G : Set ℕ)

/-- `s_N = Σ_{n ∈ G, n ≤ N} 10^{-n}`. -/
noncomputable def gs (N : ℕ) : ℚ :=
  ∑ n ∈ Finset.range (N + 1), if n ∈ G then (10⁻¹ : ℚ) ^ n else 0

/-- `J_N = s_N ∣ (s_N + 10^{-N}/9)`. -/
noncomputable def gJ (N : ℕ) : Ivl ℚ :=
  ⟨gs G N, gs G N + (10⁻¹ : ℚ) ^ N / 9, by
    have : (0 : ℚ) ≤ (10⁻¹ : ℚ) ^ N / 9 := by positivity
    linarith⟩

theorem gs_succ (N : ℕ) :
    gs G (N + 1) = gs G N + if N + 1 ∈ G then (10⁻¹ : ℚ) ^ (N + 1) else 0 :=
  Finset.sum_range_succ _ _

theorem gJ_succ (N : ℕ) : gJ G (N + 1) ⊆ gJ G N := by
  have ht : (0 : ℚ) ≤ (10⁻¹ : ℚ) ^ N := by positivity
  have e : (10⁻¹ : ℚ) ^ (N + 1) = (10⁻¹ : ℚ) ^ N / 10 := by rw [pow_succ]; ring
  constructor
  · show gs G N ≤ gs G (N + 1)
    rw [gs_succ]; split_ifs <;> [(rw [e]; linarith); simp]
  · show gs G (N + 1) + (10⁻¹ : ℚ) ^ (N + 1) / 9 ≤ gs G N + (10⁻¹ : ℚ) ^ N / 9
    rw [gs_succ, e]; split_ifs <;> linarith

/-- Every `J_M` with `M ≥ N` lies in `J_N`. -/
theorem gJ_mono {N M : ℕ} (h : N ≤ M) : gJ G M ⊆ gJ G N := by
  induction M, h using Nat.le_induction with
  | base => exact ⟨le_rfl, le_rfl⟩
  | succ M _ ih => have := gJ_succ G M; ivl

/-- The `J_N` form a fine family. -/
theorem gJ_fine : Fine (Set.range (gJ G)) := by
  refine ⟨?_, fun ε hε => ?_⟩
  · rintro _ ⟨N, rfl⟩ _ ⟨M, rfl⟩
    have h1 := (gJ G N).le; have h2 := (gJ G M).le
    rcases le_total N M with h | h
    · have := gJ_mono G h; ivl
    · have := gJ_mono G h; ivl
  · obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (show (10⁻¹ : ℚ) < 1 by norm_num)
    refine ⟨gJ G N, ⟨N, rfl⟩, ?_⟩
    have ht : (0 : ℚ) ≤ (10⁻¹ : ℚ) ^ N := by positivity
    show gs G N + (10⁻¹ : ℚ) ^ N / 9 - gs G N < ε
    linarith

/-- The constant `x_G`. -/
noncomputable def gConst : Relation ℚ := gen (Set.range (gJ G)) (gJ_fine G).bracketing

theorem gs_pos {n N : ℕ} (hn : n ∈ G) (hN : n ≤ N) : 0 < gs G N := by
  have h1 : (if n ∈ G then (10⁻¹ : ℚ) ^ n else 0) ≤ gs G N :=
    Finset.single_le_sum (f := fun n => if n ∈ G then (10⁻¹ : ℚ) ^ n else 0)
      (fun i _ => by split_ifs <;> positivity) (Finset.mem_range.2 (by omega))
  rw [ite_eq_left hn] at h1
  have : (0 : ℚ) < (10⁻¹ : ℚ) ^ n := by positivity
  linarith

theorem gs_empty (h : G = ∅) (N : ℕ) : gs G N = 0 := by
  subst h; simp [gs]

/-- `0 ∣ 0` is an `x_G`-interval exactly when `G` is empty. -/
theorem gConst_isRoot_zero : (gConst G).IsRoot 0 ↔ G = ∅ := by
  have key := gen_rel (gJ_fine G).bracketing (I := Ivl.pt 0)
  constructor
  · intro h
    have h' := key.1 h
    by_contra hne
    obtain ⟨n, hn⟩ := Set.ne_empty_iff_nonempty.1 hne
    have := h' _ ⟨n, rfl⟩
    have hp := gs_pos G hn le_rfl
    have : (gJ G n).lo = gs G n := rfl
    ivl
  · intro h
    refine key.2 ?_
    rintro _ ⟨N, rfl⟩
    have h1 : (gJ G N).lo = 0 := gs_empty G h N
    have h2 := (gJ G N).le
    ivl

/-- `1` is never the root, when `0 ∉ G`. -/
theorem gConst_not_isRoot_one (h0 : 0 ∉ G) : ¬ (gConst G).IsRoot 1 := by
  intro h
  have := root_mem h (mem_gen (gJ_fine G).bracketing ⟨0, rfl⟩)
  have h2 : (gJ G 0).hi = 0 + 1 / 9 := by
    show gs G 0 + (10⁻¹ : ℚ) ^ 0 / 9 = _
    simp [gs, h0]
  have : (1 : ℚ) ≤ (gJ G 0).hi := this.2
  rw [h2] at this
  norm_num at this

/-- The certification search for `0 ∣ 1` stops exactly when `G` is not empty: for any
proto-oracle with relation `x_G` and any sequence of its prophecies with `|P n| < 1/(n+1)`. -/
theorem gConst_search (h0 : 0 ∉ G) {R : OracleType (Set.univ : Set ℚ)} (h : R.IsProto)
    (hx : R.rel h = gConst G) {P : ℕ → Ivl ℚ} (hP : ∀ n, P n ∈ R.Pro)
    (hlen : ∀ n, (P n).len < 1 / (n + 1)) :
    (∃ n, (P n).StrictIn ⟨0, 1, zero_le_one⟩ ∨ ¬ (P n).Meets ⟨0, 1, zero_le_one⟩) ↔
      G.Nonempty := by
  rw [OracleType.certification h _ hP hlen, hx, ← Set.ne_empty_iff_nonempty]
  show ¬ (gConst G).IsRoot 0 ∧ ¬ (gConst G).IsRoot 1 ↔ _
  rw [Ne, ← gConst_isRoot_zero]
  exact ⟨fun h => h.1, fun h => ⟨h, gConst_not_isRoot_one G h0⟩⟩

/-- The even numbers `n ≥ 4` that are not sums of two primes. -/
def goldbachSet : Set ℕ := {n | 4 ≤ n ∧ Even n ∧ ¬ ∃ p q, p.Prime ∧ q.Prime ∧ p + q = n}

/-- The Goldbach constant is `0̄` exactly when the Goldbach conjecture holds. -/
theorem goldbach_iff :
    (gConst goldbachSet).IsRoot 0 ↔
      ∀ n, 4 ≤ n → Even n → ∃ p q, p.Prime ∧ q.Prime ∧ p + q = n := by
  rw [gConst_isRoot_zero, Set.eq_empty_iff_forall_notMem]
  constructor
  · intro h n h4 he
    by_contra hc
    exact h n ⟨h4, he, hc⟩
  · rintro h n ⟨h4, he, hc⟩
    exact hc (h n h4 he)

end Goldbach

end Oracles
