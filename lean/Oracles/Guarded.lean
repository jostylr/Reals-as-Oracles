import Oracles.Graded

/-!
# Oracles without distance (Section 11 of `oracles_short.tex`)

Here the base is any linear dense betweenness space that is unblocked.  There is no order in
the statements, so an interval is given by a pair of ends in either order, as in
`DedekindRelations`.  Proofs choose an orientation, as the paper's proof does.

A procedure on pairs could in principle treat `(a, b)` and `(b, a)` differently.  The
properties below are stated so that the theorems hold for every such procedure; the only place
this shows is Closed, which is asked of an interval having the root as either end.
-/

namespace Oracles

open Classical DedekindRelations
open DedekindRelations.Relation (ofPoint)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Guarded

variable {Q : Type*} [LinearBetweenness Q]

/-- The core outputs of a guarded oracle-type. -/
inductive GOut (Q : Type*) where
  | yes (J : Q × Q)
  | no (J : Q × Q)
  | bare
  | decline

namespace GOut

/-- The first entry is `1`. -/
def IsYes : GOut Q → Prop
  | yes _ => True
  | _ => False

/-- The first entry is `0`. -/
def IsNo : GOut Q → Prop
  | no _ => True
  | bare => True
  | _ => False

theorem IsYes.exists {o : GOut Q} (h : o.IsYes) : ∃ J, o = yes J := by
  cases o <;> simp [IsYes] at h; exact ⟨_, rfl⟩

theorem not_yes_no {o : GOut Q} (h : o.IsYes) (h' : o.IsNo) : False := by
  cases o <;> simp [IsYes, IsNo] at h h'

theorem isYes_of {o : GOut Q} (h : ¬ o.IsNo) (h' : o ≠ decline) : o.IsYes := by
  cases o <;> simp [IsYes, IsNo] at h h' ⊢

end GOut

/-- The intervals `I` and `J` intersect. -/
def PMeets (I J : Q × Q) : Prop := ∃ m, Bet I.1 m I.2 ∧ Bet J.1 m J.2

/-- `I ⊆ J`. -/
def PSub (I J : Q × Q) : Prop := ∀ m, Bet I.1 m I.2 → Bet J.1 m J.2

/-- `G` is a guard of `I`: it contains `I`, and neither end of `G` lies in `I`. -/
def IsGuard (G I : Q × Q) : Prop := PSub I G ∧ ¬ Bet I.1 G.1 I.2 ∧ ¬ Bet I.1 G.2 I.2

/-! ## Order forms (proof devices) -/

section Order

variable [LinearOrder Q] [Oriented Q]

theorem pmeets_iff {I J : Q × Q} :
    PMeets I J ↔ min I.1 I.2 ≤ max J.1 J.2 ∧ min J.1 J.2 ≤ max I.1 I.2 := by
  simp only [PMeets, bet_iff_min_le_max]
  constructor
  · rintro ⟨m, h⟩; grind
  · intro h; exact ⟨max (min I.1 I.2) (min J.1 J.2), by grind⟩

theorem psub_iff {I J : Q × Q} :
    PSub I J ↔ min J.1 J.2 ≤ min I.1 I.2 ∧ max I.1 I.2 ≤ max J.1 J.2 := by
  simp only [PSub, bet_iff_min_le_max]
  constructor
  · intro h; have h1 := h I.1; have h2 := h I.2; grind
  · intro h m hm; grind

theorem isGuard_iff {G I : Q × Q} :
    IsGuard G I ↔ min G.1 G.2 < min I.1 I.2 ∧ max I.1 I.2 < max G.1 G.2 := by
  simp only [IsGuard, psub_iff, bet_iff_min_le_max]
  grind

theorem exists_lt' [Unblocked Q] (a : Q) : ∃ b, b < a := by
  obtain ⟨b, c, h⟩ := Unblocked.unblocked a
  rw [sbet_iff_lt] at h
  rcases h with h | h
  · exact ⟨b, h.1⟩
  · exact ⟨c, h.1⟩

theorem exists_gt' [Unblocked Q] (a : Q) : ∃ b, a < b := by
  obtain ⟨b, c, h⟩ := Unblocked.unblocked a
  rw [sbet_iff_lt] at h
  rcases h with h | h
  · exact ⟨c, h.2⟩
  · exact ⟨b, h.2⟩

variable [DenseBetweenness Q]

theorem rel_iff_pair {x : Relation Q} {a b : Q} :
    x.rel a b ↔ ofPoint (min a b) ≤ x ∧ x ≤ ofPoint (max a b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h]; exact Relation.rel_iff_le_of_le h
  · rw [min_eq_right h, max_eq_left h, ← Relation.rel_iff_le_of_le h]
    exact ⟨fun h' => x.isBetRel.symm h', fun h' => x.isBetRel.symm h'⟩

end Order

/-! ## Guards exist -/

/-- (G1) Every interval has a guard. -/
theorem exists_guard [Unblocked Q] (I : Q × Q) : ∃ G, IsGuard G I := by
  obtain ⟨_, _⟩ := exists_oriented Q
  obtain ⟨u, hu⟩ := exists_lt' (min I.1 I.2)
  obtain ⟨v, hv⟩ := exists_gt' (max I.1 I.2)
  exact ⟨(u, v), by rw [isGuard_iff]; grind⟩

/-- (G1) If `I` lies strictly inside `H`, then `I` has a guard that lies strictly inside `H`
(here in the form: a guard contained in `H`). -/
theorem exists_guard_sub [DenseBetweenness Q] {I H : Q × Q} (h : IsGuard H I) :
    ∃ G, IsGuard G I ∧ IsGuard H G := by
  obtain ⟨_, _⟩ := exists_oriented Q
  rw [isGuard_iff] at h
  obtain ⟨u, hu1, hu2⟩ := exists_between h.1
  obtain ⟨v, hv1, hv2⟩ := exists_between h.2
  exact ⟨(u, v), by simp only [isGuard_iff]; grind⟩

/-- (G2) If `I` is disjoint from `J`, then `I` has a guard disjoint from `J`. -/
theorem exists_guard_disjoint [DenseBetweenness Q] [Unblocked Q] {I J : Q × Q}
    (h : ¬ PMeets I J) : ∃ G, IsGuard G I ∧ ¬ PMeets G J := by
  obtain ⟨_, _⟩ := exists_oriented Q
  rw [pmeets_iff, not_and_or, not_le, not_le] at h
  rcases h with h | h
  · -- `J` lies below `I`
    obtain ⟨u, hu1, hu2⟩ := exists_between h
    obtain ⟨v, hv⟩ := exists_gt' (max I.1 I.2)
    exact ⟨(u, v), by simp only [isGuard_iff, pmeets_iff]; grind⟩
  · obtain ⟨v, hv1, hv2⟩ := exists_between h
    obtain ⟨u, hu⟩ := exists_lt' (min I.1 I.2)
    exact ⟨(u, v), by simp only [isGuard_iff, pmeets_iff]; grind⟩

/-! ## Guarded oracle-types -/

/-- A guarded procedure: for an interval and a guard, the set of possible outputs. -/
abbrev GProc (Q : Type*) := Q × Q → Q × Q → Set (GOut Q)

/-- The prophecies of a guarded procedure. -/
def GProc.Pro (R : GProc Q) : Set (Q × Q) :=
  {J | ∃ I G, IsGuard G I ∧ (GOut.yes J ∈ R I G ∨ GOut.no J ∈ R I G)}

/-- A guarded oracle-type: it always has an output, and it has the Range property. -/
structure GuardedType (Q : Type*) [LinearBetweenness Q] where
  /-- The possible outputs. -/
  out : GProc Q
  nonempty : ∀ I G, IsGuard G I → (out I G).Nonempty
  range_yes : ∀ I G J, IsGuard G I → GOut.yes J ∈ out I G → PMeets J I ∧ PSub J G
  range_no : ∀ I G J, IsGuard G I → GOut.no J ∈ out I G → ¬ PMeets J I
  range_bare : ∀ I G, IsGuard G I → GOut.bare ∈ out I G →
    ∃ G', IsGuard G' I ∧ ∀ P ∈ GProc.Pro out, ¬ (PMeets P I ∧ PSub P G')

namespace GuardedType

variable (R : GuardedType Q)

/-- The prophecies. -/
def Pro : Set (Q × Q) := GProc.Pro R.out

/-- `R(I, G) ≡ 1`. -/
def AllYes (I G : Q × Q) : Prop := ∀ o ∈ R.out I G, o.IsYes

/-- `R(I, G) ≡ 0`. -/
def AllNo (I G : Q × Q) : Prop := ∀ o ∈ R.out I G, o.IsNo

/-- Some output of `R(I, G)` has first entry `0`. -/
def SomeNo (I G : Q × Q) : Prop := ∃ o ∈ R.out I G, o.IsNo

/-- Existence. -/
def Existence : Prop := ∃ I G, IsGuard G I ∧ ∃ o ∈ R.out I G, o.IsYes

/-- Separation, with independent guards for the two halves. -/
def Separation : Prop :=
  ∀ P ∈ R.Pro, ∀ m, Bet P.1 m P.2 → ∀ G₁ G₂, IsGuard G₁ (P.1, m) → IsGuard G₂ (m, P.2) →
    R.AllYes (P.1, m) G₁ ∨ R.AllYes (m, P.2) G₂

/-- Disjointness. -/
def Disjointness : Prop :=
  ∀ J ∈ R.Pro, ∀ I G, ¬ PMeets I J → IsGuard G I → ¬ PMeets G J → R.AllNo I G

/-- Certainty. -/
def Certainty : Prop := ∀ I G, IsGuard G I → GOut.decline ∉ R.out I G

/-- Consistency. -/
def Consistency : Prop := ∀ I G, IsGuard G I → (∃ P ∈ R.Pro, PSub P I) → ¬ R.SomeNo I G

/-- `q` is a root: every guard of `q ∣ q` contains a prophecy. -/
def IsRoot (q : Q) : Prop := ∀ G, IsGuard G (q, q) → ∃ P ∈ R.Pro, PSub P G

/-- Closed. -/
def Closed : Prop :=
  ∀ q, R.IsRoot q → ∀ I : Q × Q, (I.1 = q ∨ I.2 = q) → ∀ G, IsGuard G I → ¬ R.SomeNo I G

/-- A guarded proto-oracle. -/
structure IsProto : Prop where
  existence : R.Existence
  separation : R.Separation
  disjointness : R.Disjointness

/-- A complete guarded oracle. -/
structure IsComplete : Prop extends R.IsProto where
  certainty : R.Certainty
  consistency : R.Consistency
  closed : R.Closed

/-- `I` is a Yes interval. -/
def IsYesIvl (I : Q × Q) : Prop := ∀ G, IsGuard G I → R.AllYes I G

/-- `I` is a No interval. -/
def IsNoIvl (I : Q × Q) : Prop := ∃ G, IsGuard G I ∧ R.SomeNo I G

variable {R}

theorem mem_pro_of_yes {I G J : Q × Q} (hG : IsGuard G I) (h : GOut.yes J ∈ R.out I G) :
    J ∈ R.Pro := ⟨I, G, hG, Or.inl h⟩

theorem Existence.exists_pro (h : R.Existence) : ∃ P, P ∈ R.Pro := by
  obtain ⟨I, G, hG, o, ho, hy⟩ := h
  obtain ⟨J, rfl⟩ := hy.exists
  exact ⟨J, mem_pro_of_yes hG ho⟩

/-- Splitting a prophecy and running both halves returns a prophecy inside one of the two
guards. -/
theorem IsProto.sep_out (h : R.IsProto) {P : Q × Q} (hP : P ∈ R.Pro) {m : Q}
    (hm : Bet P.1 m P.2) {G₁ G₂ : Q × Q} (hG₁ : IsGuard G₁ (P.1, m))
    (hG₂ : IsGuard G₂ (m, P.2)) :
    ∃ J ∈ R.Pro, (PSub J G₁ ∧ PMeets J (P.1, m)) ∨ (PSub J G₂ ∧ PMeets J (m, P.2)) := by
  rcases h.separation P hP m hm G₁ G₂ hG₁ hG₂ with hy | hy
  · obtain ⟨o, ho⟩ := R.nonempty _ _ hG₁
    obtain ⟨J, rfl⟩ := (hy o ho).exists
    obtain ⟨h1, h2⟩ := R.range_yes _ _ J hG₁ ho
    exact ⟨J, mem_pro_of_yes hG₁ ho, Or.inl ⟨h2, h1⟩⟩
  · obtain ⟨o, ho⟩ := R.nonempty _ _ hG₂
    obtain ⟨J, rfl⟩ := (hy o ho).exists
    obtain ⟨h1, h2⟩ := R.range_yes _ _ J hG₂ ho
    exact ⟨J, mem_pro_of_yes hG₂ ho, Or.inr ⟨h2, h1⟩⟩

/-- The same in an orientation: split the prophecy `P` at `m`; guard the lower half by `u ∣ s`
and the upper half by `t ∣ v`.  Some prophecy lies in `u ∣ s` or in `t ∣ v`. -/
theorem IsProto.sep_ord [LinearOrder Q] [Oriented Q] (h : R.IsProto) {P : Q × Q}
    (hP : P ∈ R.Pro) {m u s t v : Q} (hm1 : min P.1 P.2 ≤ m) (hm2 : m ≤ max P.1 P.2)
    (hu : u < min P.1 P.2) (hs : m < s) (ht : t < m) (hv : max P.1 P.2 < v) :
    ∃ J ∈ R.Pro, (u ≤ min J.1 J.2 ∧ max J.1 J.2 ≤ s) ∨ (t ≤ min J.1 J.2 ∧ max J.1 J.2 ≤ v) := by
  have hm : Bet P.1 m P.2 := bet_iff_min_le_max.2 ⟨hm1, hm2⟩
  rcases le_total P.1 P.2 with hle | hle
  · obtain ⟨J, hJ, hc⟩ := h.sep_out hP hm (G₁ := (u, s)) (G₂ := (t, v))
      (by rw [isGuard_iff]; grind) (by rw [isGuard_iff]; grind)
    refine ⟨J, hJ, ?_⟩
    simp only [psub_iff] at hc
    grind
  · obtain ⟨J, hJ, hc⟩ := h.sep_out hP hm (G₁ := (t, v)) (G₂ := (u, s))
      (by rw [isGuard_iff]; grind) (by rw [isGuard_iff]; grind)
    refine ⟨J, hJ, ?_⟩
    simp only [psub_iff] at hc
    grind

variable [DenseBetweenness Q] [Unblocked Q]

/-- Theorem 11.1(a).  Any two prophecies of a guarded proto-oracle intersect. -/
theorem IsProto.pairwiseMeet (h : R.IsProto) : PairwiseMeet R.Pro := by
  intro P hP T hT
  by_contra hcon
  have hTP : ¬ PMeets T P := fun ⟨m, h1, h2⟩ => hcon ⟨m, h2, h1⟩
  obtain ⟨G, hG, hGP⟩ := exists_guard_disjoint hTP
  have hG' : IsGuard G (T.1, T.1) := by
    obtain ⟨_, _⟩ := exists_oriented Q
    rw [isGuard_iff] at hG ⊢
    grind
  have hTT : ¬ PMeets (T.1, T.1) P := by
    obtain ⟨_, _⟩ := exists_oriented Q
    rw [pmeets_iff] at hTP ⊢
    grind
  have hd1 := h.disjointness P hP (T.1, T.1) G hTT hG' hGP
  have hd2 := h.disjointness P hP (T.1, T.2) G hTP hG hGP
  obtain ⟨o1, ho1⟩ := R.nonempty _ _ hG'
  obtain ⟨o2, ho2⟩ := R.nonempty (T.1, T.2) _ hG
  rcases h.separation T hT T.1 (bet_left _ _) G G hG' hG with hy | hy
  · exact GOut.not_yes_no (hy o1 ho1) (hd1 o1 ho1)
  · exact GOut.not_yes_no (hy o2 ho2) (hd2 o2 ho2)

/-- Theorem 11.1(b).  The prophecies of a guarded proto-oracle form a bracketing family. -/
theorem IsProto.isBracketing (h : R.IsProto) : IsBracketing R.Pro := by
  refine ⟨h.existence.exists_pro, h.pairwiseMeet, fun c d hcd => ?_⟩
  by_contra hcon
  push Not at hcon
  wlog hlt : ∃ _ : LinearOrder Q, Oriented Q ∧ c < d generalizing c d
  · exact this d c (Ne.symm hcd) (fun P hP => (hcon P hP).symm) (by
      obtain ⟨_, _⟩ := exists_oriented Q
      rcases lt_or_gt_of_ne hcd with h' | h'
      · exact absurd ⟨_, ‹_›, h'⟩ hlt
      · exact ⟨_, ‹_›, h'⟩)
  obtain ⟨_, _, hcd'⟩ := hlt
  obtain ⟨P, hP⟩ := h.existence.exists_pro
  have hPc := hcon P hP
  simp only [bet_iff_min_le_max] at hPc
  obtain ⟨m, hm1, hm2⟩ := exists_between hcd'
  obtain ⟨u, hu⟩ := exists_lt' (min P.1 P.2)
  obtain ⟨v, hv⟩ := exists_gt' (max P.1 P.2)
  obtain ⟨s, hs1, hs2⟩ := exists_between hm2
  obtain ⟨t, ht1, ht2⟩ := exists_between hm1
  obtain ⟨J, hJ, hc⟩ := h.sep_ord hP (m := m) (u := u) (s := s) (t := t) (v := v)
    (by grind) (by grind) hu hs1 ht2 hv
  have hJc := hcon J hJ
  simp only [bet_iff_min_le_max] at hJc
  grind

/-- The relation `x_R` of a guarded proto-oracle. -/
noncomputable def rel (R : GuardedType Q) (h : R.IsProto) : Relation Q :=
  generate R.Pro h.isBracketing

theorem rel_iff (h : R.IsProto) {I : Q × Q} :
    (R.rel h).rel I.1 I.2 ↔ ∀ P ∈ R.Pro, PMeets I P := Iff.rfl

theorem pro_rel (h : R.IsProto) {P : Q × Q} (hP : P ∈ R.Pro) : (R.rel h).rel P.1 P.2 :=
  subset_generate h.isBracketing hP

/-- Theorem 11.1(c).  An interval that is not an `x_R`-interval is a No interval. -/
theorem IsProto.isNoIvl_of_not_rel (h : R.IsProto) {I : Q × Q} (hI : ¬ (R.rel h).rel I.1 I.2) :
    R.IsNoIvl I := by
  rw [rel_iff] at hI
  push Not at hI
  obtain ⟨P, hP, hIP⟩ := hI
  obtain ⟨G, hG, hGP⟩ := exists_guard_disjoint hIP
  obtain ⟨o, ho⟩ := R.nonempty I G hG
  exact ⟨G, hG, o, ho, h.disjointness P hP I G hIP hG hGP o ho⟩

/-- Theorem 11.1(c), middle step.  An `x_R`-interval with neither end the root contains a
prophecy. -/
theorem IsProto.exists_pro_sub (h : R.IsProto) {I : Q × Q} (hI : (R.rel h).rel I.1 I.2)
    (h1 : ¬ (R.rel h).IsRoot I.1) (h2 : ¬ (R.rel h).IsRoot I.2) : ∃ P ∈ R.Pro, PSub P I := by
  obtain ⟨_, _⟩ := exists_oriented Q
  set x := R.rel h with hx
  have hI' := rel_iff_pair.1 hI
  have hne1 : x ≠ ofPoint I.1 := fun e => h1 (e ▸ Relation.ofPoint_isRoot I.1)
  have hne2 : x ≠ ofPoint I.2 := fun e => h2 (e ▸ Relation.ofPoint_isRoot I.2)
  have ha : ofPoint (min I.1 I.2) < x := by
    refine lt_of_le_of_ne hI'.1 ?_
    rcases min_choice I.1 I.2 with e | e <;> rw [e] <;> [exact Ne.symm hne1; exact Ne.symm hne2]
  have hb : x < ofPoint (max I.1 I.2) := by
    refine lt_of_le_of_ne hI'.2 ?_
    rcases max_choice I.1 I.2 with e | e <;> rw [e] <;> [exact hne1; exact hne2]
  -- a prophecy that does not contain the lower end
  have hex : ∃ T ∈ R.Pro, min I.1 I.2 < min T.1 T.2 := by
    by_contra hcon
    push Not at hcon
    have hroot : x.rel (min I.1 I.2) (min I.1 I.2) := by
      show ∀ P ∈ R.Pro, PMeets (min I.1 I.2, min I.1 I.2) P
      intro P hP
      have hP' := rel_iff_pair.1 (pro_rel h hP)
      have := Relation.ofPoint_lt_ofPoint.1 (ha.trans_le hP'.2)
      have := hcon P hP
      rw [pmeets_iff]; grind
    exact ha.ne' (Relation.eq_ofPoint_of_isRoot hroot)
  obtain ⟨T, hT, hTlo⟩ := hex
  by_cases hThi : max T.1 T.2 < max I.1 I.2
  · exact ⟨T, hT, by rw [psub_iff]; grind⟩
  rw [not_lt] at hThi
  have hT' := rel_iff_pair.1 (pro_rel h hT)
  obtain ⟨k', hk1, hk2⟩ := Relation.exists_ofPoint_between hb
  have hk' : k' < max I.1 I.2 := Relation.ofPoint_lt_ofPoint.1 hk2
  have hTk : min T.1 T.2 < k' := Relation.ofPoint_lt_ofPoint.1 (hT'.1.trans_lt hk1)
  obtain ⟨m, hm1, hm2⟩ := exists_between hk'
  obtain ⟨u, hu1, hu2⟩ := exists_between hTlo
  obtain ⟨s, hs1, hs2⟩ := exists_between hm2
  obtain ⟨t, ht1, ht2⟩ := exists_between hm1
  obtain ⟨v, hv⟩ := exists_gt' (max T.1 T.2)
  obtain ⟨J, hJ, hc⟩ := h.sep_ord hT (m := m) (u := u) (s := s) (t := t) (v := v)
    (by grind) (by grind) hu2 hs1 ht2 hv
  have hJ' := rel_iff_pair.1 (pro_rel h hJ)
  have hJk : min J.1 J.2 < k' := Relation.ofPoint_lt_ofPoint.1 (hJ'.1.trans_lt hk1)
  exact ⟨J, hJ, by rw [psub_iff]; grind⟩

/-- Theorem 11.1(c), last step.  The root of `x_R` is a root of `R`: every guard of the root
contains a prophecy. -/
theorem IsProto.isRoot_of_rel_isRoot (h : R.IsProto) {a : Q} (ha : (R.rel h).IsRoot a) :
    R.IsRoot a := by
  intro G hG
  obtain ⟨_, _⟩ := exists_oriented Q
  rw [isGuard_iff] at hG
  simp only [min_self, max_self] at hG
  have hmem : ∀ P ∈ R.Pro, min P.1 P.2 ≤ a ∧ a ≤ max P.1 P.2 := fun P hP =>
    bet_iff_min_le_max.1 ((R.rel h).root_mem ha (pro_rel h hP))
  -- first bring the upper end below the upper end of the guard
  have step1 : ∃ T ∈ R.Pro, max T.1 T.2 < max G.1 G.2 := by
    obtain ⟨P, hP⟩ := h.existence.exists_pro
    by_cases hP' : max P.1 P.2 < max G.1 G.2
    · exact ⟨P, hP, hP'⟩
    rw [not_lt] at hP'
    have := hmem P hP
    obtain ⟨m, hm1, hm2⟩ := exists_between hG.2
    obtain ⟨u, hu⟩ := exists_lt' (min P.1 P.2)
    obtain ⟨v, hv⟩ := exists_gt' (max P.1 P.2)
    obtain ⟨s, hs1, hs2⟩ := exists_between hm2
    obtain ⟨t, ht1, ht2⟩ := exists_between hm1
    obtain ⟨J, hJ, hc⟩ := h.sep_ord hP (m := m) (u := u) (s := s) (t := t) (v := v)
      (by grind) (by grind) hu hs1 ht2 hv
    have := hmem J hJ
    exact ⟨J, hJ, by grind⟩
  obtain ⟨T, hT, hThi⟩ := step1
  by_cases hTlo : min G.1 G.2 < min T.1 T.2
  · exact ⟨T, hT, by rw [psub_iff]; grind⟩
  rw [not_lt] at hTlo
  have := hmem T hT
  obtain ⟨m, hm1, hm2⟩ := exists_between hG.1
  obtain ⟨u, hu⟩ := exists_lt' (min T.1 T.2)
  obtain ⟨v, hv1, hv2⟩ := exists_between hThi
  obtain ⟨s, hs1, hs2⟩ := exists_between hm2
  obtain ⟨t, ht1, ht2⟩ := exists_between hm1
  obtain ⟨J, hJ, hc⟩ := h.sep_ord hT (m := m) (u := u) (s := s) (t := t) (v := v)
    (by grind) (by grind) hu hs1 ht2 hv1
  have := hmem J hJ
  exact ⟨J, hJ, by rw [psub_iff]; grind⟩

/-- Theorem 11.1(c).  A root of `R` is the root of `x_R`. -/
theorem IsProto.rel_isRoot_of_isRoot (h : R.IsProto) {q : Q} (hq : R.IsRoot q) :
    (R.rel h).IsRoot q := by
  show (R.rel h).rel q q
  rw [rel_iff (I := (q, q))]
  intro P hP
  by_contra hcon
  obtain ⟨G, hG, hGP⟩ := exists_guard_disjoint hcon
  obtain ⟨T, hT, hTG⟩ := hq G hG
  obtain ⟨m, hm1, hm2⟩ := h.pairwiseMeet T hT P hP
  exact hGP ⟨m, hTG m hm1, hm2⟩

/-- Theorem 11.1(c).  The roots of a guarded proto-oracle are exactly the root of `x_R`. -/
theorem IsProto.isRoot_iff (h : R.IsProto) {q : Q} : R.IsRoot q ↔ (R.rel h).IsRoot q :=
  ⟨h.rel_isRoot_of_isRoot, h.isRoot_of_rel_isRoot⟩

/-- Theorem 11.1(c).  For a complete guarded oracle every `x_R`-interval is a Yes interval. -/
theorem IsComplete.isYesIvl_of_rel (h : R.IsComplete) {I : Q × Q}
    (hI : (R.rel h.toIsProto).rel I.1 I.2) : R.IsYesIvl I := by
  intro G hG o ho
  refine GOut.isYes_of (fun hn => ?_) (fun hd => h.certainty I G hG (hd ▸ ho))
  have hno : R.SomeNo I G := ⟨o, ho, hn⟩
  by_cases h1 : (R.rel h.toIsProto).IsRoot I.1
  · exact h.closed I.1 (h.toIsProto.isRoot_of_rel_isRoot h1) I (Or.inl rfl) G hG hno
  by_cases h2 : (R.rel h.toIsProto).IsRoot I.2
  · exact h.closed I.2 (h.toIsProto.isRoot_of_rel_isRoot h2) I (Or.inr rfl) G hG hno
  exact h.consistency I G hG (h.toIsProto.exists_pro_sub hI h1 h2) hno

/-- Theorem 11.1(c).  The Yes intervals of a complete guarded oracle are exactly the
`x_R`-intervals. -/
theorem IsComplete.isYesIvl_iff (h : R.IsComplete) {I : Q × Q} :
    R.IsYesIvl I ↔ (R.rel h.toIsProto).rel I.1 I.2 := by
  refine ⟨fun hy => ?_, h.isYesIvl_of_rel⟩
  by_contra hrel
  obtain ⟨G, hG, o, ho, hn⟩ := h.toIsProto.isNoIvl_of_not_rel hrel
  exact GOut.not_yes_no (hy G hG o ho) hn

end GuardedType

end Guarded

end Oracles
