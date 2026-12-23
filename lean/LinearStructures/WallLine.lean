import LinearStructures.WallSpace
import LinearStructures.OneLine

/-!
# Point walls on one line (Section 8.3)

`Q` is a dense linear order without endpoints.  The walls are the cuts at points, bounded means
contained in an interval, and the boxes are the inclusive intervals.
-/

namespace LinearStructures.Walls

open Set

variable {Q : Type*} [LinearOrder Q]

/-- The cut at `c` with the lower closed side first. -/
def lowCut (c : Q) : Cut Q := ⟨Iic c, Ici c, fun p => le_total p c⟩

/-- The cut at `c` with the upper closed side first. -/
def upCut (c : Q) : Cut Q := ⟨Ici c, Iic c, fun p => le_total c p⟩

/-- The point walls of a line. -/
def lineSpace (Q : Type*) [LinearOrder Q] : Space Q where
  W := {c | ∃ q, c = lowCut q ∨ c = upCut q}
  flip := by
    rintro c ⟨q, rfl | rfl⟩
    · exact ⟨q, .inr rfl⟩
    · exact ⟨q, .inl rfl⟩
  Bdd := fun K => ∃ a b, K ⊆ Icc a b
  mono := fun _ _ h ⟨a, b, hb⟩ => ⟨a, b, h.trans hb⟩

theorem low_mem (q : Q) : lowCut q ∈ (lineSpace Q).W := ⟨q, .inl rfl⟩
theorem up_mem (q : Q) : upCut q ∈ (lineSpace Q).W := ⟨q, .inr rfl⟩

theorem ordConnected_inter {L : List (Cut Q)} (hL : ∀ c ∈ L, c ∈ (lineSpace Q).W) :
    (inter L).OrdConnected := by
  induction L with
  | nil => rw [inter_nil]; exact ordConnected_univ
  | cons a L ih =>
    rw [inter_cons]
    refine OrdConnected.inter ?_ (ih fun c hc => hL c (by simp [hc]))
    obtain ⟨q, rfl | rfl⟩ := hL a (by simp)
    · exact ordConnected_Iic
    · exact ordConnected_Ici

/-- The boxes of the line are the inclusive intervals, singletons included. -/
theorem line_box_iff [NoMinOrder Q] [NoMaxOrder Q] {K : Set Q} :
    K ∈ (lineSpace Q).Box ↔ IsIvl K := by
  constructor
  · rintro ⟨hne, ⟨a, b, hab⟩, L, hL, rfl⟩
    have key : ∀ L : List (Cut Q), (∀ c ∈ L, c ∈ (lineSpace Q).W) → ∀ a b : Q,
        (Icc a b ∩ inter L).Nonempty → IsIvl (Icc a b ∩ inter L) := by
      intro L
      induction L with
      | nil =>
        intro _ a b h
        rw [inter_nil, inter_univ] at h ⊢
        exact ⟨a, b, nonempty_Icc.1 h, rfl⟩
      | cons c L ih =>
        intro hL a b h
        rw [inter_cons, ← inter_assoc] at h ⊢
        have hL' : ∀ c ∈ L, c ∈ (lineSpace Q).W := fun c hc => hL c (by simp [hc])
        obtain ⟨q, rfl | rfl⟩ := hL c (by simp)
        · have e : Icc a b ∩ (lowCut q).side = Icc a (min b q) := by
            ext p; simp [lowCut, and_assoc]
          rw [e] at h ⊢
          exact ih hL' _ _ h
        · have e : Icc a b ∩ (upCut q).side = Icc (max a q) b := by
            ext p; simp only [upCut, mem_inter_iff, mem_Icc, mem_Ici, max_le_iff]; tauto
          rw [e] at h ⊢
          exact ih hL' _ _ h
    have := key L hL a b (by rwa [inter_eq_right.2 hab])
    rwa [inter_eq_right.2 hab] at this
  · rintro ⟨a, b, hab, rfl⟩
    refine ⟨nonempty_Icc.2 hab, ⟨a, b, le_rfl⟩, [upCut a, lowCut b], ?_, ?_⟩
    · intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact up_mem a
      · exact low_mem b
    · ext p; simp [inter, upCut, lowCut]

/-- The guards of the line. -/
theorem line_prec_iff [NoMinOrder Q] [NoMaxOrder Q] {D C : Cut Q} :
    Prec (lineSpace Q).W D C ↔
      (∃ d c, d < c ∧ D = lowCut d ∧ C = lowCut c) ∨
      (∃ d c, c < d ∧ D = upCut d ∧ C = upCut c) := by
  constructor
  · rintro ⟨⟨d, rfl | rfl⟩, ⟨c, rfl | rfl⟩, -, h⟩
    · exact Or.inl ⟨d, c, not_le.1 (h d (mem_Iic.2 le_rfl)), rfl, rfl⟩
    · obtain ⟨p, hp⟩ := exists_lt (min d c)
      exact (h p (hp.le.trans (min_le_left _ _)) (hp.le.trans (min_le_right _ _))).elim
    · obtain ⟨p, hp⟩ := exists_gt (max d c)
      exact (h p ((le_max_left _ _).trans hp.le) ((le_max_right _ _).trans hp.le)).elim
    · exact Or.inr ⟨d, c, not_le.1 (h d (mem_Ici.2 le_rfl)), rfl, rfl⟩
  · rintro (⟨d, c, h, rfl, rfl⟩ | ⟨d, c, h, rfl, rfl⟩)
    · refine ⟨low_mem d, low_mem c, fun e => ?_, fun p hp hq => (h.trans_le hq).not_ge hp⟩
      have := congrArg Cut.side e
      exact h.ne (Iic_injective this)
    · refine ⟨up_mem d, up_mem c, fun e => ?_, fun p hp hq => (hq.trans_lt h).not_ge hp⟩
      have := congrArg Cut.side e
      exact h.ne' (Ici_injective this)

/-- Different point walls are gapped. -/
theorem line_gapped [NoMinOrder Q] [NoMaxOrder Q] {p q : Q} (h : p < q) :
    Prec (lineSpace Q).W (lowCut p) (lowCut q) :=
  line_prec_iff.2 (Or.inl ⟨p, q, h, rfl, rfl⟩)

/-- The one-dimensional rule of Lemma 8.6. -/
def StepUp (x : Set (Set Q)) : Prop :=
  ∀ a b c, Icc a b ∈ x → a ≤ c → c < b → Icc a c ∉ x → ∃ d, c < d ∧ d ≤ b ∧ Icc d b ∈ x

/-- The reverse of `StepUp`. -/
def StepDown (x : Set (Set Q)) : Prop :=
  ∀ a b c, Icc a b ∈ x → a < c → c ≤ b → Icc c b ∉ x → ∃ d, a ≤ d ∧ d < c ∧ Icc a d ∈ x

/-- Refinement on the line. -/
def LineRefinement (x : Set (Set Q)) : Prop :=
  ∀ K ∈ x, ∀ c ∈ (lineSpace Q).W, (K ∩ c.side).Nonempty →
    K ∩ c.side ∈ x ∨ Reject (lineSpace Q).W x K (K ∩ c.side)

/-- Endpoint Inward of the relations paper, for both endpoints. -/
def Inward (x : Set (Set Q)) : Prop :=
  (∀ a b, a < b → Icc a b ∈ x → {a} ∉ x → ∃ d, a < d ∧ d ≤ b ∧ Icc d b ∈ x) ∧
  (∀ a b, a < b → Icc a b ∈ x → {b} ∉ x → ∃ d, a ≤ d ∧ d < b ∧ Icc a d ∈ x)

variable [DenselyOrdered Q] [NoMinOrder Q] [NoMaxOrder Q] {x : Set (Set Q)}

/-- Lemma 8.6, first equivalence. -/
theorem lineRefinement_iff (hb : ∀ I ∈ x, IsIvl I)
    (hcon : ∀ I ∈ x, ∀ J, IsIvl J → I ⊆ J → J ∈ x) :
    LineRefinement x ↔ StepUp x ∧ StepDown x := by
  constructor
  · intro h
    constructor
    · intro a b c hab hac hcb hn
      have e : Icc a b ∩ (lowCut c).side = Icc a c := by
        ext p; simp only [lowCut, mem_inter_iff, mem_Icc, mem_Iic]; constructor
        · tauto
        · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.trans hcb.le⟩, h2⟩
      have := h _ hab (lowCut c) (low_mem c) (by rw [e]; exact nonempty_Icc.2 hac)
      rw [e] at this
      obtain ⟨J, hJ, hJK, hm⟩ := (this.resolve_left hn).retained
      obtain ⟨d, e', hde, rfl⟩ := hb J hJ
      have hd := hJK (left_mem_Icc.2 hde)
      refine ⟨d, ?_, hd.2, hcon _ hJ _ (isIvl_Icc hd.2) fun p hp => ⟨hp.1, (hJK hp).2⟩⟩
      by_contra hle
      exact hm d (left_mem_Icc.2 hde) ⟨hd.1, not_lt.1 hle⟩
    · intro a b c hab hac hcb hn
      have e : Icc a b ∩ (upCut c).side = Icc c b := by
        ext p; simp only [upCut, mem_inter_iff, mem_Icc, mem_Ici]; constructor
        · tauto
        · rintro ⟨h1, h2⟩; exact ⟨⟨hac.le.trans h1, h2⟩, h1⟩
      have := h _ hab (upCut c) (up_mem c) (by rw [e]; exact nonempty_Icc.2 hcb)
      rw [e] at this
      obtain ⟨J, hJ, hJK, hm⟩ := (this.resolve_left hn).retained
      obtain ⟨d', d, hde, rfl⟩ := hb J hJ
      have hd := hJK (right_mem_Icc.2 hde)
      refine ⟨d, hd.1, ?_, hcon _ hJ _ (isIvl_Icc hd.1) fun p hp => ⟨(hJK hp).1, hp.2⟩⟩
      by_contra hle
      exact hm d (right_mem_Icc.2 hde) ⟨not_lt.1 hle, hd.2⟩
  · rintro ⟨hu, hd⟩ K hK c ⟨q, hq⟩ hne
    by_cases hn : K ∩ c.side ∈ x
    · exact Or.inl hn
    right
    obtain ⟨a, b, hab, rfl⟩ := hb K hK
    obtain ⟨p, hp, hpc⟩ := hne
    rcases hq with rfl | rfl
    · have haq : a ≤ q := hp.1.trans hpc
      have hqb : q < b := by
        by_contra h
        refine hn ?_
        rwa [inter_eq_left.2 fun r (hr : r ∈ Icc a b) => hr.2.trans (not_lt.1 h)]
      have e : Icc a b ∩ (lowCut q).side = Icc a q := by
        ext p; simp only [lowCut, mem_inter_iff, mem_Icc, mem_Iic]; constructor
        · tauto
        · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.trans hqb.le⟩, h2⟩
      rw [e] at hn ⊢
      obtain ⟨d, h1, h2, h3⟩ := hu a b q hK haq hqb hn
      obtain ⟨m, hm1, hm2⟩ := exists_between h1
      refine Space.reject_iff.2 ⟨[(upCut d, upCut m)], by simp, ?_, ?_, ?_⟩
      · simpa using line_prec_iff.2 (Or.inr ⟨d, m, hm2, rfl, rfl⟩)
      · convert h3 using 1
        ext p
        simp only [List.map_cons, List.map_nil, inter_cons, inter_nil, inter_univ, upCut,
          mem_inter_iff, mem_Icc, mem_Ici]
        exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨haq.trans (h1.le.trans h.1), h.2⟩, h.1⟩⟩
      · rw [eq_empty_iff_forall_notMem]
        rintro r ⟨hr, hr'⟩
        simp only [List.map_cons, List.map_nil, inter_cons, inter_nil, inter_univ, upCut,
          mem_Ici] at hr'
        exact (hm1.trans_le hr').not_ge hr.2
    · have hqb : q ≤ b := le_trans hpc hp.2
      have haq : a < q := by
        by_contra h
        refine hn ?_
        rwa [inter_eq_left.2 fun r (hr : r ∈ Icc a b) => (not_lt.1 h).trans hr.1]
      have e : Icc a b ∩ (upCut q).side = Icc q b := by
        ext p; simp only [upCut, mem_inter_iff, mem_Icc, mem_Ici]; constructor
        · tauto
        · rintro ⟨h1, h2⟩; exact ⟨⟨haq.le.trans h1, h2⟩, h1⟩
      rw [e] at hn ⊢
      obtain ⟨d, h1, h2, h3⟩ := hd a b q hK haq hqb hn
      obtain ⟨m, hm1, hm2⟩ := exists_between h2
      refine Space.reject_iff.2 ⟨[(lowCut d, lowCut m)], by simp, ?_, ?_, ?_⟩
      · simpa using line_prec_iff.2 (Or.inl ⟨d, m, hm1, rfl, rfl⟩)
      · convert h3 using 1
        ext p
        simp only [List.map_cons, List.map_nil, inter_cons, inter_nil, inter_univ, lowCut,
          mem_inter_iff, mem_Icc, mem_Iic]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans (h2.le.trans hqb)⟩, h.2⟩⟩
      · rw [eq_empty_iff_forall_notMem]
        rintro r ⟨hr, hr'⟩
        simp only [List.map_cons, List.map_nil, inter_cons, inter_nil, inter_univ, lowCut,
          mem_Iic] at hr'
        exact (hr'.trans_lt hm2).not_ge hr.1

omit [DenselyOrdered Q] [NoMinOrder Q] [NoMaxOrder Q] in
/-- Lemma 8.6, second equivalence. -/
theorem step_iff (hcon : ∀ I ∈ x, ∀ J, IsIvl J → I ⊆ J → J ∈ x) :
    StepUp x ∧ StepDown x ↔ Separation x ∧ Inward x := by
  constructor
  · rintro ⟨hu, hd⟩
    refine ⟨fun a b c hac hcb hab => ?_, fun a b hab h hn => ?_, fun a b hab h hn => ?_⟩
    · by_cases h : Icc a c ∈ x
      · exact Or.inl h
      · right
        rcases hcb.eq_or_lt with rfl | hcb
        · exact (h hab).elim
        · obtain ⟨d, h1, h2, h3⟩ := hu a b c hab hac hcb h
          exact hcon _ h3 _ (isIvl_Icc hcb.le) (Icc_subset_Icc_left h1.le)
    · exact hu a b a h le_rfl hab (by rwa [Icc_self])
    · exact hd a b b h hab le_rfl (by rwa [Icc_self])
  · rintro ⟨hs, h1, h2⟩
    refine ⟨fun a b c hab hac hcb hn => ?_, fun a b c hab hac hcb hn => ?_⟩
    · have h := (hs a b c hac hcb.le hab).resolve_left hn
      exact h1 c b hcb h fun hc => hn (hcon _ hc _ (isIvl_Icc hac) (by simpa using hac))
    · have h := (hs a b c hac.le hcb hab).resolve_right hn
      exact h2 a c hac h fun hc => hn (hcon _ hc _ (isIvl_Icc hcb) (by simpa using hcb))

omit [DenselyOrdered Q] in
/-- Wall Singular on the line is pairwise intersection. -/
theorem line_singular_iff (hb : ∀ I ∈ x, IsIvl I) :
    (∀ g : Guard (lineSpace Q).W, OnWall x g.inner → ¬ OnWall x g.outer) ↔
      ∀ I ∈ x, ∀ J ∈ x, (I ∩ J).Nonempty := by
  constructor
  · intro h
    have key : ∀ a b c d, a ≤ b → c ≤ d → Icc a b ∈ x → Icc c d ∈ x → c ≤ b := by
      intro a b c d hab hcd h1 h2
      by_contra hn
      push Not at hn
      refine h (line_gapped hn).guard ⟨⟨_, h1, fun p hp => hp.2⟩, _, h2, fun p hp => ?_⟩
        ⟨⟨_, h1, fun p hp => ?_⟩, _, h2, fun p hp => hp.1⟩
      · exact hn.le.trans hp.1
      · exact hp.2.trans hn.le
    intro I hI J hJ
    obtain ⟨a, b, hab, rfl⟩ := hb I hI
    obtain ⟨c, d, hcd, rfl⟩ := hb J hJ
    rw [Icc_inter_Icc, nonempty_Icc, max_le_iff, le_min_iff, le_min_iff]
    exact ⟨⟨hab, key c d a b hcd hab hJ hI⟩, key a b c d hab hcd hI hJ, hcd⟩
  · rintro h g ⟨⟨I, hI, hIs⟩, -⟩ ⟨-, J, hJ, hJs⟩
    obtain ⟨p, hp, hq⟩ := h I hI J hJ
    exact g.gap p (hIs hp) (hJs hq)

/-- Theorem 4: on a dense line without endpoints the locating families are exactly the
relations. -/
theorem line_locating_iff : (lineSpace Q).Loc x ↔ IsRel x := by
  constructor
  · intro hx
    have hb : ∀ I ∈ x, IsIvl I := fun I hI => line_box_iff.1 (hx.boxes hI)
    have hcon : ∀ I ∈ x, ∀ J, IsIvl J → I ⊆ J → J ∈ x := fun I hI J hJ h =>
      hx.consistency I hI J (line_box_iff.2 hJ) h
    have hmeet := (line_singular_iff hb).1 hx.singular
    have href := (step_iff hcon).1 ((lineRefinement_iff hb hcon).1 hx.refinement)
    have hinter : ∀ I ∈ x, ∀ J ∈ x, I ∩ J ∈ x := by
      intro I hI J hJ
      obtain ⟨-, -, L, hL, rfl⟩ := hx.boxes hJ
      have hbox := Space.box_inter (hx.boxes hI) hL (hmeet I hI _ hJ)
      refine (hx.finite_decision hI hbox inter_subset_left).resolve_right ?_
      -- if rejected, the retained member misses `J`
      intro hr
      obtain ⟨M, hM, hMI, hmiss⟩ := (Space.reject_iff.2 hr).retained
      obtain ⟨p, hp, hpJ⟩ := hmeet M hM _ hJ
      exact hmiss p hp ⟨hMI hp, hpJ⟩
    refine ⟨⟨hx.existence, hb, hcon, hinter⟩, ?_⟩
    rintro I ⟨a, b, hab, rfl⟩ hall
    obtain ⟨M, hM⟩ := hx.existence
    obtain ⟨c, d, hcd, rfl⟩ := hb M hM
    have hK : Icc (min a c) (max b d) ∈ x := hcon _ hM _
      (isIvl_Icc ((min_le_left _ _).trans (hab.trans (le_max_left _ _))))
      (Icc_subset_Icc (min_le_right _ _) (le_max_right _ _))
    refine (hx.finite_decision hK (line_box_iff.2 (isIvl_Icc hab))
      (Icc_subset_Icc (min_le_left _ _) (le_max_left _ _))).resolve_right fun hr => ?_
    obtain ⟨M, hM, _, hmiss⟩ := (Space.reject_iff.2 hr).retained
    obtain ⟨p, hp, hpM⟩ := hall M hM
    exact hmiss p hpM hp
  · intro hx
    have hb := hx.1.isIvl
    have hcon := hx.1.consistency
    have hout : ∀ a b c, Icc a b ∈ x → c ∈ Icc a b → {c} ∉ x → ∃ J ∈ x, c ∉ J ∧ J ⊆ Icc a b := by
      intro a b c hab hc hn
      by_contra h
      push Not at h
      refine hn (hx.2 _ (isIvl_singleton c) fun J hJ => ⟨c, rfl, ?_⟩)
      by_contra hcJ
      exact h (J ∩ Icc a b) (hx.1.inter _ hJ _ hab) (fun h => hcJ h.1) inter_subset_right
    have hinw : Inward x := by
      constructor
      · intro a b hab h hn
        obtain ⟨J, hJ, haJ, hsub⟩ := hout a b a h ⟨le_rfl, hab.le⟩ hn
        obtain ⟨d, e, hde, rfl⟩ := hb J hJ
        have hd := hsub (left_mem_Icc.2 hde)
        refine ⟨d, lt_of_le_of_ne hd.1 ?_, hd.2, hcon _ hJ _ (isIvl_Icc hd.2) fun p hp =>
          ⟨hp.1, (hsub hp).2⟩⟩
        rintro rfl
        exact haJ (left_mem_Icc.2 hde)
      · intro a b hab h hn
        obtain ⟨J, hJ, haJ, hsub⟩ := hout a b b h ⟨hab.le, le_rfl⟩ hn
        obtain ⟨e, d, hde, rfl⟩ := hb J hJ
        have hd := hsub (right_mem_Icc.2 hde)
        refine ⟨d, hd.1, lt_of_le_of_ne hd.2 ?_, hcon _ hJ _ (isIvl_Icc hd.1) fun p hp =>
          ⟨(hsub hp).1, hp.2⟩⟩
        rintro rfl
        exact haJ (right_mem_Icc.2 hde)
    exact ⟨fun I hI => line_box_iff.2 (hb I hI), hx.1.nonempty,
      fun I hI J hJ h => hcon I hI J (line_box_iff.1 hJ) h,
      (line_singular_iff hb).2 fun I hI J hJ => hx.1.meet hI hJ,
      (lineRefinement_iff hb hcon).2 ((step_iff hcon).2 ⟨hx.isPrime.2, hinw⟩)⟩

/-! ### Independence (Proposition 8.7) -/

/-- Existence. -/
def RuleE (x : Set (Set ℚ)) : Prop := x.Nonempty
/-- Consistency. -/
def RuleC (x : Set (Set ℚ)) : Prop :=
  ∀ J ∈ x, ∀ L ∈ (lineSpace ℚ).Box, J ⊆ L → L ∈ x
/-- Singular. -/
def RuleS (x : Set (Set ℚ)) : Prop :=
  ∀ g : Guard (lineSpace ℚ).W, OnWall x g.inner → ¬ OnWall x g.outer
/-- Refinement. -/
def RuleR (x : Set (Set ℚ)) : Prop := LineRefinement x

/-- The four rules together are the definition of a locating family. -/
theorem loc_iff_rules {x : Set (Set ℚ)} :
    (lineSpace ℚ).Loc x ↔ x ⊆ (lineSpace ℚ).Box ∧ RuleE x ∧ RuleC x ∧ RuleS x ∧ RuleR x :=
  ⟨fun h => ⟨h.boxes, h.existence, h.consistency, h.singular, h.refinement⟩,
    fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩⟩

theorem independent_existence : ∃ x : Set (Set ℚ), x ⊆ (lineSpace ℚ).Box ∧
    ¬ RuleE x ∧ RuleC x ∧ RuleS x ∧ RuleR x :=
  ⟨∅, empty_subset _, not_nonempty_empty, fun _ h => h.elim, fun _ ⟨⟨_, h, _⟩, _⟩ => h.elim,
    fun _ h => h.elim⟩

theorem independent_singular : ∃ x : Set (Set ℚ), x ⊆ (lineSpace ℚ).Box ∧
    RuleE x ∧ RuleC x ∧ ¬ RuleS x ∧ RuleR x := by
  refine ⟨(lineSpace ℚ).Box, le_rfl, ⟨{0}, line_box_iff.2 (isIvl_singleton 0)⟩,
    fun _ _ L hL _ => hL, fun h => ?_, fun K hK c hc hne => Or.inl (Space.box_side hK hc hne)⟩
  have := (line_singular_iff (x := (lineSpace ℚ).Box) fun I hI => line_box_iff.1 hI).1 h
    {0} (line_box_iff.2 (isIvl_singleton 0)) {1} (line_box_iff.2 (isIvl_singleton 1))
  simp at this

theorem independent_consistency : ∃ x : Set (Set ℚ), x ⊆ (lineSpace ℚ).Box ∧
    RuleE x ∧ ¬ RuleC x ∧ RuleS x ∧ RuleR x := by
  have hsh : Shrinks (lineSpace ℚ) 0 := by
    rintro C ⟨q, rfl | rfl⟩ h
    · have h : (0 : ℚ) < q := not_le.1 h
      exact ⟨lowCut 0, line_gapped h, le_refl (0 : ℚ)⟩
    · have h : q < (0 : ℚ) := not_le.1 h
      exact ⟨upCut 0, line_prec_iff.2 (Or.inr ⟨0, q, h, rfl, rfl⟩), le_refl (0 : ℚ)⟩
  have hint : Interpolates (lineSpace ℚ) := by
    intro D C h
    rcases line_prec_iff.1 h with ⟨d, c, h', rfl, rfl⟩ | ⟨d, c, h', rfl, rfl⟩
    · obtain ⟨m, h1, h2⟩ := exists_between h'
      exact ⟨lowCut m, line_gapped h1, line_gapped h2⟩
    · obtain ⟨m, h1, h2⟩ := exists_between h'
      exact ⟨upCut m, line_prec_iff.2 (Or.inr ⟨_, _, h2, rfl, rfl⟩),
        line_prec_iff.2 (Or.inr ⟨_, _, h1, rfl, rfl⟩)⟩
  refine ⟨{K | K ∈ pointFam (lineSpace ℚ) 0 ∧ K ⊆ Icc (-1) 1}, fun K h => h.1.1,
    ⟨{0}, ⟨line_box_iff.2 (isIvl_singleton 0), rfl⟩, by simp⟩, fun h => ?_, ?_, ?_⟩
  · have := (h {0} ⟨⟨line_box_iff.2 (isIvl_singleton 0), rfl⟩, by simp⟩ (Icc 0 2)
      (line_box_iff.2 (isIvl_Icc (by norm_num))) (by simp)).2
      (right_mem_Icc.2 (by norm_num : (0 : ℚ) ≤ 2))
    norm_num at this
  · rintro g ⟨⟨I, hI, hIs⟩, -⟩ ⟨-, J, hJ, hJs⟩
    exact g.gap 0 (hIs hI.1.2) (hJs hJ.1.2)
  · intro K hK c hc hne
    by_cases hn : K ∩ c.side ∈ pointFam (lineSpace ℚ) 0
    · exact Or.inl ⟨hn, inter_subset_left.trans hK.2⟩
    · right
      obtain ⟨D, C, hp, h1, h2⟩ := pointFam_oneGuard hsh hint K hK.1 c hc hne hn
      exact Space.reject_iff.2 ⟨[(D, C)], by simp, by simpa using hp,
        by simpa using ⟨h1, inter_subset_left.trans hK.2⟩, by simpa using h2⟩

theorem independent_refinement : ∃ x : Set (Set ℚ), x ⊆ (lineSpace ℚ).Box ∧
    RuleE x ∧ RuleC x ∧ RuleS x ∧ ¬ RuleR x := by
  have hb : ∀ I ∈ {K : Set ℚ | ∃ a b, a ≤ 0 ∧ 0 < b ∧ K = Icc a b}, IsIvl I := by
    rintro _ ⟨a, b, ha, hb, rfl⟩; exact isIvl_Icc (ha.trans hb.le)
  refine ⟨{K | ∃ a b, a ≤ 0 ∧ 0 < b ∧ K = Icc a b}, fun I hI => line_box_iff.2 (hb I hI),
    ⟨_, 0, 1, le_rfl, one_pos, rfl⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨a, b, ha, hb, rfl⟩ L hL h
    obtain ⟨c, d, hcd, rfl⟩ := line_box_iff.1 hL
    have h1 := h (left_mem_Icc.2 (ha.trans hb.le))
    have h2 := h (right_mem_Icc.2 (ha.trans hb.le))
    exact ⟨c, d, h1.1.trans ha, hb.trans_le h2.2, rfl⟩
  · refine (line_singular_iff hb).2 ?_
    rintro _ ⟨a, b, ha, hb, rfl⟩ _ ⟨c, d, hc, hd, rfl⟩
    exact ⟨0, ⟨ha, hb.le⟩, hc, hd.le⟩
  · intro h
    have := h (Icc 0 1) ⟨0, 1, le_rfl, one_pos, rfl⟩ (lowCut 0) (low_mem 0)
      ⟨0, ⟨le_rfl, zero_le_one⟩, le_refl (0 : ℚ)⟩
    have e : Icc (0 : ℚ) 1 ∩ (lowCut (0 : ℚ)).side = {0} := by
      ext p; simp only [lowCut, mem_inter_iff, mem_Icc, mem_Iic, mem_singleton_iff]
      exact ⟨fun h => le_antisymm h.2 h.1.1, fun h => by subst h; norm_num⟩
    rw [e] at this
    rcases this with ⟨a, b, ha, hb, he⟩ | hr
    · have : b ∈ ({0} : Set ℚ) := he ▸ right_mem_Icc.2 (ha.trans hb.le)
      exact hb.ne' this
    · obtain ⟨_, ⟨a, b, ha, hb, rfl⟩, _, hm⟩ := hr.retained
      exact hm 0 ⟨ha, hb.le⟩ rfl

end LinearStructures.Walls
