import LinearStructures.WallSplit
import LinearStructures.WallLine
import Mathlib.SetTheory.Ordinal.Family
import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal

/-!
# An uncountable set of walls (end of Section 10)

A dense line without endpoints satisfies the hypotheses of Section 8.4, and for the
lexicographic order on `(ω₁ + 1) × ℚ` the space of locating families is not first countable, so no
metric induces its topology.
-/

namespace LinearStructures.Walls

open Set Topology Filter

section Line

variable {Q : Type*} [LinearOrder Q] [DenselyOrdered Q] [NoMinOrder Q] [NoMaxOrder Q]

omit [DenselyOrdered Q] in
theorem line_gapped' {p q : Q} (h : p < q) : Prec (lineSpace Q).W (upCut q) (upCut p) :=
  line_prec_iff.2 (Or.inr ⟨q, p, h, rfl, rfl⟩)

/-- The point walls of a dense line without endpoints satisfy the hypotheses of Section 8.4. -/
theorem line_good : Good (lineSpace Q) where
  interp := by
    rintro D C h
    rcases line_prec_iff.1 h with ⟨d, c, hdc, rfl, rfl⟩ | ⟨d, c, hdc, rfl, rfl⟩
    · obtain ⟨e, h1, h2⟩ := exists_between hdc
      exact ⟨_, line_gapped h1, line_gapped h2⟩
    · obtain ⟨e, h1, h2⟩ := exists_between hdc
      exact ⟨_, line_gapped' h2, line_gapped' h1⟩
  inBox := fun p => ⟨{p}, line_box_iff.2 (isIvl_singleton p), rfl⟩
  shrinks := by
    rintro p _ ⟨q, rfl | rfl⟩ hp
    · obtain ⟨e, h1, h2⟩ := exists_between (not_le.1 hp : p < q)
      exact ⟨_, line_gapped h2, h1.le⟩
    · obtain ⟨e, h1, h2⟩ := exists_between (not_le.1 hp : q < p)
      exact ⟨_, line_gapped' h1, h2.le⟩
  bound := by
    intro J hJ K hK
    obtain ⟨a, b, hab, rfl⟩ := line_box_iff.1 hJ
    obtain ⟨c, d, hcd, rfl⟩ := line_box_iff.1 hK
    obtain ⟨u, hu⟩ := exists_lt (min a c)
    obtain ⟨v, hv⟩ := exists_gt (max b d)
    have huv : u ≤ v := (hu.trans_le ((min_le_left _ _).trans (hab.trans (le_max_left _ _)))).le.trans hv.le
    have e : inter [upCut u, lowCut v] = Icc u v := by
      simp only [inter_cons, inter_nil, inter_univ]; rfl
    refine ⟨[upCut u, lowCut v], e ▸ line_box_iff.2 (isIvl_Icc huv), fun C hC => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl
    · exact ⟨_, line_gapped' hu, fun p hp => (min_le_left _ _).trans hp.1,
        fun p hp => (min_le_right _ _).trans hp.1⟩
    · exact ⟨_, line_gapped hv, fun p hp => hp.2.trans (le_max_left _ _),
        fun p hp => hp.2.trans (le_max_right _ _)⟩
  sep := by
    intro p q hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨_, _, line_gapped h, le_refl p, le_refl q⟩
    · exact ⟨_, _, line_gapped' h, le_refl p, le_refl q⟩

omit [DenselyOrdered Q] in
theorem line_segIn : SegIn (lineSpace Q) (id : Q → Q) where
  inj := Function.injective_id
  box := fun a b => by
    by_cases h : a ≤ b
    · exact ⟨_, line_box_iff.2 (isIvl_Icc h), fun i h1 h2 => ⟨h1, h2⟩⟩
    · exact ⟨_, line_box_iff.2 (isIvl_singleton a), fun i h1 h2 => (h (h1.trans h2)).elim⟩
  conv := by
    rintro _ ⟨q, rfl | rfl⟩
    · change (Ici q)ᶜ.OrdConnected; rw [compl_Ici]; exact ordConnected_Iio
    · change (Iic q)ᶜ.OrdConnected; rw [compl_Iic]; exact ordConnected_Ioi
  conv' := by
    rintro _ ⟨q, rfl | rfl⟩
    · exact ordConnected_Ici
    · exact ordConnected_Iic

/-- If a gap of the line is not approached from below by a sequence, the space of locating families
is not first countable. -/
theorem not_firstCountable {A : LowerSet Q} (hA : IsGap A)
    (h : ∀ u : ℕ → Q, (∀ n, u n ∈ A) → ∃ q ∈ A, ∀ n, u n ≤ q) :
    ¬ FirstCountableTopology (Fam (lineSpace Q)) := by
  intro hf
  have h𝒮 := line_good (Q := Q)
  obtain ⟨⟨y, hy, _⟩, _⟩ := line_segIn.exists_limits h𝒮 hA
  have := low_neBot hA.lower
  have hcl : y ∈ closure (h𝒮.old '' (A : Set Q)) := by
    refine mem_closure_of_tendsto hy ?_
    obtain ⟨a, ha⟩ := hA.lower
    exact (ev_low ⟨a, ha⟩).2 ⟨a, ha, fun x hx _ => ⟨x, hx, rfl⟩⟩
  obtain ⟨v, hv, hvy⟩ := mem_closure_iff_seq_limit.1 hcl
  choose u hu huv using hv
  obtain ⟨q, hq, hle⟩ := h u hu
  obtain ⟨q', hq', hlt⟩ := hA.no_max q hq
  have h1 : y ∈ U (lineSpace Q) (upCut q) := by
    refine ⟨upCut q', line_gapped' hlt, h𝒮.limit_mem_V (l := map id (low A)) hy (up_mem q') ?_⟩
    rw [eventually_map]
    exact (ev_low hA.lower).2 ⟨q', hq', fun x _ hx => hx⟩
  obtain ⟨n, hn⟩ := (hvy.eventually_mem ((isOpen_U (up_mem q)).mem_nhds h1)).exists
  rw [← huv n] at hn
  exact (h𝒮.old_mem_U (up_mem q)).1 hn (hle n)

end Line

/-- The countable ordinals. -/
abbrev CountableOrd : Type 1 := Iio (Ordinal.omega 1)

/-- `(ω₁ + 1) × ℚ` with the lexicographic order. -/
abbrev LongLine : Type 1 := WithTop CountableOrd ×ₗ ℚ

theorem longLine_lt {a b : LongLine} :
    a < b ↔ (ofLex a).1 < (ofLex b).1 ∨ (ofLex a).1 = (ofLex b).1 ∧ (ofLex a).2 < (ofLex b).2 :=
  Prod.Lex.lt_iff

instance : NoMaxOrder LongLine := ⟨fun a =>
  ⟨toLex ((ofLex a).1, (ofLex a).2 + 1), longLine_lt.2 (Or.inr ⟨rfl, lt_add_one _⟩)⟩⟩

instance : NoMinOrder LongLine := ⟨fun a =>
  ⟨toLex ((ofLex a).1, (ofLex a).2 - 1), longLine_lt.2 (Or.inr ⟨rfl, sub_one_lt _⟩)⟩⟩

instance : DenselyOrdered LongLine := ⟨fun a b h => by
  rcases longLine_lt.1 h with h | ⟨h1, h2⟩
  · exact ⟨toLex ((ofLex a).1, (ofLex a).2 + 1), longLine_lt.2 (Or.inr ⟨rfl, lt_add_one _⟩),
      longLine_lt.2 (Or.inl h)⟩
  · obtain ⟨c, h3, h4⟩ := exists_between h2
    exact ⟨toLex ((ofLex a).1, c), longLine_lt.2 (Or.inr ⟨rfl, h3⟩),
      longLine_lt.2 (Or.inr ⟨h1, h4⟩)⟩⟩

/-- The points before the final rational block. -/
def beforeLast : LowerSet LongLine := ⟨{a | (ofLex a).1 < ⊤}, fun a b hba ha => by
  rcases hba.eq_or_lt with rfl | h
  · exact ha
  · rcases longLine_lt.1 h with h | ⟨h, _⟩
    · exact h.trans ha
    · change (ofLex b).1 < ⊤; rw [h]; exact ha⟩

theorem mem_beforeLast {a : LongLine} : a ∈ beforeLast ↔ (ofLex a).1 < ⊤ := Iff.rfl

theorem isGap_beforeLast : IsGap beforeLast where
  lower := ⟨toLex (((⟨0, Ordinal.omega_pos 1⟩ : CountableOrd) : WithTop CountableOrd), 0),
    WithTop.coe_lt_top _⟩
  upper := ⟨toLex (⊤, 0), fun h => lt_irrefl _ (mem_beforeLast.1 h)⟩
  no_max := fun a ha => ⟨toLex ((ofLex a).1, (ofLex a).2 + 1), ha,
    longLine_lt.2 (Or.inr ⟨rfl, lt_add_one _⟩)⟩
  no_min := fun a ha => ⟨toLex ((ofLex a).1, (ofLex a).2 - 1), ha,
    longLine_lt.2 (Or.inr ⟨rfl, sub_one_lt _⟩)⟩

/-- The walled line `(ω₁ + 1) × ℚ` satisfies the hypotheses of Section 8.4, and no metric induces
the topology of its space of locating families. -/
theorem no_compatible_metric : Good (lineSpace LongLine) ∧
    ¬ TopologicalSpace.MetrizableSpace (Fam (lineSpace LongLine)) := by
  refine ⟨line_good, fun hm => ?_⟩
  refine not_firstCountable isGap_beforeLast (fun u hu => ?_) inferInstance
  choose w hw using fun n => WithTop.ne_top_iff_exists.1 (mem_beforeLast.1 (hu n)).ne
  have hsup : ⨆ n, Order.succ (w n).1 < Ordinal.omega 1 := Ordinal.iSup_lt_omega_one fun n =>
    (Cardinal.isSuccLimit_omega 1).succ_lt (w n).2
  refine ⟨toLex (((⟨_, hsup⟩ : CountableOrd) : WithTop CountableOrd), 0), WithTop.coe_lt_top _,
    fun n => (longLine_lt.2 (Or.inl ?_)).le⟩
  rw [← hw n]
  refine WithTop.coe_lt_coe.2 (Subtype.coe_lt_coe.1 ?_)
  exact (Order.lt_succ _).trans_le (Ordinal.le_iSup (fun n => Order.succ (w n).1) n)

end LinearStructures.Walls
