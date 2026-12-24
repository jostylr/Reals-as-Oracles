import LinearStructures.Hulls

/-!
# Closing the collection of lines (Sections 2 and 4.4 of `linear-structures.tex`)

Maudlin's axioms (L3) and (L4), the examples of Section 2 that satisfy them, and Proposition 4.6:
a complete line system can be enlarged, on the same points, to one with (L3) and (L4) in which
every line is still complete.
-/

namespace LinearStructures

open Set

variable {S : Type*} {Λ : Set (Set S)}

/-- `p` is an endpoint of `l`: it is not strictly between two points of `l`. -/
def IsEnd (Λ : Set (Set S)) (l : Set S) (p : S) : Prop :=
  p ∈ l ∧ ∀ a ∈ l, ∀ b ∈ l, a ≠ b → p ∈ between Λ l a b → p = a ∨ p = b

/-- (L3), point-splicing. -/
def L3 (Λ : Set (Set S)) : Prop :=
  ∀ l ∈ Λ, ∀ m ∈ Λ, ∀ p, l ∩ m = {p} → IsEnd Λ l p → IsEnd Λ m p →
    (∀ n ∈ Λ, n ⊆ (l ∪ m) \ {p} → ¬ ((n ∩ l).Nonempty ∧ (n ∩ m).Nonempty)) → l ∪ m ∈ Λ

/-- The points of `T` between `a` and `b` in the order `r`. -/
def ival (r : S → S → Prop) (T : Set S) (a b : S) : Set S := {c | c ∈ T ∧ r a c ∧ r c b}

/-- `T`, ordered by `r`, is as in the hypothesis of (L4): the closed lines contained in it are
exactly its intervals between two distinct points. -/
def ClosedLinesAre (Λ : Set (Set S)) (r : S → S → Prop) (T : Set S) : Prop :=
  ∀ t ⊆ T, IsClosedLine Λ t ↔ ∃ a ∈ T, ∃ b ∈ T, a ≠ b ∧ r a b ∧ t = ival r T a b

/-- (L4), completion of the collection of lines. -/
def L4 (Λ : Set (Set S)) : Prop :=
  ∀ (T : Set S) (r : S → S → Prop), T.Nontrivial → LinOn r T → ClosedLinesAre Λ r T → T ∈ Λ

/-! ### Examples 2.1 and 2.4 -/

section Blocks

variable {Q κ : Type*} [LinearOrder Q]

/-- The convex subsets with at least two points that lie in one block of `c`. -/
def blockLines (c : Q → κ) : Set (Set Q) := {l | l ∈ convexLines Q ∧ ∀ a ∈ l, ∀ b ∈ l, c a = c b}

theorem ordLine_blockLines {c : Q → κ} {l : Set Q} (hl : l ∈ blockLines c) :
    OrdLine (blockLines c) l := fun m hm hm2 =>
  Iff.trans ⟨fun h => h.1, fun h => ⟨h, fun a ha b hb => hl.2 a (hm ha) b (hm hb)⟩⟩
    (ordLine_convexLines hl.1 m hm hm2)

theorem isLineSystem_blockLines (c : Q → κ) : IsLineSystem (blockLines c) where
  two := fun l (hl : l ∈ blockLines c) => hl.1.1
  seg := fun l (hl : l ∈ blockLines c) => ⟨(· ≤ ·), ⟨fun _ _ => le_rfl,
    fun _ _ _ _ _ _ => le_trans, fun _ _ _ _ => le_antisymm, fun a _ b _ => le_total a b⟩,
    ordLine_blockLines hl⟩

/-- Convex sets in blocks satisfy (L3). -/
theorem L3_blockLines (c : Q → κ) : L3 (blockLines c) := by
  intro l hl m hm p hp h1 h2 _
  have hpl : p ∈ l := h1.1
  have hpm : p ∈ m := h2.1
  have hend : ∀ {l : Set Q}, l ∈ blockLines c → IsEnd (blockLines c) l p →
      (∀ q ∈ l, p ≤ q) ∨ ∀ q ∈ l, q ≤ p := by
    intro l hl h
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨a, ha, hap⟩, b, hb, hpb⟩ := hcon
    rcases h.2 a ha b hb (hap.trans hpb).ne (by
      rw [(ordLine_blockLines hl).between_eq ha hb (hap.trans hpb)]
      exact ⟨⟨hap.le, hpb.le⟩, h.1⟩) with e | e
    · exact hap.ne e.symm
    · exact hpb.ne e
  have hnt : ∀ {l : Set Q}, l ∈ blockLines c → ∃ q ∈ l, q ≠ p := fun hl => hl.1.1.exists_ne p
  obtain ⟨a, ha, hap⟩ := hnt hl
  obtain ⟨b, hb, hbp⟩ := hnt hm
  have hno : ∀ q, q ∈ l → q ∈ m → q = p := fun q h h' => (hp.subset ⟨h, h'⟩ : q ∈ ({p} : Set Q))
  have hopp : ((∀ q ∈ l, p ≤ q) ∧ ∀ q ∈ m, q ≤ p) ∨ ((∀ q ∈ l, q ≤ p) ∧ ∀ q ∈ m, p ≤ q) := by
    rcases hend hl h1 with h3 | h3 <;> rcases hend hm h2 with h4 | h4
    · rcases le_total a b with h | h
      · exact (hap (hno a ha (hm.1.2.out hpm hb ⟨h3 a ha, h⟩))).elim
      · exact (hbp (hno b (hl.1.2.out hpl ha ⟨h4 b hb, h⟩) hb)).elim
    · exact Or.inl ⟨h3, h4⟩
    · exact Or.inr ⟨h3, h4⟩
    · rcases le_total a b with h | h
      · exact (hbp (hno b (hl.1.2.out ha hpl ⟨h, h4 b hb⟩) hb)).elim
      · exact (hap (hno a ha (hm.1.2.out hb hpm ⟨h, h3 a ha⟩))).elim
  have hblock : ∀ q ∈ l ∪ m, c q = c p := by
    rintro q (h | h)
    exacts [hl.2 q h p hpl, hm.2 q h p hpm]
  refine ⟨⟨hl.1.1.mono subset_union_left, ⟨?_⟩⟩, fun a ha b hb => (hblock a ha).trans (hblock b hb).symm⟩
  rintro x hx y hy z ⟨h3, h4⟩
  have hl' := hl.1.2
  have hm' := hm.1.2
  rcases le_total z p with h | h
  · rcases hx with hx | hx
    · exact Or.inl (hl'.out hx hpl ⟨h3, h⟩)
    · exact Or.inr (hm'.out hx hpm ⟨h3, h⟩)
  · rcases hy with hy | hy
    · exact Or.inl (hl'.out hpl hy ⟨h, h4⟩)
    · exact Or.inr (hm'.out hpm hy ⟨h, h4⟩)

/-- Convex sets in blocks satisfy (L4). -/
theorem L4_blockLines (c : Q → κ) : L4 (blockLines c) := by
  intro T r hT hr h
  have key : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → ∃ t ∈ blockLines c, t ⊆ T ∧ a ∈ t ∧ b ∈ t := by
    intro a ha b hb hab
    rcases hr.2.2.2 a ha b hb with h1 | h1
    · exact ⟨ival r T a b, ((h _ fun _ (h : _ ∈ ival _ _ _ _) => h.1).2 ⟨a, ha, b, hb, hab, h1, rfl⟩).1, fun _ h => h.1,
        ⟨ha, hr.1 a ha, h1⟩, ⟨hb, h1, hr.1 b hb⟩⟩
    · exact ⟨ival r T b a, ((h _ fun _ (h : _ ∈ ival _ _ _ _) => h.1).2 ⟨b, hb, a, ha, hab.symm, h1, rfl⟩).1,
        fun _ h => h.1, ⟨ha, h1, hr.1 a ha⟩, ⟨hb, hr.1 b hb, h1⟩⟩
  refine ⟨⟨hT, ⟨fun a ha b hb d hd => ?_⟩⟩, fun a ha b hb => ?_⟩
  · by_cases hab : a = b
    · subst hab; rw [← le_antisymm hd.1 hd.2]; exact ha
    · obtain ⟨t, ht, h1, h2, h3⟩ := key a ha b hb hab
      exact h1 (ht.1.2.out h2 h3 hd)
  · by_cases hab : a = b
    · rw [hab]
    · obtain ⟨t, ht, h1, h2, h3⟩ := key a ha b hb hab
      exact ht.2 a h2 b h3

theorem blockLines_unit : blockLines (fun _ : Q => ()) = convexLines Q := by
  ext l; exact ⟨fun h => h.1, fun h => ⟨h, fun _ _ _ _ => rfl⟩⟩

/-- Example 2.1 satisfies (L3) and (L4). -/
theorem L3_L4_line : L3 (convexLines Q) ∧ L4 (convexLines Q) := by
  rw [← blockLines_unit]; exact ⟨L3_blockLines _, L4_blockLines _⟩

/-- Example 2.4: the rationals with the convex sets on one side of `√2`; (L1) to (L4) hold. -/
theorem cut_example : IsLineSystem (blockLines fun q : ℚ => (q : ℝ) < √2) ∧
    L3 (blockLines fun q : ℚ => (q : ℝ) < √2) ∧ L4 (blockLines fun q : ℚ => (q : ℝ) < √2) :=
  ⟨isLineSystem_blockLines _, L3_blockLines _, L4_blockLines _⟩

end Blocks

/-! ### Adjoining a line -/

/-- The order `r` on `T` fits the lines of `Λ`: old lines inside `T` are convex, and a segment of
`T` inside an old line is an old line. -/
structure Fits (Λ : Set (Set S)) (r : S → S → Prop) (T : Set S) : Prop where
  lin : LinOn r T
  two : T.Nontrivial
  old : ∀ m ∈ Λ, m ⊆ T → ConvIn r T m
  seg : ∀ l ∈ Λ, ∀ m ⊆ l, m ⊆ T → m.Nontrivial → ConvIn r T m → m ∈ Λ

/-- `Λ` with `T` and its segments. -/
def adjoin (Λ : Set (Set S)) (r : S → S → Prop) (T : Set S) : Set (Set S) :=
  Λ ∪ {m | m ⊆ T ∧ m.Nontrivial ∧ ConvIn r T m}

variable {r : S → S → Prop} {T : Set S}

theorem ConvIn.mono {L M N : Set S} (h : ConvIn r L N) (hM : M ⊆ L) : ConvIn r M N :=
  fun a ha b hb c hc => h a ha b hb c (hM hc)

/-- Inside an old line the enlarged system has only old lines. -/
theorem Fits.mem_old (h : Fits Λ r T) {l m : Set S} (hl : l ∈ Λ) (hm : m ⊆ l) :
    m ∈ adjoin Λ r T ↔ m ∈ Λ :=
  ⟨fun h' => h'.elim id fun h1 => h.seg l hl m hm h1.1 h1.2.1 h1.2.2, Or.inl⟩

/-- Adjoining a fitting line gives a line system. -/
theorem Fits.isLineSystem (h : Fits Λ r T) (hΛ : IsLineSystem Λ) : IsLineSystem (adjoin Λ r T) where
  two := by rintro l (hl | hl); exacts [hΛ.two l hl, hl.2.1]
  seg := by
    rintro l (hl | ⟨h1, h2, h3⟩)
    · obtain ⟨r', h1, h2⟩ := hΛ.seg l hl
      exact ⟨r', h1, fun m hm hm2 => (h.mem_old hl hm).trans (h2 m hm hm2)⟩
    · refine ⟨r, ⟨fun a ha => h.lin.1 a (h1 ha), fun a ha b hb c hc =>
        h.lin.2.1 a (h1 ha) b (h1 hb) c (h1 hc), fun a ha b hb => h.lin.2.2.1 a (h1 ha) b (h1 hb),
        fun a ha b hb => h.lin.2.2.2 a (h1 ha) b (h1 hb)⟩, fun m hm hm2 => ⟨?_, fun h4 => Or.inr
          ⟨hm.trans h1, hm2, fun a ha b hb c hc hac hcb =>
            h4 a ha b hb c (h3 a (hm ha) b (hm hb) c hc hac hcb) hac hcb⟩⟩⟩
      rintro (h4 | h4)
      · exact (h.old m h4 (hm.trans h1)).mono h1
      · exact h4.2.2.mono h1

theorem Fits.between_old (h : Fits Λ r T) {l : Set S} (hl : l ∈ Λ) (a b : S) :
    between (adjoin Λ r T) l a b = between Λ l a b := by
  ext c
  exact and_congr_right fun _ => ⟨fun h1 m hm => h1 m (Or.inl hm), fun h1 m hm hml =>
    h1 m ((h.mem_old hl hml).1 hm) hml⟩

theorem Fits.ivl_old (h : Fits Λ r T) {l : Set S} (hl : l ∈ Λ) :
    Ivl (adjoin Λ r T) l = Ivl Λ l := by
  funext I; simp only [Ivl, h.between_old hl]

/-- A line system all of whose lines are complete: dense, and every relation is rooted. -/
def IsComplete (Λ : Set (Set S)) : Prop :=
  IsDense Λ ∧ ∀ l ∈ Λ, ∀ x, RelP (Ivl Λ l) x → ∃ p, {p} ∈ x

/-- Adjoining a fitting line keeps the system complete if every pair of points of `T` has an old
line inside its interval, and every relation has a singleton or an old line among its members. -/
theorem Fits.complete (h : Fits Λ r T) (hΛ : IsLineSystem Λ) (hc : IsComplete Λ)
    (h1 : ∀ l ⊆ T, l.Nontrivial → ConvIn r T l → ∀ a ∈ l, ∀ b ∈ l, a ≠ b →
      ∃ c ∈ between (adjoin Λ r T) l a b, c ≠ a ∧ c ≠ b)
    (h2 : ∀ l ⊆ T, l.Nontrivial → ConvIn r T l → ∀ x, RelP (Ivl (adjoin Λ r T) l) x →
      (∃ p, {p} ∈ x) ∨ ∃ I ∈ x, I ∈ Λ) : IsComplete (adjoin Λ r T) := by
  have hΛ' := h.isLineSystem hΛ
  constructor
  · rintro l (hl | hl) a ha b hb hab
    · rw [h.between_old hl]; exact hc.1 l hl a ha b hb hab
    · exact h1 l hl.1 hl.2.1 hl.2.2 a ha b hb hab
  · rintro l (hl | hl) x hx
    · rw [h.ivl_old hl] at hx; exact hc.2 l hl x hx
    · rcases h2 l hl.1 hl.2.1 hl.2.2 x hx with h3 | ⟨I, hI, hIΛ⟩
      · exact h3
      · have hcl : IsClosedLine (adjoin Λ r T) I := hΛ'.closedLine_of_ivl (Or.inr hl) (hx.ivl I hI)
          (hΛ.two I hIΛ)
        have h4 : RelP (Ivl (adjoin Λ r T) I) (restr x I) := by
          rw [hΛ'.ivl_sub (Or.inr hl) hcl.1 (hx.ivl I hI).subset]; exact restr_isRel hx hI
        rw [h.ivl_old hIΛ] at h4
        obtain ⟨p, hp⟩ := hc.2 I hIΛ _ h4
        exact ⟨p, hp.1⟩

/-! ### Repairing (L4) -/

theorem ival_conv (hr : LinOn r T) {a b : S} (ha : a ∈ T) (hb : b ∈ T) :
    ConvIn r T (ival r T a b) := fun u hu v hv c hc huc hcv =>
  ⟨hc, hr.2.1 a ha u hu.1 c hc hu.2.1 huc, hr.2.1 c hc v hv.1 b hb hcv hv.2.2⟩

/-- In a line system, a segment of `T` between two points, computed in any order fitting `T`. -/
theorem Fits.between_new (h : Fits Λ r T) {l : Set S} (hl : l ⊆ T)
    (hlc : ConvIn r T l) {a b : S} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) (hr : r a b) :
    between (adjoin Λ r T) l a b = ival r T a b := by
  have hsub : ival r T a b ⊆ l := fun c hc => hlc a ha b hb c hc.1 hc.2.1 hc.2.2
  have ha' : a ∈ ival r T a b := ⟨hl ha, h.lin.1 a (hl ha), hr⟩
  have hb' : b ∈ ival r T a b := ⟨hl hb, hr, h.lin.1 b (hl hb)⟩
  apply Subset.antisymm
  · intro c hc
    exact hc.2 _ (Or.inr ⟨fun _ (h : _ ∈ ival _ _ _ _) => h.1, ⟨a, ha', b, hb', hab⟩, ival_conv h.lin (hl ha) (hl hb)⟩)
      hsub ha' hb'
  · intro c hc
    refine ⟨hsub hc, fun m hm hml ham hbm => ?_⟩
    have : ConvIn r T m := hm.elim (fun h1 => h.old m h1 (hml.trans hl)) fun h1 => h1.2.2
    exact this a ham b hbm c hc.1 hc.2.1 hc.2.2

/-- The intervals of a new line. -/
theorem Fits.ivl_new (h : Fits Λ r T) {l : Set S} (hl : l ⊆ T) (hlc : ConvIn r T l) {I : Set S}
    (hI : Ivl (adjoin Λ r T) l I) :
    (∃ p ∈ l, I = {p}) ∨ ∃ a ∈ l, ∃ b ∈ l, a ≠ b ∧ r a b ∧ I = ival r T a b := by
  rcases hI with h1 | ⟨a, ha, b, hb, hab, rfl⟩
  · exact Or.inl h1
  · rcases h.lin.2.2.2 a (hl ha) b (hl hb) with h2 | h2
    · exact Or.inr ⟨a, ha, b, hb, hab, h2, h.between_new hl hlc ha hb hab h2⟩
    · refine Or.inr ⟨b, hb, a, ha, hab.symm, h2, ?_⟩
      rw [between_comm]; exact h.between_new hl hlc hb ha hab.symm h2

/-- Convexity in a line, read off from its intervals. -/
theorem IsLineSystem.mem_iff_between (hΛ : IsLineSystem Λ) {l m : Set S} (hl : l ∈ Λ) (hm : m ⊆ l)
    (hm2 : m.Nontrivial) : m ∈ Λ ↔ ∀ a ∈ m, ∀ b ∈ m, a ≠ b → between Λ l a b ⊆ m := by
  constructor
  · exact fun h a ha b hb _ c hc => hc.2 m h hm ha hb
  · intro h
    obtain ⟨o, ho⟩ := hΛ.exists_ord hl
    refine (ho m hm hm2).2 fun a ha b hb c hc hac hcb => ?_
    rcases (hac.trans hcb).eq_or_lt with rfl | hab
    · rwa [le_antisymm hcb hac]
    · refine h a ha b hb hab.ne ?_
      rw [ho.between_eq (hm ha) (hm hb) hab]; exact ⟨⟨hac, hcb⟩, hc⟩

theorem IsLineSystem.between_mem (hΛ : IsLineSystem Λ) {l : Set S} (hl : l ∈ Λ) {a b : S}
    (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) : between Λ l a b ∈ Λ :=
  (hΛ.joins_between hl ha hb hab).1

/-- A line required by (L4) fits. -/
theorem fits_L4 (hΛ : IsLineSystem Λ) (hT : T.Nontrivial) (hr : LinOn r T)
    (h : ClosedLinesAre Λ r T) : Fits Λ r T := by
  refine ⟨hr, hT, fun m hm hmT a ha b hb c hc hac hcb => ?_, fun l hl m hml hmT hm2 hmc => ?_⟩
  · by_cases hab : a = b
    · subst hab; rwa [← hr.2.2.1 a (hmT ha) c hc hac hcb]
    have hj := hΛ.joins_between hm ha hb hab
    obtain ⟨u, hu, v, hv, -, -, e⟩ := (h _ (between_subset.trans hmT)).1
      ⟨hj.1, Or.inr ⟨a, hj.2.1, b, hj.2.2.1, hab, hj.2.2.2.2⟩⟩
    refine (between_subset : between Λ m a b ⊆ m) ?_
    rw [e]
    exact ival_conv hr hu hv a (e ▸ hj.2.1) b (e ▸ hj.2.2.1) c hc hac hcb
  · refine (hΛ.mem_iff_between hl hml hm2).2 fun a ha b hb hab => ?_
    have key : ∀ a ∈ m, ∀ b ∈ m, a ≠ b → r a b → between Λ l a b ⊆ m := by
      intro a ha b hb hab hrab c hc
      have hsub : ival r T a b ⊆ m := fun d hd => hmc a ha b hb d hd.1 hd.2.1 hd.2.2
      have hcl := (h (ival r T a b) fun _ h => h.1).2 ⟨a, hmT ha, b, hmT hb, hab, hrab, rfl⟩
      exact hsub (hc.2 _ hcl.1 (hsub.trans hml) ⟨hmT ha, hr.1 a (hmT ha), hrab⟩
        ⟨hmT hb, hrab, hr.1 b (hmT hb)⟩)
    rcases hr.2.2.2 a (hmT ha) b (hmT hb) with h1 | h1
    · exact key a ha b hb hab h1
    · rw [between_comm]; exact key b hb a ha hab.symm h1

/-- Adjoining a line required by (L4) keeps a system complete. -/
theorem complete_L4 (hΛ : IsLineSystem Λ) (hc : IsComplete Λ) (hT : T.Nontrivial) (hr : LinOn r T)
    (h : ClosedLinesAre Λ r T) : IsComplete (adjoin Λ r T) := by
  have hf := fits_L4 hΛ hT hr h
  refine hf.complete hΛ hc ?_ ?_
  · have key : ∀ l ⊆ T, ConvIn r T l → ∀ a ∈ l, ∀ b ∈ l, a ≠ b → r a b →
        ∃ c ∈ between (adjoin Λ r T) l a b, c ≠ a ∧ c ≠ b := by
      intro l hl hlc a ha b hb hab hrab
      rw [hf.between_new hl hlc ha hb hab hrab]
      have hcl := (h (ival r T a b) fun _ h => h.1).2 ⟨a, hl ha, b, hl hb, hab, hrab, rfl⟩
      obtain ⟨c, hc1, hc2⟩ := hc.1 _ hcl.1 a ⟨hl ha, hr.1 a (hl ha), hrab⟩ b
        ⟨hl hb, hrab, hr.1 b (hl hb)⟩ hab
      exact ⟨c, hc1.1, hc2⟩
    intro l hl _ hlc a ha b hb hab
    rcases hr.2.2.2 a (hl ha) b (hl hb) with h1 | h1
    · exact key l hl hlc a ha b hb hab h1
    · obtain ⟨c, h2, h3, h4⟩ := key l hl hlc b hb a ha hab.symm h1
      exact ⟨c, by rwa [between_comm], h4, h3⟩
  · intro l hl _ hlc x hx
    obtain ⟨I, hI⟩ := hx.nonempty
    rcases hf.ivl_new hl hlc (hx.ivl I hI) with ⟨p, _, rfl⟩ | ⟨a, ha, b, hb, hab, hrab, rfl⟩
    · exact Or.inl ⟨p, hI⟩
    · exact Or.inr ⟨_, hI, ((h (ival r T a b) fun _ h => h.1).2
        ⟨a, hl ha, b, hl hb, hab, hrab, rfl⟩).1⟩

/-! ### Repairing (L3) -/

/-- The data of a violation of (L3). -/
structure Joint (Λ : Set (Set S)) (l m : Set S) (p : S) : Prop where
  left : l ∈ Λ
  right : m ∈ Λ
  inter : l ∩ m = {p}
  endl : IsEnd Λ l p
  endr : IsEnd Λ m p
  apart : ∀ n ∈ Λ, n ⊆ (l ∪ m) \ {p} → ¬ ((n ∩ l).Nonempty ∧ (n ∩ m).Nonempty)

theorem Joint.symm {l m : Set S} {p : S} (h : Joint Λ l m p) : Joint Λ m l p :=
  ⟨h.right, h.left, by rw [inter_comm]; exact h.inter, h.endr, h.endl, fun n hn hs h' =>
    h.apart n hn (by rwa [union_comm]) h'.symm⟩

/-- An old line through the joint contains with a point of an arm the part of the arm up to the
joint. -/
theorem Joint.arm (hΛ : IsLineSystem Λ) {l m : Set S} {p : S} (h : Joint Λ l m p) {n : Set S}
    (hn : n ∈ Λ) (hnT : n ⊆ l ∪ m) (hp : p ∈ n) {a : S} (ha : a ∈ n) (hal : a ∈ l) (hap : a ≠ p) :
    between Λ l a p ⊆ n := by
  have hN := hΛ.between_mem hn ha hp hap
  have hsub : between Λ n a p ⊆ l := by
    intro d hd
    rcases hnT hd.1 with h1 | h1
    · exact h1
    by_cases hdp : d = p
    · rw [hdp]; exact h.endl.1
    exfalso
    have had : a ≠ d := by
      rintro rfl
      exact hap (h.inter.subset ⟨hal, h1⟩)
    refine h.apart _ (hΛ.between_mem hn ha hd.1 had) (fun c hc => ⟨hnT hc.1, ?_⟩)
      ⟨⟨a, left_mem_between ha, hal⟩, ⟨d, right_mem_between hd.1, h1⟩⟩
    rintro rfl
    -- `p` between `a` and `d`, and `d` between `a` and `p`
    obtain ⟨o, ho⟩ := hΛ.exists_ord hn
    rcases lt_or_gt_of_ne had with h2 | h2
    · rw [ho.between_eq ha hd.1 h2] at hc
      have h3 : a < c := lt_of_le_of_ne hc.1.1 hap
      rw [ho.between_eq ha hp h3] at hd
      exact hdp (le_antisymm hd.1.2 hc.1.2)
    · rw [between_comm, ho.between_eq hd.1 ha h2] at hc
      have h3 : c < a := lt_of_le_of_ne hc.1.2 hap.symm
      rw [between_comm, ho.between_eq hp ha h3] at hd
      exact hdp (le_antisymm hc.1.1 hd.1.1)
  exact fun c hc => (hc.2 _ hN hsub (left_mem_between ha) (right_mem_between hp)).1

/-- An order of an arm with the joint at the top. -/
theorem IsEnd.exists_ord (hΛ : IsLineSystem Λ) {l : Set S} (hl : l ∈ Λ) {p : S}
    (h : IsEnd Λ l p) : (∃ o : LinearOrder S, @OrdLine S o Λ l ∧ ∀ q ∈ l, o.le q p) ∧
      ∃ o : LinearOrder S, @OrdLine S o Λ l ∧ ∀ q ∈ l, o.le p q := by
  obtain ⟨o, ho⟩ := hΛ.exists_ord hl
  have hd : @OrdLine S (inferInstanceAs (LinearOrder Sᵒᵈ)) Λ l := by
    intro n hn hn2
    refine (ho n hn hn2).trans ?_
    exact ⟨fun h a ha b hb c hc h1 h2 => h b hb a ha c hc h2 h1,
      fun h a ha b hb c hc h1 h2 => h b hb a ha c hc h2 h1⟩
  have : (∀ q ∈ l, q ≤ p) ∨ ∀ q ∈ l, p ≤ q := by
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨b, hb, hpb⟩, a, ha, hap⟩ := hcon
    rcases h.2 a ha b hb (hap.trans hpb).ne (by
      rw [ho.between_eq ha hb (hap.trans hpb)]; exact ⟨⟨hap.le, hpb.le⟩, h.1⟩) with e | e
    · exact hap.ne e.symm
    · exact hpb.ne e
  rcases this with h1 | h1
  · exact ⟨⟨o, ho, h1⟩, ⟨inferInstanceAs (LinearOrder Sᵒᵈ), hd, h1⟩⟩
  · exact ⟨⟨inferInstanceAs (LinearOrder Sᵒᵈ), hd, h1⟩, ⟨o, ho, h1⟩⟩

theorem mem_between_ord (o : LinearOrder S) {l : Set S} (ho : OrdLine Λ l) {a b : S} (ha : a ∈ l)
    (hb : b ∈ l) (hab : a ≠ b) (h : a ≤ b) {c : S} :
    c ∈ between Λ l a b ↔ (o.le a c ∧ o.le c b) ∧ c ∈ l := by
  rw [ho.between_eq ha hb (lt_of_le_of_ne h hab)]; exact Iff.rfl

/-- The order of the spliced line, in terms of the betweenness of the arms. -/
theorem Joint.exists_order (hΛ : IsLineSystem Λ) {l m : Set S} {p : S} (h : Joint Λ l m p) :
    ∃ r : S → S → Prop, LinOn r (l ∪ m) ∧ (∀ a ∈ l, ∀ b ∈ m, r a b) ∧
      (∀ a ∈ l, ∀ b ∈ l, a ≠ b → r a b → ival r (l ∪ m) a b = between Λ l a b) ∧
      (∀ a ∈ m, ∀ b ∈ m, a ≠ b → r a b → ival r (l ∪ m) a b = between Λ m a b) := by
  obtain ⟨⟨o, ho, hop⟩, -⟩ := h.endl.exists_ord hΛ h.left
  obtain ⟨-, ⟨o', ho', hop'⟩⟩ := h.endr.exists_ord hΛ h.right
  have hpl := h.endl.1
  have hpm := h.endr.1
  have hlm : ∀ q, q ∈ l → q ∈ m → q = p := fun q h1 h2 => h.inter.subset ⟨h1, h2⟩
  let r : S → S → Prop := fun x y => (x ∈ l ∧ y ∈ l ∧ o.le x y) ∨ (x ∈ m ∧ y ∈ m ∧ o'.le x y) ∨
    (x ∈ l ∧ y ∈ m)
  have orefl := o.le_refl
  have orefl' := o'.le_refl
  have hrl : ∀ a ∈ l, ∀ b ∈ l, (r a b ↔ o.le a b) := by
    intro a ha b hb
    refine ⟨?_, fun h => Or.inl ⟨ha, hb, h⟩⟩
    rintro (h | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩)
    · exact h.2.2
    · rw [hlm a ha h1, hlm b hb h2]; exact orefl p
    · rw [hlm b hb h2]; exact hop a ha
  have hrm : ∀ a ∈ m, ∀ b ∈ m, (r a b ↔ o'.le a b) := by
    intro a ha b hb
    refine ⟨?_, fun h => Or.inr (Or.inl ⟨ha, hb, h⟩)⟩
    rintro (⟨h1, h2, h3⟩ | h | ⟨h1, h2⟩)
    · rw [hlm a h1 ha, hlm b h2 hb]
    · exact h.2.2
    · rw [hlm a h1 ha]; exact hop' b hb
  have hrlm : ∀ a ∈ l, ∀ b ∈ m, r a b := fun a ha b hb => Or.inr (Or.inr ⟨ha, hb⟩)
  have hrml : ∀ a ∈ m, ∀ b ∈ l, r a b → a = p ∧ b = p := by
    rintro a ha b hb (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩)
    · have := hlm a h1 ha
      subst this
      exact ⟨rfl, o.le_antisymm _ _ (hop b hb) h3⟩
    · have := hlm b hb h2
      subst this
      exact ⟨o'.le_antisymm _ _ h3 (hop' a ha), rfl⟩
    · exact ⟨hlm a h1 ha, hlm b hb h2⟩
  refine ⟨r, ⟨?_, ?_, ?_, ?_⟩, hrlm, ?_, ?_⟩
  · rintro a (ha | ha)
    · exact (hrl a ha a ha).2 (orefl a)
    · exact (hrm a ha a ha).2 (orefl' a)
  · rintro a ha b hb c hc hab hbc
    rcases ha with ha | ha
    · rcases hc with hc | hc
      · rcases hb with hb | hb
        · exact (hrl a ha c hc).2 (o.le_trans _ _ _ ((hrl a ha b hb).1 hab) ((hrl b hb c hc).1 hbc))
        · rw [(hrml b hb c hc hbc).2]; exact (hrl a ha p hpl).2 (hop a ha)
      · exact hrlm a ha c hc
    · rcases hb with hb | hb
      · obtain ⟨rfl, rfl⟩ := hrml a ha b hb hab
        exact hbc
      · rcases hc with hc | hc
        · obtain ⟨rfl, rfl⟩ := hrml b hb c hc hbc
          exact hab
        · exact (hrm a ha c hc).2 (o'.le_trans _ _ _ ((hrm a ha b hb).1 hab)
            ((hrm b hb c hc).1 hbc))
  · rintro a (ha | ha) b (hb | hb) hab hba
    · exact o.le_antisymm _ _ ((hrl a ha b hb).1 hab) ((hrl b hb a ha).1 hba)
    · have := hrml b hb a ha hba; rw [this.1, this.2]
    · have := hrml a ha b hb hab; rw [this.1, this.2]
    · exact o'.le_antisymm _ _ ((hrm a ha b hb).1 hab) ((hrm b hb a ha).1 hba)
  · rintro a (ha | ha) b (hb | hb)
    · exact (o.le_total a b).imp (hrl a ha b hb).2 (hrl b hb a ha).2
    · exact Or.inl (hrlm a ha b hb)
    · exact Or.inr (hrlm b hb a ha)
    · exact (o'.le_total a b).imp (hrm a ha b hb).2 (hrm b hb a ha).2
  · intro a ha b hb hab hrab
    ext c
    rw [mem_between_ord o ho ha hb hab ((hrl a ha b hb).1 hrab)]
    constructor
    · rintro ⟨hc, h1, h2⟩
      have hcl : c ∈ l := by
        rcases hc with hc | hc
        · exact hc
        · rw [(hrml c hc b hb h2).1]; exact hpl
      exact ⟨⟨(hrl a ha c hcl).1 h1, (hrl c hcl b hb).1 h2⟩, hcl⟩
    · rintro ⟨⟨h1, h2⟩, hcl⟩
      exact ⟨Or.inl hcl, (hrl a ha c hcl).2 h1, (hrl c hcl b hb).2 h2⟩
  · intro a ha b hb hab hrab
    ext c
    rw [mem_between_ord o' ho' ha hb hab ((hrm a ha b hb).1 hrab)]
    constructor
    · rintro ⟨hc, h1, h2⟩
      have hcl : c ∈ m := by
        rcases hc with hc | hc
        · rw [(hrml a ha c hc h1).2]; exact hpm
        · exact hc
      exact ⟨⟨(hrm a ha c hcl).1 h1, (hrm c hcl b hb).1 h2⟩, hcl⟩
    · rintro ⟨⟨h1, h2⟩, hcl⟩
      exact ⟨Or.inr hcl, (hrm a ha c hcl).2 h1, (hrm c hcl b hb).2 h2⟩

/-- Every pair of distinct points of the spliced line, in order, is in one arm or on both sides of
the joint. -/
theorem Joint.cases {l m : Set S} {p : S} (h : Joint Λ l m p) (hr : LinOn r (l ∪ m))
    (hlm : ∀ a ∈ l, ∀ b ∈ m, r a b) {a b : S} (ha : a ∈ l ∪ m) (hb : b ∈ l ∪ m) (hab : a ≠ b)
    (hrab : r a b) : (a ∈ l ∧ b ∈ l) ∨ (a ∈ m ∧ b ∈ m) ∨ (a ∈ l ∧ b ∈ m ∧ a ≠ p ∧ b ≠ p) := by
  have hpl := h.endl.1
  have hpm := h.endr.1
  rcases id ha with ha' | ha' <;> rcases id hb with hb' | hb'
  · exact Or.inl ⟨ha', hb'⟩
  · by_cases h1 : a = p
    · exact Or.inr (Or.inl ⟨h1 ▸ hpm, hb'⟩)
    · by_cases h2 : b = p
      · exact Or.inl ⟨ha', h2 ▸ hpl⟩
      · exact Or.inr (Or.inr ⟨ha', hb', h1, h2⟩)
  · exact (hab (hr.2.2.1 a ha b hb hrab (hlm b hb' a ha'))).elim
  · exact Or.inr (Or.inl ⟨ha', hb'⟩)

/-- A splice required by (L3) fits, and it keeps a complete system complete. -/
theorem Joint.fits (hΛ : IsLineSystem Λ) {l m : Set S} {p : S} (h : Joint Λ l m p) :
    ∃ r, Fits Λ r (l ∪ m) ∧ (IsComplete Λ → IsComplete (adjoin Λ r (l ∪ m))) := by
  obtain ⟨r, hr, hlm, hl, hm⟩ := h.exists_order hΛ
  have hpl := h.endl.1
  have hpm := h.endr.1
  have hpT : p ∈ l ∪ m := Or.inl hpl
  have hle : ∀ a ∈ l, r a p := fun a ha => hlm a ha p hpm
  have hge : ∀ b ∈ m, r p b := fun b hb => hlm p hpl b hb
  -- every piece of an interval across the joint
  have hsplit : ∀ a ∈ l, ∀ b ∈ m, ∀ c ∈ ival r (l ∪ m) a b,
      c ∈ ival r (l ∪ m) a p ∨ c ∈ ival r (l ∪ m) p b := by
    rintro a ha b hb c ⟨hc, h1, h2⟩
    rcases hc with hc | hc
    · exact Or.inl ⟨Or.inl hc, h1, hle c hc⟩
    · exact Or.inr ⟨Or.inr hc, hge c hc, h2⟩
  have hf : Fits Λ r (l ∪ m) := by
    refine ⟨hr, (hΛ.two l h.left).mono subset_union_left, ?_, ?_⟩
    · intro n hn hnT a ha b hb c hc hac hcb
      by_cases hab : a = b
      · subst hab; rwa [← hr.2.2.1 a (hnT ha) c hc hac hcb]
      have hrab := hr.2.1 a (hnT ha) c hc b (hnT hb) hac hcb
      by_cases hp : p ∈ n
      · have hL : ∀ a ∈ n, a ∈ l → ival r (l ∪ m) a p ⊆ n := by
          intro a ha hal
          by_cases hap : a = p
          · subst hap
            intro c hc; rwa [← hr.2.2.1 a (hnT ha) c hc.1 hc.2.1 hc.2.2]
          · rw [hl a hal p hpl hap (hle a hal)]; exact h.arm hΛ hn hnT hp ha hal hap
        have hM : ∀ b ∈ n, b ∈ m → ival r (l ∪ m) p b ⊆ n := by
          intro b hb hbm
          by_cases hbp : b = p
          · subst hbp
            intro c hc; rwa [← hr.2.2.1 b (hnT hb) c hc.1 hc.2.1 hc.2.2]
          · rw [hm p hpm b hbm (Ne.symm hbp) (hge b hbm), between_comm]
            exact h.symm.arm hΛ hn (by rwa [union_comm]) hp hb hbm hbp
        rcases h.cases hr hlm (hnT ha) (hnT hb) hab hrab with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, _⟩
        · exact hL a ha h1 ⟨hc, hac, hr.2.1 c hc b (hnT hb) p hpT hcb (hle b h2)⟩
        · exact hM b hb h2 ⟨hc, hr.2.1 p hpT a (hnT ha) c hc (hge a h1) hac, hcb⟩
        · rcases hsplit a h1 b h2 c ⟨hc, hac, hcb⟩ with h3 | h3
          · exact hL a ha h1 h3
          · exact hM b hb h2 h3
      · have hno := h.apart n hn fun q hq => ⟨hnT hq, fun e => hp (e ▸ hq)⟩
        rcases h.cases hr hlm (hnT ha) (hnT hb) hab hrab with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, _⟩
        · have hnl : n ⊆ l := fun q hq => (hnT hq).resolve_right fun hq' =>
            hno ⟨⟨a, ha, h1⟩, ⟨q, hq, hq'⟩⟩
          exact (hl a h1 b h2 hab hrab ▸ (⟨hc, hac, hcb⟩ : c ∈ ival r (l ∪ m) a b) :
            c ∈ between Λ l a b).2 n hn hnl ha hb
        · have hnm : n ⊆ m := fun q hq => (hnT hq).resolve_left fun hq' =>
            hno ⟨⟨q, hq, hq'⟩, ⟨a, ha, h1⟩⟩
          exact (hm a h1 b h2 hab hrab ▸ (⟨hc, hac, hcb⟩ : c ∈ ival r (l ∪ m) a b) :
            c ∈ between Λ m a b).2 n hn hnm ha hb
        · exact (hno ⟨⟨a, ha, h1⟩, ⟨b, hb, h2⟩⟩).elim
    · intro k hk n hnk hnT hn2 hnc
      refine (hΛ.mem_iff_between hk hnk hn2).2 ?_
      have key : ∀ a ∈ n, ∀ b ∈ n, a ≠ b → r a b → between Λ k a b ⊆ n := by
        intro a ha b hb hab hrab
        have hsub : ∀ u ∈ n, ∀ v ∈ n, ival r (l ∪ m) u v ⊆ n := fun u hu v hv c hc =>
          hnc u hu v hv c hc.1 hc.2.1 hc.2.2
        -- an old line inside `n` through two of its points
        have harm : ∀ {j : Set S} {u v : S}, j ∈ Λ → u ∈ j → v ∈ j → u ≠ v → between Λ j u v ⊆ n →
            between Λ k u v ⊆ between Λ j u v := fun hj hu hv huv hs c hc =>
          hc.2 _ (hΛ.between_mem hj hu hv huv) (hs.trans hnk) (left_mem_between hu)
            (right_mem_between hv)
        rcases h.cases hr hlm (hnT ha) (hnT hb) hab hrab with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩
        · have hs := hl a h1 b h2 hab hrab ▸ hsub a ha b hb
          exact (harm h.left h1 h2 hab hs).trans hs
        · have hs := hm a h1 b h2 hab hrab ▸ hsub a ha b hb
          exact (harm h.right h1 h2 hab hs).trans hs
        · have hp : p ∈ n := hnc a ha b hb p hpT (hle a h1) (hge b h2)
          have hs1 := hl a h1 p hpl h3 (hle a h1) ▸ hsub a ha p hp
          have hs2 := hm p hpm b h2 h4.symm (hge b h2) ▸ hsub p hp b hb
          have k1 := harm h.left h1 hpl h3 hs1
          have k2 := harm h.right hpm h2 h4.symm hs2
          have n1 : b ∉ between Λ k a p := fun hb' =>
            h4 (h.inter.subset ⟨(k1 hb').1, h2⟩)
          have n2 : a ∉ between Λ k p b := fun ha' =>
            h3 (h.inter.subset ⟨h1, (k2 ha').1⟩)
          have hs : between Λ k a b ⊆ between Λ k a p ∪ between Λ k p b := by
            obtain ⟨o, ho⟩ := hΛ.exists_ord hk
            have ak := hnk ha
            have bk := hnk hb
            have pk := hnk hp
            intro c hc
            have hck := hc.1
            rcases lt_or_gt_of_ne h3 with q1 | q1 <;> rcases lt_or_gt_of_ne h4 with q2 | q2
            · rw [ho.between_eq ak pk q1] at n1
              rw [between_comm, ho.between_eq bk pk q2] at n2
              rcases le_total a b with q3 | q3
              · exact (n1 ⟨⟨q3, q2.le⟩, bk⟩).elim
              · exact (n2 ⟨⟨q3, q1.le⟩, ak⟩).elim
            · rw [ho.between_eq ak bk (q1.trans q2)] at hc
              rcases le_total c p with q3 | q3
              · left; rw [ho.between_eq ak pk q1]; exact ⟨⟨hc.1.1, q3⟩, hck⟩
              · right; rw [ho.between_eq pk bk q2]; exact ⟨⟨q3, hc.1.2⟩, hck⟩
            · rw [between_comm, ho.between_eq bk ak (q2.trans q1)] at hc
              rcases le_total c p with q3 | q3
              · right; rw [between_comm, ho.between_eq bk pk q2]; exact ⟨⟨hc.1.1, q3⟩, hck⟩
              · left; rw [between_comm, ho.between_eq pk ak q1]; exact ⟨⟨q3, hc.1.2⟩, hck⟩
            · rw [between_comm, ho.between_eq pk ak q1] at n1
              rw [ho.between_eq pk bk q2] at n2
              rcases le_total a b with q3 | q3
              · exact (n2 ⟨⟨q1.le, q3⟩, ak⟩).elim
              · exact (n1 ⟨⟨q2.le, q3⟩, bk⟩).elim
          exact hs.trans (union_subset (k1.trans hs1) (k2.trans hs2))
      intro a ha b hb hab
      rcases hr.2.2.2 a (hnT ha) b (hnT hb) with h1 | h1
      · exact key a ha b hb hab h1
      · rw [between_comm]; exact key b hb a ha hab.symm h1
  refine ⟨r, hf, fun hc => hf.complete hΛ hc ?_ ?_⟩
  · have key : ∀ n ⊆ l ∪ m, ConvIn r (l ∪ m) n → ∀ a ∈ n, ∀ b ∈ n, a ≠ b → r a b →
        ∃ c ∈ between (adjoin Λ r (l ∪ m)) n a b, c ≠ a ∧ c ≠ b := by
      intro n hnT hnc a ha b hb hab hrab
      rw [hf.between_new hnT hnc ha hb hab hrab]
      rcases h.cases hr hlm (hnT ha) (hnT hb) hab hrab with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩
      · rw [hl a h1 b h2 hab hrab]; exact hc.1 l h.left a h1 b h2 hab
      · rw [hm a h1 b h2 hab hrab]; exact hc.1 m h.right a h1 b h2 hab
      · exact ⟨p, ⟨hpT, hle a h1, hge b h2⟩, h3.symm, h4.symm⟩
    intro n hnT _ hnc a ha b hb hab
    rcases hr.2.2.2 a (hnT ha) b (hnT hb) with h1 | h1
    · exact key n hnT hnc a ha b hb hab h1
    · obtain ⟨c, h2, h3, h4⟩ := key n hnT hnc b hb a ha hab.symm h1
      exact ⟨c, by rwa [between_comm], h4, h3⟩
  · intro n hnT _ hnc x hx
    obtain ⟨I, hI⟩ := hx.nonempty
    rcases hf.ivl_new hnT hnc (hx.ivl I hI) with ⟨q, _, rfl⟩ | ⟨a, ha, b, hb, hab, hrab, rfl⟩
    · exact Or.inl ⟨q, hI⟩
    rcases h.cases hr hlm (hnT ha) (hnT hb) hab hrab with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩
    · exact Or.inr ⟨_, hI, by rw [hl a h1 b h2 hab hrab]; exact hΛ.between_mem h.left h1 h2 hab⟩
    · exact Or.inr ⟨_, hI, by rw [hm a h1 b h2 hab hrab]; exact hΛ.between_mem h.right h1 h2 hab⟩
    · -- Separation at the joint
      have hp : p ∈ n := hnc a ha b hb p hpT (hle a h1) (hge b h2)
      have i1 : Ivl (adjoin Λ r (l ∪ m)) n (ival r (l ∪ m) a p) :=
        Or.inr ⟨a, ha, p, hp, h3, (hf.between_new hnT hnc ha hp h3 (hle a h1)).symm⟩
      have i2 : Ivl (adjoin Λ r (l ∪ m)) n (ival r (l ∪ m) p b) :=
        Or.inr ⟨p, hp, b, hb, h4.symm, (hf.between_new hnT hnc hp hb h4.symm (hge b h2)).symm⟩
      have : ival r (l ∪ m) a p ∈ x ∨ ival r (l ∪ m) p b ∈ x := by
        by_contra hcon
        rw [not_or] at hcon
        have k1 : ∃ J ∈ x, ¬ (ival r (l ∪ m) a p ∩ J).Nonempty := by
          by_contra hh; push Not at hh; exact hcon.1 (hx.closed _ i1 hh)
        have k2 : ∃ J ∈ x, ¬ (ival r (l ∪ m) p b ∩ J).Nonempty := by
          by_contra hh; push Not at hh; exact hcon.2 (hx.closed _ i2 hh)
        obtain ⟨J, hJ, k1⟩ := k1
        obtain ⟨K, hK, k2⟩ := k2
        obtain ⟨c, hcI, hcJ, hcK⟩ := ((hf.isLineSystem hΛ).ivSys
          (Or.inr ⟨hnT, ⟨a, ha, b, hb, hab⟩, hnc⟩)).nonempty _
          (hx.ivl _ (hx.inter _ hI _ (hx.inter _ hJ _ hK)))
        rcases hsplit a h1 b h2 c hcI with h5 | h5
        · exact k1 ⟨c, h5, hcJ⟩
        · exact k2 ⟨c, h5, hcK⟩
      rcases this with h5 | h5
      · exact Or.inr ⟨_, h5, by
          rw [hl a h1 p hpl h3 (hle a h1)]; exact hΛ.between_mem h.left h1 hpl h3⟩
      · exact Or.inr ⟨_, h5, by
          rw [hm p hpm b h2 h4.symm (hge b h2)]; exact hΛ.between_mem h.right hpm h2 h4.symm⟩

/-! ### The enlargement -/

/-- A line keeps its segments when the line system is enlarged. -/
theorem IsLineSystem.mem_of_enlarge {Λ₁ Λ₂ : Set (Set S)} (h1 : IsLineSystem Λ₁)
    (h2 : IsLineSystem Λ₂) (hs : Λ₁ ⊆ Λ₂) {l m : Set S} (hl : l ∈ Λ₁) (hm : m ∈ Λ₂) (hml : m ⊆ l) :
    m ∈ Λ₁ := by
  obtain ⟨o, ho⟩ := h1.exists_ord hl
  have hsub : ∀ a b, between Λ₂ l a b ⊆ between Λ₁ l a b := fun a b c hc =>
    ⟨hc.1, fun n hn => hc.2 n (hs hn)⟩
  -- in an order for `Λ₂`, one of three points is between the others
  have htri : ∀ a ∈ l, ∀ b ∈ l, ∀ c ∈ l, a ≠ b → c ≠ a → c ≠ b → c ∈ between Λ₂ l a b ∨
      a ∈ between Λ₂ l c b ∨ b ∈ between Λ₂ l a c := by
    obtain ⟨o', ho'⟩ := h2.exists_ord (hs hl)
    have key : ∀ a ∈ l, ∀ b ∈ l, ∀ c ∈ l, a < b → c ≠ a → c ≠ b → c ∈ between Λ₂ l a b ∨
        a ∈ between Λ₂ l c b ∨ b ∈ between Λ₂ l a c := by
      intro a ha b hb c hc hab hca hcb
      rcases lt_or_gt_of_ne hca with q | q
      · right; left
        rw [ho'.between_eq hc hb (q.trans hab)]; exact ⟨⟨q.le, hab.le⟩, ha⟩
      · rcases lt_or_gt_of_ne hcb with q' | q'
        · left; rw [ho'.between_eq ha hb hab]; exact ⟨⟨q.le, q'.le⟩, hc⟩
        · right; right
          rw [ho'.between_eq ha hc q]; exact ⟨⟨hab.le, q'.le⟩, hb⟩
    intro a ha b hb c hc hab hca hcb
    rcases lt_or_gt_of_ne hab with q | q
    · exact key a ha b hb c hc q hca hcb
    · rcases key b hb a ha c hc q hcb hca with h | h | h
      · left; rwa [between_comm]
      · right; right; rwa [between_comm]
      · right; left; rwa [between_comm]
  refine (h1.mem_iff_between hl hml (h2.two m hm)).2 fun a ha b hb hab c hc => ?_
  by_cases hca : c = a
  · exact hca ▸ ha
  by_cases hcb : c = b
  · exact hcb ▸ hb
  have hal := hml ha
  have hbl := hml hb
  rcases htri a hal b hbl c hc.1 hab hca hcb with h | h | h
  · exact h.2 m hm hml ha hb
  · exfalso
    have h := hsub _ _ h
    have hcl := hc.1
    rcases lt_or_gt_of_ne hab with q | q
    · rw [ho.between_eq hal hbl q] at hc
      rw [ho.between_eq hcl hbl (lt_of_le_of_ne hc.1.2 hcb)] at h
      exact hca (le_antisymm h.1.1 hc.1.1)
    · rw [between_comm, ho.between_eq hbl hal q] at hc
      rw [between_comm, ho.between_eq hbl hcl (lt_of_le_of_ne hc.1.1 (Ne.symm hcb))] at h
      exact hca (le_antisymm hc.1.2 h.1.2)
  · exfalso
    have h := hsub _ _ h
    have hcl := hc.1
    rcases lt_or_gt_of_ne hab with q | q
    · rw [ho.between_eq hal hbl q] at hc
      rw [ho.between_eq hal hcl (lt_of_le_of_ne hc.1.1 (Ne.symm hca))] at h
      exact hcb (le_antisymm hc.1.2 h.1.2)
    · rw [between_comm, ho.between_eq hbl hal q] at hc
      rw [between_comm, ho.between_eq hcl hal (lt_of_le_of_ne hc.1.2 hca)] at h
      exact hcb (le_antisymm h.1.1 hc.1.1)

/-- The union of a chain of complete line systems is a complete line system. -/
theorem chain_union {c : Set (Set (Set S))} (hc : ∀ Λ ∈ c, IsLineSystem Λ ∧ IsComplete Λ)
    (hch : IsChain (· ⊆ ·) c) : IsLineSystem (⋃₀ c) ∧ IsComplete (⋃₀ c) := by
  have key : ∀ Λ ∈ c, ∀ l ∈ Λ, ∀ m ⊆ l, m ∈ ⋃₀ c ↔ m ∈ Λ := by
    intro Λ hΛ l hl m hm
    refine ⟨fun ⟨Λ', hΛ', h⟩ => ?_, fun h => ⟨Λ, hΛ, h⟩⟩
    rcases hch.total hΛ hΛ' with h1 | h1
    · exact (hc Λ hΛ).1.mem_of_enlarge (hc Λ' hΛ').1 h1 hl h hm
    · exact h1 h
  have hb : ∀ Λ ∈ c, ∀ l ∈ Λ, ∀ a b, between (⋃₀ c) l a b = between Λ l a b := by
    intro Λ hΛ l hl a b
    ext d
    exact and_congr_right fun _ => ⟨fun h m hm hml => h m ⟨Λ, hΛ, hm⟩ hml,
      fun h m hm hml => h m ((key Λ hΛ l hl m hml).1 hm) hml⟩
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rintro l ⟨Λ, hΛ, hl⟩; exact (hc Λ hΛ).1.two l hl
  · rintro l ⟨Λ, hΛ, hl⟩
    obtain ⟨r, h1, h2⟩ := (hc Λ hΛ).1.seg l hl
    exact ⟨r, h1, fun m hm hm2 => (key Λ hΛ l hl m hm).trans (h2 m hm hm2)⟩
  · rintro l ⟨Λ, hΛ, hl⟩ a ha b hb' hab
    rw [hb Λ hΛ l hl]; exact (hc Λ hΛ).2.1 l hl a ha b hb' hab
  · rintro l ⟨Λ, hΛ, hl⟩ x hx
    have : Ivl (⋃₀ c) l = Ivl Λ l := by funext I; simp only [Ivl, hb Λ hΛ l hl]
    rw [this] at hx
    exact (hc Λ hΛ).2.2 l hl x hx

/-- Proposition 4.6: a complete line system has an enlargement on the same points that satisfies
(L1) to (L4) and in which every line is complete. -/
theorem exists_enlargement (hΛ : IsLineSystem Λ) (hc : IsComplete Λ) :
    ∃ M, Λ ⊆ M ∧ IsLineSystem M ∧ IsComplete M ∧ L3 M ∧ L4 M := by
  obtain ⟨M, h1, h2⟩ := zorn_subset_nonempty {Λ' | IsLineSystem Λ' ∧ IsComplete Λ'}
    (fun c hc hch _ => ⟨⋃₀ c, chain_union (fun Λ' h => hc h) hch, fun s hs => subset_sUnion_of_mem hs⟩)
    Λ ⟨hΛ, hc⟩
  have hM := h2.prop
  refine ⟨M, h1, hM.1, hM.2, ?_, ?_⟩
  · intro l hl m hm p h3 h4 h5 h6
    have hj : Joint M l m p := ⟨hl, hm, h3, h4, h5, h6⟩
    obtain ⟨r, hf, hc'⟩ := hj.fits hM.1
    exact h2.le_of_ge ⟨hf.isLineSystem hM.1, hc' hM.2⟩ subset_union_left
      (Or.inr ⟨Subset.rfl, hf.two, fun _ _ _ _ c hc _ _ => hc⟩)
  · intro T r hT hr h
    have hf := fits_L4 hM.1 hT hr h
    exact h2.le_of_ge ⟨hf.isLineSystem hM.1, complete_L4 hM.1 hM.2 hT hr h⟩ subset_union_left
      (Or.inr ⟨Subset.rfl, hf.two, fun _ _ _ _ c hc _ _ => hc⟩)

end LinearStructures
