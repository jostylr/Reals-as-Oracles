import LinearStructures.Relative

/-!
# Line systems (Section 2 of `linear_structures.tex`)

A line system is a set `Λ` of sets of points with (L1) and (L2).  A linear betweenness on a
line is given by a linear order of the line, which is the same thing up to reversal.  The
intervals of a line are defined from `Λ` alone (`between`, `Ivl`), which is the content of
Lemma 2.1: the betweenness of a line is determined by which of its subsets are lines, and the
betweenness of a segment is the restriction of that of the line.
-/

namespace LinearStructures

open Set

variable {S : Type*}

/-- `r` is a linear order on the set `L`. -/
def LinOn (r : S → S → Prop) (L : Set S) : Prop :=
  (∀ a ∈ L, r a a) ∧ (∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ L, r a b → r b c → r a c) ∧
    (∀ a ∈ L, ∀ b ∈ L, r a b → r b a → a = b) ∧ ∀ a ∈ L, ∀ b ∈ L, r a b ∨ r b a

/-- `M` is convex in `L` for the order `r`. -/
def ConvIn (r : S → S → Prop) (L M : Set S) : Prop :=
  ∀ a ∈ M, ∀ b ∈ M, ∀ c ∈ L, r a c → r c b → c ∈ M

/-- A line system: (L1) every line has at least two points, and (L2) every line carries a linear
order for which a subset with at least two points is a line exactly when it is convex. -/
structure IsLineSystem (Λ : Set (Set S)) : Prop where
  two : ∀ l ∈ Λ, l.Nontrivial
  seg : ∀ l ∈ Λ, ∃ r : S → S → Prop, LinOn r l ∧
    ∀ m, m ⊆ l → m.Nontrivial → (m ∈ Λ ↔ ConvIn r l m)

/-- A linear order on a set extends to a linear order of the whole type (Szpilrajn). -/
theorem LinOn.exists_linearOrder {r : S → S → Prop} {L : Set S} (h : LinOn r L) :
    ∃ o : LinearOrder S, ∀ a ∈ L, ∀ b ∈ L, (o.le a b ↔ r a b) := by
  classical
  obtain ⟨hrefl, htrans, hanti, htot⟩ := h
  let r' : S → S → Prop := fun a b => a = b ∨ (a ∈ L ∧ b ∈ L ∧ r a b)
  have : IsPartialOrder S r' :=
    { refl := fun a => Or.inl rfl
      trans := by
        rintro a b c (rfl | ⟨ha, hb, hab⟩) (rfl | ⟨hb', hc, hbc⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨hb', hc, hbc⟩
        · exact Or.inr ⟨ha, hb, hab⟩
        · exact Or.inr ⟨ha, hc, htrans a ha b hb c hc hab hbc⟩
      antisymm := by
        rintro a b (rfl | ⟨ha, hb, hab⟩) (h | ⟨-, -, hba⟩)
        · rfl
        · rfl
        · exact h.symm
        · exact hanti a ha b hb hab hba }
  obtain ⟨s, hs, hrs⟩ := extend_partialOrder r'
  have := hs
  refine ⟨{ le := s
            lt := fun a b => s a b ∧ ¬ s b a
            le_refl := fun a => refl_of s a
            le_trans := fun a b c => trans_of s
            lt_iff_le_not_ge := fun _ _ => Iff.rfl
            le_antisymm := fun a b => antisymm_of s
            le_total := total_of s
            toDecidableLE := Classical.decRel _ }, fun a ha b hb => ⟨fun hab => ?_, fun hab => ?_⟩⟩
  · rcases htot a ha b hb with h | h
    · exact h
    · have : a = b := antisymm_of s hab (hrs _ _ (Or.inr ⟨hb, ha, h⟩))
      rw [this]; exact hrefl b hb
  · exact hrs _ _ (Or.inr ⟨ha, hb, hab⟩)

/-- The order of the ambient type realizes (L2) for the line `l`. -/
def OrdLine [LinearOrder S] (Λ : Set (Set S)) (l : Set S) : Prop :=
  ∀ m, m ⊆ l → m.Nontrivial → (m ∈ Λ ↔ ∀ a ∈ m, ∀ b ∈ m, ∀ c ∈ l, a ≤ c → c ≤ b → c ∈ m)

theorem IsLineSystem.exists_ord {Λ : Set (Set S)} (hΛ : IsLineSystem Λ) {l : Set S} (hl : l ∈ Λ) :
    ∃ o : LinearOrder S, @OrdLine S o Λ l := by
  obtain ⟨r, hr, hseg⟩ := hΛ.seg l hl
  obtain ⟨o, ho⟩ := hr.exists_linearOrder
  refine ⟨o, fun m hm hm2 => ?_⟩
  rw [hseg m hm hm2]
  constructor
  · intro h a ha b hb c hc hac hcb
    exact h a ha b hb c hc ((ho a (hm ha) c hc).1 hac) ((ho c hc b (hm hb)).1 hcb)
  · intro h a ha b hb c hc hac hcb
    exact h a ha b hb c hc ((ho a (hm ha) c hc).2 hac) ((ho c hc b (hm hb)).2 hcb)

/-- The points of the line `l` between `a` and `b`: those that lie on every segment of `l`
through `a` and `b`. -/
def between (Λ : Set (Set S)) (l : Set S) (a b : S) : Set S :=
  {c | c ∈ l ∧ ∀ m ∈ Λ, m ⊆ l → a ∈ m → b ∈ m → c ∈ m}

/-- An interval of the line `l`: a point of `l`, or the points between two distinct points. -/
def Ivl (Λ : Set (Set S)) (l : Set S) (I : Set S) : Prop :=
  (∃ p ∈ l, I = {p}) ∨ ∃ a ∈ l, ∃ b ∈ l, a ≠ b ∧ I = between Λ l a b

/-- A closed line: a line that is an interval of itself, that is, a line with two endpoints. -/
def IsClosedLine (Λ : Set (Set S)) (r : Set S) : Prop := r ∈ Λ ∧ Ivl Λ r r

variable {Λ : Set (Set S)} {l : Set S}

theorem between_comm (a b : S) : between Λ l a b = between Λ l b a := by
  ext c; exact ⟨fun h => ⟨h.1, fun m hm hml hb ha => h.2 m hm hml ha hb⟩,
    fun h => ⟨h.1, fun m hm hml ha hb => h.2 m hm hml hb ha⟩⟩

theorem left_mem_between {a b : S} (ha : a ∈ l) : a ∈ between Λ l a b :=
  ⟨ha, fun _ _ _ h _ => h⟩

theorem right_mem_between {a b : S} (hb : b ∈ l) : b ∈ between Λ l a b :=
  ⟨hb, fun _ _ _ _ h => h⟩

theorem between_subset {a b : S} : between Λ l a b ⊆ l := fun _ h => h.1

theorem Ivl.subset {I : Set S} (h : Ivl Λ l I) : I ⊆ l := by
  rcases h with ⟨p, hp, rfl⟩ | ⟨a, -, b, -, -, rfl⟩
  · exact singleton_subset_iff.2 hp
  · exact between_subset

section Ordered

variable [LinearOrder S]

/-- Lemma 2.1, in an order of the line: the points between `a < b` are the order interval. -/
theorem OrdLine.between_eq (h : OrdLine Λ l) {a b : S} (ha : a ∈ l) (hb : b ∈ l) (hab : a < b) :
    between Λ l a b = Icc a b ∩ l := by
  ext c
  constructor
  · rintro ⟨hc, hm⟩
    have haI : a ∈ Icc a b ∩ l := ⟨⟨le_rfl, hab.le⟩, ha⟩
    have hbI : b ∈ Icc a b ∩ l := ⟨⟨hab.le, le_rfl⟩, hb⟩
    refine hm (Icc a b ∩ l) ?_ inter_subset_right haI hbI
    rw [h _ inter_subset_right ⟨a, haI, b, hbI, hab.ne⟩]
    intro p hp q hq c hc hpc hcq
    exact ⟨⟨hp.1.1.trans hpc, hcq.trans hq.1.2⟩, hc⟩
  · rintro ⟨hc, hcl⟩
    refine ⟨hcl, fun m hm hml ham hbm => ?_⟩
    exact (h m hml ⟨a, ham, b, hbm, hab.ne⟩).1 hm a ham b hbm c hcl hc.1 hc.2

/-- The intervals of a line are the order intervals, in an order of the line. -/
theorem OrdLine.ivl_iff (h : OrdLine Λ l) {I : Set S} : Ivl Λ l I ↔ Iv l I := by
  constructor
  · rintro (⟨p, hp, rfl⟩ | ⟨a, ha, b, hb, hab, rfl⟩)
    · exact iv_singleton hp
    · rcases lt_or_gt_of_ne hab with hlt | hlt
      · rw [h.between_eq ha hb hlt]; exact iv_Icc ha hb hlt.le
      · rw [between_comm, h.between_eq hb ha hlt]; exact iv_Icc hb ha hlt.le
  · rintro ⟨a, ha, b, hb, hab, rfl⟩
    rcases hab.eq_or_lt with rfl | hlt
    · left
      refine ⟨a, ha, ?_⟩
      ext q; simp only [mem_singleton_iff, mem_inter_iff, mem_Icc]
      exact ⟨fun hq => le_antisymm hq.1.2 hq.1.1, fun hq => by rw [hq]; exact ⟨⟨le_rfl, le_rfl⟩, ha⟩⟩
    · right
      exact ⟨a, ha, b, hb, hlt.ne, (h.between_eq ha hb hlt).symm⟩

theorem OrdLine.ivl_eq (h : OrdLine Λ l) : Ivl Λ l = Iv l := funext fun _ => propext h.ivl_iff

/-- A line contained in a line is convex in it. -/
theorem OrdLine.convex (h : OrdLine Λ l) (hΛ : IsLineSystem Λ) {m : Set S} (hm : m ∈ Λ)
    (hml : m ⊆ l) : ∀ a ∈ m, ∀ b ∈ m, ∀ c ∈ l, a ≤ c → c ≤ b → c ∈ m :=
  (h m hml (hΛ.two m hm)).1 hm

end Ordered

/-- The intervals of a line of a line system have the properties used by the theory of
relations. -/
theorem IsLineSystem.ivSys (hΛ : IsLineSystem Λ) (hl : l ∈ Λ) : IvSys (Ivl Λ l) := by
  obtain ⟨o, ho⟩ := hΛ.exists_ord hl
  rw [ho.ivl_eq]
  exact LinearStructures.ivSys l

/-- Lemma 2.1: the betweenness of a segment is the restriction of that of the line. -/
theorem IsLineSystem.between_sub (hΛ : IsLineSystem Λ) (hl : l ∈ Λ) {r : Set S} (hr : r ∈ Λ)
    (hrl : r ⊆ l) {a b : S} (ha : a ∈ r) (hb : b ∈ r) (hab : a ≠ b) :
    between Λ r a b = between Λ l a b := by
  obtain ⟨o, ho⟩ := hΛ.exists_ord hl
  ext c
  constructor
  · rintro ⟨hc, hm⟩
    refine ⟨hrl hc, fun m hmΛ hml ham hbm => ?_⟩
    have hmr : m ∩ r ∈ Λ := by
      rw [ho _ (inter_subset_left.trans hml) ⟨a, ⟨ham, ha⟩, b, ⟨hbm, hb⟩, hab⟩]
      intro p hp q hq c hc hpc hcq
      exact ⟨ho.convex hΛ hmΛ hml p hp.1 q hq.1 c hc hpc hcq,
        ho.convex hΛ hr hrl p hp.2 q hq.2 c hc hpc hcq⟩
    exact (hm _ hmr inter_subset_right ⟨ham, ha⟩ ⟨hbm, hb⟩).1
  · rintro ⟨hc, hm⟩
    exact ⟨hm r hr hrl ha hb, fun m hmΛ hmr ham hbm => hm m hmΛ (hmr.trans hrl) ham hbm⟩

/-- Lemma 2.1: the intervals of a segment are the intervals of the line contained in it. -/
theorem IsLineSystem.ivl_sub (hΛ : IsLineSystem Λ) (hl : l ∈ Λ) {r : Set S} (hr : r ∈ Λ)
    (hrl : r ⊆ l) : Ivl Λ r = within (Ivl Λ l) r := by
  funext I
  apply propext
  constructor
  · intro h
    refine ⟨?_, h.subset⟩
    rcases h with ⟨p, hp, rfl⟩ | ⟨a, ha, b, hb, hab, rfl⟩
    · exact Or.inl ⟨p, hrl hp, rfl⟩
    · exact Or.inr ⟨a, hrl ha, b, hrl hb, hab, hΛ.between_sub hl hr hrl ha hb hab⟩
  · rintro ⟨h | ⟨a, ha, b, hb, hab, rfl⟩, hIr⟩
    · obtain ⟨p, hp, rfl⟩ := h
      exact Or.inl ⟨p, singleton_subset_iff.1 hIr, rfl⟩
    · have har : a ∈ r := hIr (left_mem_between ha)
      have hbr : b ∈ r := hIr (right_mem_between hb)
      exact Or.inr ⟨a, har, b, hbr, hab, (hΛ.between_sub hl hr hrl har hbr hab).symm⟩

/-- An interval of a line with at least two points is a closed line. -/
theorem IsLineSystem.closedLine_of_ivl (hΛ : IsLineSystem Λ) (hl : l ∈ Λ) {I : Set S}
    (hI : Ivl Λ l I) (h2 : I.Nontrivial) : IsClosedLine Λ I := by
  have hIΛ : I ∈ Λ := by
    obtain ⟨o, ho⟩ := hΛ.exists_ord hl
    rw [ho _ hI.subset h2]
    obtain ⟨a, ha, b, hb, hab, rfl⟩ := ho.ivl_iff.1 hI
    intro p hp q hq c hc hpc hcq
    exact ⟨⟨hp.1.1.trans hpc, hcq.trans hq.1.2⟩, hc⟩
  refine ⟨hIΛ, ?_⟩
  rw [hΛ.ivl_sub hl hIΛ hI.subset]
  exact ⟨hI, Subset.rfl⟩

/-- A closed line contained in a line is an interval of it. -/
theorem IsLineSystem.ivl_of_closedLine (hΛ : IsLineSystem Λ) (hl : l ∈ Λ) {r : Set S}
    (hr : IsClosedLine Λ r) (hrl : r ⊆ l) : Ivl Λ l r := by
  have := hr.2
  rw [hΛ.ivl_sub hl hr.1 hrl] at this
  exact this.1

/-- An interval that is not a single point has at least two points. -/
theorem Ivl.nontrivial_of_not_singleton {I : Set S} (hI : Ivl Λ l I) (h : ∀ p, I ≠ {p}) :
    I.Nontrivial := by
  rcases hI with ⟨p, -, rfl⟩ | ⟨a, ha, b, hb, hab, rfl⟩
  · exact absurd rfl (h p)
  · exact ⟨a, left_mem_between ha, b, right_mem_between hb, hab⟩

/-- A dense line system: between two distinct points of a line there is a third. -/
def IsDense (Λ : Set (Set S)) : Prop :=
  ∀ l ∈ Λ, ∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∃ c ∈ between Λ l a b, c ≠ a ∧ c ≠ b

theorem IsDense.ord [LinearOrder S] (hd : IsDense Λ) (hl : l ∈ Λ) (h : OrdLine Λ l) :
    ∀ a ∈ l, ∀ b ∈ l, a < b → ∃ c ∈ l, a < c ∧ c < b := by
  intro a ha b hb hab
  obtain ⟨c, hc, hca, hcb⟩ := hd l hl a ha b hb hab.ne
  rw [h.between_eq ha hb hab] at hc
  exact ⟨c, hc.2, lt_of_le_of_ne hc.1.1 (Ne.symm hca), lt_of_le_of_ne hc.1.2 hcb⟩

end LinearStructures
