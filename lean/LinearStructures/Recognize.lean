import LinearStructures.Splicing
import LinearStructures.Completion

/-!
# Recognizing the completion along lines

Suppose a line system `M` on `X` contains a dense line system `Λ` on `S` by an injection `e`, its
lines are complete and are, up to ends, filled-in lines of `Λ`.  Under the conditions of
`Completes` the completion along lines `Comp Λ` maps injectively to `X`, onto the points that are
old or on a line of `M`, and carries `CLines Λ` to `M`.  This is used for the rational circle
(Proposition 4.5) and for the rational straight lines (Proposition 5.1).
-/

namespace LinearStructures

open Set

variable {S X : Type*}

/-- A closed line of `M` with old endpoints. -/
def Frame (M : Set (Set X)) (e : S → X) (K : Set X) : Prop :=
  K ∈ M ∧ ∃ a b, a ≠ b ∧ e a ∈ K ∧ e b ∈ K ∧ between M K (e a) (e b) = K

/-- The conditions under which `M` is the completion of `Λ`. -/
structure Completes (Λ : Set (Set S)) (M : Set (Set X)) (e : S → X) : Prop where
  inj : Function.Injective e
  sys : IsLineSystem Λ
  sys' : IsLineSystem M
  /-- Old points are dense in the lines. -/
  dense : ∀ L ∈ M, ∀ p ∈ L, ∀ q ∈ L, p ≠ q → ∃ s, e s ∈ between M L p q ∧ e s ≠ p ∧ e s ≠ q
  /-- The lines are complete. -/
  rooted : ∀ L ∈ M, ∀ x, RelP (Ivl M L) x → ∃ p, {p} ∈ x
  /-- The old lines are the traces of the lines. -/
  trace : ∀ L ∈ M, e ⁻¹' L ∈ Λ
  lift : ∀ l ∈ Λ, ∃ L ∈ M, l = e ⁻¹' L
  /-- Closed lines with old endpoints are determined by their traces. -/
  seg_unique : ∀ K K', Frame M e K → Frame M e K' → e ⁻¹' K = e ⁻¹' K' → K = K'
  /-- Two lines through a new point share a segment around it. -/
  common : ∀ x, x ∉ range e → ∀ K K', Frame M e K → Frame M e K' → x ∈ K → x ∈ K' →
    ∃ K'', Frame M e K'' ∧ x ∈ K'' ∧ K'' ⊆ K ∩ K'
  /-- Each line lies in one in which its new points are between old points. -/
  wide : ∀ L ∈ M, ∃ L' ∈ M, L ⊆ L' ∧ ∀ x ∈ L, x ∉ range e →
    ∃ a b, a ≠ b ∧ e a ∈ L' ∧ e b ∈ L' ∧ x ∈ between M L' (e a) (e b)

/-- The point `P` of `X` lies in the filled-in intervals of the relation `x`. -/
def On (M : Set (Set X)) (e : S → X) (x : Set (Set S)) (P : X) : Prop :=
  (∀ c, {c} ∈ x → P = e c) ∧
    ((∀ c, {c} ∉ x) → ∀ I ∈ x, ∀ K, Frame M e K → e ⁻¹' K = I → P ∈ K)

/-- Separation for relations on an ordered line. -/
theorem RelP.split [LinearOrder S] {l : Set S} {x : Set (Set S)} (hx : RelP (Iv l) x) {a b c : S}
    (ha : a ∈ l) (hb : b ∈ l) (hc : c ∈ l) (h1 : a ≤ c) (h2 : c ≤ b) (h : Icc a b ∩ l ∈ x) :
    Icc a c ∩ l ∈ x ∨ Icc c b ∩ l ∈ x := by
  have h3 := (mem_iff_between hx ha hb (h1.trans h2)).1 h
  rw [mem_iff_between hx ha hc h1, mem_iff_between hx hc hb h2]
  by_cases h4 : RLt x (pt (Iv l) c)
  · exact Or.inl ⟨h3.1, rlt_asymm hx (pt_rel hc) h4⟩
  · exact Or.inr ⟨h4, h3.2⟩

/-- Of three points on a line one lies between the others. -/
theorem IsLineSystem.tri {Λ : Set (Set S)} (hΛ : IsLineSystem Λ) {l : Set S} (hl : l ∈ Λ)
    {a b c : S} (ha : a ∈ l) (hb : b ∈ l) (hc : c ∈ l) (hab : a ≠ b) (hac : a ≠ c) (hcb : c ≠ b) :
    c ∈ between Λ l a b ∨ b ∈ between Λ l a c ∨ a ∈ between Λ l c b := by
  obtain ⟨o, ho'⟩ := hΛ.exists_ord hl
  have hm := fun (u v w : S) (hu : u ∈ l) (hv : v ∈ l) (hw : w ∈ l)
      (huv : u ≠ v) (h1 : o.le u w) (h2 : o.le w v) =>
    (mem_between_ord o ho' hu hv huv (o.le_trans _ _ _ h1 h2)).2 ⟨⟨h1, h2⟩, hw⟩
  rcases o.le_total a c with g1 | g1 <;> rcases o.le_total c b with g2 | g2 <;>
    rcases o.le_total a b with g3 | g3
  · exact Or.inl (hm a b c ha hb hc hab g1 g2)
  · exact Or.inl (hm a b c ha hb hc hab g1 g2)
  · exact Or.inr (Or.inl (hm a c b ha hc hb hac g3 g2))
  · exact Or.inr (Or.inr (by rw [between_comm]; exact hm b c a hb hc ha hcb.symm g3 g1))
  · exact Or.inr (Or.inr (hm c b a hc hb ha hcb g1 g3))
  · exact Or.inr (Or.inl (by rw [between_comm]; exact hm c a b hc ha hb hac.symm g2 g3))
  · exact Or.inl (by rw [between_comm]; exact hm b a c hb ha hc hab.symm g2 g1)
  · exact Or.inl (by rw [between_comm]; exact hm b a c hb ha hc hab.symm g2 g1)

namespace Completes

variable {Λ : Set (Set S)} {M : Set (Set X)} {e : S → X} (h : Completes Λ M e)
include h

section Ordered

variable [LinearOrder X] [LinearOrder S] (he : ∀ a b, e a ≤ e b ↔ a ≤ b) {L : Set X}
  (hL : L ∈ M) (ho : OrdLine M L)
include he hL ho

omit h hL ho in
theorem lt' {a b : S} : e a < e b ↔ a < b := by
  rw [← not_le, ← not_le, he]

theorem between_sub {a b c : S} (ha : a ∈ e ⁻¹' L) (hb : b ∈ e ⁻¹' L) (hab : a < b)
    (hc : c ∈ between Λ (e ⁻¹' L) a b) : a ≤ c ∧ c ≤ b := by
  have hlt : e a < e b := (lt' he).2 hab
  have hB := h.sys'.between_mem hL ha hb hlt.ne
  have := hc.2 _ (h.trace _ hB) (fun s hs => (between_subset hs : e s ∈ L)) (left_mem_between ha)
    (right_mem_between hb)
  have h1 : e c ∈ between M L (e a) (e b) := this
  rw [ho.between_eq ha hb hlt] at h1
  exact ⟨(he _ _).1 h1.1.1, (he _ _).1 h1.1.2⟩

/-- The order of a line gives the order of its trace. -/
theorem ordLine_trace : OrdLine Λ (e ⁻¹' L) := by
  have hl := h.trace L hL
  have key : ∀ a ∈ e ⁻¹' L, ∀ b ∈ e ⁻¹' L, a < b →
      between Λ (e ⁻¹' L) a b = Icc a b ∩ e ⁻¹' L := by
    intro a ha b hb hab
    apply Subset.antisymm
    · exact fun c hc => ⟨h.between_sub he hL ho ha hb hab hc, between_subset hc⟩
    · rintro c ⟨⟨h1, h2⟩, hc⟩
      rcases h1.eq_or_lt with rfl | h1
      · exact left_mem_between ha
      rcases h2.eq_or_lt with rfl | h2
      · exact right_mem_between hb
      -- one of the three points is between the others in `Λ`
      have htri : c ∈ between Λ (e ⁻¹' L) a b ∨ b ∈ between Λ (e ⁻¹' L) a c ∨
          a ∈ between Λ (e ⁻¹' L) c b := by
        exact h.sys.tri hl ha hb hc hab.ne h1.ne h2.ne
      rcases htri with h3 | h3 | h3
      · exact h3
      · exact ((h.between_sub he hL ho ha hc h1 h3).2.not_gt h2).elim
      · exact ((h.between_sub he hL ho hc hb h2 h3).1.not_gt h1).elim
  intro m hm hm2
  rw [h.sys.mem_iff_between hl hm hm2]
  constructor
  · intro h1 a ha b hb c hc hac hcb
    rcases (hac.trans hcb).eq_or_lt with rfl | hab
    · rwa [← le_antisymm hac hcb]
    · exact h1 a ha b hb hab.ne ((key a (hm ha) b (hm hb) hab).symm ▸ ⟨⟨hac, hcb⟩, hc⟩)
  · intro h1 a ha b hb hab
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · rw [key a (hm ha) b (hm hb) hlt]
      exact fun c hc => h1 a ha b hb c hc.2 hc.1.1 hc.1.2
    · rw [between_comm, key b (hm hb) a (hm ha) hlt]
      exact fun c hc => h1 b hb a ha c hc.2 hc.1.1 hc.1.2

theorem frame_Icc {a b : S} (ha : a ∈ e ⁻¹' L) (hb : b ∈ e ⁻¹' L) (hab : a < b) :
    Frame M e (Icc (e a) (e b) ∩ L) ∧ e ⁻¹' (Icc (e a) (e b) ∩ L) = Icc a b ∩ e ⁻¹' L := by
  have hlt : e a < e b := (lt' he).2 hab
  have e1 := ho.between_eq ha hb hlt
  have hB := h.sys'.between_mem hL ha hb hlt.ne
  have ha' : e a ∈ between M L (e a) (e b) := left_mem_between ha
  have hb' : e b ∈ between M L (e a) (e b) := right_mem_between hb
  refine ⟨e1 ▸ ⟨hB, a, b, hab.ne, ha', hb', ?_⟩, ?_⟩
  · rw [h.sys'.between_sub hL hB between_subset ha' hb' hlt.ne]
  · ext s
    exact and_congr_left' (and_congr (he _ _) (he _ _))

/-- Two points in all filled-in intervals of a relation are equal. -/
theorem narrow {x : Set (Set S)} (hx : RelP (Iv (e ⁻¹' L)) x) {P Q : X} (hP : P ∈ L) (hQ : Q ∈ L)
    (h1 : ∀ a ∈ e ⁻¹' L, ∀ b ∈ e ⁻¹' L, a ≤ b → Icc a b ∩ e ⁻¹' L ∈ x →
      (e a ≤ P ∧ P ≤ e b) ∧ e a ≤ Q ∧ Q ≤ e b) : P = Q := by
  have key : ∀ P Q, P ∈ L → Q ∈ L → (∀ a ∈ e ⁻¹' L, ∀ b ∈ e ⁻¹' L, a ≤ b →
      Icc a b ∩ e ⁻¹' L ∈ x → (e a ≤ P ∧ P ≤ e b) ∧ e a ≤ Q ∧ Q ≤ e b) → ¬ P < Q := by
    intro P Q hP hQ h1 hlt
    obtain ⟨c, hc, h2, h3⟩ := h.dense L hL P hP Q hQ hlt.ne
    rw [ho.between_eq hP hQ hlt] at hc
    obtain ⟨⟨h4, h5⟩, hcL⟩ := hc
    have h4 := lt_of_le_of_ne h4 h2.symm
    have h5 := lt_of_le_of_ne h5 h3
    obtain ⟨I, hI⟩ := hx.nonempty
    obtain ⟨a, ha, b, hb, hab, rfl⟩ := hx.ivl I hI
    obtain ⟨⟨h6, _⟩, _, h7⟩ := h1 a ha b hb hab hI
    have hac : a ≤ c := (he _ _).1 (h6.trans h4.le)
    have hcb : c ≤ b := (he _ _).1 (h5.le.trans h7)
    rcases hx.split ha hb hcL hac hcb hI with h8 | h8
    · exact (h1 a ha c hcL hac h8).2.2.not_gt h5
    · exact (h1 c hcL b hb hcb h8).1.1.not_gt h4
  rcases lt_trichotomy P Q with h2 | h2 | h2
  · exact (key P Q hP hQ h1 h2).elim
  · exact h2
  · exact (key Q P hQ hP (fun a ha b hb hab hI => (h1 a ha b hb hab hI).symm) h2).elim

/-- In an order of the line, `On` says that the point is in the filled-in intervals. -/
theorem on_iff {x : Set (Set S)} (hx : RelP (Iv (e ⁻¹' L)) x) {P : X} : (On M e x P ∧ P ∈ L) ↔
    P ∈ L ∧ ∀ a ∈ e ⁻¹' L, ∀ b ∈ e ⁻¹' L, a ≤ b → Icc a b ∩ e ⁻¹' L ∈ x → e a ≤ P ∧ P ≤ e b := by
  constructor
  · rintro ⟨⟨h1, h2⟩, hP⟩
    refine ⟨hP, fun a ha b hb hab hI => ?_⟩
    by_cases hr : ∃ c, {c} ∈ x
    · obtain ⟨c, hc⟩ := hr
      obtain ⟨d, hd, hd'⟩ := hx.meet (ivSys _) hI hc
      obtain rfl : d = c := hd'
      rw [h1 d hc]
      exact ⟨(he _ _).2 hd.1.1, (he _ _).2 hd.1.2⟩
    · push Not at hr
      have hlt : a < b := lt_of_le_of_ne hab fun e' => hr a (by
        subst e'
        rwa [Icc_self, inter_eq_left.2 (singleton_subset_iff.2 ha)] at hI)
      obtain ⟨h3, h4⟩ := h.frame_Icc he hL ho ha hb hlt
      exact (h2 hr _ hI _ h3 h4).1
  · rintro ⟨hP, h1⟩
    refine ⟨⟨fun c hc => ?_, fun hr I hI K hK hKI => ?_⟩, hP⟩
    · have hcl : c ∈ e ⁻¹' L := (hx.ivl _ hc).subset rfl
      have := h1 c hcl c hcl le_rfl (by
        rwa [Icc_self, inter_eq_left.2 (singleton_subset_iff.2 hcl)])
      exact le_antisymm this.2 this.1
    · obtain ⟨a, ha, b, hb, hab, rfl⟩ := hx.ivl I hI
      have hlt : a < b := lt_of_le_of_ne hab fun e' => hr a (by
        subst e'
        rwa [Icc_self, inter_eq_left.2 (singleton_subset_iff.2 ha)] at hI)
      obtain ⟨h3, h4⟩ := h.frame_Icc he hL ho ha hb hlt
      rw [h.seg_unique K _ hK h3 (hKI.trans h4.symm)]
      exact ⟨h1 a ha b hb hab hI, hP⟩

/-- A relation on the trace has a point on the line. -/
theorem exists_on {x : Set (Set S)} (hx : RelP (Iv (e ⁻¹' L)) x) : ∃ P, On M e x P ∧ P ∈ L := by
  let G : Set (Set X) := {I | ∃ a ∈ e ⁻¹' L, ∃ b ∈ e ⁻¹' L, a ≤ b ∧ Icc a b ∩ e ⁻¹' L ∈ x ∧
    I = Icc (e a) (e b) ∩ L}
  have hG : Bracketing (Iv L) G := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · obtain ⟨I, hI⟩ := hx.nonempty
      obtain ⟨a, ha, b, hb, hab, rfl⟩ := hx.ivl I hI
      exact ⟨_, a, ha, b, hb, hab, hI, rfl⟩
    · rintro _ ⟨a, ha, b, hb, hab, hI, rfl⟩
      exact iv_Icc ha hb ((he _ _).2 hab)
    · rintro _ ⟨a, ha, b, hb, hab, hI, rfl⟩ _ ⟨c, hc, d, hd, hcd, hJ, rfl⟩
      obtain ⟨s, hs, hs'⟩ := hx.meet (ivSys _) hI hJ
      exact ⟨e s, ⟨⟨(he _ _).2 hs.1.1, (he _ _).2 hs.1.2⟩, hs.2⟩,
        ⟨(he _ _).2 hs'.1.1, (he _ _).2 hs'.1.2⟩, hs'.2⟩
    · intro u v huv
      obtain ⟨I, hI⟩ := hx.nonempty
      obtain ⟨a, ha, b, hb, hab, rfl⟩ := hx.ivl I hI
      have h1 := huv _ ⟨a, ha, b, hb, hab, hI, rfl⟩
      refine h.narrow he hL ho hx h1.1.2 h1.2.2 fun a ha b hb hab hI => ?_
      have h2 := huv _ ⟨a, ha, b, hb, hab, hI, rfl⟩
      exact ⟨h2.1.1, h2.2.1⟩
  have hrel := gen_isRel (ivSys L) hG
  obtain ⟨P, hP⟩ := h.rooted L hL (gen (Iv L) G) (by rw [ho.ivl_eq]; exact hrel)
  have hPL : P ∈ L := (hrel.ivl _ hP).subset rfl
  refine ⟨P, (h.on_iff he hL ho hx).2 ⟨hPL, fun a ha b hb hab hI => ?_⟩⟩
  obtain ⟨Q, hQ, hQ'⟩ := hP.2 _ ⟨a, ha, b, hb, hab, hI, rfl⟩
  obtain rfl : Q = P := hQ
  exact hQ'.1

theorem mem_iff {x : Set (Set S)} (hx : RelP (Iv (e ⁻¹' L)) x) {P : X} (hP : On M e x P)
    (hPL : P ∈ L) {a b : S} (ha : a ∈ e ⁻¹' L) (hb : b ∈ e ⁻¹' L) (hab : a ≤ b) :
    Icc a b ∩ e ⁻¹' L ∈ x ↔ e a ≤ P ∧ P ≤ e b := by
  have h1 := ((h.on_iff he hL ho hx).1 ⟨hP, hPL⟩).2
  refine ⟨h1 a ha b hb hab, fun h2 => hx.closed _ (iv_Icc ha hb hab) fun J hJ => ?_⟩
  obtain ⟨c, hc, d, hd, hcd, rfl⟩ := hx.ivl J hJ
  have h3 := h1 c hc d hd hcd hJ
  refine ⟨max a c, ⟨⟨le_max_left _ _, max_le hab ?_⟩, ?_⟩, ⟨le_max_right _ _, max_le ?_ hcd⟩, ?_⟩
  · exact (he _ _).1 (h3.1.trans h2.2)
  · rcases max_choice a c with e' | e' <;> rw [e'] <;> assumption
  · exact (he _ _).1 (h2.1.trans h3.2)
  · rcases max_choice a c with e' | e' <;> rw [e'] <;> assumption

/-- The relation of a point of the line lying between old points. -/
theorem exists_rel {P : X} (hP : P ∈ L) {a₀ b₀ : S} (ha₀ : a₀ ∈ e ⁻¹' L) (hb₀ : b₀ ∈ e ⁻¹' L)
    (h1 : e a₀ ≤ P) (h2 : P ≤ e b₀) : ∃ x, RelP (Iv (e ⁻¹' L)) x ∧ On M e x P := by
  let x : Set (Set S) := {I | ∃ a ∈ e ⁻¹' L, ∃ b ∈ e ⁻¹' L, a ≤ b ∧ I = Icc a b ∩ e ⁻¹' L ∧
    e a ≤ P ∧ P ≤ e b}
  have hmem : ∀ a ∈ e ⁻¹' L, ∀ b ∈ e ⁻¹' L, a ≤ b → Icc a b ∩ e ⁻¹' L ∈ x → e a ≤ P ∧ P ≤ e b := by
    rintro a ha b hb hab ⟨c, hc, d, hd, hcd, e', h3, h4⟩
    have hc' : c ∈ Icc a b ∩ e ⁻¹' L := e' ▸ ⟨⟨le_rfl, hcd⟩, hc⟩
    have hd' : d ∈ Icc a b ∩ e ⁻¹' L := e' ▸ ⟨⟨hcd, le_rfl⟩, hd⟩
    exact ⟨((he _ _).2 hc'.1.1).trans h3, h4.trans ((he _ _).2 hd'.1.2)⟩
  have hx : RelP (Iv (e ⁻¹' L)) x := by
    refine ⟨⟨_, a₀, ha₀, b₀, hb₀, (he _ _).1 (h1.trans h2), rfl, h1, h2⟩, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨a, ha, b, hb, hab, rfl, _⟩; exact iv_Icc ha hb hab
    · rintro _ ⟨a, ha, b, hb, hab, rfl, h3, h4⟩ _ ⟨c, hc, d, hd, hcd, rfl⟩ hsub
      have ha' := hsub ⟨⟨le_rfl, hab⟩, ha⟩
      have hb' := hsub ⟨⟨hab, le_rfl⟩, hb⟩
      exact ⟨c, hc, d, hd, hcd, rfl, ((he _ _).2 ha'.1.1).trans h3, h4.trans ((he _ _).2 hb'.1.2)⟩
    · rintro _ ⟨a, ha, b, hb, hab, rfl, h3, h4⟩ _ ⟨c, hc, d, hd, hcd, rfl, h5, h6⟩
      have g1 : e (max a c) ≤ P := by rcases max_choice a c with e' | e' <;> rw [e'] <;> assumption
      have g2 : P ≤ e (min b d) := by rcases min_choice b d with e' | e' <;> rw [e'] <;> assumption
      refine ⟨max a c, ?_, min b d, ?_, (he _ _).1 (g1.trans g2), ?_, g1, g2⟩
      · rcases max_choice a c with e' | e' <;> rw [e'] <;> assumption
      · rcases min_choice b d with e' | e' <;> rw [e'] <;> assumption
      · rw [← Icc_inter_Icc]; ext s; simp only [mem_inter_iff]; tauto
    · rintro _ ⟨a, ha, b, hb, hab, rfl⟩ hall
      refine ⟨a, ha, b, hb, hab, rfl, ?_, ?_⟩
      · by_contra hlt
        have hlt := not_le.1 hlt
        obtain ⟨c, hc, h3, h4⟩ := h.dense L hL P hP _ ha hlt.ne
        rw [ho.between_eq hP ha hlt] at hc
        have h5 := lt_of_le_of_ne hc.1.2 h4
        obtain ⟨s, hs, hs'⟩ := hall _ ⟨a₀, ha₀, c, hc.2, (he _ _).1 (h1.trans hc.1.1), rfl, h1, hc.1.1⟩
        exact (hs.1.1.trans hs'.1.2).not_gt ((lt' he).1 h5)
      · by_contra hlt
        have hlt := not_le.1 hlt
        obtain ⟨c, hc, h3, h4⟩ := h.dense L hL _ hb P hP hlt.ne
        rw [ho.between_eq hb hP hlt] at hc
        have h5 := lt_of_le_of_ne hc.1.1 h3.symm
        obtain ⟨s, hs, hs'⟩ := hall _ ⟨c, hc.2, b₀, hb₀, (he _ _).1 (hc.1.2.trans h2), rfl, hc.1.2, h2⟩
        exact (hs'.1.1.trans hs.1.2).not_gt ((lt' he).1 h5)
  exact ⟨x, hx, ((h.on_iff he hL ho hx).2 ⟨hP, hmem⟩).1⟩

end Ordered

/-- Orders on a line and on its trace. -/
theorem exists_orders {L : Set X} (hL : L ∈ M) : ∃ (oX : LinearOrder X) (oS : LinearOrder S),
    (∀ a b, oX.le (e a) (e b) ↔ oS.le a b) ∧ @OrdLine X oX M L ∧ @OrdLine S oS Λ (e ⁻¹' L) := by
  obtain ⟨oX, ho⟩ := h.sys'.exists_ord hL
  let oS : LinearOrder S := LinearOrder.lift' e h.inj
  exact ⟨oX, oS, fun _ _ => Iff.rfl, ho, h.ordLine_trace (fun _ _ => Iff.rfl) hL ho⟩

theorem frame_of_closed {t : Set S} (ht : IsClosedLine Λ t) : ∃ K, Frame M e K ∧ e ⁻¹' K = t := by
  obtain ⟨L, hL, rfl⟩ := h.lift t ht.1
  obtain ⟨oX, oS, he, ho, ho'⟩ := h.exists_orders hL
  obtain ⟨a, ha, b, hb, hab, e'⟩ := ho'.ivl_iff.1 ht.2
  have hlt : a < b := lt_of_le_of_ne hab fun e2 => by
    subst e2
    obtain ⟨u, hu, v, hv, huv⟩ := h.sys.two _ ht.1
    rw [e', Icc_self] at hu hv
    exact huv (hu.1.trans hv.1.symm)
  obtain ⟨h1, h2⟩ := h.frame_Icc he hL ho ha hb hlt
  exact ⟨_, h1, h2.trans e'.symm⟩

theorem closed_of_frame {K : Set X} (hK : Frame M e K) : IsClosedLine Λ (e ⁻¹' K) := by
  obtain ⟨hKM, a, b, hab, ha, hb, e'⟩ := hK
  obtain ⟨oX, oS, he, ho, ho'⟩ := h.exists_orders hKM
  have key : ∀ a b : S, a < b → e a ∈ K → e b ∈ K → between M K (e a) (e b) = K →
      IsClosedLine Λ (e ⁻¹' K) := fun a b hab ha hb e' => by
    refine ⟨h.trace K hKM, ho'.ivl_iff.2 ⟨a, ha, b, hb, hab.le, ?_⟩⟩
    rw [ho.between_eq ha hb ((lt' he).2 hab)] at e'
    have := (h.frame_Icc he hKM ho ha hb hab).2
    rwa [e'] at this
  rcases lt_or_gt_of_ne hab with hlt | hlt
  · exact key a b hlt ha hb e'
  · exact key b a hlt hb ha (by rw [between_comm]; exact e')

/-- Every relation on an old line has a point. -/
theorem exists_on' {l : Set S} (hl : l ∈ Λ) {x : Set (Set S)} (hx : RelP (Ivl Λ l) x) :
    ∃ P, On M e x P := by
  obtain ⟨L, hL, rfl⟩ := h.lift l hl
  obtain ⟨oX, oS, he, ho, ho'⟩ := h.exists_orders hL
  obtain ⟨P, hP, _⟩ := h.exists_on he hL ho (ho'.ivl_eq ▸ hx)
  exact ⟨P, hP⟩

/-- The point of a gap lies on every line whose trace carries the gap. -/
theorem on_mem {L : Set X} (hL : L ∈ M) {x : Set (Set S)} (hx : RelP (Ivl Λ (e ⁻¹' L)) x)
    {P : X} (hP : On M e x P) : P ∈ L := by
  obtain ⟨oX, oS, he, ho, ho'⟩ := h.exists_orders hL
  have hx' : RelP (Iv (e ⁻¹' L)) x := ho'.ivl_eq ▸ hx
  by_cases hr : ∃ c, {c} ∈ x
  · obtain ⟨c, hc⟩ := hr
    rw [hP.1 c hc]; exact (hx.ivl _ hc).subset rfl
  · push Not at hr
    obtain ⟨I, hI⟩ := hx.nonempty
    obtain ⟨a, ha, b, hb, hab, rfl⟩ := hx'.ivl I hI
    have hlt : a < b := lt_of_le_of_ne hab fun e' => hr a (by
      subst e'
      rwa [Icc_self, inter_eq_left.2 (singleton_subset_iff.2 ha)] at hI)
    obtain ⟨h3, h4⟩ := h.frame_Icc he hL ho ha hb hlt
    exact (hP.2 hr _ hI _ h3 h4).2

theorem on_unique {l : Set S} (hl : l ∈ Λ) {x : Set (Set S)} (hx : RelP (Ivl Λ l) x) {P Q : X}
    (hP : On M e x P) (hQ : On M e x Q) : P = Q := by
  obtain ⟨L, hL, rfl⟩ := h.lift l hl
  obtain ⟨oX, oS, he, ho, ho'⟩ := h.exists_orders hL
  have hx' : RelP (Iv (e ⁻¹' L)) x := ho'.ivl_eq ▸ hx
  have hPL := h.on_mem hL hx hP
  have hQL := h.on_mem hL hx hQ
  exact h.narrow he hL ho hx' hPL hQL fun a ha b hb hab hI =>
    ⟨(h.mem_iff he hL ho hx' hP hPL ha hb hab).1 hI, (h.mem_iff he hL ho hx' hQ hQL ha hb hab).1 hI⟩

/-- A closed line whose filled-in version contains the point of a relation is an interval of it. -/
theorem mem_of_frame {l : Set S} (hl : l ∈ Λ) {x : Set (Set S)} (hx : RelP (Ivl Λ l) x) {P : X}
    (hP : On M e x P) {K : Set X} (hK : Frame M e K) (hKl : e ⁻¹' K ⊆ l) (hPK : P ∈ K) :
    e ⁻¹' K ∈ x := by
  obtain ⟨L, hL, rfl⟩ := h.lift l hl
  obtain ⟨oX, oS, he, ho, ho'⟩ := h.exists_orders hL
  have hx' : RelP (Iv (e ⁻¹' L)) x := ho'.ivl_eq ▸ hx
  have hcl := h.closed_of_frame hK
  obtain ⟨a, ha, b, hb, hab, e1⟩ := ho'.ivl_iff.1 (h.sys.ivl_of_closedLine hl hcl hKl)
  have hlt : a < b := lt_of_le_of_ne hab fun e2 => by
    subst e2
    obtain ⟨u, hu, v, hv, huv⟩ := h.sys.two _ hcl.1
    rw [e1, Icc_self] at hu hv
    exact huv (hu.1.trans hv.1.symm)
  obtain ⟨h1, h2⟩ := h.frame_Icc he hL ho ha hb hlt
  have h3 := h.seg_unique K _ hK h1 (e1.trans h2.symm)
  rw [h3] at hPK
  rw [e1]
  exact (h.mem_iff he hL ho hx' hP hPK.2 ha hb hab).2 hPK.1

omit h in
theorem On.restr {x : Set (Set S)} {P : X} (hP : On M e x P) (hg : ∀ c, {c} ∉ x) (t : Set S) :
    On M e (restr x t) P :=
  ⟨fun c hc => (hg c hc.1).elim, fun _ I hI => hP.2 hg I hI.1⟩

/-- Relations sent to the same point of the completion along lines have the same point in `X`. -/
theorem on_eq {l l' : Set S} (hl : l ∈ Λ) {x x' : Set (Set S)}
    (hx : RelP (Ivl Λ l) x) (hx' : RelP (Ivl Λ l') x') {p : Comp Λ} (hp : Inc Λ x p)
    (hp' : Inc Λ x' p) {P P' : X} (hP : On M e x P) (hP' : On M e x' P') : P = P' := by
  rcases p with s | g
  · rw [hP.1 s (inc_inl_iff.1 hp), hP'.1 s (inc_inl_iff.1 hp')]
  · have hg : ∀ c, {c} ∉ x := by
      rcases hp with ⟨q, _, e'⟩ | ⟨h1, _⟩
      · cases e'
      · exact h1
    have hg' : ∀ c, {c} ∉ x' := by
      rcases hp' with ⟨q, _, e'⟩ | ⟨h1, _⟩
      · cases e'
      · exact h1
    obtain ⟨t, ht, _, _, h3, h4, h5⟩ := (h.sys.same_point_iff hl hx hx' hg hg').1 ⟨_, hp, hp'⟩
    exact h.on_unique ht.1 (h.sys.restr_rel hl hx ht h3) (On.restr hP hg t) (h5 ▸ On.restr hP' hg' t)

/-- The point of `X` of a point of the completion along lines. -/
theorem exists_point (p : Comp Λ) : ∃ P, (∀ s, p = Sum.inl s → P = e s) ∧
    ∀ l ∈ Λ, ∀ x, RelP (Ivl Λ l) x → Inc Λ x p → On M e x P := by
  rcases p with s | c
  · refine ⟨e s, fun t ht => by rw [Sum.inl.inj ht], fun l hl x hx hp => ?_⟩
    have hs := inc_inl_iff.1 hp
    exact ⟨fun c hc => by rw [hx.root_unique (h.sys.ivSys hl) hc hs], fun hg => (hg s hs).elim⟩
  · obtain ⟨q, rfl⟩ := Quot.exists_rep c
    have hq : Inc Λ q.1.2 (Sum.inr (Quot.mk _ q)) :=
      inc_gap q.2.2.2 q (q.2.2.1.self_mem q.2.1) q.2.2.1.restr_self.symm
    obtain ⟨P, hP⟩ := h.exists_on' q.2.1.1 q.2.2.1
    refine ⟨P, fun s hs => (by cases hs), fun l hl x hx hp => ?_⟩
    obtain ⟨P', hP'⟩ := h.exists_on' hl hx
    rwa [h.on_eq q.2.1.1 q.2.2.1 hx hq hp hP hP']

/-- The map from the completion along lines to `X`. -/
noncomputable def toSpace (p : Comp Λ) : X := (h.exists_point p).choose

theorem toSpace_inl (s : S) : h.toSpace (Sum.inl s) = e s := (h.exists_point _).choose_spec.1 s rfl

theorem toSpace_on {l : Set S} (hl : l ∈ Λ) {x : Set (Set S)} (hx : RelP (Ivl Λ l) x)
    {p : Comp Λ} (hp : Inc Λ x p) : On M e x (h.toSpace p) :=
  (h.exists_point p).choose_spec.2 l hl x hx hp

theorem toSpace_eq {l : Set S} (hl : l ∈ Λ) {x : Set (Set S)} (hx : RelP (Ivl Λ l) x)
    {p : Comp Λ} (hp : Inc Λ x p) {P : X} (hP : On M e x P) : h.toSpace p = P :=
  h.on_unique hl hx (h.toSpace_on hl hx hp) hP

/-- The point of a gap is new. -/
theorem gap_new {l : Set S} (hl : l ∈ Λ) {x : Set (Set S)} (hx : RelP (Ivl Λ l) x)
    (hg : ∀ c, {c} ∉ x) {P : X} (hP : On M e x P) : P ∉ range e := by
  rintro ⟨s, rfl⟩
  obtain ⟨L, hL, rfl⟩ := h.lift l hl
  obtain ⟨oX, oS, he, ho, ho'⟩ := h.exists_orders hL
  have hsL : s ∈ e ⁻¹' L := h.on_mem hL hx hP
  have := (h.mem_iff he hL ho (ho'.ivl_eq ▸ hx) hP hsL hsL hsL le_rfl).2 ⟨le_rfl, le_rfl⟩
  rw [Icc_self, inter_eq_left.2 (singleton_subset_iff.2 hsL)] at this
  exact hg s this

theorem toSpace_injective : Function.Injective h.toSpace := by
  have gap : ∀ c : Quot (PEq Λ), ∃ q : PSeg Λ, c = Quot.mk _ q ∧ On M e q.1.2 (h.toSpace (Sum.inr c)) :=
    fun c => by
      obtain ⟨q, rfl⟩ := Quot.exists_rep c
      exact ⟨q, rfl, h.toSpace_on q.2.1.1 q.2.2.1
        (inc_gap q.2.2.2 q (q.2.2.1.self_mem q.2.1) q.2.2.1.restr_self.symm)⟩
  rintro (s | c) (s' | c') hcc
  · rw [toSpace_inl, toSpace_inl] at hcc; rw [h.inj hcc]
  · obtain ⟨q, _, hq⟩ := gap c'
    rw [toSpace_inl] at hcc
    exact (h.gap_new q.2.1.1 q.2.2.1 q.2.2.2 hq ⟨s, hcc⟩).elim
  · obtain ⟨q, _, hq⟩ := gap c
    rw [toSpace_inl] at hcc
    exact (h.gap_new q.2.1.1 q.2.2.1 q.2.2.2 hq ⟨s', hcc.symm⟩).elim
  · obtain ⟨q, rfl, hq⟩ := gap c
    obtain ⟨q', rfl, hq'⟩ := gap c'
    rw [← hcc] at hq'
    generalize h.toSpace (Sum.inr (Quot.mk _ q)) = P at hq hq'
    obtain ⟨⟨t, y⟩, ht, hy, hg⟩ := q
    obtain ⟨⟨t', y'⟩, ht', hy', hg'⟩ := q'
    dsimp only at ht hy hg ht' hy' hg' hq hq'
    obtain ⟨K, hK, hKt⟩ := h.frame_of_closed ht
    obtain ⟨K', hK', hKt'⟩ := h.frame_of_closed ht'
    have hPK := hq.2 hg t (hy.self_mem ht) K hK hKt
    have hPK' := hq'.2 hg' t' (hy'.self_mem ht') K' hK' hKt'
    obtain ⟨K₂, hK₂, hPK₂, hsub⟩ := h.common P (h.gap_new ht.1 hy hg hq) K K' hK hK' hPK hPK'
    have hs : e ⁻¹' K₂ ⊆ t := by rw [← hKt]; exact preimage_mono (hsub.trans inter_subset_left)
    have hs' : e ⁻¹' K₂ ⊆ t' := by rw [← hKt']; exact preimage_mono (hsub.trans inter_subset_right)
    have hscl := h.closed_of_frame hK₂
    have key : ∀ {t t' : Set S} {y y' : Set (Set S)}, IsClosedLine Λ t → RelP (Ivl Λ t) y →
        (∀ c, {c} ∉ y) → IsClosedLine Λ t' → RelP (Ivl Λ t') y' → On M e y P → On M e y' P →
        e ⁻¹' K₂ ⊆ t' → restr y (e ⁻¹' K₂) ⊆ restr y' (e ⁻¹' K₂) := by
      intro t t' y y' ht hy hg ht' hy' hq hq' hs' I hI
      have hIcl := h.sys.closedLine_of_mem_gap ht.1 hy hg hI.1
      obtain ⟨J, hJ, rfl⟩ := h.frame_of_closed hIcl
      exact ⟨h.mem_of_frame ht'.1 hy' hq' hJ (hI.2.trans hs') (hq.2 hg _ hI.1 J hJ rfl), hI.2⟩
    refine congrArg Sum.inr (Quot.sound ⟨e ⁻¹' K₂, hscl, hs, hs',
      h.mem_of_frame ht.1 hy hq hK₂ hs hPK₂, h.mem_of_frame ht'.1 hy' hq' hK₂ hs' hPK₂, ?_⟩)
    exact Subset.antisymm (key ht hy hg ht' hy' hq hq' hs') (key ht' hy' hg' ht hy hq' hq hs)

/-- A point of a line in a wide line has a relation there. -/
theorem exists_rel' {L : Set X} (hL : L ∈ M) {P : X} (hP : P ∈ L)
    (hw : P ∉ range e → ∃ a b, a ≠ b ∧ e a ∈ L ∧ e b ∈ L ∧ P ∈ between M L (e a) (e b)) :
    ∃ x, RelP (Ivl Λ (e ⁻¹' L)) x ∧ On M e x P := by
  obtain ⟨oX, oS, he, ho, ho'⟩ := h.exists_orders hL
  rw [ho'.ivl_eq]
  by_cases hold : P ∈ range e
  · obtain ⟨s, rfl⟩ := hold
    exact h.exists_rel he hL ho hP (a₀ := s) (b₀ := s) hP hP le_rfl le_rfl
  · obtain ⟨a, b, hab, ha, hb, hPab⟩ := hw hold
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · rw [ho.between_eq ha hb ((lt' he).2 hlt)] at hPab
      exact h.exists_rel he hL ho hP (a₀ := a) (b₀ := b) ha hb hPab.1.1 hPab.1.2
    · rw [between_comm, ho.between_eq hb ha ((lt' he).2 hlt)] at hPab
      exact h.exists_rel he hL ho hP (a₀ := b) (b₀ := a) hb ha hPab.1.1 hPab.1.2

/-- The points of `X` obtained are the old ones and those on lines of `M`. -/
theorem range_toSpace : range h.toSpace = range e ∪ ⋃₀ M := by
  apply Subset.antisymm
  · rintro _ ⟨s | c, rfl⟩
    · exact Or.inl ⟨s, (h.toSpace_inl s).symm⟩
    · right
      obtain ⟨q, rfl⟩ := Quot.exists_rep c
      obtain ⟨L, hL, hLq⟩ := h.lift _ q.2.1.1
      have hq := h.toSpace_on q.2.1.1 q.2.2.1
        (inc_gap q.2.2.2 q (q.2.2.1.self_mem q.2.1) q.2.2.1.restr_self.symm)
      exact ⟨L, hL, h.on_mem hL (hLq ▸ q.2.2.1) hq⟩
  · rintro P (⟨s, rfl⟩ | ⟨L, hL, hP⟩)
    · exact ⟨_, h.toSpace_inl s⟩
    · obtain ⟨L', hL', hsub, hw⟩ := h.wide L hL
      obtain ⟨x, hx, hxP⟩ := h.exists_rel' hL' (hsub hP) (hw P hP)
      obtain ⟨p, hp⟩ := h.sys.inc_exists (h.trace _ hL') hx
      exact ⟨p, h.toSpace_eq (h.trace _ hL') hx hp hxP⟩

/-- The completed lines are the lines of `M`. -/
theorem image_mem_iff (A : Set (Comp Λ)) : A ∈ CLines Λ ↔ h.toSpace '' A ∈ M := by
  constructor
  · intro hA
    have hA2 := (h.sys.isLineSystem_cLines.two A hA).image h.toSpace_injective
    obtain ⟨l, hl, J, hJ, _, hJc, rfl⟩ := hA
    obtain ⟨L, hL, rfl⟩ := h.lift l hl
    obtain ⟨oX, oS, he, ho, ho'⟩ := h.exists_orders hL
    have hpt : ∀ P ∈ h.toSpace '' img Λ J, ∃ x ∈ J, On M e x P := by
      rintro _ ⟨p, ⟨x, hx, hp⟩, rfl⟩; exact ⟨x, hx, h.toSpace_on hl (hJ x hx) hp⟩
    have hsub : h.toSpace '' img Λ J ⊆ L := fun P hP => by
      obtain ⟨x, hx, hxP⟩ := hpt P hP; exact h.on_mem hL (hJ x hx) hxP
    refine (ho _ hsub hA2).2 fun P hP Q hQ R hR hPR hRQ => ?_
    rcases hPR.eq_or_lt with rfl | hPR
    · exact hP
    rcases hRQ.eq_or_lt with rfl | hRQ
    · exact hQ
    obtain ⟨x, hx, hxP⟩ := hpt P hP
    obtain ⟨z, hz, hzQ⟩ := hpt Q hQ
    obtain ⟨a, ha, h1, h2⟩ := h.dense L hL P (hsub hP) R hR hPR.ne
    rw [ho.between_eq (hsub hP) hR hPR] at ha
    obtain ⟨b, hb, h3, h4⟩ := h.dense L hL R hR Q (hsub hQ) hRQ.ne
    rw [ho.between_eq hR (hsub hQ) hRQ] at hb
    obtain ⟨y, hy, hyR⟩ := h.exists_rel he hL ho hR (a₀ := a) (b₀ := b) ha.2 hb.2 ha.1.2 hb.1.1
    have hx' : RelP (Iv (e ⁻¹' L)) x := ho'.ivl_eq ▸ hJ x hx
    have hz' : RelP (Iv (e ⁻¹' L)) z := ho'.ivl_eq ▸ hJ z hz
    have hyJ : y ∈ J := by
      refine hJc x hx z hz y (ho'.ivl_eq.symm ▸ hy) fun I hIx hIz => ?_
      obtain ⟨c, hc, d, hd, hcd, rfl⟩ := hx'.ivl I hIx
      have g1 := (h.mem_iff he hL ho hx' hxP (hsub hP) hc hd hcd).1 hIx
      have g2 := (h.mem_iff he hL ho hz' hzQ (hsub hQ) hc hd hcd).1 hIz
      exact (h.mem_iff he hL ho hy hyR hR hc hd hcd).2 ⟨g1.1.trans hPR.le, hRQ.le.trans g2.2⟩
    obtain ⟨p, hp⟩ := h.sys.inc_exists hl (hJ y hyJ)
    exact ⟨p, ⟨y, hyJ, hp⟩, h.toSpace_eq hl (hJ y hyJ) hp hyR⟩
  · intro hA
    obtain ⟨L, hL, hsub, hw⟩ := h.wide _ hA
    have hl := h.trace L hL
    obtain ⟨oX, oS, he, ho, ho'⟩ := h.exists_orders hL
    have hrel : ∀ P ∈ h.toSpace '' A, ∃ x, RelP (Ivl Λ (e ⁻¹' L)) x ∧ On M e x P := fun P hP =>
      h.exists_rel' hL (hsub hP) (hw P hP)
    refine ⟨e ⁻¹' L, hl, {z | RelP (Ivl Λ (e ⁻¹' L)) z ∧ ∃ P ∈ h.toSpace '' A, On M e z P},
      fun x hx => hx.1, ?_, ?_, ?_⟩
    · obtain ⟨P, hP, Q, hQ, hPQ⟩ := h.sys'.two _ hA
      obtain ⟨x, hx, hxP⟩ := hrel P hP
      obtain ⟨z, hz, hzQ⟩ := hrel Q hQ
      refine ⟨x, ⟨hx, P, hP, hxP⟩, z, ⟨hz, Q, hQ, hzQ⟩, ?_⟩
      rintro rfl
      exact hPQ (h.on_unique hl hx hxP hzQ)
    · rintro x ⟨hx, P, hP, hxP⟩ z ⟨hz, Q, hQ, hzQ⟩ y hy hbet
      obtain ⟨R, hyR⟩ := h.exists_on' hl hy
      have hR := h.on_mem hL hy hyR
      have hx' : RelP (Iv (e ⁻¹' L)) x := ho'.ivl_eq ▸ hx
      have hy' : RelP (Iv (e ⁻¹' L)) y := ho'.ivl_eq ▸ hy
      have hz' : RelP (Iv (e ⁻¹' L)) z := ho'.ivl_eq ▸ hz
      refine ⟨hy, R, ?_, hyR⟩
      have hconv := ho.convex h.sys' hA hsub
      obtain ⟨I, hI⟩ := hx'.nonempty
      obtain ⟨a, ha, b, hb, hab, rfl⟩ := hx'.ivl I hI
      obtain ⟨I', hI'⟩ := hz'.nonempty
      obtain ⟨a', ha', b', hb', hab', rfl⟩ := hz'.ivl I' hI'
      have g1 := (h.mem_iff he hL ho hx' hxP (hsub hP) ha hb hab).1 hI
      have g2 := (h.mem_iff he hL ho hz' hzQ (hsub hQ) ha' hb' hab').1 hI'
      have hlow : min P Q ≤ R := by
        by_contra hlt
        have hlt := not_le.1 hlt
        have hmL : min P Q ∈ L := by
          rcases min_choice P Q with e' | e' <;> rw [e']; exacts [hsub hP, hsub hQ]
        obtain ⟨c, hc, h1, h2⟩ := h.dense L hL R hR _ hmL hlt.ne
        rw [ho.between_eq hR hmL hlt] at hc
        have h1 := lt_of_le_of_ne hc.1.1 h1.symm
        have hcP := hc.1.2.trans (min_le_left P Q)
        have hcQ := hc.1.2.trans (min_le_right P Q)
        have hmb : max b b' ∈ e ⁻¹' L := by
          rcases max_choice b b' with e' | e' <;> rw [e'] <;> assumption
        have hPb : P ≤ e (max b b') := g1.2.trans ((he _ _).2 (le_max_left _ _))
        have hQb : Q ≤ e (max b b') := g2.2.trans ((he _ _).2 (le_max_right _ _))
        have hcm : c ≤ max b b' := (he _ _).1 (hcP.trans hPb)
        have := hbet _ ((h.mem_iff he hL ho hx' hxP (hsub hP) hc.2 hmb hcm).2 ⟨hcP, hPb⟩)
          ((h.mem_iff he hL ho hz' hzQ (hsub hQ) hc.2 hmb hcm).2 ⟨hcQ, hQb⟩)
        exact ((h.mem_iff he hL ho hy' hyR hR hc.2 hmb hcm).1 this).1.not_gt h1
      have hupp : R ≤ max P Q := by
        by_contra hlt
        have hlt := not_le.1 hlt
        have hmL : max P Q ∈ L := by
          rcases max_choice P Q with e' | e' <;> rw [e']; exacts [hsub hP, hsub hQ]
        obtain ⟨c, hc, h1, h2⟩ := h.dense L hL _ hmL R hR hlt.ne
        rw [ho.between_eq hmL hR hlt] at hc
        have h2 := lt_of_le_of_ne hc.1.2 h2
        have hcP := (le_max_left P Q).trans hc.1.1
        have hcQ := (le_max_right P Q).trans hc.1.1
        have hmb : min a a' ∈ e ⁻¹' L := by
          rcases min_choice a a' with e' | e' <;> rw [e'] <;> assumption
        have hPb : e (min a a') ≤ P := ((he _ _).2 (min_le_left _ _)).trans g1.1
        have hQb : e (min a a') ≤ Q := ((he _ _).2 (min_le_right _ _)).trans g2.1
        have hcm : min a a' ≤ c := (he _ _).1 (hPb.trans hcP)
        have := hbet _ ((h.mem_iff he hL ho hx' hxP (hsub hP) hmb hc.2 hcm).2 ⟨hPb, hcP⟩)
          ((h.mem_iff he hL ho hz' hzQ (hsub hQ) hmb hc.2 hcm).2 ⟨hQb, hcQ⟩)
        exact ((h.mem_iff he hL ho hy' hyR hR hmb hc.2 hcm).1 this).2.not_gt h2
      refine hconv (min P Q) ?_ (max P Q) ?_ R hR hlow hupp
      · rcases min_choice P Q with e' | e' <;> rw [e'] <;> assumption
      · rcases max_choice P Q with e' | e' <;> rw [e'] <;> assumption
    · ext p
      constructor
      · intro hp
        obtain ⟨x, hx, hxP⟩ := hrel _ ⟨p, hp, rfl⟩
        obtain ⟨p', hp'⟩ := h.sys.inc_exists hl hx
        rw [← h.toSpace_injective (h.toSpace_eq hl hx hp' hxP)]
        exact ⟨x, ⟨hx, _, ⟨p, hp, rfl⟩, hxP⟩, hp'⟩
      · rintro ⟨z, ⟨hz, _, ⟨p', hp', rfl⟩, hzP⟩, hp⟩
        rwa [h.toSpace_injective (h.toSpace_eq hl hz hp hzP)]

end Completes

end LinearStructures
