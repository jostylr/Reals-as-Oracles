import LinearStructures.Recognize
import LinearStructures.Carriers

/-!
# The two examples after Theorem 1

The completion along lines of the rational line is the real line with its convex sets.  When the
lines have to stay on one side of `√2`, the completion is the set of reals other than `√2`.  Both
are the case of a closed set `D` of irrational numbers that no line may pass.
-/

namespace LinearStructures

open Set

/-- The convex sets of rationals with at least two points that do not pass a point of `D`. -/
def ratAvoid (D : Set ℝ) : Set (Set ℚ) :=
  {l | l.Nontrivial ∧ l.OrdConnected ∧ ∀ d ∈ D, ∀ a ∈ l, ∀ b ∈ l, ¬ ((a : ℝ) < d ∧ d < b)}

/-- The convex sets of reals with at least two points that miss `D`. -/
def realAvoid (D : Set ℝ) : Set (Set ℝ) := {l | l.Nontrivial ∧ l.OrdConnected ∧ ∀ d ∈ D, d ∉ l}

/-- A collection of convex sets closed under convex parts is a line system, in the given order. -/
theorem convex_system {Q : Type*} [LinearOrder Q] {Λ : Set (Set Q)}
    (h1 : ∀ l ∈ Λ, l.Nontrivial ∧ l.OrdConnected)
    (h2 : ∀ l ∈ Λ, ∀ m ⊆ l, m.Nontrivial → m.OrdConnected → m ∈ Λ) :
    IsLineSystem Λ ∧ ∀ l ∈ Λ, OrdLine Λ l := by
  have key : ∀ l ∈ Λ, OrdLine Λ l := fun l hl m hm hm2 =>
    ⟨fun h a ha b hb c _ hac hcb => (h1 m h).2.out ha hb ⟨hac, hcb⟩,
      fun h => h2 l hl m hm hm2 ⟨fun a ha b hb c hc =>
        h a ha b hb c ((h1 l hl).2.out (hm ha) (hm hb) hc) hc.1 hc.2⟩⟩
  exact ⟨⟨fun l hl => (h1 l hl).1, fun l hl => ⟨(· ≤ ·), ⟨fun _ _ => le_rfl,
    fun _ _ _ _ _ _ => le_trans, fun _ _ _ _ => le_antisymm, fun a _ b _ => le_total a b⟩,
    key l hl⟩⟩, key⟩

variable {D : Set ℝ}

theorem ratAvoid_system (D : Set ℝ) :
    IsLineSystem (ratAvoid D) ∧ ∀ l ∈ ratAvoid D, OrdLine (ratAvoid D) l :=
  convex_system (fun _ h => ⟨h.1, h.2.1⟩) fun _ h _ hm h2 h3 =>
    ⟨h2, h3, fun d hd a ha b hb => h.2.2 d hd a (hm ha) b (hm hb)⟩

theorem realAvoid_system (D : Set ℝ) :
    IsLineSystem (realAvoid D) ∧ ∀ l ∈ realAvoid D, OrdLine (realAvoid D) l :=
  convex_system (fun _ h => ⟨h.1, h.2.1⟩) fun _ h _ hm h2 h3 =>
    ⟨h2, h3, fun d hd hdm => h.2.2 d hd (hm hdm)⟩

theorem realAvoid_between {L : Set ℝ} (hL : L ∈ realAvoid D) {a b : ℝ} (ha : a ∈ L) (hb : b ∈ L)
    (hab : a < b) : between (realAvoid D) L a b = Icc a b := by
  rw [((realAvoid_system D).2 L hL).between_eq ha hb hab]
  exact inter_eq_left.2 (hL.2.1.out ha hb)

theorem frame_avoid {F : Set ℝ} (hF : Frame (realAvoid D) ((↑) : ℚ → ℝ) F) :
    ∃ a b : ℚ, a < b ∧ F = Icc (a : ℝ) b := by
  obtain ⟨hFM, a, b, hab, ha, hb, e⟩ := hF
  rcases lt_or_gt_of_ne hab with h | h
  · exact ⟨a, b, h, by rw [← realAvoid_between hFM ha hb (by exact_mod_cast h)]; exact e.symm⟩
  · refine ⟨b, a, h, ?_⟩
    rw [← realAvoid_between hFM hb ha (by exact_mod_cast h), between_comm]; exact e.symm

theorem frame_avoid' {a b : ℚ} (hab : a < b) (h : ∀ d ∈ D, d ∉ Icc (a : ℝ) b) :
    Frame (realAvoid D) ((↑) : ℚ → ℝ) (Icc (a : ℝ) b) := by
  have h' : (a : ℝ) < b := by exact_mod_cast hab
  have hM : Icc (a : ℝ) b ∈ realAvoid D :=
    ⟨⟨a, ⟨le_rfl, h'.le⟩, b, ⟨h'.le, le_rfl⟩, h'.ne⟩, ordConnected_Icc, h⟩
  exact ⟨hM, a, b, hab.ne, ⟨le_rfl, h'.le⟩, ⟨h'.le, le_rfl⟩,
    realAvoid_between hM ⟨le_rfl, h'.le⟩ ⟨h'.le, le_rfl⟩ h'⟩

theorem completes_avoid (hD : IsClosed D) (hirr : ∀ d ∈ D, ∀ q : ℚ, d ≠ q) :
    Completes (ratAvoid D) (realAvoid D) ((↑) : ℚ → ℝ) where
  inj := Rat.cast_injective
  sys := (ratAvoid_system D).1
  sys' := (realAvoid_system D).1
  dense := by
    intro L hL p hp q hq hne
    rcases lt_or_gt_of_ne hne with h | h
    · obtain ⟨r, h1, h2⟩ := exists_rat_btwn h
      exact ⟨r, by rw [realAvoid_between hL hp hq h]; exact ⟨h1.le, h2.le⟩, h1.ne', h2.ne⟩
    · obtain ⟨r, h1, h2⟩ := exists_rat_btwn h
      exact ⟨r, by rw [between_comm, realAvoid_between hL hq hp h]; exact ⟨h1.le, h2.le⟩, h2.ne, h1.ne'⟩
  rooted := by
    intro L hL x hx
    let P : Carriers ℝ Unit := ⟨fun _ => univ, fun _ t => t, fun _ _ _ _ _ h => h,
      fun _ _ h => (h rfl).elim⟩
    have hP : ∀ m : Set ℝ, m ∈ P.lines ↔ m.Nontrivial ∧ m.OrdConnected := by
      intro m
      constructor
      · rintro ⟨_, N, hN, rfl⟩
        change (id '' N).Nontrivial ∧ (id '' N).OrdConnected
        rw [image_id]
        exact ⟨hN.two, ⟨fun a ha b hb t ht => hN.conv a ha b hb t (mem_univ _) ht.1 ht.2⟩⟩
      · rintro ⟨h1, h2⟩
        exact ⟨(), m, ⟨subset_univ _, h1, fun a ha b hb t _ h3 h4 => h2.out ha hb ⟨h3, h4⟩⟩,
          (image_id m).symm⟩
    have hb : ∀ p q, between (realAvoid D) L p q = between P.lines L p q := by
      intro p q
      ext s
      refine and_congr_right fun _ => ⟨fun h m hm hml => h m ?_ hml, fun h m hm hml => h m ?_ hml⟩
      · exact ⟨((hP m).1 hm).1, ((hP m).1 hm).2, fun d hd hdm => hL.2.2 d hd (hml hdm)⟩
      · exact (hP m).2 ⟨hm.1, hm.2.1⟩
    have hivl : Ivl (realAvoid D) L = Ivl P.lines L := by funext I; simp only [Ivl, hb]
    rw [hivl] at hx
    exact Carriers.gapFree (P := P) (fun _ => isClosed_univ) ((hP L).2 ⟨hL.1, hL.2.1⟩) hx
  trace := by
    intro L hL
    obtain ⟨a, ha, b, hb, hab⟩ := hL.1.exists_lt
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn hab
    obtain ⟨q', h3, h4⟩ := exists_rat_btwn h2
    refine ⟨⟨q, hL.2.1.out ha hb ⟨h1.le, h2.le⟩, q', hL.2.1.out ha hb ⟨(h1.trans h3).le, h4.le⟩,
      fun e => h3.ne (by rw [e])⟩, ⟨fun u hu v hv w hw =>
        hL.2.1.out hu hv ⟨by exact_mod_cast hw.1, by exact_mod_cast hw.2⟩⟩, ?_⟩
    exact fun d hd u hu v hv h => hL.2.2 d hd (hL.2.1.out hu hv ⟨h.1.le, h.2.le⟩)
  lift := by
    intro l hl
    refine ⟨{t : ℝ | ∃ a ∈ l, ∃ b ∈ l, (a : ℝ) ≤ t ∧ t ≤ b}, ⟨?_, ⟨?_⟩, ?_⟩, ?_⟩
    · obtain ⟨a, ha, b, hb, hab⟩ := hl.1
      exact ⟨a, ⟨a, ha, a, ha, le_rfl, le_rfl⟩, b, ⟨b, hb, b, hb, le_rfl, le_rfl⟩,
        fun e => hab (by exact_mod_cast e)⟩
    · rintro s ⟨a, ha, _, _, h1, _⟩ t ⟨_, _, b, hb, _, h2⟩ u hu
      exact ⟨a, ha, b, hb, h1.trans hu.1, hu.2.trans h2⟩
    · rintro d hd ⟨a, ha, b, hb, h1, h2⟩
      exact hl.2.2 d hd a ha b hb ⟨lt_of_le_of_ne h1 (hirr d hd a).symm, lt_of_le_of_ne h2 (hirr d hd b)⟩
    · ext q
      constructor
      · exact fun hq => ⟨q, hq, q, hq, le_rfl, le_rfl⟩
      · rintro ⟨a, ha, b, hb, h1, h2⟩
        exact hl.2.1.out ha hb ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  seg_unique := by
    intro F F' hF hF' e
    obtain ⟨a, b, hab, rfl⟩ := frame_avoid hF
    obtain ⟨a', b', hab', rfl⟩ := frame_avoid hF'
    have h : ∀ a b : ℚ, ((↑) : ℚ → ℝ) ⁻¹' Icc (a : ℝ) b = Icc a b := fun a b => by
      ext q; simp
    rw [h, h] at e
    obtain ⟨rfl, rfl⟩ := (Icc_eq_Icc_iff hab.le).1 e
    rfl
  common := by
    intro x hx F F' hF hF' hxF hxF'
    obtain ⟨a, b, hab, rfl⟩ := frame_avoid hF
    obtain ⟨a', b', hab', rfl⟩ := frame_avoid hF'
    have hq : ∀ q : ℚ, x ≠ q := fun q e => hx ⟨q, e.symm⟩
    have g1 : ((max a a' : ℚ) : ℝ) < x := by
      rw [Rat.cast_max]
      exact max_lt (lt_of_le_of_ne hxF.1 (hq a).symm) (lt_of_le_of_ne hxF'.1 (hq a').symm)
    have g2 : x < ((min b b' : ℚ) : ℝ) := by
      rw [Rat.cast_min]
      exact lt_min (lt_of_le_of_ne hxF.2 (hq b)) (lt_of_le_of_ne hxF'.2 (hq b'))
    have hsub : Icc ((max a a' : ℚ) : ℝ) (min b b' : ℚ) ⊆ Icc (a : ℝ) b ∩ Icc (a' : ℝ) b' := by
      rw [Rat.cast_max, Rat.cast_min, Icc_inter_Icc]
    exact ⟨_, frame_avoid' (by exact_mod_cast g1.trans g2) fun d hd hd' =>
      hF.1.2.2 d hd (hsub hd').1, ⟨g1.le, g2.le⟩, hsub⟩
  wide := by
    intro L hL
    have hsub : L ⊆ {y | ∀ x ∈ L, ∀ d ∈ D, d ∉ uIcc x y} := fun y hy x hx d hd h =>
      hL.2.2 d hd (hL.2.1.uIcc_subset hx hy h)
    have hL' : {y | ∀ x ∈ L, ∀ d ∈ D, d ∉ uIcc x y} ∈ realAvoid D := by
      refine ⟨hL.1.mono hsub, ⟨fun y hy y' hy' z hz x hx d hd h => ?_⟩, fun d hd h => ?_⟩
      · rcases le_total x z with hxz | hxz
        · rw [uIcc_of_le hxz] at h
          exact hy' x hx d hd (by rw [uIcc_of_le (hxz.trans hz.2)]; exact ⟨h.1, h.2.trans hz.2⟩)
        · rw [uIcc_of_ge hxz] at h
          exact hy x hx d hd (by rw [uIcc_of_ge (hz.1.trans hxz)]; exact ⟨hz.1.trans h.1, h.2⟩)
      · obtain ⟨x, hx⟩ := hL.1.nonempty
        exact h x hx d hd right_mem_uIcc
    refine ⟨_, hL', hsub, fun x hx _ => ?_⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hD.isOpen_compl x fun h => hL.2.2 x h hx
    obtain ⟨a, h1, h2⟩ := exists_rat_btwn (show x - ε < x by linarith)
    obtain ⟨b, h3, h4⟩ := exists_rat_btwn (show x < x + ε by linarith)
    have hmem : ∀ y : ℝ, x - ε < y → y < x + ε → y ∈ {y | ∀ x ∈ L, ∀ d ∈ D, d ∉ uIcc x y} := by
      intro y hy1 hy2 z hz d hd h
      rcases uIcc_subset_uIcc_union_uIcc (b := x) h with h | h
      · exact hL.2.2 d hd (hL.2.1.uIcc_subset hz hx h)
      · have hdb : d ∉ Metric.ball x ε := fun h => hball h hd
        refine hdb ?_
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        rcases le_total x y with hxy | hxy
        · rw [uIcc_of_le hxy] at h; constructor <;> linarith [h.1, h.2]
        · rw [uIcc_of_ge hxy] at h; constructor <;> linarith [h.1, h.2]
    have ha := hmem a h1 (by linarith)
    have hb := hmem b (by linarith) h4
    refine ⟨a, b, fun e => (h2.trans h3).ne (by rw [e]), ha, hb, ?_⟩
    rw [realAvoid_between hL' ha hb (h2.trans h3)]
    exact ⟨h2.le, h3.le⟩

/-- The completion along lines of the rationals whose lines may not pass a closed set `D` of
irrational numbers is the set of reals outside `D`. -/
theorem completion_avoid (hD : IsClosed D) (hirr : ∀ d ∈ D, ∀ q : ℚ, d ≠ q) :
    ∃ f : Comp (ratAvoid D) → ℝ, Function.Injective f ∧ range f = Dᶜ ∧
      (∀ q : ℚ, f (Sum.inl q) = q) ∧ ∀ A, A ∈ CLines (ratAvoid D) ↔ f '' A ∈ realAvoid D := by
  have h := completes_avoid hD hirr
  refine ⟨h.toSpace, h.toSpace_injective, ?_, h.toSpace_inl, h.image_mem_iff⟩
  rw [h.range_toSpace]
  ext x
  constructor
  · rintro (⟨q, rfl⟩ | ⟨L, hL, hx⟩) hd
    · exact hirr _ hd q rfl
    · exact hL.2.2 x hd hx
  · intro hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hD.isOpen_compl x hx
    refine Or.inr ⟨Metric.ball x ε, ⟨⟨x, Metric.mem_ball_self hε, x + ε / 2, ?_, by linarith⟩, ?_,
      fun d hd h => hball h hd⟩, Metric.mem_ball_self hε⟩
    · rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
    · rw [Real.ball_eq_Ioo]; exact ordConnected_Ioo

/-- Example 2.1 after Theorem 1: the completion of the rational line is the real line, and the
completed lines are the convex sets with at least two points. -/
theorem completion_line : ∃ f : Comp (ratAvoid ∅) → ℝ, Function.Bijective f ∧
    (∀ q : ℚ, f (Sum.inl q) = q) ∧
    ∀ A, A ∈ CLines (ratAvoid ∅) ↔ (f '' A).Nontrivial ∧ (f '' A).OrdConnected := by
  obtain ⟨f, h1, h2, h3, h4⟩ := completion_avoid (D := ∅) isClosed_empty (by simp)
  refine ⟨f, ⟨h1, range_eq_univ.1 (by rw [h2, compl_empty])⟩, h3, fun A => ?_⟩
  rw [h4]; simp [realAvoid]

/-- Example 2.4 after Theorem 1: when no line may pass `√2` nothing is supplied there. -/
theorem completion_cut : ∃ f : Comp (ratAvoid {√2}) → ℝ, Function.Injective f ∧
    range f = {√2}ᶜ ∧ (∀ q : ℚ, f (Sum.inl q) = q) ∧
    ∀ A, A ∈ CLines (ratAvoid {√2}) ↔ f '' A ∈ realAvoid {√2} :=
  completion_avoid isClosed_singleton (by
    rintro d rfl q e; exact irrational_sqrt_two ⟨q, e.symm⟩)

end LinearStructures
