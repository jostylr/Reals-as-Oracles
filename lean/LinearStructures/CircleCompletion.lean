import LinearStructures.Circle
import LinearStructures.Recognize
import LinearStructures.Carriers

/-!
# Completing the rational circle (Proposition 4.5 of `linear_structures.tex`)

The rational circle with all its arcs satisfies (L3) and (L4).  Its completion along lines is the
real circle with the arcs convex in a chart cut at a rational point, and this system has neither
(L3) nor (L4).
-/

namespace LinearStructures

open Set Topology

/-! ### Splicing and closure under a bijection -/

section Transport

variable {X Y : Type*} {M : Set (Set X)} {N : Set (Set Y)} {f : Y → X} (hf : Function.Bijective f)
  (h : ∀ A, A ∈ N ↔ f '' A ∈ M)
include hf h

theorem pre_mem {l : Set X} : f ⁻¹' l ∈ N ↔ l ∈ M := by rw [h, image_preimage_eq _ hf.2]

theorem between_pre (l : Set X) (a b : Y) :
    between N (f ⁻¹' l) a b = f ⁻¹' between M l (f a) (f b) := by
  ext c
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun m hm hml ha hb => h2 _ ((pre_mem hf h).2 hm) (preimage_mono hml) ha hb⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun m hm hml ha hb => ?_⟩
    exact hf.1.mem_set_image.1 (h2 _ ((h m).1 hm) (image_subset_iff.2 hml) ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩)

theorem isEnd_pre {l : Set X} {p : Y} : IsEnd N (f ⁻¹' l) p ↔ IsEnd M l (f p) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun a ha b hb hab hm => ?_⟩
    obtain ⟨a, rfl⟩ := hf.2 a
    obtain ⟨b, rfl⟩ := hf.2 b
    exact (h2 a ha b hb (fun e => hab (by rw [e])) (by rw [between_pre hf h]; exact hm)).imp
      (congrArg f) (congrArg f)
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun a ha b hb hab hm => ?_⟩
    rw [between_pre hf h] at hm
    exact (h2 _ ha _ hb (hf.1.ne hab) hm).imp (fun e => hf.1 e) (fun e => hf.1 e)

theorem isClosedLine_pre {l : Set X} : IsClosedLine N (f ⁻¹' l) ↔ IsClosedLine M l := by
  have hpre : Function.Injective (preimage f) := hf.2.preimage_injective
  refine and_congr (pre_mem hf h) ?_
  constructor
  · rintro (⟨p, hp, e⟩ | ⟨a, ha, b, hb, hab, e⟩)
    · refine Or.inl ⟨f p, hp, hpre (e.trans ?_)⟩
      ext q; exact ⟨fun hq => congrArg f hq, fun hq => hf.1 hq⟩
    · exact Or.inr ⟨f a, ha, f b, hb, hf.1.ne hab, hpre (e.trans (between_pre hf h l a b))⟩
  · rintro (⟨p, hp, e⟩ | ⟨a, ha, b, hb, hab, e⟩)
    · obtain ⟨p, rfl⟩ := hf.2 p
      refine Or.inl ⟨p, hp, ?_⟩
      rw [e]; ext q; exact ⟨fun hq => hf.1 hq, fun hq => congrArg f hq⟩
    · obtain ⟨a, rfl⟩ := hf.2 a
      obtain ⟨b, rfl⟩ := hf.2 b
      refine Or.inr ⟨a, ha, b, hb, fun e => hab (by rw [e]), ?_⟩
      rw [between_pre hf h, ← e]

/-- (L3) passes along a bijection that matches the lines. -/
theorem L3_push (h3 : L3 N) : L3 M := by
  intro l hl m hm p e hpl hpm hav
  obtain ⟨p, rfl⟩ := hf.2 p
  refine (pre_mem hf h).1 (h3 (f ⁻¹' l) ((pre_mem hf h).2 hl) (f ⁻¹' m) ((pre_mem hf h).2 hm) p ?_
    ((isEnd_pre hf h).2 hpl) ((isEnd_pre hf h).2 hpm) ?_)
  · rw [← preimage_inter, e]; ext q; exact ⟨fun hq => hf.1 hq, fun hq => congrArg f hq⟩
  · rintro n hn hs ⟨⟨q, hq, hql⟩, ⟨q', hq', hqm⟩⟩
    refine hav (f '' n) ((h n).1 hn) ?_ ⟨⟨f q, ⟨q, hq, rfl⟩, hql⟩, ⟨f q', ⟨q', hq', rfl⟩, hqm⟩⟩
    rintro _ ⟨s, hs', rfl⟩
    exact ⟨(hs hs').1, fun e => (hs hs').2 (hf.1 e)⟩

/-- (L4) passes along a bijection that matches the lines. -/
theorem L4_push (h4 : L4 N) : L4 M := by
  intro A r hA hr hcl
  refine (pre_mem hf h).1 (h4 (f ⁻¹' A) (fun a b => r (f a) (f b)) ?_ ?_ ?_)
  · obtain ⟨a, ha, b, hb, hab⟩ := hA
    obtain ⟨a, rfl⟩ := hf.2 a
    obtain ⟨b, rfl⟩ := hf.2 b
    exact ⟨a, ha, b, hb, fun e => hab (by rw [e])⟩
  · exact ⟨fun a ha => hr.1 _ ha, fun a ha b hb c hc => hr.2.1 _ ha _ hb _ hc,
      fun a ha b hb h1 h2 => hf.1 (hr.2.2.1 _ ha _ hb h1 h2), fun a ha b hb => hr.2.2.2 _ ha _ hb⟩
  · intro t ht
    have e : f ⁻¹' (f '' t) = t := preimage_image_eq _ hf.1
    have h1 : IsClosedLine N t ↔ IsClosedLine M (f '' t) := by
      rw [← isClosedLine_pre hf h, e]
    rw [h1, hcl _ (image_subset_iff.2 ht)]
    constructor
    · rintro ⟨a, ha, b, hb, hab, hrab, e'⟩
      obtain ⟨a, rfl⟩ := hf.2 a
      obtain ⟨b, rfl⟩ := hf.2 b
      exact ⟨a, ha, b, hb, fun e => hab (by rw [e]), hrab, by rw [← e, e']; rfl⟩
    · rintro ⟨a, ha, b, hb, hab, hrab, e'⟩
      refine ⟨_, ha, _, hb, hf.1.ne hab, hrab, ?_⟩
      have : t = f ⁻¹' ival r A (f a) (f b) := e'
      rw [this, image_preimage_eq _ hf.2]

end Transport

/-! ### The real circle with rational cuts -/

/-- The rational parameters. -/
def ratCuts : Set ℝ := range ((↑) : ℚ → ℝ)

theorem rat_cut (q : ℚ) : (q : ℝ) ∈ ratCuts := ⟨q, rfl⟩

/-- The rational circle in the real circle. -/
noncomputable def ratCirc (p : Circ ℚ) : Circ ℝ := cpt ((cpt_surj p).choose : ℝ)

theorem ratCirc_cpt (q : ℚ) : ratCirc (cpt q) = cpt (q : ℝ) := by
  obtain ⟨n, hn⟩ := cpt_eq.1 (cpt_surj (cpt q)).choose_spec
  refine cpt_eq.2 ⟨n, ?_⟩
  exact_mod_cast hn

theorem ratCirc_injective : Function.Injective ratCirc := by
  intro p p' h
  obtain ⟨q, rfl⟩ := cpt_surj p
  obtain ⟨q', rfl⟩ := cpt_surj p'
  rw [ratCirc_cpt, ratCirc_cpt] at h
  obtain ⟨n, hn⟩ := cpt_eq.1 h
  exact cpt_eq.2 ⟨n, by exact_mod_cast hn⟩

theorem ratCirc_pre (J : Set ℝ) : ratCirc ⁻¹' (cpt '' J) = cpt '' {q : ℚ | (q : ℝ) ∈ J} := by
  ext p
  constructor
  · rintro ⟨x, hx, e⟩
    obtain ⟨q, rfl⟩ := cpt_surj p
    rw [ratCirc_cpt] at e
    obtain ⟨n, hn⟩ := cpt_eq.1 e.symm
    refine ⟨q + n, ?_, cpt_add q n⟩
    change ((q + n : ℚ) : ℝ) ∈ J
    push_cast
    rwa [← hn]
  · rintro ⟨q, hq, rfl⟩; exact ⟨q, hq, (ratCirc_cpt q).symm⟩

theorem ratCirc_range {x : ℝ} (h : cpt x ∉ range ratCirc) (q : ℚ) : x ≠ q := by
  rintro rfl; exact h ⟨_, ratCirc_cpt q⟩

/-- The closed arcs with rational endpoints. -/
theorem frame_circle {F : Set (Circ ℝ)} : Frame (arcs ratCuts) ratCirc F ↔
    ∃ a b : ℚ, a < b ∧ b < a + 1 ∧ F = cpt '' Icc (a : ℝ) b := by
  constructor
  · rintro ⟨⟨_, ⟨c, rfl⟩, J, hJ, _, hJc, rfl⟩, p, q, hpq, ⟨x, hx, hp⟩, ⟨y, hy, hq⟩, e⟩
    have hrat : ∀ {x : ℝ} {p : Circ ℚ}, cpt x = ratCirc p → ∃ a : ℚ, x = a := by
      intro x p h
      obtain ⟨a, rfl⟩ := cpt_surj p
      rw [ratCirc_cpt] at h
      obtain ⟨n, hn⟩ := cpt_eq.1 h.symm
      exact ⟨a + n, by push_cast; exact hn⟩
    obtain ⟨a, rfl⟩ := hrat hp
    obtain ⟨b, rfl⟩ := hrat hq
    rw [← hp, ← hq] at e
    have hsm : ∀ {a b : ℚ}, (a : ℝ) ∈ J → (b : ℝ) ∈ J → b < a + 1 := fun ha hb => by
      have : (_ : ℝ) < _ + 1 := (hJ hb).2.trans (add_lt_add_left (hJ ha).1 1)
      exact_mod_cast this
    rcases lt_trichotomy a b with h | rfl | h
    · refine ⟨a, b, h, hsm hx hy, ?_⟩
      rw [← arc_between (rat_cut c) hJ hJc hx hy (by exact_mod_cast h)]; exact e.symm
    · exact (hpq (ratCirc_injective (hp.symm.trans hq))).elim
    · refine ⟨b, a, h, hsm hy hx, ?_⟩
      rw [← arc_between (rat_cut c) hJ hJc hy hx (by exact_mod_cast h), between_comm]; exact e.symm
  · rintro ⟨a, b, hab, hba, rfl⟩
    obtain ⟨c, h1, h2⟩ := exists_between (show b - 1 < a by linarith)
    have h1' : (b : ℝ) < c + 1 := by exact_mod_cast (show b < c + 1 by linarith)
    have h2' : (c : ℝ) < a := by exact_mod_cast h2
    have hab' : (a : ℝ) < b := by exact_mod_cast hab
    have hJ : Icc (a : ℝ) b ⊆ Ioo (c : ℝ) (c + 1) := fun x hx =>
      ⟨h2'.trans_le hx.1, hx.2.trans_lt h1'⟩
    have ha : (a : ℝ) ∈ Icc (a : ℝ) b := ⟨le_rfl, hab'.le⟩
    have hb : (b : ℝ) ∈ Icc (a : ℝ) b := ⟨hab'.le, le_rfl⟩
    refine ⟨⟨c, ⟨c, rfl⟩, _, hJ, Icc_nontriv hab', ordConnected_Icc, rfl⟩, cpt a, cpt b, ?_, ?_, ?_, ?_⟩
    · intro e
      exact hab.ne (cpt_inj e (by linarith) (by linarith))
    · rw [ratCirc_cpt]; exact ⟨_, ha, rfl⟩
    · rw [ratCirc_cpt]; exact ⟨_, hb, rfl⟩
    · rw [ratCirc_cpt, ratCirc_cpt]
      exact arc_between (rat_cut c) hJ ordConnected_Icc ha hb hab'

theorem continuous_cpt : Continuous (cpt : ℝ → Circ ℝ) := AddCircle.continuous_mk' 1

/-- A closed arc is determined by its rational points. -/
theorem frame_closure {F : Set (Circ ℝ)} (hF : Frame (arcs ratCuts) ratCirc F) :
    F = closure (ratCirc '' (ratCirc ⁻¹' F)) := by
  obtain ⟨a, b, hab, _, rfl⟩ := frame_circle.1 hF
  have hab' : (a : ℝ) < b := by exact_mod_cast hab
  apply Subset.antisymm
  · have h1 : Icc (a : ℝ) b ⊆ closure (Ioo (a : ℝ) b ∩ range ((↑) : ℚ → ℝ)) := by
      rw [← closure_Ioo hab'.ne]
      refine closure_minimal ?_ isClosed_closure
      exact Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo
    refine (image_mono h1).trans ((image_closure_subset_closure_image continuous_cpt).trans
      (closure_mono ?_))
    rintro _ ⟨_, ⟨hx, ⟨q, rfl⟩⟩, rfl⟩
    have e := ratCirc_cpt q
    exact ⟨cpt q, mem_preimage.2 (e ▸ ⟨_, Ioo_subset_Icc_self hx, rfl⟩), e⟩
  · refine closure_minimal (image_preimage_subset _ _) ?_
    exact (isCompact_Icc.image continuous_cpt).isClosed

/-- Every relation on an arc of the real circle is rooted. -/
theorem arcs_rooted {T : Set ℝ} {L : Set (Circ ℝ)} (hL : L ∈ arcs T) {x : Set (Set (Circ ℝ))}
    (hx : RelP (Ivl (arcs T) L) x) : ∃ p, {p} ∈ x := by
  by_contra hg
  push Not at hg
  have hΛ := isLineSystem_arcs T
  obtain ⟨I, hI⟩ := hx.nonempty
  have hIcl := hΛ.closedLine_of_mem_gap hL hx hg hI
  have hrel := hΛ.restr_rel hL hx hIcl hI
  obtain ⟨a, b, hab, ⟨c, hc, h1, h2⟩, rfl⟩ := arc_closed_iff.1 hIcl
  have hJ : Icc a b ⊆ Ioo c (c + 1) := fun x hx => ⟨h1.trans_le hx.1, hx.2.trans_lt h2⟩
  let P : Carriers (Circ ℝ) Unit := ⟨fun _ => Icc a b, fun _ => cpt, fun _ => (cpt_injOn c).mono hJ,
    fun _ _ h => (h rfl).elim⟩
  have hfull : P.IsPiece () (Icc a b) := ⟨Subset.rfl, Icc_nontriv hab, fun _ _ _ _ _ ht _ _ => ht⟩
  have hlines : ∀ m ⊆ cpt '' Icc a b, m ∈ arcs T ↔ m ∈ P.lines := by
    intro m hm
    constructor
    · intro h
      have hm2 := hΛ.two m h
      obtain ⟨N, hN, hNc, rfl⟩ := (arcs_sub hc hJ hm hm2).1 h
      exact ⟨(), N, ⟨hN, nontrivial_of_image _ _ hm2, fun u hu v hv t _ h1 h2 =>
        hNc.out hu hv ⟨h1, h2⟩⟩, rfl⟩
    · rintro ⟨_, N, hN, rfl⟩
      exact ⟨c, hc, N, hN.sub.trans hJ, hN.two, ⟨fun u hu v hv t ht =>
        hN.conv u hu v hv t ⟨(hN.sub hu).1.trans ht.1, ht.2.trans (hN.sub hv).2⟩ ht.1 ht.2⟩, rfl⟩
  have hb : ∀ p q, between (arcs T) (cpt '' Icc a b) p q = between P.lines (cpt '' Icc a b) p q := by
    intro p q
    ext s
    exact and_congr_right fun _ => ⟨fun h m hm hml => h m ((hlines m hml).2 hm) hml,
      fun h m hm hml => h m ((hlines m hml).1 hm) hml⟩
  have hivl : Ivl (arcs T) (cpt '' Icc a b) = Ivl P.lines (cpt '' Icc a b) := by
    funext I; simp only [Ivl, hb]
  rw [hivl] at hrel
  obtain ⟨p, hp⟩ := Carriers.gapFree (P := P) (fun _ => isClosed_Icc) ⟨(), _, hfull, rfl⟩ hrel
  exact hg p hp.1

/-- The real circle with rational cuts completes the rational circle. -/
theorem completes_circle : Completes (arcs (univ : Set ℚ)) (arcs ratCuts) ratCirc where
  inj := ratCirc_injective
  sys := isLineSystem_arcs _
  sys' := isLineSystem_arcs _
  dense := by
    rintro _ ⟨c, hc, J, hJ, _, hJc, rfl⟩ _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
    have key : ∀ a ∈ J, ∀ b ∈ J, a < b → ∃ s, ratCirc s ∈ between (arcs ratCuts) (cpt '' J) (cpt a)
        (cpt b) ∧ ratCirc s ≠ cpt a ∧ ratCirc s ≠ cpt b := by
      intro a ha b hb hab
      obtain ⟨q, h1, h2⟩ := exists_rat_btwn hab
      have hq := hJc.out ha hb ⟨h1.le, h2.le⟩
      refine ⟨cpt q, ?_⟩
      rw [ratCirc_cpt, arc_between hc hJ hJc ha hb hab]
      exact ⟨⟨q, ⟨h1.le, h2.le⟩, rfl⟩, fun e => h1.ne' (cpt_injOn c (hJ hq) (hJ ha) e),
        fun e => h2.ne (cpt_injOn c (hJ hq) (hJ hb) e)⟩
    rcases lt_trichotomy a b with h | rfl | h
    · exact key a ha b hb h
    · exact (hne rfl).elim
    · obtain ⟨p, h1, h2, h3⟩ := key b hb a ha h
      exact ⟨p, by rwa [between_comm], h3, h2⟩
  rooted := fun _ hL _ hx => arcs_rooted hL hx
  trace := by
    rintro _ ⟨_, ⟨c, rfl⟩, J, hJ, hJ2, hJc, rfl⟩
    rw [ratCirc_pre]
    obtain ⟨a, ha, b, hb, hab⟩ := hJ2.exists_lt
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn hab
    obtain ⟨q', h3, h4⟩ := exists_rat_btwn h2
    refine ⟨c, mem_univ _, _, ?_, ⟨q, hJc.out ha hb ⟨h1.le, h2.le⟩, q',
      hJc.out ha hb ⟨(h1.trans h3).le, h4.le⟩, fun e => h3.ne (by rw [e])⟩, ⟨?_⟩, rfl⟩
    · intro r hr
      have := hJ hr
      exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
    · intro u hu v hv w hw
      exact hJc.out hu hv ⟨by exact_mod_cast hw.1, by exact_mod_cast hw.2⟩
  lift := by
    rintro _ ⟨c, _, J, hJ, hJ2, hJc, rfl⟩
    refine ⟨cpt '' {t : ℝ | ∃ a ∈ J, ∃ b ∈ J, (a : ℝ) ≤ t ∧ t ≤ b}, ⟨c, ⟨c, rfl⟩, _, ?_, ?_, ⟨?_⟩, rfl⟩, ?_⟩
    · rintro t ⟨a, ha, b, hb, h1, h2⟩
      have h3 : (c : ℝ) < a := by exact_mod_cast (hJ ha).1
      have h4 : (b : ℝ) < c + 1 := by exact_mod_cast (hJ hb).2
      exact ⟨h3.trans_le h1, h2.trans_lt h4⟩
    · obtain ⟨a, ha, b, hb, hab⟩ := hJ2
      exact ⟨a, ⟨a, ha, a, ha, le_rfl, le_rfl⟩, b, ⟨b, hb, b, hb, le_rfl, le_rfl⟩,
        fun e => hab (by exact_mod_cast e)⟩
    · rintro s ⟨a, ha, _, _, h1, _⟩ t ⟨_, _, b, hb, _, h2⟩ u hu
      exact ⟨a, ha, b, hb, h1.trans hu.1, hu.2.trans h2⟩
    · rw [ratCirc_pre]
      congr 1
      ext q
      constructor
      · exact fun hq => ⟨q, hq, q, hq, le_rfl, le_rfl⟩
      · rintro ⟨a, ha, b, hb, h1, h2⟩
        exact hJc.out ha hb ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  seg_unique := fun F F' hF hF' e => by rw [frame_closure hF, frame_closure hF', e]
  common := by
    intro p hp F F' hF hF' hpF hpF'
    obtain ⟨a, b, hab, hba, rfl⟩ := frame_circle.1 hF
    obtain ⟨a', b', hab', hba', rfl⟩ := frame_circle.1 hF'
    obtain ⟨u, hu, rfl⟩ := hpF
    obtain ⟨u', hu', e⟩ := hpF'
    obtain ⟨n, rfl⟩ := cpt_eq.1 e.symm
    have hirr := ratCirc_range hp
    have k1 := lt_of_le_of_ne hu.1 (hirr a).symm
    have k2 := lt_of_le_of_ne hu.2 (hirr b)
    have k3 : ((a' - n : ℚ) : ℝ) < u := by
      refine lt_of_le_of_ne ?_ (hirr _).symm
      push_cast; linarith [hu'.1]
    have k4 : u < ((b' - n : ℚ) : ℝ) := by
      refine lt_of_le_of_ne ?_ (hirr _)
      push_cast; linarith [hu'.2]
    have g1 : ((max a (a' - n) : ℚ) : ℝ) < u := by rw [Rat.cast_max]; exact max_lt k1 k3
    have g2 : u < ((min b (b' - n) : ℚ) : ℝ) := by rw [Rat.cast_min]; exact lt_min k2 k4
    refine ⟨cpt '' Icc ((max a (a' - n) : ℚ) : ℝ) ((min b (b' - n) : ℚ) : ℝ), frame_circle.2
      ⟨_, _, by exact_mod_cast g1.trans g2, ?_, rfl⟩, ⟨u, ⟨g1.le, g2.le⟩, rfl⟩, ?_⟩
    · calc min b (b' - n) ≤ b := min_le_left _ _
        _ < a + 1 := hba
        _ ≤ max a (a' - n) + 1 := by gcongr; exact le_max_left _ _
    · rintro _ ⟨v, hv, rfl⟩
      rw [Rat.cast_max, Rat.cast_min] at hv
      have h1 := max_le_iff.1 hv.1
      have h2 := le_min_iff.1 hv.2
      push_cast at h1 h2
      exact ⟨⟨v, ⟨h1.1, h2.1⟩, rfl⟩, ⟨v + n, ⟨by linarith [h1.2], by linarith [h2.2]⟩, cpt_add _ _⟩⟩
  wide := by
    rintro _ ⟨_, ⟨c, rfl⟩, J, hJ, _, _, rfl⟩
    have hc1 : (c : ℝ) < c + 1 := lt_add_one _
    obtain ⟨d, hd, hd'⟩ := exists_between hc1
    obtain ⟨d', h1, h2⟩ := exists_between hd'
    refine ⟨cpt '' Ioo (c : ℝ) (c + 1), ⟨c, ⟨c, rfl⟩, _, Subset.rfl, ⟨d, ⟨hd, hd'⟩, d',
      ⟨hd.trans h1, h2⟩, h1.ne⟩, ordConnected_Ioo, rfl⟩, image_mono hJ, ?_⟩
    rintro _ ⟨u, hu, rfl⟩ _
    obtain ⟨a, h3, h4⟩ := exists_rat_btwn (hJ hu).1
    obtain ⟨b, h5, h6⟩ := exists_rat_btwn (hJ hu).2
    have ha : (a : ℝ) ∈ Ioo (c : ℝ) (c + 1) := ⟨h3, h4.trans (hJ hu).2⟩
    have hb : (b : ℝ) ∈ Ioo (c : ℝ) (c + 1) := ⟨(hJ hu).1.trans h5, h6⟩
    refine ⟨cpt a, cpt b, ?_, ?_, ?_, ?_⟩
    · intro e
      have := congrArg ratCirc e
      rw [ratCirc_cpt, ratCirc_cpt] at this
      exact (h4.trans h5).ne (cpt_injOn _ ha hb this)
    · rw [ratCirc_cpt]; exact ⟨_, ha, rfl⟩
    · rw [ratCirc_cpt]; exact ⟨_, hb, rfl⟩
    · rw [ratCirc_cpt, ratCirc_cpt, arc_between (rat_cut c) Subset.rfl ordConnected_Ioo ha hb (h4.trans h5)]
      exact ⟨u, ⟨h4.le, h5.le⟩, rfl⟩

/-! ### Both axioms fail for the real circle with rational cuts -/

/-- The circle with an irrational point removed is not one of the arcs. -/
theorem punctured_not_line {v : ℝ} (hv : ∀ q : ℚ, v ≠ q) : ({cpt v}ᶜ : Set (Circ ℝ)) ∉ arcs ratCuts := by
  rintro ⟨_, ⟨c, rfl⟩, J, hJ, _, _, e⟩
  refine cut_not_mem hJ (e ▸ fun h => ?_)
  obtain ⟨n, hn⟩ := cpt_eq.1 (h : cpt (c : ℝ) = cpt v)
  exact hv (c + n) (by push_cast; exact hn)

/-- A proper closed arc is a closed line for the rational cuts. -/
theorem closed_arc {a b : ℝ} (h1 : a < b) (h2 : b < a + 1) :
    IsClosedLine (arcs ratCuts) (cpt '' Icc a b) := by
  obtain ⟨c, h3, h4⟩ := exists_rat_btwn (show b - 1 < a by linarith)
  exact arc_closed_iff.2 ⟨a, b, h1, ⟨c, ⟨c, rfl⟩, h4, by linarith⟩, rfl⟩

theorem not_L4_circle : ¬ L4 (arcs ratCuts) := by
  intro h
  have hv : ∀ q : ℚ, √2 ≠ q := fun q e => irrational_sqrt_two ⟨q, e.symm⟩
  set v := √2
  have hcv : ({cpt v}ᶜ : Set (Circ ℝ)) = cpt '' Ioo v (v + 1) := by
    ext p
    constructor
    · intro hp
      obtain ⟨x, hx, rfl⟩ := exists_param v hp
      exact ⟨x, hx, rfl⟩
    · intro hp e
      exact cut_not_mem Subset.rfl ((show p = cpt v from e) ▸ hp)
  obtain ⟨r, h1, h2, -⟩ := arc_order (mem_univ v) (Subset.rfl (s := Ioo v (v + 1))) ordConnected_Ioo
  rw [← hcv] at h1
  have hival : ∀ a ∈ Ioo v (v + 1), ∀ b ∈ Ioo v (v + 1),
      ival r {cpt v}ᶜ (cpt a) (cpt b) = cpt '' Icc a b := by
    intro a ha b hb
    rw [hcv]
    ext p
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, h3, h4⟩
      exact ⟨x, ⟨(h2 a ha x hx).1 h3, (h2 x hx b hb).1 h4⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      have hx' : x ∈ Ioo v (v + 1) := ⟨ha.1.trans_le hx.1, hx.2.trans_lt hb.2⟩
      exact ⟨⟨x, hx', rfl⟩, (h2 a ha x hx').2 hx.1, (h2 x hx' b hb).2 hx.2⟩
  refine punctured_not_line hv (h _ r ?_ h1 fun t ht => ?_)
  · rw [hcv]
    exact Nontrivial.image_of_injOn ⟨v + 1 / 3, ⟨by linarith, by linarith⟩, v + 1 / 2,
      ⟨by linarith, by linarith⟩, by intro e; linarith⟩ (cpt_injOn v)
  · constructor
    · intro hcl
      obtain ⟨a, b, hab, ⟨c, _, h3, h4⟩, rfl⟩ := arc_closed_iff.1 hcl
      obtain ⟨N, hN, hNc, e⟩ := recut (N := Icc a b) ordConnected_Icc ⟨a, le_rfl, hab.le⟩
        (c := v) fun h => ht h rfl
      -- the closed arc is an interval in the chart cut at `v`
      have hu : IsClosedLine (arcs (univ : Set ℝ)) (cpt '' N) := e ▸
        arc_closed_iff.2 ⟨a, b, hab, ⟨c, mem_univ _, h3, h4⟩, rfl⟩
      have hN2 := nontrivial_of_image _ _ ((isLineSystem_arcs _).two _ hu.1)
      rcases hu.2 with ⟨p, _, e'⟩ | ⟨_, ⟨s, hs, rfl⟩, _, ⟨w, hw, rfl⟩, hne, e'⟩
      · exact (not_nontrivial_singleton (e' ▸ (isLineSystem_arcs _).two _ hu.1)).elim
      · have hsv : ∀ s ∈ N, cpt s ∈ ({cpt v}ᶜ : Set (Circ ℝ)) := fun s hs =>
          hcv ▸ ⟨s, hN hs, rfl⟩
        rcases lt_trichotomy s w with hsw | rfl | hsw
        · refine ⟨_, hsv s hs, _, hsv w hw, hne, (h2 s (hN hs) w (hN hw)).2 hsw.le, ?_⟩
          rw [hival s (hN hs) w (hN hw), ← e, e', arc_between (mem_univ v) hN hNc hs hw hsw]
        · exact (hne rfl).elim
        · refine ⟨_, hsv w hw, _, hsv s hs, hne.symm, (h2 w (hN hw) s (hN hs)).2 hsw.le, ?_⟩
          rw [hival w (hN hw) s (hN hs), ← e, e', between_comm,
            arc_between (mem_univ v) hN hNc hw hs hsw]
    · rintro ⟨p, hp, q, hq, hpq, hr, rfl⟩
      rw [hcv] at hp hq
      obtain ⟨a, ha, rfl⟩ := hp
      obtain ⟨b, hb, rfl⟩ := hq
      rw [hival a ha b hb]
      exact closed_arc (lt_of_le_of_ne ((h2 a ha b hb).1 hr) fun e => hpq (by rw [e]))
        (by linarith [ha.1, hb.2])

theorem not_L3_circle : ¬ L3 (arcs ratCuts) := by
  intro h
  have hv : ∀ q : ℚ, √2 ≠ q := fun q e => irrational_sqrt_two ⟨q, e.symm⟩
  set v := √2
  set w := v + 1 / 2 with hw
  obtain ⟨c, hc1, hc2⟩ := exists_rat_btwn (show v - 1 / 2 < v by linarith)
  obtain ⟨d, hd1, hd2⟩ := exists_rat_btwn (show v < v + 1 / 2 by linarith)
  have hJ : Ioc v w ⊆ Ioo (c : ℝ) (c + 1) := fun x hx => ⟨hc2.trans hx.1, by linarith [hx.2]⟩
  have hN : Ico w (v + 1) ⊆ Ioo (d : ℝ) (d + 1) := fun x hx => ⟨hd2.trans_le hx.1, by linarith [hx.2]⟩
  have hwJ : w ∈ Ioc v w := ⟨by linarith, le_rfl⟩
  have hwN : w ∈ Ico w (v + 1) := ⟨le_rfl, by linarith⟩
  have hl : cpt '' Ioc v w ∈ arcs ratCuts := ⟨c, ⟨c, rfl⟩, _, hJ,
    ⟨v + 1 / 4, ⟨by linarith, by linarith⟩, w, hwJ, by intro e; linarith⟩, ordConnected_Ioc, rfl⟩
  have hm : cpt '' Ico w (v + 1) ∈ arcs ratCuts := ⟨d, ⟨d, rfl⟩, _, hN,
    ⟨w, hwN, v + 3 / 4, ⟨by linarith, by linarith⟩, by intro e; linarith⟩, ordConnected_Ico, rfl⟩
  have hJv : Ioc v w ⊆ Ioo v (v + 1) := fun x hx => ⟨hx.1, by linarith [hx.2]⟩
  have hNv : Ico w (v + 1) ⊆ Ioo v (v + 1) := fun x hx => ⟨by linarith [hx.1], hx.2⟩
  have hU : cpt '' Ioc v w ∪ cpt '' Ico w (v + 1) = ({cpt v}ᶜ : Set (Circ ℝ)) := by
    ext p
    constructor
    · rintro (hp | hp) e
      · exact cut_not_mem hJv ((show p = cpt v from e) ▸ hp)
      · exact cut_not_mem hNv ((show p = cpt v from e) ▸ hp)
    · intro hp
      obtain ⟨x, hx, rfl⟩ := exists_param v hp
      rcases le_total x w with h1 | h1
      · exact Or.inl ⟨x, ⟨hx.1, h1⟩, rfl⟩
      · exact Or.inr ⟨x, ⟨h1, hx.2⟩, rfl⟩
  refine punctured_not_line hv (hU ▸ h _ hl _ hm (cpt w) ?_ ?_ ?_ ?_)
  · ext p
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, ⟨y, hy, e⟩⟩
      obtain rfl := cpt_injOn v (hNv hy) (hJv hx) e
      rw [le_antisymm hx.2 hy.1]; rfl
    · rintro rfl; exact ⟨⟨w, hwJ, rfl⟩, ⟨w, hwN, rfl⟩⟩
  · exact (arc_end_iff (rat_cut c) hJ ordConnected_Ioc hwJ).2 (Or.inl fun x hx => hx.2)
  · exact (arc_end_iff (rat_cut d) hN ordConnected_Ico hwN).2 (Or.inr fun x hx => hx.1)
  · rintro n hn hs ⟨⟨_, hxn, ⟨x, hx, rfl⟩⟩, ⟨_, hyn, ⟨y, hy, rfl⟩⟩⟩
    rw [hU] at hs
    obtain ⟨J', hJ', hJc', rfl⟩ := arc_in_chart hn (c := v) fun h => (hs h).1 rfl
    have h1 := mem_of_cpt (cpt_injOn v) hJ' (hJv hx) hxn
    have h2 := mem_of_cpt (cpt_injOn v) hJ' (hNv hy) hyn
    exact (hs ⟨w, hJc'.out h1 h2 ⟨hx.2, hy.1⟩, rfl⟩).2 rfl

/-- Proposition 4.5: the rational circle is a dense line system with (L3) and (L4).  Its
completion along lines is the real circle with the arcs convex in a chart cut at an old point, and
satisfies neither (L3) nor (L4). -/
theorem completion_circle :
    (IsLineSystem (arcs (univ : Set ℚ)) ∧ IsDense (arcs (univ : Set ℚ)) ∧ L3 (arcs (univ : Set ℚ)) ∧
      L4 (arcs (univ : Set ℚ))) ∧
    (∃ f : Comp (arcs (univ : Set ℚ)) → Circ ℝ, Function.Bijective f ∧
      (∀ q : ℚ, f (Sum.inl (cpt q)) = cpt (q : ℝ)) ∧
      ∀ A, A ∈ CLines (arcs (univ : Set ℚ)) ↔ f '' A ∈ arcs ratCuts) ∧
    ¬ L3 (CLines (arcs (univ : Set ℚ))) ∧ ¬ L4 (CLines (arcs (univ : Set ℚ))) := by
  have h := completes_circle
  have hbij : Function.Bijective h.toSpace := by
    refine ⟨h.toSpace_injective, range_eq_univ.1 (eq_univ_of_forall fun p => ?_)⟩
    rw [h.range_toSpace]
    by_cases hp : p = cpt ((0 : ℚ) : ℝ)
    · exact Or.inl ⟨cpt 0, by rw [hp, ratCirc_cpt]⟩
    · obtain ⟨x, hx, rfl⟩ := exists_param _ hp
      refine Or.inr ⟨cpt '' Ioo (((0 : ℚ) : ℝ)) ((0 : ℚ) + 1), ⟨_, ⟨0, rfl⟩, _, Subset.rfl,
        ⟨1 / 3, ?_, 1 / 2, ?_, by norm_num⟩, ordConnected_Ioo, rfl⟩, ⟨x, hx, rfl⟩⟩ <;> norm_num
  refine ⟨⟨isLineSystem_arcs _, isDense_arcs _, arcs_L3, arcs_L4⟩, ⟨h.toSpace, hbij, fun q => ?_,
    h.image_mem_iff⟩, fun h3 => not_L3_circle (L3_push hbij h.image_mem_iff h3),
    fun h4 => not_L4_circle (L4_push hbij h.image_mem_iff h4)⟩
  rw [h.toSpace_inl, ratCirc_cpt]

/-- The real circle with every arc satisfies (L3) and (L4). -/
theorem real_circle : IsLineSystem (arcs (univ : Set ℝ)) ∧ L3 (arcs (univ : Set ℝ)) ∧
    L4 (arcs (univ : Set ℝ)) := ⟨isLineSystem_arcs _, arcs_L3, arcs_L4⟩

end LinearStructures
