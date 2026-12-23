import LinearStructures.WallHoles

/-!
# Which lines reach a point, and why descent can fail (Sections 9.2 and 9.3)

Proposition 9.5 and the example of the horizontal chord of a deleted disc.
-/

namespace LinearStructures.Walls

open Set Topology

section Reach

variable {ι : Type*} [Fintype ι] {S : Set (ι → ℝ)}

/-- The rational points of an open set. -/
def ratIn (O : Set (ι → ℝ)) : Set (ι → ℝ) := {z | z ∈ O ∧ ∃ q, z = rat q}

/-- Near a point of the closure, the rational points of an open set reach the open side of
every wall whose closed side accumulates there. -/
theorem strict_near {O : Set (ι → ℝ)} (hO : IsOpen O) {a : ι → ℚ} (ha : a ≠ 0) {s : ℚ}
    {u : ι → ℝ} (h : u ∈ closure (Subtype.val '' (hcut (ratIn O) a s).opp)) {V : Set (ι → ℝ)}
    (hV : V ∈ 𝓝 u) : ∃ p : ratIn O, p.1 ∈ V ∧ (s : ℝ) < lin a p.1 := by
  obtain ⟨V', hV'V, hV', huV'⟩ := mem_nhds_iff.1 hV
  obtain ⟨_, h1, p, hp, rfl⟩ := mem_closure_iff_nhds.1 h V' (hV'.mem_nhds huV')
  have hp : (s : ℝ) ≤ lin a p.1 := hp
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (hO.inter hV') p.1 ⟨p.2.1, h1⟩
  have hpos := lin_self_pos ha
  -- move a little in the direction of the normal
  let δ : ℝ := ε / (2 * (‖rat a‖ + 1))
  have hδ : 0 < δ := by positivity
  have hmove : p.1 + δ • rat a ∈ O ∩ V' := by
    refine hb (mem_ball_iff_norm.2 ?_)
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ.le]
    calc δ * ‖rat a‖ ≤ δ * (‖rat a‖ + 1) := by gcongr; linarith
      _ = ε / 2 := by simp only [δ]; field_simp
      _ < ε := by linarith
  have hlin : (s : ℝ) < lin a (p.1 + δ • rat a) := by
    rw [lin_add, lin_smul]; nlinarith [mul_pos hδ hpos]
  obtain ⟨w, ⟨h2, h3⟩, _⟩ := exists_rat_aff (p.1 + δ • rat a)
    (Filter.inter_mem ((hO.inter hV').mem_nhds hmove)
      (show {z | (s : ℝ) < lin a z} ∈ _ from
        (isOpen_lt continuous_const (continuous_lin a)).mem_nhds hlin))
  exact ⟨⟨_, h2.1, w, rfl⟩, hV'V h2.2, h3⟩

/-- Proposition 9.5, first statement: the roomy members of `F u` are the boxes containing all
points of `S` near `u`. -/
theorem roomy_iff {O : Set (ι → ℝ)} (hO : IsOpen O) {u : ι → ℝ} (hu : u ∈ closure (ratIn O))
    {K : Set (ratIn O)} : Roomy (affSpace (ratIn O)) (F (ratIn O) u) K ↔
      K ∈ (affSpace (ratIn O)).Box ∧ ∃ V ∈ 𝓝 u, ∀ p : ratIn O, p.1 ∈ V → p ∈ K := by
  constructor
  · rintro ⟨hK, hr⟩
    obtain ⟨_, _, L, hL, rfl⟩ := hK.1
    refine ⟨hK.1, ?_⟩
    have : ∀ M : List (Cut (ratIn O)), (∀ c ∈ M, c ∈ L) →
        ∃ V ∈ 𝓝 u, ∀ p : ratIn O, p.1 ∈ V → p ∈ inter M := by
      intro M
      induction M with
      | nil => exact fun _ => ⟨univ, Filter.univ_mem, by simp⟩
      | cons c M ih =>
        intro hM
        obtain ⟨V, hV, h1⟩ := ih fun c hc => hM c (by simp [hc])
        have hcL := hM c (by simp)
        have hs : inter L ⊆ c.side := fun p hp => hp c hcL
        have hn : u ∉ closure (Subtype.val '' c.opp) := fun h => by
          refine hr c (hL c hcL) ⟨⟨_, hK, hs⟩, ?_⟩ hs
          exact (F_onWall (c := c.flip) ((affSpace _).flip c (hL c hcL))).2 h
        refine ⟨V ∩ (closure (Subtype.val '' c.opp))ᶜ,
          Filter.inter_mem hV (isClosed_closure.isOpen_compl.mem_nhds hn), fun p hp => ?_⟩
        rw [inter_cons]
        exact ⟨(c.cover p).resolve_right fun h => hp.2 (subset_closure ⟨p, h, rfl⟩), h1 p hp.1⟩
    exact this L fun _ h => h
  · rintro ⟨hK, V, hV, h⟩
    refine ⟨⟨hK, closure_near (K := univ) (by simpa using hu) hV fun p _ hp => h p hp⟩, ?_⟩
    rintro c ⟨a, ha, s, rfl⟩ ⟨-, hw⟩ hs
    have := (F_onWall (c := (hcut (ratIn O) a s).flip)
      ((affSpace _).flip _ (hcut_mem ha s))).1 hw
    obtain ⟨p, h1, h2⟩ := strict_near hO ha this hV
    have h3 : lin a p.1 ≤ s := hs (h p h1)
    linarith

/-- Proposition 9.5, second statement: a set of old points meets every roomy member exactly when
its closure contains `u`. -/
theorem reaches_iff {O : Set (ι → ℝ)} (hO : IsOpen O) {u : ι → ℝ} (hu : u ∈ closure (ratIn O))
    {A : Set (ratIn O)} : (∀ K, Roomy (affSpace (ratIn O)) (F (ratIn O) u) K → (A ∩ K).Nonempty) ↔
      u ∈ closure (Subtype.val '' A) := by
  classical
  constructor
  · intro h
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨l, r, hl⟩ := exists_rect_near u hε
    have hnh := rect_nhds (l := l) (r := r) fun i => ⟨(hl i).2.1, (hl i).2.2.1⟩
    have hin : ∀ p : ratIn O, p.1 ∈ {z : ι → ℝ | ∀ i, (l i : ℝ) < z i ∧ z i < r i} →
        p ∈ inter (rect (ratIn O) l r) :=
      fun p hp => inter_rect.2 fun i => ⟨(hp i).1.le, (hp i).2.le⟩
    have hne : (inter (rect (ratIn O) l r)).Nonempty := by
      obtain ⟨z, h1, h2⟩ := mem_closure_iff_nhds.1 hu _ hnh
      exact ⟨⟨z, h2⟩, hin _ h1⟩
    obtain ⟨p, hp, hpK⟩ := h _ ((roomy_iff hO hu).2 ⟨rect_box hne, _, hnh, hin⟩)
    refine ⟨_, ⟨p, hp, rfl⟩, ?_⟩
    rw [dist_comm, dist_eq_norm]
    refine (pi_norm_lt_iff hε).2 fun i => ?_
    have h1 := inter_rect.1 hpK i
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [(hl i).1, (hl i).2.2.2, h1.1, h1.2]
  · intro h K hK
    obtain ⟨_, V, hV, h1⟩ := (roomy_iff hO hu).1 hK
    obtain ⟨_, h2, p, hp, rfl⟩ := mem_closure_iff_nhds.1 h V hV
    exact ⟨p, hp, h1 p h2⟩

end Reach

/-! ### Descent fails on the chord of a deleted disc -/

section Descent

/-- The rational points of the horizontal axis outside the disc of squared radius `3`. -/
def chord : Set ℝ := {t | 3 < t ^ 2 ∧ ∃ q : ℚ, t = q}

/-- The division of the chord at the level `s`. -/
def chCut (s : ℚ) : Cut chord := ⟨{p | p.1 ≤ s}, {p | (s : ℝ) ≤ p.1}, fun p => le_total p.1 s⟩

/-- The induced walls on the chord. -/
def chSpace : Space chord where
  W := {c | ∃ s, c = chCut s ∨ c = (chCut s).flip}
  flip := by
    rintro c ⟨s, rfl | rfl⟩
    · exact ⟨s, .inr rfl⟩
    · exact ⟨s, .inl rfl⟩
  Bdd := fun K => Bornology.IsBounded (Subtype.val '' K)
  mono := fun _ _ h hb => hb.subset (image_mono h)

/-- The thin members at the rim point `√3`. -/
def chFam : Set (Set chord) := {K | K ∈ chSpace.Box ∧ √3 ∈ closure (Subtype.val '' K)}

theorem sqrt3_lt {t : ℝ} (ht : 0 ≤ t) (h : 3 < t ^ 2) : √3 < t := (Real.sqrt_lt' (by nlinarith [sq_nonneg t, lt_of_le_of_ne ht (by rintro rfl; norm_num at h)])).2 h

theorem chord_cases (p : chord) : √3 < p.1 ∨ p.1 < -√3 := by
  rcases le_total 0 p.1 with h | h
  · exact Or.inl (sqrt3_lt h p.2.1)
  · right
    have := sqrt3_lt (t := -p.1) (by linarith) (by have := p.2.1; nlinarith)
    linarith

theorem mk_chord (q : ℚ) (h : √3 < |(q : ℝ)|) : (q : ℝ) ∈ chord := by
  refine ⟨?_, q, rfl⟩
  have h0 := Real.sqrt_nonneg 3
  have h1 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  rw [← sq_abs]; nlinarith

/-- Rational points of the chord just to the left of `-√3`. -/
theorem exists_left {a : ℝ} (ha : a < -√3) : ∃ p : chord, a < p.1 ∧ p.1 < -√3 := by
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn ha
  have h0 := Real.sqrt_nonneg 3
  exact ⟨⟨q, mk_chord q (by rw [abs_of_neg (by linarith)]; linarith)⟩, h1, h2⟩

theorem exists_right {a : ℝ} (ha : √3 < a) : ∃ p : chord, √3 < p.1 ∧ p.1 < a := by
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn ha
  have h0 := Real.sqrt_nonneg 3
  exact ⟨⟨q, mk_chord q (by rw [abs_of_pos (by linarith)]; linarith)⟩, h1, h2⟩

/-- A member of the family has points just to the right of `√3`. -/
theorem near_right {K : Set chord} (hK : √3 ∈ closure (Subtype.val '' K)) {a : ℝ} (ha : √3 < a) :
    ∃ p ∈ K, √3 < p.1 ∧ p.1 < a := by
  have h0 : (0 : ℝ) < √3 := by positivity
  obtain ⟨_, ⟨h1, h2⟩, p, hp, rfl⟩ := mem_closure_iff_nhds.1 hK (Ioo 0 a) (Ioo_mem_nhds h0 ha)
  exact ⟨p, hp, (chord_cases p).resolve_right (by linarith), h2⟩

/-- Every guard of the chord whose inner side holds a member leaves a tail of the left
component in its outer side. -/
theorem guard_left {D C : Cut chord} (h : Prec chSpace.W D C) {K : Set chord}
    (hK : √3 ∈ closure (Subtype.val '' K)) (hKD : K ⊆ D.side) :
    ∃ a < -√3, ∀ p : chord, a < p.1 → p.1 < -√3 → p ∈ C.side := by
  have h0 : (0 : ℝ) < √3 := by positivity
  obtain ⟨⟨d, hd⟩, ⟨s, hs⟩, hne, hgap⟩ := h
  have big : ∀ r : ℝ, ∃ p : chord, r < p.1 := fun r => by
    obtain ⟨q, h1⟩ := exists_rat_gt (max r √3)
    exact ⟨⟨q, mk_chord q (by
      rw [abs_of_pos (by linarith [le_max_right r √3])]; exact (le_max_right _ _).trans_lt h1)⟩,
      (le_max_left _ _).trans_lt h1⟩
  have small : ∀ r : ℝ, ∃ p : chord, p.1 < r := fun r => by
    obtain ⟨p, hp⟩ := exists_left (a := min (r - 1) (-√3 - 1))
      ((min_le_right _ _).trans_lt (by linarith))
    obtain ⟨q, h1⟩ := exists_rat_lt (min r (-√3))
    exact ⟨⟨q, mk_chord q (by
      have := h1.trans_le (min_le_right _ _)
      rw [abs_of_neg (by linarith)]; linarith)⟩, h1.trans_le (min_le_left _ _)⟩
  rcases hs with rfl | rfl
  · -- the outer side is a left ray
    rcases hd with rfl | rfl
    · refine ⟨-√3 - 1, by linarith, fun p _ hp => ?_⟩
      obtain ⟨q, hq, h1, _⟩ := near_right hK (a := √3 + 1) (by linarith)
      have h2 : q.1 ≤ d := hKD hq
      have h3 : ¬ (s : ℝ) ≤ q.1 := hgap q h2
      change p.1 ≤ s
      linarith
    · obtain ⟨p, hp⟩ := big (max d s)
      exact (hgap p (show (d : ℝ) ≤ p.1 from ((le_max_left _ _).trans hp.le))
        (show (s : ℝ) ≤ p.1 from (le_max_right _ _).trans hp.le)).elim
  · -- the outer side is a right ray
    rcases hd with rfl | rfl
    · obtain ⟨p, hp⟩ := small (min d s)
      exact (hgap p (show p.1 ≤ d from hp.le.trans (min_le_left _ _))
        (show p.1 ≤ s from hp.le.trans (min_le_right _ _))).elim
    · by_cases hsl : (s : ℝ) < -√3
      · exact ⟨s, hsl, fun p h1 _ => h1.le⟩
      exfalso
      -- both cuts are the division at the hole
      have hdr : ∀ p : chord, √3 < p.1 → (d : ℝ) ≤ p.1 := fun p hp => by
        obtain ⟨q, hq, _, h2⟩ := near_right hK hp
        exact (show (d : ℝ) ≤ q.1 from hKD hq).trans h2.le
      have hsr : ∀ p : chord, √3 < p.1 → (s : ℝ) < p.1 := fun p hp => not_le.1 (hgap p (hdr p hp))
      have hsl' : ∀ p : chord, p.1 < -√3 → p.1 < s := fun p hp => hp.trans_le (not_lt.1 hsl)
      have hdl : ∀ p : chord, p.1 < -√3 → p.1 < d := fun p hp => by
        by_contra hc
        exact hgap p (not_lt.1 hc) (hsl' p hp).le
      have hgapd : ∀ p : chord, √3 < p.1 → (d : ℝ) < p.1 := fun p hp => by
        obtain ⟨q, h1, h2⟩ := exists_right hp
        exact (hdr q h1).trans_lt h2
      refine hne (Cut.ext' ?_ ?_) <;> ext p <;> rcases chord_cases p with hp | hp
      · exact ⟨fun _ => (hsr p hp).le, fun _ => hdr p hp⟩
      · exact ⟨fun h => absurd h (hdl p hp).not_ge, fun h => absurd h (hsl' p hp).not_ge⟩
      · exact ⟨fun h => absurd h (hgapd p hp).not_ge, fun h => absurd h (hsr p hp).not_ge⟩
      · exact ⟨fun _ => (hsl' p hp).le, fun _ => (hdl p hp).le⟩

/-- Section 9.3: on the chord the thin members at `√3` fail Refinement, with any finite number
of guards. -/
theorem descent_fails : ∃ K ∈ chFam, ∃ c ∈ chSpace.W, (K ∩ c.side).Nonempty ∧
    K ∩ c.side ∉ chFam ∧ ¬ chSpace.Rejects chFam K (K ∩ c.side) := by
  have h0 : (0 : ℝ) < √3 := by positivity
  have h2 : √3 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  let K : Set chord := inter [chCut 2, (chCut (-2)).flip]
  have hKm : ∀ p : chord, p ∈ K ↔ -2 ≤ p.1 ∧ p.1 ≤ 2 := by
    intro p
    simp only [K, inter_cons, inter_nil, inter_univ, mem_inter_iff]
    change p.1 ≤ ((2 : ℚ) : ℝ) ∧ ((-2 : ℚ) : ℝ) ≤ p.1 ↔ _
    push_cast; tauto
  have hKb : K ∈ chSpace.Box := by
    refine ⟨?_, ?_, _, ?_, rfl⟩
    · obtain ⟨p, h3, h4⟩ := exists_right h2
      exact ⟨p, (hKm p).2 ⟨by linarith, h4.le⟩⟩
    · refine (Metric.isBounded_Icc (-2 : ℝ) 2).subset ?_
      rintro _ ⟨p, hp, rfl⟩
      exact (hKm p).1 hp
    · intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact ⟨2, .inl rfl⟩
      · exact ⟨-2, .inr rfl⟩
  have hK : K ∈ chFam := by
    refine ⟨hKb, Metric.mem_closure_iff.2 fun ε hε => ?_⟩
    obtain ⟨p, h3, h4⟩ := exists_right (a := min 2 (√3 + ε)) (lt_min h2 (by linarith))
    refine ⟨_, ⟨p, (hKm p).2 ⟨by linarith, (h4.trans_le (min_le_left _ _)).le⟩, rfl⟩, ?_⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [h4.trans_le (min_le_right _ _)]
  have hside : ∀ p : chord, p ∈ (chCut 0).side ↔ p.1 ≤ 0 := fun p => by
    change p.1 ≤ ((0 : ℚ) : ℝ) ↔ _; simp
  refine ⟨K, hK, chCut 0, ⟨0, .inl rfl⟩, ?_, ?_, ?_⟩
  · obtain ⟨p, h3, h4⟩ := exists_left (a := -2) (by linarith)
    exact ⟨p, (hKm p).2 ⟨h3.le, by linarith⟩, (hside p).2 (by linarith)⟩
  · rintro ⟨_, h⟩
    obtain ⟨p, hp, h3, _⟩ := near_right h (a := √3 + 1) (by linarith)
    linarith [(hside p).1 hp.2]
  · rintro ⟨G, _, hG, h3, h4⟩
    have : ∀ M : List (Cut chord × Cut chord), (∀ g ∈ M, g ∈ G) →
        ∃ a < -√3, ∀ p : chord, a < p.1 → p.1 < -√3 → p ∈ inter (M.map Prod.snd) := by
      intro M
      induction M with
      | nil => exact fun _ => ⟨-√3 - 1, by linarith, by simp⟩
      | cons g M ih =>
        intro hM
        obtain ⟨a, ha, h5⟩ := ih fun g hg => hM g (by simp [hg])
        have hg := hM g (by simp)
        obtain ⟨b, hb, h6⟩ := guard_left (hG g hg) h3.2 fun p hp =>
          hp.2 _ (List.mem_map_of_mem hg)
        refine ⟨max a b, max_lt ha hb, fun p hp hp' => ?_⟩
        rw [List.map_cons, inter_cons]
        exact ⟨h6 p ((le_max_right _ _).trans_lt hp) hp', h5 p ((le_max_left _ _).trans_lt hp) hp'⟩
    obtain ⟨a, ha, h5⟩ := this G fun _ h => h
    obtain ⟨p, h6, h7⟩ := exists_left (a := max a (-2)) (max_lt ha (by linarith))
    have : p ∈ K ∩ (chCut 0).side ∩ inter (G.map Prod.snd) :=
      ⟨⟨(hKm p).2 ⟨((le_max_right _ _).trans_lt h6).le, by linarith⟩, (hside p).2 (by linarith)⟩,
        h5 p ((le_max_left _ _).trans_lt h6) h7⟩
    rw [h4] at this
    exact this

end Descent

end LinearStructures.Walls
