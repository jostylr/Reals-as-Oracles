import LinearStructures.Splicing
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# Arcs of a circle (Proposition 4.5 of `linear-structures.tex`, first half)

The circle `K/ℤ` over an ordered field, with the nontrivial arcs that are convex in the chart cut
at some point of a set `T`.  With every point allowed as a cut the arcs form a line system with
(L3) and (L4).  For `K = ℚ` this is the rational circle, and for `K = ℝ` the real one.
-/

namespace LinearStructures

open Set

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]

/-- The circle `K/ℤ`. -/
abbrev Circ (K : Type*) [Field K] [LinearOrder K] : Type _ := AddCircle (1 : K)

/-- The point of the circle with a given parameter. -/
def cpt (x : K) : Circ K := (x : AddCircle (1 : K))

/-- The arcs convex in a chart cut at a point of `T`. -/
def arcs (T : Set K) : Set (Set (Circ K)) :=
  {l | ∃ c ∈ T, ∃ J ⊆ Ioo c (c + 1), J.Nontrivial ∧ J.OrdConnected ∧ l = cpt '' J}

omit [IsStrictOrderedRing K] [FloorRing K] in
theorem cpt_eq {x y : K} : cpt x = cpt y ↔ ∃ n : ℤ, y = x + n := by
  rw [cpt, cpt, eq_comm, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩; exact ⟨n, by rw [zsmul_one] at hn; rw [hn]; ring⟩
  · rintro ⟨n, hn⟩; exact ⟨n, by rw [zsmul_one, hn]; ring⟩

omit [IsStrictOrderedRing K] [FloorRing K] in
theorem cpt_surj (p : Circ K) : ∃ x : K, cpt x = p := QuotientAddGroup.mk_surjective p

omit [IsStrictOrderedRing K] [FloorRing K] in
theorem cpt_add (x : K) (n : ℤ) : cpt (x + n) = cpt x := (cpt_eq.2 ⟨n, rfl⟩).symm

/-- Parameters closer than one full turn give different points. -/
theorem cpt_inj {x y : K} (h : cpt x = cpt y) (h1 : x < y + 1) (h2 : y < x + 1) : x = y := by
  obtain ⟨n, rfl⟩ := cpt_eq.1 h
  have h3 : (n : K) < 1 := by linarith
  have h4 : (-1 : K) < n := by linarith
  have h3' : n < 1 := by exact_mod_cast h3
  have h4' : -1 < n := by exact_mod_cast h4
  obtain rfl : n = 0 := by omega
  simp

theorem cpt_injOn (c : K) : InjOn cpt (Ioo c (c + 1)) := fun x hx y hy h =>
  cpt_inj h (by linarith [hx.2, hy.1]) (by linarith [hx.1, hy.2])

/-- Every point other than the cut has a parameter in the chart. -/
theorem exists_param (c : K) {p : Circ K} (h : p ≠ cpt c) : ∃ x ∈ Ioo c (c + 1), cpt x = p := by
  obtain ⟨y, rfl⟩ := cpt_surj p
  have e : y = (y + (-⌊y - c⌋ : ℤ)) + ⌊y - c⌋ := by push_cast; ring
  have h1 := Int.floor_le (y - c)
  have h2 := Int.lt_floor_add_one (y - c)
  refine ⟨y + (-⌊y - c⌋ : ℤ), ⟨lt_of_le_of_ne ?_ fun h3 => h ?_, ?_⟩, cpt_add _ _⟩
  · push_cast; linarith
  · rw [h3, cpt_add]
  · push_cast; linarith

theorem cut_not_mem {c : K} {J : Set K} (hJ : J ⊆ Ioo c (c + 1)) : cpt c ∉ cpt '' J := by
  rintro ⟨x, hx, e⟩
  have := hJ hx
  have := cpt_inj e (by linarith [this.2]) (by linarith [this.1])
  subst this
  exact lt_irrefl _ (hJ hx).1

/-- An arc missing a point can be drawn in the chart cut at that point. -/
theorem recut {N : Set K} (hN : N.OrdConnected) (hne : N.Nonempty) {c : K} (hc : cpt c ∉ cpt '' N) :
    ∃ N' ⊆ Ioo c (c + 1), N'.OrdConnected ∧ cpt '' N' = cpt '' N := by
  obtain ⟨x₀, h₀⟩ := hne
  set n := ⌊x₀ - c⌋ with hn
  have h1 : c + n ≤ x₀ := by have := Int.floor_le (x₀ - c); linarith
  have h2 : x₀ < c + n + 1 := by have := Int.lt_floor_add_one (x₀ - c); linarith
  have hlow : ∀ x ∈ N, c + n < x := by
    intro x hx
    by_contra hlt
    exact hc ⟨c + n, hN.out hx h₀ ⟨not_lt.1 hlt, h1⟩, cpt_add _ _⟩
  have hupp : ∀ x ∈ N, x < c + n + 1 := by
    intro x hx
    by_contra hlt
    refine hc ⟨c + n + 1, hN.out h₀ hx ⟨h2.le, not_lt.1 hlt⟩, ?_⟩
    have := cpt_add c (n + 1)
    push_cast at this
    rwa [← add_assoc] at this
  refine ⟨{x | x + n ∈ N}, ?_, ⟨?_⟩, ?_⟩
  · intro x hx
    exact ⟨by linarith [hlow _ hx], by linarith [hupp _ hx]⟩
  · intro x hx y hy z hz
    exact hN.out hx hy ⟨by linarith [hz.1], by linarith [hz.2]⟩
  · ext p
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨x + n, hx, cpt_add _ _⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x + (-n : ℤ), ?_, cpt_add _ _⟩
      change x + ((-n : ℤ) : K) + n ∈ N
      push_cast
      rwa [neg_add_cancel_right]

omit [IsStrictOrderedRing K] [FloorRing K] in
theorem mem_of_cpt {J N : Set K} (hJ : InjOn cpt J) (hN : N ⊆ J) {x : K} (hx : x ∈ J)
    (h : cpt x ∈ cpt '' N) : x ∈ N := by
  obtain ⟨y, hy, e⟩ := h
  rwa [← hJ (hN hy) hx e]

theorem arc_in_chart {T : Set K} {l : Set (Circ K)} (hl : l ∈ arcs T) {c : K} (hc : cpt c ∉ l) :
    ∃ J ⊆ Ioo c (c + 1), J.OrdConnected ∧ l = cpt '' J := by
  obtain ⟨_, _, N, _, hN2, hNc, rfl⟩ := hl
  obtain ⟨J, hJ, hJc, e⟩ := recut hNc hN2.nonempty hc
  exact ⟨J, hJ, hJc, e.symm⟩

/-- The arcs inside an arc are its convex parts. -/
theorem arcs_sub {T : Set K} {c : K} (hc : c ∈ T) {J : Set K} (hJ : J ⊆ Ioo c (c + 1))
    {m : Set (Circ K)} (hm : m ⊆ cpt '' J) (hm2 : m.Nontrivial) :
    m ∈ arcs T ↔ ∃ N ⊆ J, N.OrdConnected ∧ m = cpt '' N := by
  constructor
  · rintro ⟨c', _, N, hN, hN2, hNc, rfl⟩
    obtain ⟨N', h1, h2, h3⟩ := recut hNc hN2.nonempty fun h => cut_not_mem hJ (hm h)
    refine ⟨N', fun x hx => ?_, h2, h3.symm⟩
    exact mem_of_cpt (cpt_injOn c) hJ (h1 hx) (hm (h3 ▸ ⟨x, hx, rfl⟩))
  · rintro ⟨N, hN, hNc, rfl⟩
    exact ⟨c, hc, N, hN.trans hJ, nontrivial_of_image _ _ hm2, hNc, rfl⟩

/-- The order of a chart is an order of the arc. -/
theorem arc_order {T : Set K} {c : K} (hc : c ∈ T) {J : Set K} (hJ : J ⊆ Ioo c (c + 1))
    (hJc : J.OrdConnected) : ∃ r : Circ K → Circ K → Prop, LinOn r (cpt '' J) ∧
      (∀ a ∈ J, ∀ b ∈ J, r (cpt a) (cpt b) ↔ a ≤ b) ∧
      ∀ m, m ⊆ cpt '' J → m.Nontrivial → (m ∈ arcs T ↔ ConvIn r (cpt '' J) m) := by
  have hinj := (cpt_injOn c).mono hJ
  have hr : ∀ a ∈ J, ∀ b ∈ J, (∃ x ∈ J, ∃ y ∈ J, cpt a = cpt x ∧ cpt b = cpt y ∧ x ≤ y) ↔ a ≤ b := by
    intro a ha b hb
    constructor
    · rintro ⟨x, hx, y, hy, e, e', h⟩
      rwa [hinj ha hx e, hinj hb hy e']
    · exact fun h => ⟨a, ha, b, hb, rfl, rfl, h⟩
  refine ⟨fun p q => ∃ x ∈ J, ∃ y ∈ J, p = cpt x ∧ q = cpt y ∧ x ≤ y, ⟨?_, ?_, ?_, ?_⟩, hr, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩; exact (hr a ha a ha).2 le_rfl
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨d, hd, rfl⟩ h1 h2
    exact (hr a ha d hd).2 (((hr a ha b hb).1 h1).trans ((hr b hb d hd).1 h2))
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ h1 h2
    rw [le_antisymm ((hr a ha b hb).1 h1) ((hr b hb a ha).1 h2)]
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact (le_total a b).imp (hr a ha b hb).2 (hr b hb a ha).2
  · intro m hm hm2
    rw [arcs_sub hc hJ hm hm2]
    constructor
    · rintro ⟨N, hN, hNc, rfl⟩ _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨d, hd, rfl⟩ h1 h2
      exact ⟨d, hNc.out ha hb ⟨(hr a (hN ha) d hd).1 h1, (hr d hd b (hN hb)).1 h2⟩, rfl⟩
    · intro h
      refine ⟨{x ∈ J | cpt x ∈ m}, sep_subset _ _, ⟨?_⟩, ?_⟩
      · intro a ha b hb d hd
        have hdJ := hJc.out ha.1 hb.1 hd
        exact ⟨hdJ, h _ ha.2 _ hb.2 _ ⟨d, hdJ, rfl⟩ ((hr a ha.1 d hdJ).2 hd.1)
          ((hr d hdJ b hb.1).2 hd.2)⟩
      · ext p
        constructor
        · intro hp
          obtain ⟨x, hx, rfl⟩ := hm hp
          exact ⟨x, ⟨hx, hp⟩, rfl⟩
        · rintro ⟨x, hx, rfl⟩; exact hx.2

/-- The arcs form a line system. -/
theorem isLineSystem_arcs (T : Set K) : IsLineSystem (arcs T) where
  two := by
    rintro _ ⟨c, _, J, hJ, h2, _, rfl⟩; exact h2.image_of_injOn ((cpt_injOn c).mono hJ)
  seg := by
    rintro _ ⟨c, hc, J, hJ, _, hJc, rfl⟩
    obtain ⟨r, h1, _, h3⟩ := arc_order hc hJ hJc
    exact ⟨r, h1, h3⟩

theorem arc_exists_ord {T : Set K} {c : K} (hc : c ∈ T) {J : Set K} (hJ : J ⊆ Ioo c (c + 1))
    (hJc : J.OrdConnected) : ∃ o : LinearOrder (Circ K), @OrdLine _ o (arcs T) (cpt '' J) ∧
      ∀ a ∈ J, ∀ b ∈ J, o.le (cpt a) (cpt b) ↔ a ≤ b := by
  obtain ⟨r, h1, h2, h3⟩ := arc_order hc hJ hJc
  obtain ⟨o, ho⟩ := h1.exists_linearOrder
  refine ⟨o, fun m hm hm2 => ?_, fun a ha b hb => (ho _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩).trans (h2 a ha b hb)⟩
  rw [h3 m hm hm2]
  constructor
  · intro h a ha b hb c hc hac hcb
    exact h a ha b hb c hc ((ho a (hm ha) c hc).1 hac) ((ho c hc b (hm hb)).1 hcb)
  · intro h a ha b hb c hc hac hcb
    exact h a ha b hb c hc ((ho a (hm ha) c hc).2 hac) ((ho c hc b (hm hb)).2 hcb)

/-- The points between two points of an arc. -/
theorem arc_between {T : Set K} {c : K} (hc : c ∈ T) {J : Set K} (hJ : J ⊆ Ioo c (c + 1))
    (hJc : J.OrdConnected) {a b : K} (ha : a ∈ J) (hb : b ∈ J) (hab : a < b) :
    between (arcs T) (cpt '' J) (cpt a) (cpt b) = cpt '' Icc a b := by
  obtain ⟨o, ho, hle⟩ := arc_exists_ord hc hJ hJc
  have hlt : o.lt (cpt a) (cpt b) := by
    rw [o.lt_iff_le_not_ge, hle a ha b hb, hle b hb a ha]; exact ⟨hab.le, hab.not_ge⟩
  rw [ho.between_eq ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ hlt]
  ext p
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨x, hx, rfl⟩⟩
    exact ⟨x, ⟨(hle a ha x hx).1 h1, (hle x hx b hb).1 h2⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    have hxJ := hJc.out ha hb hx
    exact ⟨⟨(hle a ha x hxJ).2 hx.1, (hle x hxJ b hb).2 hx.2⟩, ⟨x, hxJ, rfl⟩⟩

omit [Field K] [IsStrictOrderedRing K] [FloorRing K] in
theorem Icc_nontriv {a b : K} (hab : a < b) : (Icc a b).Nontrivial :=
  ⟨a, ⟨le_rfl, hab.le⟩, b, ⟨hab.le, le_rfl⟩, hab.ne⟩

/-- The closed lines are the arcs with two endpoints. -/
theorem arc_closed_iff {T : Set K} {l : Set (Circ K)} : IsClosedLine (arcs T) l ↔
    ∃ a b, a < b ∧ (∃ c ∈ T, c < a ∧ b < c + 1) ∧ l = cpt '' Icc a b := by
  constructor
  · rintro ⟨hl, h⟩
    have h2 := (isLineSystem_arcs T).two l hl
    obtain ⟨c, hc, J, hJ, hJ2, hJc, rfl⟩ := hl
    rcases h with ⟨p, _, e⟩ | ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hne, e⟩
    · rw [e] at h2; exact (not_nontrivial_singleton h2).elim
    · rcases lt_trichotomy a b with hab | rfl | hab
      · exact ⟨a, b, hab, ⟨c, hc, (hJ ha).1, (hJ hb).2⟩, e.trans (arc_between hc hJ hJc ha hb hab)⟩
      · exact (hne rfl).elim
      · exact ⟨b, a, hab, ⟨c, hc, (hJ hb).1, (hJ ha).2⟩, e.trans (by
          rw [between_comm]; exact arc_between hc hJ hJc hb ha hab)⟩
  · rintro ⟨a, b, hab, ⟨c, hc, h1, h2⟩, rfl⟩
    have hJ : Icc a b ⊆ Ioo c (c + 1) := fun x hx => ⟨h1.trans_le hx.1, hx.2.trans_lt h2⟩
    have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
    have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
    refine ⟨⟨c, hc, _, hJ, Icc_nontriv hab, ordConnected_Icc, rfl⟩,
      Or.inr ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, fun e => hab.ne (cpt_injOn c (hJ ha) (hJ hb) e),
        (arc_between hc hJ ordConnected_Icc ha hb hab).symm⟩⟩

/-- The arcs form a dense line system. -/
theorem isDense_arcs (T : Set K) : IsDense (arcs T) := by
  rintro _ ⟨c, hc, J, hJ, _, hJc, rfl⟩ _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
  have key : ∀ a ∈ J, ∀ b ∈ J, a < b →
      ∃ p ∈ between (arcs T) (cpt '' J) (cpt a) (cpt b), p ≠ cpt a ∧ p ≠ cpt b := by
    intro a ha b hb hab
    obtain ⟨d, h1, h2⟩ := exists_between hab
    have hd := hJc.out ha hb ⟨h1.le, h2.le⟩
    exact ⟨cpt d, by rw [arc_between hc hJ hJc ha hb hab]; exact ⟨d, ⟨h1.le, h2.le⟩, rfl⟩,
      fun e => h1.ne' (cpt_injOn c (hJ hd) (hJ ha) e), fun e => h2.ne (cpt_injOn c (hJ hd) (hJ hb) e)⟩
  rcases lt_trichotomy a b with h | rfl | h
  · exact key a ha b hb h
  · exact (hne rfl).elim
  · obtain ⟨p, h1, h2, h3⟩ := key b hb a ha h
    exact ⟨p, by rwa [between_comm], h3, h2⟩

/-- An endpoint of an arc is an extreme parameter, and conversely. -/
theorem arc_end_iff {T : Set K} {c : K} (hc : c ∈ T) {J : Set K} (hJ : J ⊆ Ioo c (c + 1))
    (hJc : J.OrdConnected) {a : K} (ha : a ∈ J) :
    IsEnd (arcs T) (cpt '' J) (cpt a) ↔ (∀ x ∈ J, x ≤ a) ∨ ∀ x ∈ J, a ≤ x := by
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨b, hb, hab⟩, d, hd, hda⟩ := hcon
    rcases h.2 (cpt d) ⟨d, hd, rfl⟩ (cpt b) ⟨b, hb, rfl⟩
      (fun e => (hda.trans hab).ne (cpt_injOn c (hJ hd) (hJ hb) e)) (by
        rw [arc_between hc hJ hJc hd hb (hda.trans hab)]
        exact ⟨a, ⟨hda.le, hab.le⟩, rfl⟩) with e | e
    · exact hda.ne' (cpt_injOn c (hJ ha) (hJ hd) e)
    · exact hab.ne (cpt_injOn c (hJ ha) (hJ hb) e)
  · intro h
    refine ⟨⟨a, ha, rfl⟩, ?_⟩
    have key : ∀ x ∈ J, ∀ y ∈ J, x < y → cpt a ∈ between (arcs T) (cpt '' J) (cpt x) (cpt y) →
        cpt a = cpt x ∨ cpt a = cpt y := by
      intro x hx y hy hxy hm
      rw [arc_between hc hJ hJc hx hy hxy] at hm
      have hm := mem_of_cpt (cpt_injOn c) (fun z hz => hJ (hJc.out hx hy hz)) (hJ ha) hm
      rcases h with h | h
      · exact Or.inr (by rw [le_antisymm hm.2 (h y hy)])
      · exact Or.inl (by rw [le_antisymm (h x hx) hm.1])
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne hm
    rcases lt_trichotomy x y with hxy | rfl | hxy
    · exact key x hx y hy hxy hm
    · exact (hne rfl).elim
    · rw [between_comm] at hm; exact (key y hy x hx hxy hm).symm

/-- (L3) holds when every point of the circle may be a cut. -/
theorem arcs_L3 : L3 (arcs (univ : Set K)) := by
  rintro l hl m hm p hlm hpl hpm hav
  have hl2 := (isLineSystem_arcs _).two l hl
  have hm2 := (isLineSystem_arcs _).two m hm
  have hpl' : p ∈ l := hpl.1
  have hpm' : p ∈ m := hpm.1
  by_cases hU : ∃ q, q ∉ l ∪ m
  · obtain ⟨q, hq⟩ := hU
    obtain ⟨c, rfl⟩ := cpt_surj q
    obtain ⟨J, hJ, hJc, rfl⟩ := arc_in_chart hl fun h => hq (Or.inl h)
    obtain ⟨N, hN, hNc, rfl⟩ := arc_in_chart hm fun h => hq (Or.inr h)
    obtain ⟨a, haJ, rfl⟩ := hpl'
    have haN : a ∈ N := mem_of_cpt (cpt_injOn c) hN (hJ haJ) hpm'
    have honly : ∀ x ∈ J, x ∈ N → x = a := fun x h1 h2 =>
      cpt_injOn c (hJ h1) (hJ haJ) (hlm.subset ⟨⟨x, h1, rfl⟩, ⟨x, h2, rfl⟩⟩)
    obtain ⟨u, hu, hua⟩ := (nontrivial_of_image _ _ hl2).exists_ne a
    obtain ⟨v, hv, hva⟩ := (nontrivial_of_image _ _ hm2).exists_ne a
    have hconn : (J ∪ N).OrdConnected := by
      constructor
      rcases (arc_end_iff (mem_univ c) hJ hJc haJ).1 hpl with h1 | h1 <;>
        rcases (arc_end_iff (mem_univ c) hN hNc haN).1 hpm with h2 | h2
      · exfalso
        have h3 := lt_of_le_of_ne (h1 u hu) hua
        have h4 := lt_of_le_of_ne (h2 v hv) hva
        exact (max_lt h3 h4).ne (honly _ (hJc.out hu haJ ⟨le_max_left _ _, (max_lt h3 h4).le⟩)
          (hNc.out hv haN ⟨le_max_right _ _, (max_lt h3 h4).le⟩))
      · intro x hx y hy z hz
        rcases le_total z a with h | h
        · rcases hx with hx | hx
          · exact Or.inl (hJc.out hx haJ ⟨hz.1, h⟩)
          · rw [le_antisymm h ((h2 x hx).trans hz.1)]; exact Or.inl haJ
        · rcases hy with hy | hy
          · rw [le_antisymm (hz.2.trans (h1 y hy)) h]; exact Or.inl haJ
          · exact Or.inr (hNc.out haN hy ⟨h, hz.2⟩)
      · intro x hx y hy z hz
        rcases le_total z a with h | h
        · rcases hx with hx | hx
          · rw [le_antisymm h ((h1 x hx).trans hz.1)]; exact Or.inl haJ
          · exact Or.inr (hNc.out hx haN ⟨hz.1, h⟩)
        · rcases hy with hy | hy
          · exact Or.inl (hJc.out haJ hy ⟨h, hz.2⟩)
          · rw [le_antisymm (hz.2.trans (h2 y hy)) h]; exact Or.inl haJ
      · exfalso
        have h3 := lt_of_le_of_ne (h1 u hu) hua.symm
        have h4 := lt_of_le_of_ne (h2 v hv) hva.symm
        exact (lt_min h3 h4).ne' (honly _ (hJc.out haJ hu ⟨(lt_min h3 h4).le, min_le_left _ _⟩)
          (hNc.out haN hv ⟨(lt_min h3 h4).le, min_le_right _ _⟩))
    exact ⟨c, mem_univ _, J ∪ N, union_subset hJ hN,
      (nontrivial_of_image _ _ hl2).mono subset_union_left, hconn, (image_union _ _ _).symm⟩
  · push Not at hU
    exfalso
    obtain ⟨a, rfl⟩ := cpt_surj p
    obtain ⟨u, hu, hua⟩ := hl2.exists_ne (cpt a)
    obtain ⟨v, hv, hva⟩ := hm2.exists_ne (cpt a)
    have h1 : a < a + 1 := lt_add_one a
    obtain ⟨d, hd1, hd2⟩ := exists_between h1
    obtain ⟨d', hd1', hd2'⟩ := exists_between hd2
    refine hav (cpt '' Ioo a (a + 1)) ⟨a, mem_univ _, _, Subset.rfl,
      ⟨d, ⟨hd1, hd2⟩, d', ⟨hd1.trans hd1', hd2'⟩, hd1'.ne⟩, ordConnected_Ioo, rfl⟩ ?_ ⟨?_, ?_⟩
    · rintro q hq
      exact ⟨hU q, fun e => cut_not_mem Subset.rfl (e ▸ hq)⟩
    · obtain ⟨x, hx, e⟩ := exists_param a hua; exact ⟨u, ⟨x, hx, e⟩, hu⟩
    · obtain ⟨x, hx, e⟩ := exists_param a hva; exact ⟨v, ⟨x, hx, e⟩, hv⟩

/-- (L4) holds when every point of the circle may be a cut. -/
theorem arcs_L4 : L4 (arcs (univ : Set K)) := by
  intro A r hA hr h
  -- a pair of points of `A` lies in a closed line in `A`
  have hpair : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → ∃ t ⊆ A, IsClosedLine (arcs univ) t ∧ p ∈ t ∧ q ∈ t := by
    have key : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → r p q →
        ∃ t ⊆ A, IsClosedLine (arcs univ) t ∧ p ∈ t ∧ q ∈ t := fun p hp q hq hne hrpq =>
      ⟨ival r A p q, sep_subset _ _, (h _ (sep_subset _ _)).2 ⟨p, hp, q, hq, hne, hrpq, rfl⟩,
        ⟨hp, hr.1 p hp, hrpq⟩, ⟨hq, hrpq, hr.1 q hq⟩⟩
    intro p hp q hq hne
    rcases hr.2.2.2 p hp q hq with h1 | h1
    · exact key p hp q hq hne h1
    · obtain ⟨t, h2, h3, h4, h5⟩ := key q hq p hp hne.symm h1; exact ⟨t, h2, h3, h5, h4⟩
  by_cases hU : ∃ q, q ∉ A
  · obtain ⟨q, hq⟩ := hU
    obtain ⟨c, rfl⟩ := cpt_surj q
    have e : A = cpt '' {x ∈ Ioo c (c + 1) | cpt x ∈ A} := by
      ext p
      constructor
      · intro hp
        obtain ⟨x, hx, rfl⟩ := exists_param c fun e => hq (e ▸ hp)
        exact ⟨x, ⟨hx, hp⟩, rfl⟩
      · rintro ⟨x, hx, rfl⟩; exact hx.2
    refine ⟨c, mem_univ _, {x ∈ Ioo c (c + 1) | cpt x ∈ A}, sep_subset _ _,
      nontrivial_of_image _ _ (e ▸ hA), ⟨fun x hx y hy z hz => ?_⟩, e⟩
    have hzI : z ∈ Ioo c (c + 1) := ⟨hx.1.1.trans_le hz.1, hz.2.trans_lt hy.1.2⟩
    refine ⟨hzI, ?_⟩
    by_cases hxy : x = y
    · subst hxy; rw [le_antisymm hz.2 hz.1]; exact hx.2
    obtain ⟨t, htA, ht, hxt, hyt⟩ := hpair _ hx.2 _ hy.2 fun e => hxy (cpt_injOn c hx.1 hy.1 e)
    obtain ⟨_, _, N₀, _, hN2, hNc₀, rfl⟩ := ht.1
    obtain ⟨N, hN, hNc, eN⟩ := recut hNc₀ hN2.nonempty fun h => hq (htA h)
    rw [← eN] at hxt hyt htA
    exact htA ⟨z, hNc.out (mem_of_cpt (cpt_injOn c) hN hx.1 hxt)
      (mem_of_cpt (cpt_injOn c) hN hy.1 hyt) hz, rfl⟩
  · -- the whole circle
    push Not at hU
    exfalso
    have hclosed : ∀ a : K, IsClosedLine (arcs univ) (cpt '' Icc a (a + 1 / 2)) := fun a =>
      arc_closed_iff.2 ⟨a, a + 1 / 2, by linarith, ⟨a - 1 / 4, mem_univ _, by linarith, by linarith⟩,
        rfl⟩
    have hconv : ∀ a : K, ∀ p ∈ cpt '' Icc a (a + 1 / 2), ∀ q ∈ cpt '' Icc a (a + 1 / 2), ∀ s, r p s →
        r s q → s ∈ cpt '' Icc a (a + 1 / 2) := by
      intro a p hp q hq s h1 h2
      obtain ⟨u, _, v, _, _, _, e⟩ := (h _ fun p _ => hU p).1 (hclosed a)
      rw [e] at hp hq ⊢
      exact ⟨hU s, hr.2.1 u (hU u) p (hU p) s (hU s) hp.2.1 h1,
        hr.2.1 s (hU s) q (hU q) v (hU v) h2 hq.2.2⟩
    have hz1 : cpt (0 : K) ∈ cpt '' Icc (0 : K) (0 + 1 / 2) := ⟨0, ⟨le_rfl, by linarith⟩, rfl⟩
    have hw1 : cpt (1 / 2 : K) ∈ cpt '' Icc (0 : K) (0 + 1 / 2) := ⟨1 / 2, ⟨by linarith, by linarith⟩, rfl⟩
    have hw2 : cpt (1 / 2 : K) ∈ cpt '' Icc (1 / 2 : K) (1 / 2 + 1 / 2) :=
      ⟨1 / 2, ⟨le_rfl, by linarith⟩, rfl⟩
    have hz2 : cpt (0 : K) ∈ cpt '' Icc (1 / 2 : K) (1 / 2 + 1 / 2) := by
      refine ⟨1, ⟨by linarith, by linarith⟩, ?_⟩
      have := cpt_add (0 : K) 1
      push_cast at this
      rwa [zero_add] at this
    have hne : cpt (0 : K) ≠ cpt (1 / 2) := fun e => by
      have := cpt_inj e (by linarith) (by linarith)
      linarith
    have hinter : ∀ s, s ∈ cpt '' Icc (0 : K) (0 + 1 / 2) → s ∈ cpt '' Icc (1 / 2 : K) (1 / 2 + 1 / 2) →
        s = cpt 0 ∨ s = cpt (1 / 2) := by
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
      by_cases hy1 : y < x + 1
      · right
        have := cpt_inj e hy1 (by linarith [hx.2, hy.1])
        subst this
        rw [le_antisymm (hx.2.trans (by linarith)) hy.1]
      · left
        rw [le_antisymm (by linarith [hy.2, not_lt.1 hy1] : x ≤ 0) hx.1]
    -- the interval between the two points would be a line with two points
    have hno : ∀ p q : Circ K, p ≠ q → r p q → (∀ s, r p s → r s q → s = p ∨ s = q) → False := by
      intro p q hpq hrpq hs
      have hcl := (h _ (sep_subset _ _)).2 ⟨p, hU p, q, hU q, hpq, hrpq, rfl⟩
      obtain ⟨s, hs1, hs2, hs3⟩ := isDense_arcs univ _ hcl.1 p ⟨hU p, hr.1 p (hU p), hrpq⟩ q
        ⟨hU q, hrpq, hr.1 q (hU q)⟩ hpq
      have := between_subset hs1
      exact (hs s this.2.1 this.2.2).elim hs2 hs3
    rcases hr.2.2.2 _ (hU (cpt 0)) _ (hU (cpt (1 / 2))) with h1 | h1
    · exact hno _ _ hne h1 fun s h2 h3 =>
        hinter s (hconv 0 _ hz1 _ hw1 s h2 h3) (hconv _ _ hz2 _ hw2 s h2 h3)
    · exact hno _ _ hne.symm h1 fun s h2 h3 =>
        (hinter s (hconv 0 _ hw1 _ hz1 s h2 h3) (hconv _ _ hw2 _ hz2 s h2 h3)).symm

end LinearStructures
