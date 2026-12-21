import DedekindRelations.Compatible

/-!
# Change of base (Section 10.2 of the paper)

`D ⊆ Q` is a base when it is dense in `Q` and every element of `Q` lies in an interval whose
ends are in `D`.  Then `D` is a linear dense betweenness space, and its completion is that of
`Q`.
-/

namespace DedekindRelations

open Classical

set_option linter.unusedSectionVars false

variable {Q : Type*} [LinearBetweenness Q]

/-- `D` is a base of `Q`: dense, and every element of `Q` lies between two elements of `D`. -/
class IsBase (D : Set Q) : Prop where
  dense : DenseIn D
  cover : ∀ q : Q, ∃ u ∈ D, ∃ v ∈ D, Bet u q v

namespace IsBase

variable (D : Set Q) [hD : IsBase D]

theorem exists_pair_ne : ∃ a b : D, a ≠ b := by
  obtain ⟨a, b, hab⟩ := LinearBetweenness.exists_pair (Q := Q)
  obtain ⟨s, hs, hsb⟩ := hD.dense a b hab
  obtain ⟨t, ht, htb⟩ := hD.dense a s hsb.ne12
  exact ⟨⟨t, ht⟩, ⟨s, hs⟩, fun h => htb.ne23 (congrArg Subtype.val h)⟩

theorem rep : ∃ _ : LinearOrder D, ∀ a b c : D,
    Bet a.1 b.1 c.1 ↔ (a ≤ b ∧ b ≤ c) ∨ (c ≤ b ∧ b ≤ a) := by
  obtain ⟨_, _⟩ := exists_oriented Q
  exact ⟨inferInstance, fun a b c => bet_iff_le⟩

/-- A base is a linear betweenness space, with the betweenness of `Q`. -/
noncomputable instance instLinearBetweenness : LinearBetweenness D :=
  LinearBetweenness.ofRep (fun a b c : D => Bet a.1 b.1 c.1) (rep D) (exists_pair_ne D)

variable {D}

theorem bet_iff {a b c : D} : Bet a b c ↔ Bet a.1 b.1 c.1 :=
  LinearBetweenness.ofRep_bet _ (rep D) (exists_pair_ne D) a b c

theorem sbet_iff {a b c : D} : SBet a b c ↔ SBet a.1 b.1 c.1 := by
  rw [sbet_iff_bet, sbet_iff_bet, bet_iff]
  simp only [ne_eq, Subtype.ext_iff]

/-- A base is dense. -/
instance instDenseBetweenness : DenseBetweenness D where
  dense := by
    intro a b hab
    obtain ⟨s, hs, hsb⟩ := hD.dense a.1 b.1 (fun h => hab (Subtype.ext h))
    exact ⟨⟨s, hs⟩, sbet_iff.2 hsb⟩

/-- Two intervals of `Q` with ends in `D` that meet share a point of `D`. -/
theorem exists_mem_of_inter {a b c d : D}
    (h : (interval a.1 b.1 ∩ interval c.1 d.1).Nonempty) : ∃ m : D, Bet a m b ∧ Bet c m d := by
  obtain ⟨m, hm1, hm2⟩ := h
  obtain ⟨_, _⟩ := exists_oriented Q
  rw [mem_interval, bet_iff_le] at hm1 hm2
  have : (Bet a.1 c.1 b.1 ∧ Bet c.1 c.1 d.1) ∨ (Bet a.1 d.1 b.1 ∧ Bet c.1 d.1 d.1) ∨
      (Bet a.1 a.1 b.1 ∧ Bet c.1 a.1 d.1) ∨ (Bet a.1 b.1 b.1 ∧ Bet c.1 b.1 d.1) := by
    simp only [bet_iff_le]
    grind
  rcases this with h | h | h | h
  · exact ⟨c, bet_iff.2 h.1, bet_iff.2 h.2⟩
  · exact ⟨d, bet_iff.2 h.1, bet_iff.2 h.2⟩
  · exact ⟨a, bet_iff.2 h.1, bet_iff.2 h.2⟩
  · exact ⟨b, bet_iff.2 h.1, bet_iff.2 h.2⟩

/-- Every interval lies in an interval with ends in `D`. -/
theorem exists_superset (k k' : Q) :
    ∃ e w : D, interval k k' ⊆ interval e.1 w.1 := by
  obtain ⟨_, _, hk⟩ := exists_oriented_le k k'
  obtain ⟨u, hu, v, hv, huv⟩ := hD.cover k
  obtain ⟨u', hu', v', hv', huv'⟩ := hD.cover k'
  rw [bet_iff_le] at huv huv'
  refine ⟨⟨min u v, by rcases min_cases u v with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> assumption⟩,
    ⟨max u' v', by rcases max_cases u' v' with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> assumption⟩, ?_⟩
  have h1 : min u v ≤ k := by grind
  have h2 : k' ≤ max u' v' := by grind
  apply interval_subset_interval <;> rw [mem_interval, bet_iff_le] <;> left <;>
    constructor <;> grind

variable [DenseBetweenness Q]

/-- First step of the Change of base theorem: an `x`-interval `K` and an interval `L` disjoint
from it give an `x`-interval with ends in `D` that contains `K` and is disjoint from `L`. -/
theorem exists_rel_cover (x : Relation Q) {k k' l l' : Q} (hK : x.rel k k')
    (hdis : Disjoint (interval k k') (interval l l')) :
    ∃ e w : D, x.rel e.1 w.1 ∧ interval k k' ⊆ interval e.1 w.1 ∧
      Disjoint (interval e.1 w.1) (interval l l') := by
  have key : ∀ (_ : LinearOrder Q) (_ : Oriented Q) (k k' : Q), k ≤ k' → x.rel k k' →
      Disjoint (interval k k') (interval l l') → ∃ e w : D, x.rel e.1 w.1 ∧
        interval k k' ⊆ interval e.1 w.1 ∧ Disjoint (interval e.1 w.1) (interval l l') := by
    intro _ _ k k' hk hK hdis
    rw [disjoint_interval_iff] at hdis
    obtain ⟨u, hu, v, hv, huv⟩ := hD.cover k
    obtain ⟨u', hu', v', hv', huv'⟩ := hD.cover k'
    rw [bet_iff_le] at huv huv'
    have hmin : min u v ∈ D := by
      rcases min_cases u v with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> assumption
    have hmax : max u' v' ∈ D := by
      rcases max_cases u' v' with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> assumption
    have h1 : min u v ≤ k := by grind
    have h2 : k' ≤ max u' v' := by grind
    rcases hdis with hdis | hdis
    · -- `K` is below `L`
      have hne : k' ≠ min l l' := by grind
      obtain ⟨s, hs, hsb⟩ := hD.dense k' (min l l') hne
      rw [sbet_iff_lt] at hsb
      have hs1 : k' < s ∧ s < min l l' := by grind
      refine ⟨⟨min u v, hmin⟩, ⟨s, hs⟩, x.cons_le hK h1 (by grind) (by grind)
        hs1.1.le, ?_, ?_⟩
      · apply interval_subset_interval <;> rw [mem_interval, bet_iff_le] <;> left <;>
          constructor <;> grind
      · rw [disjoint_interval_iff]
        left
        have := min_le_left l l'; have := min_le_right l l'
        refine ⟨?_, ?_, ?_, ?_⟩ <;> grind
    · have hne : max l l' ≠ k := by grind
      obtain ⟨s, hs, hsb⟩ := hD.dense (max l l') k hne
      rw [sbet_iff_lt] at hsb
      have hs1 : max l l' < s ∧ s < k := by grind
      refine ⟨⟨s, hs⟩, ⟨max u' v', hmax⟩, x.cons_le hK hs1.2.le (by grind)
        (by grind) h2, ?_, ?_⟩
      · apply interval_subset_interval <;> rw [mem_interval, bet_iff_le] <;> left <;>
          constructor <;> grind
      · rw [disjoint_interval_iff]
        right
        have := le_max_left l l'; have := le_max_right l l'
        refine ⟨?_, ?_, ?_, ?_⟩ <;> grind
  obtain ⟨_, _, hk⟩ := exists_oriented_le k k'
  exact key _ ‹_› k k' hk hK hdis

/-- The `x`-intervals with both ends in `D`. -/
def restrictFamily (x : Relation Q) : Set (D × D) := {p | x.rel p.1.1 p.2.1}

theorem isBracketing_restrictFamily (x : Relation Q) :
    IsBracketing (restrictFamily (D := D) x) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨k, k', hK⟩ := x.isBetRel.existence
    obtain ⟨e, w, hsub⟩ := exists_superset (D := D) k k'
    exact ⟨(e, w), x.mono hK hsub⟩
  · intro p hp q hq
    exact exists_mem_of_inter (x.inter_nonempty hp hq)
  · intro c d hcd
    have hcd' : c.1 ≠ d.1 := fun h => hcd (Subtype.ext h)
    have key : ∀ c : D, ¬ x.IsRoot c.1 → ∃ p ∈ restrictFamily (D := D) x, ¬ Bet p.1 c p.2 := by
      intro c hc
      obtain ⟨k, k', hK, hck⟩ := x.closed hc
      have hdis : Disjoint (interval k k') (interval c.1 c.1) := by
        rw [interval_self, Set.disjoint_singleton_right]; exact hck
      obtain ⟨e, w, hew, -, hdis'⟩ := exists_rel_cover (D := D) x hK hdis
      refine ⟨(e, w), hew, fun hb => ?_⟩
      rw [interval_self, Set.disjoint_singleton_right] at hdis'
      exact hdis' (bet_iff.1 hb)
    by_cases hc : x.IsRoot c.1
    · have hd : ¬ x.IsRoot d.1 := fun hd => hcd' (x.root_unique hc hd)
      obtain ⟨p, hp, hn⟩ := key d hd
      exact ⟨p, hp, fun h => hn h.2⟩
    · obtain ⟨p, hp, hn⟩ := key c hc
      exact ⟨p, hp, fun h => hn h.1⟩

/-- `ρ(x)`: the relation of `D` whose intervals are the `x`-intervals with ends in `D`. -/
noncomputable def restrict (x : Relation Q) : Relation D :=
  generate (restrictFamily x) (isBracketing_restrictFamily x)

/-- The intervals of `ρ(x)` are exactly the `x`-intervals with ends in `D`. -/
theorem restrict_rel {x : Relation Q} {a b : D} : (restrict x).rel a b ↔ x.rel a.1 b.1 := by
  constructor
  · intro h
    by_contra hab
    obtain ⟨k, k', hK, hdis⟩ := x.exists_disjoint_of_not_rel hab
    obtain ⟨e, w, hew, -, hdis'⟩ := exists_rel_cover (D := D) x hK hdis
    obtain ⟨m, hm1, hm2⟩ := h (e, w) hew
    exact Set.disjoint_left.1 hdis' (bet_iff.1 hm2) (bet_iff.1 hm1)
  · intro h
    exact subset_generate (isBracketing_restrictFamily x) (show (a, b) ∈ restrictFamily x from h)

/-- The intervals of a relation `y` of `D`, read as intervals of `Q`. -/
def liftFamily (y : Relation D) : Set (Q × Q) := {p | ∃ a b : D, y.rel a b ∧ p = (a.1, b.1)}

theorem isBracketing_liftFamily (y : Relation D) : IsBracketing (liftFamily y) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨a, b, hab⟩ := y.isBetRel.existence
    exact ⟨(a.1, b.1), a, b, hab, rfl⟩
  · rintro p ⟨a, b, hab, rfl⟩ q ⟨c, d, hcd, rfl⟩
    obtain ⟨m, hm1, hm2⟩ := y.inter_nonempty hab hcd
    exact ⟨m.1, bet_iff.1 hm1, bet_iff.1 hm2⟩
  · intro c d hcd
    obtain ⟨e, he, heb⟩ := hD.dense c d hcd
    by_cases hr : y.IsRoot ⟨e, he⟩
    · refine ⟨(e, e), ⟨⟨e, he⟩, ⟨e, he⟩, hr, rfl⟩, ?_⟩
      rintro ⟨h1, -⟩
      exact heb.ne12 (bet_self_iff.1 h1)
    · obtain ⟨g, g', hg, hne⟩ := y.closed hr
      refine ⟨(g.1, g'.1), ⟨g, g', hg, rfl⟩, ?_⟩
      rintro ⟨h1, h2⟩
      apply hne
      rw [mem_interval, bet_iff]
      obtain ⟨_, _⟩ := exists_oriented Q
      rw [sbet_iff_lt] at heb
      rw [bet_iff_le] at *
      grind

/-- `σ(y)`: the relation of `Q` generated by the intervals of `y`. -/
noncomputable def lift (y : Relation D) : Relation Q :=
  generate (liftFamily y) (isBracketing_liftFamily y)

theorem lift_restrict (x : Relation Q) : lift (restrict (D := D) x) = x := by
  symm
  apply generate_unique
  rintro p ⟨a, b, hab, rfl⟩
  exact restrict_rel.1 hab

theorem restrict_lift (y : Relation D) : restrict (lift y) = y := by
  apply Relation.family_injective
  apply Relation.family_maximal y (Relation.isBracketing_family _)
  intro p hp
  rw [Relation.mem_family, restrict_rel]
  exact subset_generate (isBracketing_liftFamily y)
    (show (p.1.1, p.2.1) ∈ liftFamily y from ⟨p.1, p.2, hp, rfl⟩)

/-- Theorem (Change of base): `ρ` is a bijection from `Q̄` to `D̄`, with inverse `σ`. -/
noncomputable def changeBase : Relation Q ≃ Relation D where
  toFun := restrict
  invFun := lift
  left_inv := lift_restrict
  right_inv := restrict_lift

/-- Theorem (Change of base): `ρ` preserves betweenness. -/
theorem restrict_bet {x y z : Relation Q} :
    Bet (restrict (D := D) x) (restrict y) (restrict z) ↔ Bet x y z := by
  rw [Relation.bet_iff_rbet, Relation.bet_iff_rbet]
  constructor
  · intro h a b hx hz
    by_contra hy
    obtain ⟨k, k', hK, hdis⟩ := y.exists_disjoint_of_not_rel hy
    obtain ⟨e, w, hew, -, hdis'⟩ := exists_rel_cover (D := D) y hK hdis
    obtain ⟨e', w', -, hsub, hdis''⟩ := exists_rel_cover (D := D) (Relation.ofPoint a)
      (show (Relation.ofPoint a).rel a b from bet_left a b) hdis'.symm
    have h1 := h e' w' (restrict_rel.2 (x.mono hx hsub)) (restrict_rel.2 (z.mono hz hsub))
    exact y.not_rel_of_disjoint hew hdis'' (restrict_rel.1 h1)
  · intro h a b hx hz
    exact restrict_rel.2 (h a.1 b.1 (restrict_rel.1 hx) (restrict_rel.1 hz))

/-- A relation rooted at a point of `D` corresponds to the relation of `D` rooted there. -/
theorem restrict_ofPoint (d : D) : restrict (Relation.ofPoint d.1) = Relation.ofPoint d := by
  apply Relation.ext
  funext a b
  apply propext
  rw [restrict_rel]
  exact bet_iff.symm

/-- A relation of `D` is rooted exactly when the corresponding relation of `Q` is rooted at a
point of `D`. -/
theorem restrict_isRoot {x : Relation Q} {d : D} : (restrict x).IsRoot d ↔ x.IsRoot d.1 :=
  restrict_rel

end IsBase

end DedekindRelations
