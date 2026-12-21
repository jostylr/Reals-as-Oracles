import DedekindRelations.Generation

/-!
# Completion: the betweenness of relations (Section 6.1 of the paper)

The paper defines `x ∣ y ∣ z` for relations to mean that every interval that is both an
`x`-interval and a `z`-interval is a `y`-interval, and shows that this makes `Q̄` a linear
dense betweenness space extending `Q`.

Proof device: for an orientation of `Q`, each relation is described by its lower ends and
upper ends (`Lower`, `Upper`), and the relations are linearly ordered by `x < y` when some
`x`-interval lies entirely below some `y`-interval.  The betweenness of the paper is shown to
be the betweenness of this order.
-/

namespace DedekindRelations

open Classical

set_option linter.unusedSectionVars false

variable {Q : Type*} [LinearBetweenness Q]

/-- The betweenness of relations: `y` is between `x` and `z` when every interval that is both
an `x`-interval and a `z`-interval is a `y`-interval. -/
def RBet (x y z : Relation Q) : Prop := ∀ a b, x.rel a b → z.rel a b → y.rel a b

theorem RBet.symm {x y z : Relation Q} (h : RBet x y z) : RBet z y x :=
  fun a b h1 h2 => h a b h2 h1

/-! ## The oriented toolkit -/

section OrientedToolkit

variable [LinearOrder Q] [Oriented Q]

theorem disjoint_interval_iff_of_le {a b c d : Q} (hab : a ≤ b) (hcd : c ≤ d) :
    Disjoint (interval a b) (interval c d) ↔ b < c ∨ d < a := by
  rw [Set.disjoint_left]
  constructor
  · intro h
    by_contra hn
    have h1 := h (a := a)
    have h2 := h (a := c)
    simp only [mem_interval, bet_iff_le] at h1 h2
    grind
  · intro h m hm1 hm2
    simp only [mem_interval, bet_iff_le] at hm1 hm2
    grind

namespace Relation

variable (x : Relation Q)

/-- `b` is an upper end of an `x`-interval. In ordered terms, `x ≤ b`. -/
def Upper (b : Q) : Prop := ∃ a, a ≤ b ∧ x.rel a b

/-- `a` is a lower end of an `x`-interval. In ordered terms, `a ≤ x`. -/
def Lower (a : Q) : Prop := ∃ b, a ≤ b ∧ x.rel a b

theorem cons_le {a b c d : Q} (h : x.rel a b) (h1 : c ≤ a) (h2 : c ≤ b) (h3 : a ≤ d)
    (h4 : b ≤ d) : x.rel c d :=
  Rel.cons_le x.isBetRel.symm x.isBetRel.consistency h h1 h2 h3 h4

variable {x}

theorem Upper.mono {b b' : Q} (h : x.Upper b) (hb : b ≤ b') : x.Upper b' := by
  obtain ⟨a, ha, hr⟩ := h
  exact ⟨a, ha.trans hb, x.cons_le hr le_rfl ha (ha.trans hb) hb⟩

theorem Lower.anti {a a' : Q} (h : x.Lower a) (ha : a' ≤ a) : x.Lower a' := by
  obtain ⟨b, hab, hr⟩ := h
  exact ⟨b, ha.trans hab, x.cons_le hr ha (ha.trans hab) hab le_rfl⟩

theorem exists_lower (x : Relation Q) : ∃ a, x.Lower a := by
  obtain ⟨a, b, h⟩ := x.isBetRel.existence
  rcases le_total a b with hab | hab
  · exact ⟨a, b, hab, h⟩
  · exact ⟨b, a, hab, x.symm h⟩

theorem exists_upper (x : Relation Q) : ∃ b, x.Upper b := by
  obtain ⟨a, b, h⟩ := x.isBetRel.existence
  rcases le_total a b with hab | hab
  · exact ⟨b, a, hab, h⟩
  · exact ⟨a, b, hab, x.symm h⟩

theorem lower_or_upper (x : Relation Q) (q : Q) : x.Lower q ∨ x.Upper q := by
  by_cases hroot : x.IsRoot q
  · exact Or.inl ⟨q, le_rfl, hroot⟩
  obtain ⟨c, d, hcd, hq⟩ := x.closed hroot
  rw [mem_interval, bet_iff_le] at hq
  obtain ⟨c, d, hcd, hle, hq⟩ : ∃ c d, x.rel c d ∧ c ≤ d ∧ ¬ (c ≤ q ∧ q ≤ d) := by
    rcases le_total c d with h | h
    · exact ⟨c, d, hcd, h, by grind⟩
    · exact ⟨d, c, x.symm hcd, h, by grind⟩
  by_cases hqc : q < c
  · exact Or.inl ⟨d, by order, x.cons_le hcd hqc.le (by order) hle le_rfl⟩
  · exact Or.inr ⟨c, by grind, x.cons_le hcd le_rfl hle (by grind) (by grind)⟩

theorem exists_gt_lower_of_not_upper {b : Q} (h : ¬ x.Upper b) : ∃ c, b < c ∧ x.Lower c := by
  have hroot : ¬ x.IsRoot b := fun h' => h ⟨b, le_rfl, h'⟩
  obtain ⟨c, d, hcd, hq⟩ := x.closed hroot
  rw [mem_interval, bet_iff_le] at hq
  obtain ⟨c, d, hcd, hle, hq⟩ : ∃ c d, x.rel c d ∧ c ≤ d ∧ ¬ (c ≤ b ∧ b ≤ d) := by
    rcases le_total c d with h | h
    · exact ⟨c, d, hcd, h, by grind⟩
    · exact ⟨d, c, x.symm hcd, h, by grind⟩
  by_cases hbc : b < c
  · exact ⟨c, hbc, d, hle, hcd⟩
  · exact absurd (Upper.mono ⟨c, hle, hcd⟩ (by grind)) h

theorem exists_lt_upper_of_not_lower {a : Q} (h : ¬ x.Lower a) : ∃ c, c < a ∧ x.Upper c := by
  have hroot : ¬ x.IsRoot a := fun h' => h ⟨a, le_rfl, h'⟩
  obtain ⟨c, d, hcd, hq⟩ := x.closed hroot
  rw [mem_interval, bet_iff_le] at hq
  obtain ⟨c, d, hcd, hle, hq⟩ : ∃ c d, x.rel c d ∧ c ≤ d ∧ ¬ (c ≤ a ∧ a ≤ d) := by
    rcases le_total c d with h | h
    · exact ⟨c, d, hcd, h, by grind⟩
    · exact ⟨d, c, x.symm hcd, h, by grind⟩
  by_cases hda : d < a
  · exact ⟨d, hda, c, hle, hcd⟩
  · exact absurd (Lower.anti ⟨d, hle, hcd⟩ (by grind)) h

variable [DenseBetweenness Q]

theorem Lower.le_upper {a b : Q} (h1 : x.Lower a) (h2 : x.Upper b) : a ≤ b := by
  obtain ⟨d, had, hr1⟩ := h1
  obtain ⟨c, hcb, hr2⟩ := h2
  obtain ⟨m, hm1, hm2⟩ := x.inter_nonempty hr1 hr2
  simp only [mem_interval, bet_iff_le] at hm1 hm2
  grind

theorem rel_of_lower_upper {a b : Q} (h1 : x.Lower a) (h2 : x.Upper b) : x.rel a b := by
  obtain ⟨d, had, hr1⟩ := h1
  obtain ⟨c, hcb, hr2⟩ := h2
  obtain ⟨e, f, hef, hr, he, hae, hce, hf, hfd, hfb⟩ :=
    Rel.inter_sorted x.isBetRel.symm x.isBetRel.separation x.isBetRel.consistency
      x.isBetRel.singular hr1 hr2 had hcb
  exact x.cons_le hr hae (hae.trans hef) (hef.trans hfb) hfb

/-- For `a ≤ b`: `a ∣ b` is an `x`-interval exactly when `a` is a lower end and `b` an upper
end. -/
theorem rel_iff_of_le {a b : Q} (hab : a ≤ b) : x.rel a b ↔ x.Lower a ∧ x.Upper b :=
  ⟨fun h => ⟨⟨b, hab, h⟩, ⟨a, hab, h⟩⟩, fun h => rel_of_lower_upper h.1 h.2⟩

theorem isRoot_iff {q : Q} : x.IsRoot q ↔ x.Lower q ∧ x.Upper q := rel_iff_of_le le_rfl

/-- The order of relations: some `x`-interval lies entirely below some `y`-interval. -/
def RLt (x y : Relation Q) : Prop := ∃ b c, b < c ∧ x.Upper b ∧ y.Lower c

theorem RLt.irrefl (x : Relation Q) : ¬ RLt x x := by
  rintro ⟨b, c, hbc, h1, h2⟩
  exact absurd (Lower.le_upper h2 h1) (not_le.2 hbc)

theorem RLt.trans {x y z : Relation Q} (h1 : RLt x y) (h2 : RLt y z) : RLt x z := by
  obtain ⟨b, c, hbc, hx, hy⟩ := h1
  obtain ⟨b', c', hbc', hy', hz⟩ := h2
  have := Lower.le_upper hy hy'
  exact ⟨b, c', by order, hx, hz⟩

theorem RLt.total {x y : Relation Q} (h : x ≠ y) : RLt x y ∨ RLt y x := by
  obtain ⟨a, b, c, d, hdis, hx, -, hy, -⟩ := exists_disjoint_of_ne h
  obtain ⟨a, b, hx, hab, hdis⟩ : ∃ a b, x.rel a b ∧ a ≤ b ∧
      Disjoint (interval a b) (interval c d) := by
    rcases le_total a b with h | h
    · exact ⟨a, b, hx, h, hdis⟩
    · exact ⟨b, a, x.symm hx, h, by rw [interval_comm b a]; exact hdis⟩
  obtain ⟨c, d, hy, hcd, hdis⟩ : ∃ c d, y.rel c d ∧ c ≤ d ∧
      Disjoint (interval a b) (interval c d) := by
    rcases le_total c d with h | h
    · exact ⟨c, d, hy, h, hdis⟩
    · exact ⟨d, c, y.symm hy, h, by rw [interval_comm d c]; exact hdis⟩
  rcases (disjoint_interval_iff_of_le hab hcd).1 hdis with h | h
  · exact Or.inl ⟨b, c, h, ⟨a, hab, hx⟩, ⟨d, hcd, hy⟩⟩
  · exact Or.inr ⟨d, a, h, ⟨c, hcd, hy⟩, ⟨b, hab, hx⟩⟩

/-- The linear order on relations induced by an orientation of the base space. -/
noncomputable instance instLinearOrder : LinearOrder (Relation Q) :=
  haveI : IsStrictTotalOrder (Relation Q) RLt :=
    { trichotomous := fun a b h1 h2 => by
        by_contra h
        rcases RLt.total h with h | h
        · exact h1 h
        · exact h2 h
      irrefl := RLt.irrefl
      trans := fun _ _ _ => RLt.trans }
  linearOrderOfSTO RLt

theorem lt_iff {x y : Relation Q} : x < y ↔ ∃ b c, b < c ∧ x.Upper b ∧ y.Lower c := Iff.rfl

theorem le_iff_lower {x y : Relation Q} : x ≤ y ↔ ∀ a, x.Lower a → y.Lower a := by
  constructor
  · intro h a ha
    rcases eq_or_lt_of_le h with rfl | h
    · exact ha
    obtain ⟨b, c, hbc, hx, hy⟩ := lt_iff.1 h
    have := Lower.le_upper ha hx
    exact hy.anti (by order)
  · intro h
    by_contra hn
    rw [not_le] at hn
    obtain ⟨b, c, hbc, hy, hx⟩ := lt_iff.1 hn
    exact absurd (Lower.le_upper (h c hx) hy) (not_le.2 hbc)

theorem le_iff_upper {x y : Relation Q} : x ≤ y ↔ ∀ b, y.Upper b → x.Upper b := by
  constructor
  · intro h b hb
    rcases eq_or_lt_of_le h with rfl | h
    · exact hb
    obtain ⟨b', c, hbc, hx, hy⟩ := lt_iff.1 h
    have := Lower.le_upper hy hb
    exact hx.mono (by order)
  · intro h
    by_contra hn
    rw [not_le] at hn
    obtain ⟨b, c, hbc, hy, hx⟩ := lt_iff.1 hn
    exact absurd (Lower.le_upper hx (h b hy)) (not_le.2 hbc)

/-- The betweenness of relations is the betweenness of their order. -/
theorem rbet_iff_le {x y z : Relation Q} :
    RBet x y z ↔ (x ≤ y ∧ y ≤ z) ∨ (z ≤ y ∧ y ≤ x) := by
  constructor
  · intro h
    by_contra hn
    have hcases : (y < x ∧ y < z) ∨ (x < y ∧ z < y) := by
      rcases lt_trichotomy x y with h1 | h1 | h1 <;> rcases lt_trichotomy y z with h2 | h2 | h2 <;>
        grind
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨b1, c1, hbc1, hy1, hx⟩ := lt_iff.1 h1
      obtain ⟨b2, c2, hbc2, hy2, hz⟩ := lt_iff.1 h2
      obtain ⟨u1, hu1⟩ := exists_upper x
      obtain ⟨u2, hu2⟩ := exists_upper z
      have hxl : x.Lower (min c1 c2) := hx.anti (min_le_left _ _)
      have hzl : z.Lower (min c1 c2) := hz.anti (min_le_right _ _)
      have hxu : x.Upper (max u1 u2) := hu1.mono (le_max_left _ _)
      have hzu : z.Upper (max u1 u2) := hu2.mono (le_max_right _ _)
      have hy := h _ _ (rel_of_lower_upper hxl hxu) (rel_of_lower_upper hzl hzu)
      have hyl : y.Lower (min c1 c2) := ((rel_iff_of_le (Lower.le_upper hxl hxu)).1 hy).1
      have e1 := Lower.le_upper hyl hy1
      have e2 := Lower.le_upper hyl hy2
      rcases min_choice c1 c2 with hm | hm <;> rw [hm] at e1 e2 <;> order
    · obtain ⟨b1, c1, hbc1, hx, hy1⟩ := lt_iff.1 h1
      obtain ⟨b2, c2, hbc2, hz, hy2⟩ := lt_iff.1 h2
      obtain ⟨l1, hl1⟩ := exists_lower x
      obtain ⟨l2, hl2⟩ := exists_lower z
      have hxu : x.Upper (max b1 b2) := hx.mono (le_max_left _ _)
      have hzu : z.Upper (max b1 b2) := hz.mono (le_max_right _ _)
      have hxl : x.Lower (min l1 l2) := hl1.anti (min_le_left _ _)
      have hzl : z.Lower (min l1 l2) := hl2.anti (min_le_right _ _)
      have hy := h _ _ (rel_of_lower_upper hxl hxu) (rel_of_lower_upper hzl hzu)
      have hyu : y.Upper (max b1 b2) := ((rel_iff_of_le (Lower.le_upper hxl hxu)).1 hy).2
      have e1 := Lower.le_upper hy1 hyu
      have e2 := Lower.le_upper hy2 hyu
      rcases max_choice b1 b2 with hm | hm <;> rw [hm] at e1 e2 <;> order
  · intro h a b hx hz
    have key : ∀ a b, a ≤ b → x.rel a b → z.rel a b → y.rel a b := by
      intro a b hab hx hz
      rw [rel_iff_of_le hab] at hx hz ⊢
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨le_iff_lower.1 h1 a hx.1, le_iff_upper.1 h2 b hz.2⟩
      · exact ⟨le_iff_lower.1 h1 a hz.1, le_iff_upper.1 h2 b hx.2⟩
    rcases le_total a b with hab | hab
    · exact key a b hab hx hz
    · exact y.symm (key b a hab (x.symm hx) (z.symm hz))

theorem ofPoint_lower {q a : Q} : (ofPoint q).Lower a ↔ a ≤ q := by
  constructor
  · rintro ⟨b, hab, h⟩
    rw [ofPoint_rel, bet_iff_le] at h
    grind
  · intro h
    exact ⟨q, h, by rw [ofPoint_rel]; exact bet_right a q⟩

theorem ofPoint_upper {q b : Q} : (ofPoint q).Upper b ↔ q ≤ b := by
  constructor
  · rintro ⟨a, hab, h⟩
    rw [ofPoint_rel, bet_iff_le] at h
    grind
  · intro h
    exact ⟨q, h, by rw [ofPoint_rel]; exact bet_left q b⟩

/-- `q ↦ q̄` preserves the order. -/
theorem ofPoint_lt_ofPoint {p q : Q} : ofPoint p < ofPoint q ↔ p < q := by
  rw [lt_iff]
  simp only [ofPoint_lower, ofPoint_upper]
  constructor
  · rintro ⟨b, c, h1, h2, h3⟩; order
  · intro h; exact ⟨p, q, h, le_rfl, le_rfl⟩

theorem ofPoint_le_ofPoint {p q : Q} : ofPoint p ≤ ofPoint q ↔ p ≤ q := by
  rw [← not_lt, ← not_lt, ofPoint_lt_ofPoint]

/-- `a` is a lower end of `x` exactly when `ā ≤ x`. -/
theorem lower_iff {x : Relation Q} {a : Q} : x.Lower a ↔ ofPoint a ≤ x := by
  rw [le_iff_lower]
  constructor
  · intro h c hc
    exact h.anti (ofPoint_lower.1 hc)
  · intro h
    exact h a (ofPoint_lower.2 le_rfl)

/-- `b` is an upper end of `x` exactly when `x ≤ b̄`. -/
theorem upper_iff {x : Relation Q} {b : Q} : x.Upper b ↔ x ≤ ofPoint b := by
  rw [le_iff_upper]
  constructor
  · intro h c hc
    exact h.mono (ofPoint_upper.1 hc)
  · intro h
    exact h b (ofPoint_upper.2 le_rfl)

/-- For `a ≤ b`, `a ∣ b` is an `x`-interval exactly when `ā ≤ x ≤ b̄`. -/
theorem rel_iff_le_of_le {x : Relation Q} {a b : Q} (hab : a ≤ b) :
    x.rel a b ↔ ofPoint a ≤ x ∧ x ≤ ofPoint b := by
  rw [rel_iff_of_le hab, lower_iff, upper_iff]

/-- Between two relations there is a rooted one. -/
theorem exists_ofPoint_between {x z : Relation Q} (h : x < z) :
    ∃ q, x < ofPoint q ∧ ofPoint q < z := by
  obtain ⟨b, c, hbc, hx, hz⟩ := lt_iff.1 h
  obtain ⟨q, hq1, hq2⟩ := exists_between hbc
  exact ⟨q, lt_of_le_of_lt (upper_iff.1 hx) (ofPoint_lt_ofPoint.2 hq1),
    lt_of_lt_of_le (ofPoint_lt_ofPoint.2 hq2) (lower_iff.1 hz)⟩

/-- Disjoint intervals of two relations compare the relations: the order of the relations is
the order of any points chosen from the intervals. -/
theorem lt_iff_of_disjoint {x y : Relation Q} {I J : Q × Q} {p q : Q} (hx : x.rel I.1 I.2)
    (hy : y.rel J.1 J.2) (hdis : Disjoint (interval I.1 I.2) (interval J.1 J.2))
    (hp : Bet I.1 p I.2) (hq : Bet J.1 q J.2) : (x < y ↔ p < q) ∧ (y < x ↔ q < p) := by
  obtain ⟨a, b, hx, hab, hdis, hp⟩ : ∃ a b, x.rel a b ∧ a ≤ b ∧
      Disjoint (interval a b) (interval J.1 J.2) ∧ (a ≤ p ∧ p ≤ b) := by
    rw [bet_iff_le] at hp
    rcases le_total I.1 I.2 with h | h
    · exact ⟨I.1, I.2, hx, h, hdis, by grind⟩
    · exact ⟨I.2, I.1, x.symm hx, h, by rw [interval_comm I.2 I.1]; exact hdis, by grind⟩
  obtain ⟨c, d, hy, hcd, hdis, hq⟩ : ∃ c d, y.rel c d ∧ c ≤ d ∧
      Disjoint (interval a b) (interval c d) ∧ (c ≤ q ∧ q ≤ d) := by
    rw [bet_iff_le] at hq
    rcases le_total J.1 J.2 with h | h
    · exact ⟨J.1, J.2, hy, h, hdis, by grind⟩
    · exact ⟨J.2, J.1, y.symm hy, h, by rw [interval_comm J.2 J.1]; exact hdis, by grind⟩
  rcases (disjoint_interval_iff_of_le hab hcd).1 hdis with h | h
  · have h1 : x < y := lt_iff.2 ⟨b, c, h, ⟨a, hab, hx⟩, ⟨d, hcd, hy⟩⟩
    have h2 : p < q := by order
    exact ⟨⟨fun _ => h2, fun _ => h1⟩, ⟨fun h' => absurd h1 (lt_asymm h'),
      fun h' => absurd h2 (lt_asymm h')⟩⟩
  · have h1 : y < x := lt_iff.2 ⟨d, a, h, ⟨c, hcd, hy⟩, ⟨b, hab, hx⟩⟩
    have h2 : q < p := by order
    exact ⟨⟨fun h' => absurd h1 (lt_asymm h'), fun h' => absurd h2 (lt_asymm h')⟩,
      ⟨fun _ => h2, fun _ => h1⟩⟩

end Relation

end OrientedToolkit

/-! ## `Q̄` is a linear dense betweenness space -/

variable [DenseBetweenness Q]

/-- Theorem 2(c): the relations form a linear betweenness space, with the middle of three
distinct relations being the one between the other two. -/
theorem Relation.rbet_rep : ∃ _ : LinearOrder (Relation Q), ∀ a b c : Relation Q,
    RBet a b c ↔ (a ≤ b ∧ b ≤ c) ∨ (c ≤ b ∧ b ≤ a) := by
  obtain ⟨_, _⟩ := exists_oriented Q
  exact ⟨inferInstance, fun _ _ _ => Relation.rbet_iff_le⟩

theorem Relation.exists_pair_ne : ∃ x y : Relation Q, x ≠ y := by
  obtain ⟨u, v, huv⟩ := LinearBetweenness.exists_pair (Q := Q)
  exact ⟨Relation.ofPoint u, Relation.ofPoint v, fun h => huv (Relation.ofPoint_injective h)⟩

noncomputable instance Relation.instLinearBetweenness : LinearBetweenness (Relation Q) :=
  LinearBetweenness.ofRep RBet Relation.rbet_rep Relation.exists_pair_ne

/-- Betweenness in `Q̄` is the interval-defined betweenness of relations. -/
theorem Relation.bet_iff_rbet {x y z : Relation Q} : Bet x y z ↔ RBet x y z :=
  LinearBetweenness.ofRep_bet RBet Relation.rbet_rep Relation.exists_pair_ne x y z

/-- For an orientation of `Q`, the induced order on `Q̄` is an orientation of `Q̄`. -/
instance Relation.instOriented [LinearOrder Q] [Oriented Q] : Oriented (Relation Q) :=
  Oriented.of_bet fun _ _ _ => by rw [Relation.bet_iff_rbet, Relation.rbet_iff_le]

namespace Relation

/-- Theorem 2(b). -/
theorem rbet_left (x z : Relation Q) : RBet x x z := fun _ _ h _ => h

theorem eq_of_rbet_same {x y : Relation Q} (h : RBet x y x) : y = x :=
  (bet_iff_rbet.2 h).eq_of_same

/-- Theorem 2(d), first part: `q ↦ q̄` preserves and reflects betweenness. -/
theorem bet_ofPoint_iff {p q r : Q} : Bet (ofPoint p) (ofPoint q) (ofPoint r) ↔ Bet p q r := by
  obtain ⟨_, _⟩ := exists_oriented Q
  simp only [bet_iff_le, ofPoint_le_ofPoint]

theorem sbet_ofPoint_iff {p q r : Q} :
    SBet (ofPoint p) (ofPoint q) (ofPoint r) ↔ SBet p q r := by
  obtain ⟨_, _⟩ := exists_oriented Q
  simp only [sbet_iff_lt, ofPoint_lt_ofPoint]

/-- Theorem 2(d), second part: `a ∣ b` is an `x`-interval exactly when `ā ∣ x ∣ b̄`. -/
theorem rel_iff_bet {x : Relation Q} {a b : Q} : x.rel a b ↔ Bet (ofPoint a) x (ofPoint b) := by
  obtain ⟨_, _, hab⟩ := exists_oriented_le a b
  rw [rel_iff_le_of_le hab, bet_iff_le]
  constructor
  · exact Or.inl
  · rintro (h | h)
    · exact h
    · have : ofPoint b ≤ ofPoint a := h.1.trans h.2
      have hba := ofPoint_le_ofPoint.1 this
      have : a = b := le_antisymm hab hba
      subst this
      exact h

/-- Theorem 2(e): between two distinct relations there is a rooted relation strictly between
them. -/
theorem exists_ofPoint_sbet {x z : Relation Q} (h : x ≠ z) : ∃ q, SBet x (ofPoint q) z := by
  obtain ⟨_, _⟩ := exists_oriented Q
  simp only [sbet_iff_lt]
  rcases lt_or_gt_of_ne h with h | h
  · obtain ⟨q, h1, h2⟩ := exists_ofPoint_between h
    exact ⟨q, Or.inl ⟨h1, h2⟩⟩
  · obtain ⟨q, h1, h2⟩ := exists_ofPoint_between h
    exact ⟨q, Or.inr ⟨h1, h2⟩⟩

/-- Theorem 2(c), density: `Q̄` is dense. -/
instance instDenseBetweenness : DenseBetweenness (Relation Q) :=
  ⟨fun h => by obtain ⟨q, hq⟩ := exists_ofPoint_sbet h; exact ⟨_, hq⟩⟩

/-- Theorem 2(a): for distinct relations with pairwise disjoint intervals, betweenness of the
relations is betweenness of any points chosen from those intervals. -/
theorem bet_iff_of_disjoint {x y z : Relation Q} {Ix Iy Iz : Q × Q}
    (hx : x.rel Ix.1 Ix.2) (hy : y.rel Iy.1 Iy.2) (hz : z.rel Iz.1 Iz.2)
    (hxy : Disjoint (interval Ix.1 Ix.2) (interval Iy.1 Iy.2))
    (hxz : Disjoint (interval Ix.1 Ix.2) (interval Iz.1 Iz.2))
    (hyz : Disjoint (interval Iy.1 Iy.2) (interval Iz.1 Iz.2))
    {p q r : Q} (hp : Bet Ix.1 p Ix.2) (hq : Bet Iy.1 q Iy.2) (hr : Bet Iz.1 r Iz.2) :
    Bet x y z ↔ Bet p q r := by
  obtain ⟨_, _⟩ := exists_oriented Q
  have key : ∀ (x y : Relation Q) (I J : Q × Q) (p q : Q), x.rel I.1 I.2 → y.rel J.1 J.2 →
      Disjoint (interval I.1 I.2) (interval J.1 J.2) → Bet I.1 p I.2 → Bet J.1 q J.2 →
      ((x < y ↔ p < q) ∧ (y < x ↔ q < p)) :=
    fun x y I J p q hx hy hdis hp hq => lt_iff_of_disjoint hx hy hdis hp hq
  have k1 := key x y Ix Iy p q hx hy hxy hp hq
  have k2 := key x z Ix Iz p r hx hz hxz hp hr
  have k3 := key y z Iy Iz q r hy hz hyz hq hr
  simp only [bet_iff_le, le_iff_lt_or_eq]
  have e1 : x = y → False := fun h => by
    subst h
    obtain ⟨m, hm1, hm2⟩ := x.inter_nonempty hx hy
    exact Set.disjoint_left.1 hxy hm1 hm2
  have e2 : y = z → False := fun h => by
    subst h
    obtain ⟨m, hm1, hm2⟩ := y.inter_nonempty hy hz
    exact Set.disjoint_left.1 hyz hm1 hm2
  have e3 : p = q → False := fun h => Set.disjoint_left.1 hxy hp (h ▸ hq)
  have e4 : q = r → False := fun h => Set.disjoint_left.1 hyz hq (h ▸ hr)
  grind

end Relation

end DedekindRelations
