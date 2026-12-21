import DedekindRelations.Chains

/-!
# Betweenness relations and their basic structure (Sections 3 and 4 of the paper)
-/

namespace DedekindRelations

open Classical

variable {Q : Type*} [LinearBetweenness Q]

/-- A four-entry chain `c ∣ a ∣ b ∣ d`, unpacked. -/
theorem betChain_four {c a b d : Q} :
    BetChain [c, a, b, d] ↔ Bet c a b ∧ Bet c a d ∧ Bet c b d ∧ Bet a b d := by
  constructor
  · intro h
    exact ⟨h _ _ _ (by simp), h _ _ _ (by simp), h _ _ _ (by simp), h _ _ _ (by simp)⟩
  · rintro ⟨h1, h2, h3, h4⟩ x y z hs
    simp only [List.sublist_cons_iff] at hs
    simp at hs
    grind

/-- Exactly one of three propositions holds. -/
def ExactlyOne (p q r : Prop) : Prop := (p ∧ ¬ q ∧ ¬ r) ∨ (¬ p ∧ q ∧ ¬ r) ∨ (¬ p ∧ ¬ q ∧ r)

/-! ## The five properties -/

namespace Rel

/-- The relation is symmetric. -/
def Symm (r : Q → Q → Prop) : Prop := ∀ ⦃a b⦄, r a b → r b a

/-- Existence. There exist `a` and `b` with `a ∣ₓ b`. -/
def Existence (r : Q → Q → Prop) : Prop := ∃ a b, r a b

/-- Separation. If `a ∣ₓ b` and `a ∤ c ∤ b`, then exactly one of the following holds:
`a ∣ₓ c` and not `c ∣ₓ b`; `c ∣ₓ b` and not `a ∣ₓ c`; `c ∣ₓ c`. -/
def Separation (r : Q → Q → Prop) : Prop :=
  ∀ a b c, r a b → SBet a c b → ExactlyOne (r a c ∧ ¬ r c b) (r c b ∧ ¬ r a c) (r c c)

/-- Consistency. If `c ∣ a ∣ b ∣ d` and `a ∣ₓ b`, then `c ∣ₓ d`. -/
def Consistency (r : Q → Q → Prop) : Prop := ∀ a b c d, BetChain [c, a, b, d] → r a b → r c d

/-- Singular. If `c ∣ₓ c` and `d ∣ₓ d`, then `c = d`. -/
def Singular (r : Q → Q → Prop) : Prop := ∀ c d, r c c → r d d → c = d

/-- Inward. If not `a ∣ₓ a` and `a ∣ₓ b`, there is `c ≠ a` between `a` and `b` with
`c ∣ₓ b`. -/
def Inward (r : Q → Q → Prop) : Prop := ∀ a b, ¬ r a a → r a b → ∃ c, c ≠ a ∧ Bet a c b ∧ r c b

/-- Closed (Proposition 4.2): a non-root is excluded by some `x`-interval. -/
def Closed (r : Q → Q → Prop) : Prop := ∀ a, ¬ r a a → ∃ c d, r c d ∧ a ∉ interval c d

end Rel

/-- A `Q`-betweenness relation: a symmetric relation with the five properties. -/
structure IsBetRel (r : Q → Q → Prop) : Prop where
  symm : Rel.Symm r
  existence : Rel.Existence r
  separation : Rel.Separation r
  consistency : Rel.Consistency r
  singular : Rel.Singular r
  inward : Rel.Inward r

/-- The set `Q̄` of `Q`-betweenness relations. -/
@[ext] structure Relation (Q : Type*) [LinearBetweenness Q] where
  /-- `x.rel a b` is the paper's `a ∣ₓ b`: the interval `a ∣ b` is an `x`-interval. -/
  rel : Q → Q → Prop
  isBetRel : IsBetRel rel

/-- `q` is a root of the relation. -/
def Relation.IsRoot (x : Relation Q) (q : Q) : Prop := x.rel q q

/-- The relation has a root. -/
def Relation.Rooted (x : Relation Q) : Prop := ∃ q, x.IsRoot q

/-! ## Order-form helpers (proof devices) -/

section Helpers

variable [LinearOrder Q] [Oriented Q] {r : Q → Q → Prop}

theorem Rel.cons_le (hsym : Rel.Symm r) (hcons : Rel.Consistency r) {a b c d : Q} (h : r a b)
    (h1 : c ≤ a) (h2 : c ≤ b) (h3 : a ≤ d) (h4 : b ≤ d) : r c d := by
  rcases le_total a b with hab | hab
  · refine hcons a b c d (betChain_four.2 ?_) h
    simp only [bet_iff_le]; grind
  · refine hcons b a c d (betChain_four.2 ?_) (hsym h)
    simp only [bet_iff_le]; grind

theorem Rel.sep_lt (hsep : Rel.Separation r) {a b c : Q} (h : r a b) (h1 : a < c) (h2 : c < b) :
    (r a c ∧ ¬ r c b) ∨ (r c b ∧ ¬ r a c) ∨ r c c := by
  have := hsep a b c h (sbet_iff_lt.2 (Or.inl ⟨h1, h2⟩))
  unfold ExactlyOne at this
  tauto

theorem Rel.mono_le (hsym : Rel.Symm r) (hcons : Rel.Consistency r) {e f c b : Q} (h : r e f)
    (hef : e ≤ f) (h' : (c ≤ e ∧ f ≤ b) ∨ (b ≤ e ∧ f ≤ c)) : r c b := by
  rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Rel.cons_le hsym hcons h h1 (h1.trans hef) (hef.trans h2) h2
  · exact hsym (Rel.cons_le hsym hcons h h1 (h1.trans hef) (hef.trans h2) h2)

theorem Rel.touch_le (hsym : Rel.Symm r) (hsep : Rel.Separation r) (hcons : Rel.Consistency r)
    {a p b : Q} (h1 : r a p) (h2 : r p b) (hap : a ≤ p) (hpb : p ≤ b) : r p p := by
  rcases eq_or_lt_of_le hap with rfl | hap'
  · exact h1
  rcases eq_or_lt_of_le hpb with rfl | hpb'
  · exact h2
  have hab : r a b := Rel.cons_le hsym hcons h1 le_rfl hap (hap.trans hpb) hpb
  rcases Rel.sep_lt hsep hab hap' hpb' with h | h | h
  · exact absurd h2 h.2
  · exact absurd h1 h.2
  · exact h

instance [DenseBetweenness Q] : DenselyOrdered Q := ⟨fun x y hxy => by
  obtain ⟨c, hc⟩ := exists_sbet hxy.ne
  rw [sbet_iff_lt] at hc
  exact ⟨c, by grind⟩⟩

theorem Rel.inter_aux [DenseBetweenness Q] (hsym : Rel.Symm r) (hsep : Rel.Separation r)
    (hcons : Rel.Consistency r) (hsing : Rel.Singular r) {a b c d : Q} (hab : r a b)
    (hcd : r c d) (h1 : a ≤ b) (h2 : c ≤ d) (h3 : a ≤ c) :
    ∃ f, (f = b ∨ f = d) ∧ f ≤ b ∧ f ≤ d ∧ c ≤ f ∧ r c f := by
  by_cases hdb : d ≤ b
  · exact ⟨d, Or.inr rfl, hdb, le_rfl, h2, hcd⟩
  rw [not_le] at hdb
  refine ⟨b, Or.inl rfl, le_rfl, hdb.le, ?_⟩
  rcases lt_trichotomy b c with hbc | hbc | hbc
  · exfalso
    obtain ⟨m, hm1, hm2⟩ := exists_between hbc
    obtain ⟨n, hn1, hn2⟩ := exists_between hm2
    have rm : r m m := Rel.touch_le hsym hsep hcons
      (Rel.cons_le hsym hcons hab le_rfl h1 (by order) hm1.le)
      (Rel.cons_le hsym hcons hcd hm2.le (by order) (by order) le_rfl) (by order) (by order)
    have rn : r n n := Rel.touch_le hsym hsep hcons
      (Rel.cons_le hsym hcons hab le_rfl h1 (by order) (by order))
      (Rel.cons_le hsym hcons hcd hn2.le (by order) (by order) le_rfl) (by order) (by order)
    exact absurd (hsing m n rm rn) hn1.ne
  · subst hbc
    exact ⟨le_rfl, Rel.touch_le hsym hsep hcons hab hcd h1 h2⟩
  · refine ⟨hbc.le, ?_⟩
    rcases eq_or_lt_of_le h3 with rfl | hac
    · exact hab
    rcases Rel.sep_lt hsep hab hac hbc with h | h | h
    · have hcc : r c c := Rel.touch_le hsym hsep hcons h.1 hcd hac.le h2
      exact absurd (Rel.cons_le hsym hcons hcc le_rfl le_rfl hbc.le hbc.le) h.2
    · exact h.1
    · exact Rel.cons_le hsym hcons h le_rfl le_rfl hbc.le hbc.le

/-- Intersection, for sorted intervals: the intersection of `[a, b]` and `[c, d]` is an
`x`-interval `[e, f]`. -/
theorem Rel.inter_sorted [DenseBetweenness Q] (hsym : Rel.Symm r) (hsep : Rel.Separation r)
    (hcons : Rel.Consistency r) (hsing : Rel.Singular r) {a b c d : Q} (hab : r a b)
    (hcd : r c d) (h1 : a ≤ b) (h2 : c ≤ d) :
    ∃ e f, e ≤ f ∧ r e f ∧ (e = a ∨ e = c) ∧ a ≤ e ∧ c ≤ e ∧ (f = b ∨ f = d) ∧ f ≤ b ∧ f ≤ d := by
  rcases le_total a c with h3 | h3
  · obtain ⟨f, hf, hfb, hfd, hcf, hr⟩ := Rel.inter_aux hsym hsep hcons hsing hab hcd h1 h2 h3
    exact ⟨c, f, hcf, hr, Or.inr rfl, h3, le_rfl, hf, hfb, hfd⟩
  · obtain ⟨f, hf, hfd, hfb, haf, hr⟩ := Rel.inter_aux hsym hsep hcons hsing hcd hab h2 h1 h3
    exact ⟨a, f, haf, hr, Or.inl rfl, le_rfl, h3, hf.symm, hfb, hfd⟩

end Helpers

/-! ## Basic structure, for symmetric relations with some of the properties -/

section Raw

variable {r : Q → Q → Prop}

/-- Lemma 4.2 (Touching): if `a ∣ₓ p`, `p ∣ₓ b` and `a ∣ p ∣ b`, then `p` is a root. -/
theorem Rel.touching (hsym : Rel.Symm r) (hsep : Rel.Separation r) (hcons : Rel.Consistency r)
    {a p b : Q} (h1 : r a p) (h2 : r p b) (h : Bet a p b) : r p p := by
  obtain ⟨_, _⟩ := exists_oriented Q
  rw [bet_iff_le] at h
  rcases h with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact Rel.touch_le hsym hsep hcons h1 h2 h3 h4
  · exact Rel.touch_le hsym hsep hcons (hsym h2) (hsym h1) h3 h4

/-- Proposition 4.1 (Intersection), first part: two `x`-intervals intersect in an `x`-interval.
Uses only Separation, Consistency and Singular. -/
theorem Rel.intersection [DenseBetweenness Q] (hsym : Rel.Symm r) (hsep : Rel.Separation r)
    (hcons : Rel.Consistency r) (hsing : Rel.Singular r) {a b c d : Q} (hab : r a b)
    (hcd : r c d) : ∃ e f, r e f ∧ interval e f = interval a b ∩ interval c d := by
  obtain ⟨_, _, h1⟩ := exists_oriented_le a b
  have key : ∀ c d : Q, r c d → c ≤ d →
      ∃ e f, r e f ∧ interval e f = interval a b ∩ interval c d := by
    intro c d hcd h2
    obtain ⟨e, f, hef, hr, he, hae, hce, hf, hfb, hfd⟩ :=
      Rel.inter_sorted hsym hsep hcons hsing hab hcd h1 h2
    refine ⟨e, f, hr, ?_⟩
    ext m
    simp only [mem_interval, Set.mem_inter_iff, bet_iff_le]
    grind
  rcases le_total c d with h2 | h2
  · exact key c d hcd h2
  · obtain ⟨e, f, hr, he⟩ := key d c (hsym hcd) h2
    exact ⟨e, f, hr, by rw [he, interval_comm d c]⟩

/-- Proposition 4.1 (Intersection), second part: if also `{a, c} ∣ {b, d}`, then `c ∣ₓ b` and
`a ∣ₓ d`. -/
theorem Rel.intersection_cross [DenseBetweenness Q] (hsym : Rel.Symm r)
    (hsep : Rel.Separation r) (hcons : Rel.Consistency r) (hsing : Rel.Singular r)
    {a b c d : Q} (hab : r a b) (hcd : r c d) (h : SetBet {a, c} {b, d}) : r c b ∧ r a d := by
  obtain ⟨_, _, h1⟩ := exists_oriented_le a b
  obtain ⟨hA, hB, hC⟩ := h
  have hA1 := hA a (by simp) b (by simp) d (by simp)
  have hA2 := hA c (by simp) b (by simp) d (by simp)
  have hA3 := hA a (by simp) d (by simp) b (by simp)
  have hA4 := hA c (by simp) d (by simp) b (by simp)
  have hB1 := hB b (by simp) a (by simp) c (by simp)
  have hB2 := hB d (by simp) a (by simp) c (by simp)
  have hB3 := hB b (by simp) c (by simp) a (by simp)
  have hB4 := hB d (by simp) c (by simp) a (by simp)
  have hC1 : (a = b ∨ a = d) → (c = b ∨ c = d) → a = c := fun h1 h2 =>
    hC ⟨by simp, by simpa using h1⟩ ⟨by simp, by simpa using h2⟩
  simp only [sbet_iff_lt] at hA1 hA2 hA3 hA4 hB1 hB2 hB3 hB4
  rcases le_total c d with h2 | h2
  · obtain ⟨e, f, hef, hr, he, hae, hce, hf, hfb, hfd⟩ :=
      Rel.inter_sorted hsym hsep hcons hsing hab hcd h1 h2
    refine ⟨Rel.mono_le hsym hcons hr hef ?_, Rel.mono_le hsym hcons hr hef ?_⟩ <;> grind
  · obtain ⟨e, f, hef, hr, he, hae, hde, hf, hfb, hfc⟩ :=
      Rel.inter_sorted hsym hsep hcons hsing hab (hsym hcd) h1 h2
    refine ⟨Rel.mono_le hsym hcons hr hef ?_, Rel.mono_le hsym hcons hr hef ?_⟩ <;> grind

/-- Proposition 4.2 (Closed), from Existence, Separation and Inward. -/
theorem Rel.closed_of_inward (hsym : Rel.Symm r) (hex : Rel.Existence r)
    (hsep : Rel.Separation r) (hinw : Rel.Inward r) : Rel.Closed r := by
  intro a ha
  obtain ⟨u, v, huv⟩ := hex
  by_cases hin : a ∈ interval u v
  swap
  · exact ⟨u, v, huv, hin⟩
  obtain ⟨w, hw⟩ : ∃ w, r a w := by
    by_cases hau : a = u
    · exact ⟨v, hau ▸ huv⟩
    by_cases hav : a = v
    · exact ⟨u, hav ▸ hsym huv⟩
    have hs : SBet u a v := sbet_iff_bet.2 ⟨hin, Ne.symm hau, hav⟩
    have := hsep u v a huv hs
    unfold ExactlyOne at this
    rcases this with h | h | h
    · exact ⟨u, hsym h.1.1⟩
    · exact ⟨v, h.2.1.1⟩
    · exact absurd h.2.2 ha
  obtain ⟨c, hca, hbet, hcw⟩ := hinw a w ha hw
  refine ⟨c, w, hcw, ?_⟩
  obtain ⟨_, _⟩ := exists_oriented Q
  simp only [mem_interval, bet_iff_le] at hbet ⊢
  grind

/-- Lemma 4.3, the other direction: Closed implies Inward, given Separation, Consistency and
Singular. -/
theorem Rel.inward_of_closed [DenseBetweenness Q] (hsym : Rel.Symm r)
    (hsep : Rel.Separation r) (hcons : Rel.Consistency r) (hsing : Rel.Singular r)
    (hcl : Rel.Closed r) : Rel.Inward r := by
  intro a b ha hab
  obtain ⟨c, d, hcd, hac⟩ := hcl a ha
  obtain ⟨e, f, hef, heq⟩ := Rel.intersection hsym hsep hcons hsing hab hcd
  have he : e ∈ interval a b ∩ interval c d := heq ▸ left_mem_interval e f
  have hf : f ∈ interval a b ∩ interval c d := heq ▸ right_mem_interval e f
  have hea : e ≠ a := fun h => hac (h ▸ he.2)
  have hfa : f ≠ a := fun h => hac (h ▸ hf.2)
  obtain ⟨_, _, h1⟩ := exists_oriented_le a b
  have he1 := he.1
  have hf1 := hf.1
  simp only [mem_interval, bet_iff_le] at he1 hf1 ⊢
  rcases le_total e f with h | h
  · exact ⟨e, hea, by grind, Rel.cons_le hsym hcons hef le_rfl h (by grind) (by grind)⟩
  · exact ⟨f, hfa, by grind, Rel.cons_le hsym hcons (hsym hef) le_rfl h (by grind) (by grind)⟩

/-- Lemma 4.3: for a symmetric relation satisfying Existence, Separation, Consistency and
Singular, Closed and Inward are equivalent. -/
theorem Rel.closed_iff_inward [DenseBetweenness Q] (hsym : Rel.Symm r) (hex : Rel.Existence r)
    (hsep : Rel.Separation r) (hcons : Rel.Consistency r) (hsing : Rel.Singular r) :
    Rel.Closed r ↔ Rel.Inward r :=
  ⟨Rel.inward_of_closed hsym hsep hcons hsing, Rel.closed_of_inward hsym hex hsep⟩

end Raw

/-! ## Basic structure of a relation -/

namespace Relation

variable (x : Relation Q)

theorem symm {a b : Q} (h : x.rel a b) : x.rel b a := x.isBetRel.symm h

theorem rel_comm {a b : Q} : x.rel a b ↔ x.rel b a := ⟨x.symm, x.symm⟩

/-- Consistency in interval form: an interval containing an `x`-interval is an `x`-interval. -/
theorem mono {a b c d : Q} (h : x.rel a b) (hsub : interval a b ⊆ interval c d) : x.rel c d := by
  have ha : Bet c a d := hsub (left_mem_interval a b)
  have hb : Bet c b d := hsub (right_mem_interval a b)
  obtain ⟨_, _, h1⟩ := exists_oriented_le c d
  rw [bet_iff_le] at ha hb
  exact Rel.cons_le x.isBetRel.symm x.isBetRel.consistency h (by grind) (by grind) (by grind)
    (by grind)

/-- The root of a relation is unique. -/
theorem root_unique {p q : Q} (hp : x.IsRoot p) (hq : x.IsRoot q) : p = q :=
  x.isBetRel.singular p q hp hq

/-- Every interval containing the root is an `x`-interval. -/
theorem rel_of_root {q a b : Q} (hq : x.IsRoot q) (h : Bet a q b) : x.rel a b :=
  x.mono hq (by rw [interval_self]; exact Set.singleton_subset_iff.2 h)

/-- Inward applied twice: if `a ∣ₓ b` and neither end is a root, there is `c ∣ₓ d` with
`a ∤ c ∣ d ∤ b`. -/
theorem inward_twice {a b : Q} (h : x.rel a b) (ha : ¬ x.IsRoot a) (hb : ¬ x.IsRoot b) :
    ∃ c d, x.rel c d ∧ a ≠ c ∧ d ≠ b ∧ BetChain [a, c, d, b] := by
  obtain ⟨c, hca, hbc, hcb⟩ := x.isBetRel.inward a b ha h
  obtain ⟨d, hdb, hbd, hdc⟩ := x.isBetRel.inward b c hb (x.symm hcb)
  refine ⟨c, d, x.symm hdc, Ne.symm hca, hdb, betChain_four.2 ?_⟩
  obtain ⟨_, _⟩ := exists_oriented Q
  simp only [bet_iff_le] at *
  grind

/-- Any interval is contained in an `x`-interval. -/
theorem exists_rel_superset (a b : Q) : ∃ c d, x.rel c d ∧ interval a b ⊆ interval c d := by
  obtain ⟨u, v, huv⟩ := x.isBetRel.existence
  obtain ⟨_, _⟩ := exists_oriented Q
  refine ⟨min (min a b) (min u v), max (max a b) (max u v), ?_, ?_⟩
  · exact Rel.cons_le x.isBetRel.symm x.isBetRel.consistency huv (by simp) (by simp) (by simp)
      (by simp)
  · apply interval_subset_interval <;> simp [bet_iff_le]

/-- Lemma 4.1: for any interval `a ∣ b` there is `v` with either `a ∣ₓ v` and `a ∣ b ∣ v`, or
`b ∣ₓ v` and `b ∣ a ∣ v`. -/
theorem exists_rel_from (a b : Q) :
    ∃ v, (x.rel a v ∧ Bet a b v) ∨ (x.rel b v ∧ Bet b a v) := by
  obtain ⟨u, v, huv⟩ := x.isBetRel.existence
  obtain ⟨_, _, hab⟩ := exists_oriented_le a b
  have hs := x.isBetRel.symm
  have hc := x.isBetRel.consistency
  obtain ⟨u, v, huv, huv'⟩ : ∃ u v, x.rel u v ∧ u ≤ v := by
    rcases le_total u v with h | h
    · exact ⟨u, v, huv, h⟩
    · exact ⟨v, u, x.symm huv, h⟩
  simp only [bet_iff_le]
  by_cases h1 : a ≤ u
  · exact ⟨max b v, Or.inl ⟨Rel.cons_le hs hc huv h1 (by order) (le_max_of_le_right huv') (le_max_right _ _),
      Or.inl ⟨hab, le_max_left _ _⟩⟩⟩
  rw [not_le] at h1
  by_cases h2 : v ≤ b
  · exact ⟨u, Or.inr ⟨hs (Rel.cons_le hs hc huv le_rfl huv' (by order) h2),
      Or.inr ⟨h1.le, hab⟩⟩⟩
  rw [not_le] at h2
  rcases eq_or_lt_of_le hab with rfl | hab'
  · rcases Rel.sep_lt x.isBetRel.separation huv h1 h2 with h | h | h
    · exact ⟨u, Or.inl ⟨x.symm h.1, Or.inr ⟨h1.le, le_rfl⟩⟩⟩
    · exact ⟨v, Or.inl ⟨h.1, Or.inl ⟨le_rfl, h2.le⟩⟩⟩
    · exact ⟨a, Or.inl ⟨h, Or.inl ⟨le_rfl, le_rfl⟩⟩⟩
  rcases Rel.sep_lt x.isBetRel.separation huv h1 (by order) with h | h | h
  · exact ⟨u, Or.inr ⟨hs (Rel.cons_le hs hc h.1 le_rfl h1.le (by order) hab), Or.inr ⟨h1.le, hab⟩⟩⟩
  · exact ⟨v, Or.inl ⟨h.1, Or.inl ⟨hab, h2.le⟩⟩⟩
  · exact ⟨v, Or.inl ⟨Rel.cons_le hs hc h le_rfl le_rfl (by order) (by order),
      Or.inl ⟨hab, h2.le⟩⟩⟩

/-- Lemma 4.2 (Touching). -/
theorem touching {a p b : Q} (h1 : x.rel a p) (h2 : x.rel p b) (h : Bet a p b) : x.IsRoot p :=
  Rel.touching x.isBetRel.symm x.isBetRel.separation x.isBetRel.consistency h1 h2 h

variable [DenseBetweenness Q]

/-- Proposition 4.1 (Intersection): two `x`-intervals intersect in an `x`-interval. -/
theorem intersection {a b c d : Q} (hab : x.rel a b) (hcd : x.rel c d) :
    ∃ e f, x.rel e f ∧ interval e f = interval a b ∩ interval c d :=
  Rel.intersection x.isBetRel.symm x.isBetRel.separation x.isBetRel.consistency
    x.isBetRel.singular hab hcd

/-- Proposition 4.1, second part. -/
theorem intersection_cross {a b c d : Q} (hab : x.rel a b) (hcd : x.rel c d)
    (h : SetBet {a, c} {b, d}) : x.rel c b ∧ x.rel a d :=
  Rel.intersection_cross x.isBetRel.symm x.isBetRel.separation x.isBetRel.consistency
    x.isBetRel.singular hab hcd h

/-- Two `x`-intervals meet. -/
theorem inter_nonempty {a b c d : Q} (hab : x.rel a b) (hcd : x.rel c d) :
    (interval a b ∩ interval c d).Nonempty := by
  obtain ⟨e, f, -, h⟩ := x.intersection hab hcd
  exact ⟨e, h ▸ left_mem_interval e f⟩

/-- Corollary 4.1(a): the root lies in every `x`-interval. -/
theorem root_mem {q a b : Q} (hq : x.IsRoot q) (hab : x.rel a b) : Bet a q b := by
  obtain ⟨m, hm1, hm2⟩ := x.inter_nonempty hq hab
  rw [interval_self] at hm1
  rw [Set.mem_singleton_iff] at hm1
  exact hm1 ▸ hm2

/-- Corollary 4.1(b): an interval disjoint from an `x`-interval is not an `x`-interval. -/
theorem not_rel_of_disjoint {a b c d : Q} (hab : x.rel a b)
    (h : Disjoint (interval c d) (interval a b)) : ¬ x.rel c d := by
  intro hcd
  obtain ⟨m, hm1, hm2⟩ := x.inter_nonempty hcd hab
  exact Set.disjoint_left.1 h hm1 hm2

omit [DenseBetweenness Q] in
/-- Proposition 4.2 (Closed): if `a` is not a root, some `x`-interval does not contain `a`. -/
theorem closed {a : Q} (ha : ¬ x.IsRoot a) : ∃ c d, x.rel c d ∧ a ∉ interval c d :=
  Rel.closed_of_inward x.isBetRel.symm x.isBetRel.existence x.isBetRel.separation
    x.isBetRel.inward a ha

/-- Lemma 4.4: if `a ∣ b` is not an `x`-interval, some `x`-interval is disjoint from it. -/
theorem exists_disjoint_of_not_rel {a b : Q} (h : ¬ x.rel a b) :
    ∃ c d, x.rel c d ∧ Disjoint (interval c d) (interval a b) := by
  have ha : ¬ x.IsRoot a := fun h' => h (x.rel_of_root h' (bet_left a b))
  have hb : ¬ x.IsRoot b := fun h' => h (x.rel_of_root h' (bet_right a b))
  obtain ⟨c1, d1, h1, ha1⟩ := x.closed ha
  obtain ⟨c2, d2, h2, hb2⟩ := x.closed hb
  obtain ⟨e, f, hef, heq⟩ := x.intersection h1 h2
  have hae : a ∉ interval e f := fun h' => ha1 (heq ▸ h').1
  have hbe : b ∉ interval e f := fun h' => hb2 (heq ▸ h').2
  have hsub : ¬ interval e f ⊆ interval a b := fun h' => h (x.mono hef h')
  refine ⟨e, f, hef, ?_⟩
  obtain ⟨_, _, hab⟩ := exists_oriented_le a b
  have he : e ∈ interval a b → f ∈ interval a b → False := fun h1 h2 =>
    hsub (interval_subset_interval h1 h2)
  rw [Set.disjoint_left]
  intro m hm1 hm2
  simp only [mem_interval, bet_iff_le] at *
  grind

/-- Proposition 4.3: an interval is an `x`-interval exactly when it intersects every
`x`-interval. -/
theorem rel_iff_forall_inter {a b : Q} :
    x.rel a b ↔ ∀ c d, x.rel c d → (interval a b ∩ interval c d).Nonempty := by
  constructor
  · intro h c d hcd; exact x.inter_nonempty h hcd
  · intro h
    by_contra hab
    obtain ⟨c, d, hcd, hdis⟩ := x.exists_disjoint_of_not_rel hab
    obtain ⟨m, hm1, hm2⟩ := h c d hcd
    exact Set.disjoint_left.1 hdis hm2 hm1

/-- Proposition 4.4: different relations have disjoint intervals that tell them apart. -/
theorem exists_disjoint_of_ne {x y : Relation Q} (h : x ≠ y) :
    ∃ a b c d, Disjoint (interval a b) (interval c d) ∧ x.rel a b ∧ ¬ y.rel a b ∧
      y.rel c d ∧ ¬ x.rel c d := by
  have key : ∀ x y : Relation Q, ∀ a b, x.rel a b → ¬ y.rel a b →
      ∃ a b c d, Disjoint (interval a b) (interval c d) ∧ x.rel a b ∧ ¬ y.rel a b ∧
        y.rel c d ∧ ¬ x.rel c d := by
    intro x y a b hx hy
    obtain ⟨c, d, hcd, hdis⟩ := y.exists_disjoint_of_not_rel hy
    exact ⟨a, b, c, d, hdis.symm, hx, hy, hcd, x.not_rel_of_disjoint hx hdis⟩
  have hne : ¬ ∀ a b, x.rel a b ↔ y.rel a b := by
    intro h'
    exact h (Relation.ext (funext fun a => funext fun b => propext (h' a b)))
  push Not at hne
  obtain ⟨a, b, hab⟩ := hne
  rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact key x y a b h1 h2
  · obtain ⟨a', b', c', d', hd, h3, h4, h5, h6⟩ := key y x a b h2 h1
    exact ⟨c', d', a', b', hd.symm, h5, h6, h3, h4⟩

end Relation

end DedekindRelations
