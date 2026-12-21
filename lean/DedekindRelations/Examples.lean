import DedekindRelations.Completion

/-!
# Independence of the five properties (Section 3 of the paper)

Each example satisfies four of the five properties and fails the fifth.  Two of the paper's
definitions are adjusted, as noted at `consistencyExample` and `inwardExample`, so that the
relations are symmetric.
-/

namespace DedekindRelations

open Classical

set_option linter.unusedSectionVars false

variable {Q : Type*} [LinearBetweenness Q] [DenseBetweenness Q]

/-! ## Existence -/

/-- The empty relation satisfies everything but Existence. -/
theorem existence_independent :
    let r : Q → Q → Prop := fun _ _ => False
    Rel.Symm r ∧ ¬ Rel.Existence r ∧ Rel.Separation r ∧ Rel.Consistency r ∧ Rel.Singular r ∧
      Rel.Inward r := by
  refine ⟨fun _ _ h => h, fun ⟨_, _, h⟩ => h, fun _ _ _ h => h.elim, fun _ _ _ _ _ h => h,
    fun _ _ h => h.elim, fun _ _ _ h => h.elim⟩

/-! ## Separation -/

/-- `a ∼ b` when some point is strictly between `a` and `b` and strictly between `u` and
`v`. -/
def separationExample (u v a b : Q) : Prop := ∃ c, SBet a c b ∧ SBet u c v

theorem separation_independent {u v : Q} (huv : u ≠ v) :
    Rel.Symm (separationExample u v) ∧ Rel.Existence (separationExample u v) ∧
      ¬ Rel.Separation (separationExample u v) ∧ Rel.Consistency (separationExample u v) ∧
      Rel.Singular (separationExample u v) ∧ Rel.Inward (separationExample u v) := by
  have hroot : ∀ c, ¬ separationExample u v c c := fun c ⟨m, hm, _⟩ => hm.ne13 rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro a b ⟨c, h1, h2⟩
    exact ⟨c, h1.symm, h2⟩
  · obtain ⟨c, hc⟩ := exists_sbet huv
    exact ⟨u, v, c, hc, hc⟩
  · intro hsep
    obtain ⟨c, hc⟩ := exists_sbet huv
    obtain ⟨d, hd⟩ := exists_sbet hc.ne12
    obtain ⟨e, he⟩ := exists_sbet hc.ne23
    have h1 : separationExample u v u c := by
      refine ⟨d, hd, ?_⟩
      obtain ⟨_, _⟩ := exists_oriented Q
      rw [sbet_iff_lt] at *; grind
    have h2 : separationExample u v c v := by
      refine ⟨e, he, ?_⟩
      obtain ⟨_, _⟩ := exists_oriented Q
      rw [sbet_iff_lt] at *; grind
    have := hsep u v c ⟨c, hc, hc⟩ hc
    have := hroot c
    unfold ExactlyOne at *
    tauto
  · rintro a b c d hch ⟨m, hm, hm'⟩
    refine ⟨m, ?_, hm'⟩
    rw [betChain_four] at hch
    obtain ⟨_, _⟩ := exists_oriented Q
    rw [sbet_iff_lt] at *
    simp only [bet_iff_le] at hch
    grind
  · intro c d hc; exact absurd hc (hroot c)
  · rintro a b - ⟨m, hm, hm'⟩
    obtain ⟨_, _, hab⟩ := exists_oriented_of_ne hm.ne13
    rw [sbet_iff_lt] at hm hm'
    have hm1 : a < m ∧ m < b := by grind
    have hm2 : min u v < m ∧ m < max u v := by grind
    obtain ⟨d, hd⟩ := exists_sbet (ne_of_lt (lt_min hm1.2 hm2.2))
    rw [sbet_iff_lt] at hd
    have hd1 : m < d ∧ d < min b (max u v) := by grind
    have hd2 : d < b := lt_of_lt_of_le hd1.2 (min_le_left _ _)
    have hd3 : d < max u v := lt_of_lt_of_le hd1.2 (min_le_right _ _)
    refine ⟨m, ne_of_gt hm1.1, bet_iff_le.2 (Or.inl ⟨hm1.1.le, hm1.2.le⟩), d,
      sbet_iff_lt.2 (Or.inl ⟨hd1.1, hd2⟩), sbet_iff_lt.2 ?_⟩
    grind

/-! ## Consistency -/

/-- The restriction of a relation `x` to the intervals inside a given `x`-interval `a ∣ b`.
The paper writes the condition as `a ∣ c ∣ d ∣ b`, which is not symmetric in `c` and `d`; the
symmetric form, with `c` and `d` both in `a ∣ b`, is used here. -/
def consistencyExample (x : Relation Q) (a b c d : Q) : Prop :=
  Bet a c b ∧ Bet a d b ∧ x.rel c d

/-- Consistency fails for the restriction as soon as some point lies outside `a ∣ b`.  (If
there is no such point, the restriction is `x` itself.) -/
theorem consistency_independent (x : Relation Q) {a b e : Q} (hab : x.rel a b)
    (he : ¬ Bet a e b) :
    Rel.Symm (consistencyExample x a b) ∧ Rel.Existence (consistencyExample x a b) ∧
      Rel.Separation (consistencyExample x a b) ∧ ¬ Rel.Consistency (consistencyExample x a b) ∧
      Rel.Singular (consistencyExample x a b) ∧ Rel.Inward (consistencyExample x a b) := by
  have hmem : ∀ {c d m : Q}, Bet a c b → Bet a d b → Bet c m d → Bet a m b := by
    intro c d m hc hd hm
    obtain ⟨_, _⟩ := exists_oriented Q
    rw [bet_iff_le] at *
    grind
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro c d ⟨h1, h2, h3⟩
    exact ⟨h2, h1, x.symm h3⟩
  · exact ⟨a, b, bet_left a b, bet_right a b, hab⟩
  · rintro c d m ⟨h1, h2, h3⟩ hs
    have hm := hmem h1 h2 hs.bet
    have := x.isBetRel.separation c d m h3 hs
    unfold ExactlyOne consistencyExample at *
    tauto
  · intro hcons
    obtain ⟨_, _, hle⟩ := exists_oriented_le a b
    rw [bet_iff_le] at he
    rcases lt_or_ge e a with h | h
    · have := hcons a b e b (betChain_four.2 (by simp only [bet_iff_le]; grind))
        ⟨bet_left a b, bet_right a b, hab⟩
      exact he (bet_iff_le.1 this.1)
    · have h' : b < e := by grind
      have := hcons a b a e (betChain_four.2 (by simp only [bet_iff_le]; grind))
        ⟨bet_left a b, bet_right a b, hab⟩
      exact he (bet_iff_le.1 this.2.1)
  · rintro c d ⟨-, -, hc⟩ ⟨-, -, hd⟩
    exact x.root_unique hc hd
  · rintro c d hc ⟨h1, h2, h3⟩
    have hc' : ¬ x.rel c c := fun h => hc ⟨h1, h1, h⟩
    obtain ⟨m, hm1, hm2, hm3⟩ := x.isBetRel.inward c d hc' h3
    exact ⟨m, hm1, hm2, hmem h1 h2 hm2, h2, hm3⟩

/-! ## Singular -/

/-- `a ∼ b` when `a ∣ b` meets `u ∣ v`. -/
def singularExample (u v a b : Q) : Prop := ∃ c, Bet a c b ∧ Bet u c v

theorem singularExample_iff_of_le [LinearOrder Q] [Oriented Q] {u v a b : Q} (huv : u ≤ v)
    (hab : a ≤ b) : singularExample u v a b ↔ a ≤ v ∧ u ≤ b := by
  constructor
  · rintro ⟨c, h1, h2⟩
    rw [bet_iff_le] at h1 h2
    grind
  · rintro ⟨h1, h2⟩
    refine ⟨max a u, ?_, ?_⟩ <;> rw [bet_iff_le] <;> left <;> grind

theorem singular_independent {u v : Q} (huv : u ≠ v) :
    Rel.Symm (singularExample u v) ∧ Rel.Existence (singularExample u v) ∧
      Rel.Separation (singularExample u v) ∧ Rel.Consistency (singularExample u v) ∧
      ¬ Rel.Singular (singularExample u v) ∧ Rel.Inward (singularExample u v) := by
  obtain ⟨_, _, hlt⟩ := exists_oriented_of_ne huv
  have hchar := fun a b (hab : a ≤ b) => singularExample_iff_of_le (u := u) (v := v) hlt.le hab
  have hsymm : ∀ p q, singularExample u v p q ↔ singularExample u v q p := fun p q =>
    ⟨fun ⟨c, h1, h2⟩ => ⟨c, h1.symm, h2⟩, fun ⟨c, h1, h2⟩ => ⟨c, h1.symm, h2⟩⟩
  refine ⟨fun a b h => (hsymm a b).1 h, ⟨u, u, u, bet_left u u, bet_left u v⟩, ?_, ?_, ?_, ?_⟩
  · intro a b m hab hs
    rw [sbet_iff_lt] at hs
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hchar a b (by order)] at hab
      rw [hchar a m h1.le, hchar m b h2.le, hchar m m le_rfl]
      unfold ExactlyOne; grind
    · rw [hsymm a b, hchar b a (by order)] at hab
      rw [hsymm a m, hsymm m b, hchar m a h2.le, hchar b m h1.le, hchar m m le_rfl]
      unfold ExactlyOne; grind
  · rintro a b c d hch ⟨m, hm, hm'⟩
    rw [betChain_four] at hch
    refine ⟨m, ?_, hm'⟩
    simp only [bet_iff_le] at *
    grind
  · intro hsing
    exact huv (hsing u v ⟨u, bet_left u u, bet_left u v⟩ ⟨v, bet_left v v, bet_right u v⟩)
  · intro a b ha hab
    rw [hchar a a le_rfl] at ha
    rcases le_total a b with h | h
    · rw [hchar a b h] at hab
      have hau : a < u := by grind
      refine ⟨u, ne_of_gt hau, bet_iff_le.2 (Or.inl ⟨hau.le, hab.2⟩), ?_⟩
      rw [hchar u b hab.2]; exact ⟨hlt.le, hab.2⟩
    · rw [hsymm, hchar b a h] at hab
      have hva : v < a := by grind
      refine ⟨v, ne_of_lt hva, bet_iff_le.2 (Or.inr ⟨hab.1, hva.le⟩), ?_⟩
      rw [hsymm, hchar b v hab.1]; exact ⟨hab.1, hlt.le⟩

/-! ## Inward -/

/-- `b` is strictly on the side of `v` from `q`. -/
def OnSide (q v b : Q) : Prop := b ≠ q ∧ ¬ SBet b q v

/-- `a ∼ b` when `q` is in `a ∣ b` and one end is strictly on the side of `v`.  The paper asks
this of `b` only, which is not symmetric in `a` and `b`; the symmetric form is used here. -/
def inwardExample (q v a b : Q) : Prop := Bet a q b ∧ (OnSide q v b ∨ OnSide q v a)

theorem inwardExample_iff_of_le [LinearOrder Q] [Oriented Q] {q v a b : Q} (hqv : q < v)
    (hab : a ≤ b) : inwardExample q v a b ↔ a ≤ q ∧ q < b := by
  unfold inwardExample OnSide
  rw [bet_iff_le, sbet_iff_lt, sbet_iff_lt]
  grind

theorem inward_independent {q v : Q} (hqv : q ≠ v) :
    Rel.Symm (inwardExample q v) ∧ Rel.Existence (inwardExample q v) ∧
      Rel.Separation (inwardExample q v) ∧ Rel.Consistency (inwardExample q v) ∧
      Rel.Singular (inwardExample q v) ∧ ¬ Rel.Inward (inwardExample q v) := by
  obtain ⟨_, _, hlt⟩ := exists_oriented_of_ne hqv
  have hchar := fun a b (hab : a ≤ b) => inwardExample_iff_of_le (q := q) (v := v) hlt hab
  have hsymm : ∀ a b, inwardExample q v a b ↔ inwardExample q v b a := fun a b =>
    ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
  have hroot : ∀ c, ¬ inwardExample q v c c := fun c hc => by
    rw [hchar c c le_rfl] at hc; grind
  refine ⟨fun a b h => (hsymm a b).1 h, ⟨q, v, (hchar q v hlt.le).2 ⟨le_rfl, hlt⟩⟩, ?_, ?_,
    fun c d hc => absurd hc (hroot c), ?_⟩
  · intro a b m hab hs
    rw [sbet_iff_lt] at hs
    have := hroot m
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hchar a b (by order)] at hab
      rw [hchar a m h1.le, hchar m b h2.le]
      unfold ExactlyOne; grind
    · rw [hsymm a b, hchar b a (by order)] at hab
      rw [hsymm a m, hsymm m b, hchar m a h2.le, hchar b m h1.le]
      unfold ExactlyOne; grind
  · intro a b c d hch hab
    rw [betChain_four] at hch
    simp only [bet_iff_le] at hch
    rcases le_total a b with h | h
    · rw [hchar a b h] at hab
      rcases le_total c d with h' | h'
      · rw [hchar c d h']; grind
      · rw [hsymm, hchar d c h']; grind
    · rw [hsymm, hchar b a h] at hab
      rcases le_total c d with h' | h'
      · rw [hchar c d h']; grind
      · rw [hsymm, hchar d c h']; grind
  · intro hin
    obtain ⟨c, hc1, hc2, hc3⟩ := hin q v (hroot q) ((hchar q v hlt.le).2 ⟨le_rfl, hlt⟩)
    rw [bet_iff_le] at hc2
    have hc : q < c ∧ c ≤ v := by grind
    rw [hchar c v hc.2] at hc3
    grind

/-- The paper's literal form of the last example is not a symmetric relation. -/
theorem inward_literal_not_symm {q v : Q} (hqv : q ≠ v) :
    ¬ Rel.Symm fun a b : Q => Bet a q b ∧ OnSide q v b := by
  intro h
  have h1 : Bet q q v ∧ OnSide q v v := ⟨bet_left q v, hqv.symm, fun hs => hs.ne13 rfl⟩
  exact (h h1).2.1 rfl

end DedekindRelations
