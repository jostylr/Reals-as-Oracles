import DedekindRelations.FunctionExamples

/-!
# Two remarks of `betweenness-relations.tex`

* Section 3, end: other ways to distribute the work among the rules.  Given symmetry and
  Consistency, "a cut retains at least one half" together with Inward says exactly that a rejected
  initial piece of an accepted interval can be passed; and forbidding witnesses on opposite sides
  of a gap is pairwise intersection.
* After the Extension Theorem: a function of two variables that is compatible everywhere and whose
  extension jumps at a mixed tuple such as `(0, √2)`.
-/

namespace DedekindRelations

section Rules

variable {Q : Type*} [LinearBetweenness Q] {r : Q → Q → Prop}

/-- A cut of an accepted interval retains at least one half. -/
def Rel.Half (r : Q → Q → Prop) : Prop := ∀ a b c, r a b → Bet a c b → r a c ∨ r c b

/-- A rejected initial piece `a ∣ c` of an accepted interval can be passed. -/
def Rel.Pass (r : Q → Q → Prop) : Prop :=
  ∀ a b c, r a b → Bet a c b → ¬ r a c → ∃ d, d ≠ c ∧ Bet c d b ∧ r d b

/-- With Consistency, retaining a half and Inward together are one rule. -/
theorem half_and_inward_iff (hsym : Rel.Symm r) (hcons : Rel.Consistency r) :
    (Rel.Half r ∧ Rel.Inward r) ↔ Rel.Pass r := by
  obtain ⟨_, _⟩ := exists_oriented Q
  constructor
  · rintro ⟨h1, h2⟩ a b c hab hc hn
    refine h2 c b (fun hcc => hn ?_) ((h1 a b c hab hc).resolve_left hn)
    rcases le_total a c with h | h
    · exact Rel.cons_le hsym hcons hcc h h le_rfl le_rfl
    · exact hsym (Rel.cons_le hsym hcons hcc le_rfl le_rfl h h)
  · intro h
    refine ⟨fun a b c hab hc => ?_, fun a b hn hab => h a b a hab (bet_left a b) hn⟩
    by_contra hno
    push Not at hno
    obtain ⟨d, -, hd, hdb⟩ := h a b c hab hc hno.1
    apply hno.2
    rcases bet_iff_le.1 hd with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Rel.cons_le hsym hcons hdb h1 (h1.trans h2) h2 le_rfl
    · exact hsym (Rel.cons_le hsym hcons (hsym hdb) le_rfl h1 (h1.trans h2) h2)

/-- No accepted intervals lie on opposite sides of a gap `c ≠ d`. -/
def Rel.NoGap (r : Q → Q → Prop) : Prop :=
  ∀ a b c d e f, BetChain [a, b, c, d, e, f] → r a b → r e f → c = d

/-- Forbidding witnesses on opposite sides of a gap is pairwise intersection. -/
theorem noGap_iff_meet (hsym : Rel.Symm r) :
    Rel.NoGap r ↔ ∀ a b e f, r a b → r e f → ∃ m, Bet a m b ∧ Bet e m f := by
  obtain ⟨_, _⟩ := exists_oriented Q
  constructor
  · intro h a b e f h1 h2
    wlog hab : a ≤ b generalizing a b
    · obtain ⟨m, hm, hm'⟩ := this b a (hsym h1) (le_of_not_ge hab)
      exact ⟨m, hm.symm, hm'⟩
    wlog hef : e ≤ f generalizing e f
    · obtain ⟨m, hm, hm'⟩ := this f e (hsym h2) (le_of_not_ge hef)
      exact ⟨m, hm, hm'.symm⟩
    have key : ∀ a b e f : Q, a ≤ b → b ≤ e → e ≤ f → BetChain [a, b, b, e, e, f] := by
      intro a b e f h1 h2 h3
      unfold BetChain
      intro x y z hs
      have hp : ([a, b, b, e, e, f] : List Q).Pairwise (· ≤ ·) := by
        simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
        grind
      have := hp.sublist hs
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true] at this
      exact bet_iff_le.2 (Or.inl ⟨this.1.1, this.2⟩)
    by_cases h3 : b < e
    · exact absurd (h a b b e e f (key a b e f hab h3.le hef) h1 h2) h3.ne
    by_cases h4 : f < a
    · exact absurd (h e f f a a b (key e f a b hef h4.le hab) h2 h1) h4.ne
    refine ⟨max a e, bet_iff_le.2 (Or.inl ?_), bet_iff_le.2 (Or.inl ?_)⟩ <;> grind
  · intro h a b c d e f hch h1 h2
    obtain ⟨m, hm, hm'⟩ := h a b e f h1 h2
    have key : ∀ i j k : Fin 6, [i, j, k].Sublist [0, 1, 2, 3, 4, 5] →
        Bet (![a, b, c, d, e, f] i) (![a, b, c, d, e, f] j) (![a, b, c, d, e, f] k) :=
      fun i j k h => hch _ _ _ (h.map ![a, b, c, d, e, f])
    have s0 : Bet a b c := key 0 1 2 (by decide)
    have s1 : Bet b c d := key 1 2 3 (by decide)
    have s2 : Bet c d e := key 2 3 4 (by decide)
    have s3 : Bet d e f := key 3 4 5 (by decide)
    have s4 : Bet a c e := key 0 2 4 (by decide)
    have s5 : Bet a d f := key 0 3 5 (by decide)
    have s6 : Bet a c d := key 0 2 3 (by decide)
    have s7 : Bet c d f := key 2 3 5 (by decide)
    have s8 : Bet a b d := key 0 1 3 (by decide)
    have s9 : Bet b d e := key 1 3 4 (by decide)
    have s10 : Bet b d f := key 1 3 5 (by decide)
    clear key hch h
    simp only [bet_iff_le] at *
    grind

end Rules

section Jump

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

open OrderedFieldBase

/-- If `f` has the constant value `v` on some `x`-box, it is compatible at `x` with value `v̄`. -/
theorem ext_const_on_box {ι : Type*} {f : (ι → F) → F} {x : ι → Relation F} {I : ι → F × F}
    (hI : IsBox x I) {v : F} (h : ∀ p ∈ boxSet I, f p = v) :
    ∃ hc : Compatible f x, ext f x hc = Relation.ofPoint v := by
  have hmem : ((v, v) : F × F) ∈ imageFamily f x := ⟨I, hI, fun p hp => by
    rw [h p hp]; exact bet_left _ _⟩
  have hG : IsBracketing ({(v, v)} : Set (F × F)) := by
    refine ⟨⟨_, rfl⟩, ?_, fun c d hcd => ⟨_, rfl, fun hh => hcd ?_⟩⟩
    · rintro _ rfl _ rfl
      exact ⟨v, bet_left _ _, bet_left _ _⟩
    · rw [bet_self_iff.1 hh.1, bet_self_iff.1 hh.2]
  have hc := compatible_of_subset hG (Set.singleton_subset_iff.2 hmem)
  exact ⟨hc, Relation.eq_ofPoint_of_isRoot (imageFamily_subset_ext hc hmem)⟩

/-- `f(q, r) = 1` for `q ≥ 0` and `0` otherwise. -/
noncomputable def step2 (p : Bool → F) : F := step (p false)

/-- `step2` is compatible at every pair of relations; its extension is `0̄` when the first
coordinate is below `0̄` and `1̄` otherwise. -/
theorem compatible_step2 (x : Bool → Relation F) : ∃ hc : Compatible step2 x,
    ext step2 x hc = if x false < Relation.ofPoint 0 then Relation.ofPoint (0 : F)
      else Relation.ofPoint 1 := by
  obtain ⟨a, b, hab⟩ := (x true).isBetRel.existence
  by_cases hx : (x false).IsRoot 0
  · have hx' := Relation.eq_ofPoint_of_isRoot hx
    have hI : IsBox x (fun i => bif i then (a, b) else (0, 0)) := by
      rintro (_ | _)
      · exact hx
      · exact hab
    rw [hx', ite_eq_right (lt_irrefl _)]
    refine ext_const_on_box hI fun p hp => ?_
    have : p false = 0 := bet_self_iff.1 (hp false)
    simp [step2, step, this]
  · obtain ⟨c, d, hcd, hside⟩ := exists_rel_side hx
    have hI : IsBox x (fun i => bif i then (a, b) else (c, d)) := by
      rintro (_ | _)
      · exact hcd
      · exact hab
    by_cases hlt : x false < Relation.ofPoint 0
    · rw [ite_eq_left hlt]
      exact ext_const_on_box hI fun p hp => by
        simp [step2, step, (hside _ (hp false)).2 hlt]
    · rw [ite_eq_right hlt]
      exact ext_const_on_box hI fun p hp => by
        have : ¬ p false < 0 := fun h => hlt ((hside _ (hp false)).1 h)
        simp [step2, step, this]

/-- The extension jumps at `(0̄, s)` for every relation `s`, such as `√2`: its value there is `1̄`,
and every box around `(0̄, s)` whose first interval has non-root ends is also a box of a pair at
which the value is `0̄`. -/
theorem step2_jump (s : Relation F) :
    (∀ hc, ext step2 (fun i => bif i then s else Relation.ofPoint (0 : F)) hc = Relation.ofPoint 1) ∧
    ∀ I : Bool → F × F, IsBox (fun i => bif i then s else Relation.ofPoint (0 : F)) I →
      (I false).1 ≠ 0 → (I false).2 ≠ 0 →
      ∃ y : Bool → Relation F, y true = s ∧ IsBox y I ∧ ∀ hc, ext step2 y hc = Relation.ofPoint 0 := by
  constructor
  · intro hc
    obtain ⟨hc', h⟩ := compatible_step2 (fun i => bif i then s else Relation.ofPoint (0 : F))
    simpa using h
  · intro I hI h1 h2
    have h0 : Bet (I false).1 0 (I false).2 := hI false
    have : ∃ q < 0, Bet (I false).1 q (I false).2 := by
      rcases bet_iff_le.1 h0 with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact ⟨_, lt_of_le_of_ne h3 h1, bet_left _ _⟩
      · exact ⟨_, lt_of_le_of_ne h3 h2, bet_right _ _⟩
    obtain ⟨q, hq, hqI⟩ := this
    refine ⟨fun i => bif i then s else Relation.ofPoint q, rfl, ?_, fun hc => ?_⟩
    · rintro (_ | _)
      · exact hqI
      · exact hI true
    · obtain ⟨hc', h⟩ := compatible_step2 (fun i => bif i then s else Relation.ofPoint q)
      have hlt : Relation.ofPoint q < Relation.ofPoint (0 : F) := Relation.ofPoint_lt_ofPoint.2 hq
      simpa [hlt] using h

end Jump

end DedekindRelations
