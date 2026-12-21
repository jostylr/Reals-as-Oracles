import DedekindRelations.ChangeBase

/-!
# Composition and dependence on the base (Sections 10.1 and 10.3 of the paper)

`ContinuousAt` is the paper's continuity with one change: the `x`-interval `I` is required to
have ends that are not roots of `x`.  Without that, `I` could be the singleton at a root, the
condition would hold at every rooted relation, and part (b) of the proposition would be false
(a step at `0` over the base `ℚ ∖ {0}` is a counterexample).
-/

namespace DedekindRelations

open Classical

set_option linter.unusedSectionVars false

/-! ## Composition of extensions -/

section Composition

variable {ι : Type*} {Q : ι → Type*} [∀ i, LinearBetweenness (Q i)] [∀ i, DenseBetweenness (Q i)]
  {P R : Type*} [LinearBetweenness P] [DenseBetweenness P] [LinearBetweenness R]
  [DenseBetweenness R]

/-- Extensions compose where the inner value is unrooted. -/
theorem compatible_comp {f : (∀ i, Q i) → P} {x : ∀ i, Relation (Q i)} (hf : Compatible f x)
    (hz : ¬ (ext f x hf).Rooted) {g : (Unit → P) → R}
    (hg : Compatible g (fun _ => ext f x hf)) :
    ∃ h : Compatible (fun p => g fun _ => f p) x,
      ext (fun p => g fun _ => f p) x h = ext g (fun _ => ext f x hf) hg := by
  have hsub : imageFamily g (fun _ => ext f x hf) ⊆ imageFamily (fun p => g fun _ => f p) x := by
    rintro K ⟨L, hL, hK⟩
    obtain ⟨I, hI, hfI⟩ := exists_box_of_ext_rel hf (hL ()) (fun h => hz ⟨_, h⟩)
      (fun h => hz ⟨_, h⟩)
    exact ⟨I, hI, fun p hp => hK _ fun _ => hfI p hp⟩
  exact ⟨compatible_of_subset hg hsub, ext_eq_generate hg hsub _⟩

end Composition

/-! ## Dependence on the base -/

variable {Q : Type*} [LinearBetweenness Q] [DenseBetweenness Q]
  {P : Type*} [LinearBetweenness P] [DenseBetweenness P]

/-- `g` is continuous at `x`: every `g(x)`-interval with non-root ends is a `g(y)`-interval
for all `y` sharing some `x`-interval with non-root ends. -/
def ContinuousAt (g : Relation Q → Relation P) (x : Relation Q) : Prop :=
  ∀ a b, (g x).rel a b → ¬ (g x).IsRoot a → ¬ (g x).IsRoot b →
    ∃ c d, x.rel c d ∧ ¬ x.IsRoot c ∧ ¬ x.IsRoot d ∧ ∀ y : Relation Q, y.rel c d → (g y).rel a b

/-- `g` is knowable from the base `D`: it is the extension of a function on `D` that is
compatible at every relation of `D`. -/
def KnowableFrom (D : Set Q) [IsBase D] (g : Relation Q → Relation P) : Prop :=
  ∃ f : (Unit → D) → P, ∃ hc : ∀ y : Relation D, Compatible f (fun _ => y),
    ∀ x, g x = ext f (fun _ => IsBase.restrict x) (hc _)

/-- An `x`-interval with non-root ends contains an `x`-interval with ends in `D`. -/
theorem IsBase.exists_rel_subinterval {D : Set Q} [hD : IsBase D] (x : Relation Q) {c d : Q}
    (hcd : x.rel c d) (hc : ¬ x.IsRoot c) (hd : ¬ x.IsRoot d) :
    ∃ e w : D, x.rel e.1 w.1 ∧ interval e.1 w.1 ⊆ interval c d := by
  obtain ⟨c', d', hcd', hne1, hne2, hch⟩ := x.inward_twice hcd hc hd
  obtain ⟨e, he, heb⟩ := hD.dense c c' hne1
  obtain ⟨w, hw, hwb⟩ := hD.dense d' d hne2
  rw [betChain_four] at hch
  refine ⟨⟨e, he⟩, ⟨w, hw⟩, ?_, ?_⟩
  · apply x.mono hcd'
    obtain ⟨_, _⟩ := exists_oriented Q
    rw [sbet_iff_lt] at heb hwb
    simp only [bet_iff_le] at hch
    apply interval_subset_interval <;> rw [mem_interval, bet_iff_le] <;> grind
  · obtain ⟨_, _⟩ := exists_oriented Q
    rw [sbet_iff_lt] at heb hwb
    simp only [bet_iff_le] at hch
    apply interval_subset_interval <;> rw [mem_interval, bet_iff_le] <;> grind

/-- Proposition 10.2(a): a function knowable from `D` is continuous at every relation that is
not rooted at an element of `D`. -/
theorem continuousAt_of_knowableFrom {D : Set Q} [IsBase D] {g : Relation Q → Relation P}
    (hg : KnowableFrom D g) {x : Relation Q} (hx : ∀ d : D, ¬ x.IsRoot d.1) :
    ContinuousAt g x := by
  obtain ⟨f, hc, hgf⟩ := hg
  intro a b hab ha hb
  rw [hgf x] at hab ha hb
  obtain ⟨I, hI, hy⟩ := exists_box_forall_ext_rel (hc _) hab ha hb
  refine ⟨(I ()).1.1, (I ()).2.1, IsBase.restrict_rel.1 (hI ()), hx _, hx _, fun y hyI => ?_⟩
  rw [hgf y]
  exact hy (fun _ => IsBase.restrict y) (fun _ => IsBase.restrict_rel.2 hyI) (hc _)

/-- Proposition 10.2(b): if `g` is continuous at every relation not rooted at an element of
`D`, and `g(d̄)` is rooted at `f(d)` for `d ∈ D`, then `f` is compatible and `g` is knowable
from `D`. -/
theorem knowableFrom_of_continuousAt [Unblocked P] {D : Set Q} [IsBase D]
    {g : Relation Q → Relation P}
    (hcont : ∀ x : Relation Q, (∀ d : D, ¬ x.IsRoot d.1) → ContinuousAt g x) (f : D → P)
    (hroot : ∀ d : D, g (Relation.ofPoint d.1) = Relation.ofPoint (f d)) :
    KnowableFrom D g := by
  have hsub : ∀ x : Relation Q, nonRootEnds (g x) ⊆
      imageFamily (fun p : Unit → D => f (p ())) (fun _ => IsBase.restrict x) := by
    rintro x ⟨a, b⟩ ⟨hab, ha, hb⟩
    by_cases hx : ∃ d : D, x.IsRoot d.1
    · obtain ⟨d, hd⟩ := hx
      have e : x = Relation.ofPoint d.1 := Relation.eq_ofPoint_of_isRoot hd
      refine ⟨fun _ => (d, d), fun _ => IsBase.restrict_rel.2 hd, fun p hp => ?_⟩
      have hp' : p () = d := bet_self_iff.1 (hp ())
      rw [e, hroot d] at hab
      show Bet a (f (p ())) b
      rw [hp']; exact hab
    · push Not at hx
      obtain ⟨c, d, hcd, hc, hd, hy⟩ := hcont x hx a b hab ha hb
      obtain ⟨e, w, hew, hsub'⟩ := IsBase.exists_rel_subinterval (D := D) x hcd hc hd
      refine ⟨fun _ => (e, w), fun _ => IsBase.restrict_rel.2 hew, fun p hp => ?_⟩
      have h1 : (p ()).1 ∈ interval c d := hsub' (IsBase.bet_iff.1 (hp ()))
      have h2 := hy (Relation.ofPoint (p ()).1) h1
      rw [hroot] at h2
      exact h2
  have hcx : ∀ x : Relation Q, Compatible (fun p : Unit → D => f (p ()))
      (fun _ => IsBase.restrict x) := fun x =>
    compatible_of_subset (isBracketing_nonRootEnds (g x)) (hsub x)
  have hc : ∀ y : Relation D, Compatible (fun p : Unit → D => f (p ())) (fun _ => y) := by
    intro y
    have := hcx (IsBase.lift y)
    rwa [IsBase.restrict_lift] at this
  refine ⟨_, hc, fun x => ?_⟩
  exact ext_eq_of_subset (isBracketing_nonRootEnds (g x)) (hsub x) (hc _) fun J hJ => hJ.1

/-- In a dense unblocked space, the complement of a point is a base. -/
instance isBase_compl_singleton [Unblocked Q] (q : Q) : IsBase ({q}ᶜ : Set Q) where
  dense := by
    intro a b hab
    obtain ⟨c₁, c₂, h1, h2, h3, h4⟩ := exists_two_sbet hab
    by_cases hc : c₁ = q
    · exact ⟨c₂, fun h => h1.ne23 (h.trans hc.symm), h2⟩
    · exact ⟨c₁, hc, h3⟩
  cover := by
    intro p
    obtain ⟨b, c, hs⟩ := Unblocked.unblocked p
    have key : ∀ b : Q, b ≠ p → ∃ b' : Q, b' ≠ q ∧ b' ≠ p ∧ Bet b b' p := by
      intro b hb
      by_cases hbq : b = q
      · obtain ⟨m, hm⟩ := exists_sbet hb
        exact ⟨m, fun h => hm.ne12 (hbq.trans h.symm), hm.ne23, hm.bet⟩
      · exact ⟨b, hbq, hb, bet_left b p⟩
    obtain ⟨b', hb'q, hb'p, hb'⟩ := key b hs.ne12
    obtain ⟨c', hc'q, hc'p, hc'⟩ := key c hs.ne23.symm
    refine ⟨b', hb'q, c', hc'q, ?_⟩
    obtain ⟨_, _⟩ := exists_oriented Q
    rw [sbet_iff_lt] at hs
    rw [bet_iff_le] at *
    grind

/-- Proposition 10.2(c): a function knowable from `Q ∖ {q}` for every `q` is continuous at
every relation. -/
theorem continuousAt_of_forall_knowableFrom [Unblocked Q] {g : Relation Q → Relation P}
    (hg : ∀ q : Q, KnowableFrom ({q}ᶜ : Set Q) g) (x : Relation Q) : ContinuousAt g x := by
  by_cases hx : ∃ q, x.IsRoot q
  · obtain ⟨q, hq⟩ := hx
    exact continuousAt_of_knowableFrom (hg q) fun d hd => d.2 (x.root_unique hd hq)
  · push Not at hx
    obtain ⟨q, -⟩ := LinearBetweenness.exists_pair (Q := Q)
    exact continuousAt_of_knowableFrom (hg q) fun d => hx d.1

end DedekindRelations
