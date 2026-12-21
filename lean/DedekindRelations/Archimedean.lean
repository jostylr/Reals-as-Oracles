import DedekindRelations.Order
import DedekindRelations.Cuts

/-!
# Archimedean property (Section 9 of the paper)

From here on the base space is an ordered field `F` with the betweenness of its order.  The
betweenness instance is scoped: `open OrderedFieldBase` to use it.
-/

namespace DedekindRelations

open Classical

set_option linter.unusedSectionVars false

namespace OrderedFieldBase

/-- The betweenness of an ordered field: `a ≤ b ≤ c` or `c ≤ b ≤ a`. -/
noncomputable scoped instance (priority := low) fieldBetweenness {F : Type*} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] : LinearBetweenness F := LinearBetweenness.ofLinearOrder F

end OrderedFieldBase

open OrderedFieldBase

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

instance fieldOriented : Oriented F :=
  Oriented.of_bet (LinearBetweenness.ofLinearOrder_bet (R := F))

/-- An ordered field is dense. -/
instance fieldDense : DenseBetweenness F where
  dense := by
    intro a b hab
    refine ⟨(a + b) / 2, sbet_iff_lt.2 ?_⟩
    rcases lt_or_gt_of_ne hab with h | h
    · left; constructor <;> linarith
    · right; constructor <;> linarith

/-- An ordered field is unblocked. -/
instance fieldUnblocked : Unblocked F where
  unblocked a := ⟨a - 1, a + 1, sbet_iff_lt.2 (Or.inl ⟨by linarith, by linarith⟩)⟩

/-- A fine family: pairwise intersecting intervals, with members of every positive length. -/
def IsFineFamily (G : Set (F × F)) : Prop :=
  PairwiseMeet G ∧ ∀ ε > 0, ∃ p ∈ G, |p.1 - p.2| < ε

/-- A fine family is a bracketing family. -/
theorem IsFineFamily.isBracketing {G : Set (F × F)} (h : IsFineFamily G) : IsBracketing G := by
  obtain ⟨p0, hp0, -⟩ := h.2 1 one_pos
  refine ⟨⟨p0, hp0⟩, h.1, ?_⟩
  intro c d hcd
  obtain ⟨p, hp, hlen⟩ := h.2 |c - d| (abs_pos.2 (sub_ne_zero.2 hcd))
  refine ⟨p, hp, ?_⟩
  rintro ⟨h1, h2⟩
  rw [bet_iff_le] at h1 h2
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    · rw [abs_lt] at hlen
      rcases abs_cases (c - d) with hc | hc <;> rcases hc with ⟨hc, -⟩ <;> rw [hc] at hlen <;>
        obtain ⟨hl1, hl2⟩ := hlen <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- A relation is fine if it has intervals of every positive length. -/
def Relation.IsFine (x : Relation F) : Prop := ∀ ε > 0, ∃ a b, x.rel a b ∧ |a - b| < ε

theorem Relation.isFine_iff (x : Relation F) : x.IsFine ↔ IsFineFamily x.family := by
  constructor
  · intro h
    refine ⟨x.isBracketing_family.2.1, fun ε hε => ?_⟩
    obtain ⟨a, b, hab, hlen⟩ := h ε hε
    exact ⟨(a, b), hab, hlen⟩
  · intro h ε hε
    obtain ⟨p, hp, hlen⟩ := h.2 ε hε
    exact ⟨p.1, p.2, hp, hlen⟩

/-- The halving step of Bisection, for any set of intervals with Separation. -/
theorem Rel.bisect_step {r : F → F → Prop} (hsep : Rel.Separation r) {a b : F} (h : r a b) :
    ∃ a' b', r a' b' ∧ |a' - b'| ≤ |a - b| / 2 := by
  by_cases hab : a = b
  · subst hab
    exact ⟨a, a, h, by simp⟩
  have hm : SBet a ((a + b) / 2) b := by
    rw [sbet_iff_lt]
    rcases lt_or_gt_of_ne hab with h | h
    · left; constructor <;> linarith
    · right; constructor <;> linarith
  have h3 := hsep a b _ h hm
  have e1 : a - (a + b) / 2 = (a - b) / 2 := by ring
  have e2 : (a + b) / 2 - b = (a - b) / 2 := by ring
  have habs : |(a - b) / 2| = |a - b| / 2 := by
    rw [abs_div, abs_of_pos (two_pos : (0 : F) < 2)]
  unfold ExactlyOne at h3
  have h3' : r a ((a + b) / 2) ∨ r ((a + b) / 2) b ∨ r ((a + b) / 2) ((a + b) / 2) := by
    tauto
  rcases h3' with h1 | h1 | h1
  · exact ⟨a, _, h1, by rw [e1, habs]⟩
  · exact ⟨_, b, h1, by rw [e2, habs]⟩
  · refine ⟨_, _, h1, ?_⟩
    rw [sub_self, abs_zero]
    positivity

/-- Proposition 9.1 (Bisection), for any set of intervals with Existence and Separation. -/
theorem Rel.bisection [Archimedean F] {r : F → F → Prop} (hex : Rel.Existence r)
    (hsep : Rel.Separation r) {ε : F} (hε : 0 < ε) : ∃ a b, r a b ∧ |a - b| < ε := by
  obtain ⟨a1, b1, h1⟩ := hex
  have key : ∀ n : ℕ, ∃ a b, r a b ∧ |a - b| ≤ |a1 - b1| / 2 ^ n := by
    intro n
    induction n with
    | zero => exact ⟨a1, b1, h1, by simp⟩
    | succ n ih =>
      obtain ⟨a, b, hab, hlen⟩ := ih
      obtain ⟨a', b', hab', hlen'⟩ := Rel.bisect_step hsep hab
      refine ⟨a', b', hab', hlen'.trans ?_⟩
      rw [pow_succ, ← div_div]
      exact div_le_div_of_nonneg_right hlen (by norm_num)
  obtain ⟨n, hn⟩ := exists_nat_gt (|a1 - b1| / ε)
  obtain ⟨a, b, hab, hlen⟩ := key n
  refine ⟨a, b, hab, lt_of_le_of_lt hlen ?_⟩
  have h2 : (n : F) < 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self
  have h3 : |a1 - b1| / ε < 2 ^ n := hn.trans h2
  rw [div_lt_iff₀ hε] at h3
  rw [div_lt_iff₀ (by positivity)]
  linarith [mul_comm (2 ^ n : F) ε]

/-- Proposition 9.1 (Bisection). -/
theorem Relation.bisection [Archimedean F] (x : Relation F) : x.IsFine := fun _ hε =>
  Rel.bisection x.isBetRel.existence x.isBetRel.separation hε

/-- The cut used for a non-Archimedean field: `A` is the set of elements below some natural
number, `C` its complement. -/
theorem isSymCut_of_not_archimedean {u : F} (hu : ∀ n : ℕ, (n : F) ≤ u) :
    IsSymCut {q : F | ∃ n : ℕ, q < n} ∅ {q : F | ∀ n : ℕ, (n : F) ≤ q} := by
  have hlt : ∀ a ∈ {q : F | ∃ n : ℕ, q < n}, ∀ c ∈ {q : F | ∀ n : ℕ, (n : F) ≤ q}, a < c := by
    rintro a ⟨n, hn⟩ c hc
    exact hn.trans_le (hc n)
  refine ⟨⟨⟨0, 1, by simp⟩, ⟨u, hu⟩⟩, ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩, ?_, ?_, ?_⟩
  · intro e he b hb c hc hs
    rw [sbet_iff_lt] at hs
    have := hlt e he b hb; have := hlt e he c hc
    grind
  · intro f hf b hb c hc hs
    rw [sbet_iff_lt] at hs
    have := hlt b hb f hf; have := hlt c hc f hf
    grind
  · intro a ha b _
    exact absurd (hlt a ha.1 a ha.2) (lt_irrefl _)
  · rw [Set.disjoint_left]
    intro a ha hc
    exact lt_irrefl _ (hlt a ha a hc)
  · intro b hb; exact absurd hb (Set.notMem_empty b)
  · ext q
    simp only [Set.union_empty, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    by_cases h : ∃ n : ℕ, q < n
    · exact Or.inl h
    · right; intro n; exact not_lt.1 fun hn => h ⟨n, hn⟩
  · exact Set.subsingleton_empty
  · rintro a ⟨n, hn⟩ c hc
    constructor
    · refine ⟨n, ⟨n + 1, by push_cast; linarith⟩, sbet_iff_lt.2 (Or.inl ⟨hn, ?_⟩)⟩
      have := hc (n + 1); push_cast at this; linarith
    · refine ⟨c - 1, ?_, sbet_iff_lt.2 (Or.inl ⟨?_, by linarith⟩)⟩
      · intro k
        have := hc (k + 1); push_cast at this; linarith
      · have := hc (n + 1); push_cast at this; linarith

/-- Proposition 9.2: an ordered field is Archimedean exactly when every relation is fine. -/
theorem archimedean_iff_forall_isFine : Archimedean F ↔ ∀ x : Relation F, x.IsFine := by
  constructor
  · intro _ x
    exact x.bisection
  · intro h
    rw [archimedean_iff_nat_lt]
    by_contra hc
    push Not at hc
    obtain ⟨u, hu⟩ := hc
    have hcut := isSymCut_of_not_archimedean hu
    have hlt : ∀ a ∈ {q : F | ∃ n : ℕ, q < n}, ∀ c ∈ {q : F | ∀ n : ℕ, (n : F) ≤ q}, a < c := by
      rintro a ⟨n, hn⟩ c hc
      exact hn.trans_le (hc n)
    have hchar := fun a b (hab : a ≤ b) => cutRel_iff_of_le hcut hlt
      (fun b hb => absurd hb (Set.notMem_empty b)) (fun b hb => absurd hb (Set.notMem_empty b)) hab
    obtain ⟨a, b, hab, hlen⟩ := h (cutRelation _ _ _ hcut) 1 one_pos
    have main : ∀ a b : F, a ≤ b → cutRel {q : F | ∃ n : ℕ, q < n} ∅
        {q : F | ∀ n : ℕ, (n : F) ≤ q} a b → 1 < b - a := by
      intro a b hle hr
      obtain ⟨ha, hb⟩ := (hchar a b hle).1 hr
      simp only [Set.mem_empty_iff_false, or_false] at ha hb
      obtain ⟨n, hn⟩ := ha
      have := hb (n + 1); push_cast at this; linarith
    rcases le_total a b with hle | hle
    · have := main a b hle hab
      rw [abs_lt] at hlen; linarith
    · have := main b a hle (cutRel_symm hab)
      rw [abs_lt] at hlen; linarith

/-- The family of intersections of two members of a family of intervals. -/
def interFamily (G : Set (F × F)) : Set (F × F) :=
  {r | ∃ p ∈ G, ∃ q ∈ G, interval r.1 r.2 = interval p.1 p.2 ∩ interval q.1 q.2}

/-- Proposition 9.3: in an Archimedean field, the intersections of two members of a bracketing
family form a fine family that generates the same relation. -/
theorem isFineFamily_interFamily [Archimedean F] {G : Set (F × F)} (hG : IsBracketing G) :
    IsFineFamily (interFamily G) ∧ ∀ h : IsBracketing (interFamily G),
      generate (interFamily G) h = generate G hG := by
  set x := generate G hG with hx
  have hsub : interFamily G ⊆ x.family := by
    rintro r ⟨p, hp, q, hq, hr⟩
    obtain ⟨e, f, hef, hint⟩ := x.intersection (subset_generate hG hp) (subset_generate hG hq)
    exact x.mono hef (by rw [hint, hr])
  have hfine : IsFineFamily (interFamily G) := by
    refine ⟨fun p hp q hq => ?_, fun ε hε => ?_⟩
    · obtain ⟨m, hm1, hm2⟩ := x.inter_nonempty (hsub hp) (hsub hq)
      exact ⟨m, hm1, hm2⟩
    · obtain ⟨a, b, hab, hle, hlen⟩ : ∃ a b, x.rel a b ∧ a ≤ b ∧ b - a < ε / 3 := by
        obtain ⟨a, b, hab, hlen⟩ := x.bisection (ε / 3) (by positivity)
        rw [abs_lt] at hlen
        rcases le_total a b with h | h
        · exact ⟨a, b, hab, h, by linarith⟩
        · exact ⟨b, a, x.symm hab, h, by linarith⟩
      have hLa : x.Lower a := ⟨b, hle, hab⟩
      have hUb : x.Upper b := ⟨a, hle, hab⟩
      have hp : ¬ x.IsRoot (a - ε / 3) := fun hr =>
        absurd (hLa.le_upper (Relation.isRoot_iff.1 hr).2) (by linarith)
      have hq : ¬ x.IsRoot (b + ε / 3) := fun hr =>
        absurd ((Relation.isRoot_iff.1 hr).1.le_upper hUb) (by linarith)
      have hp' : ¬ genRel G (a - ε / 3) (a - ε / 3) := hp
      have hq' : ¬ genRel G (b + ε / 3) (b + ε / 3) := hq
      rw [genRel_self_iff] at hp' hq'
      push Not at hp' hq'
      obtain ⟨g, hg, hgp⟩ := hp'
      obtain ⟨g', hg', hgq⟩ := hq'
      have hxg := subset_generate hG hg
      have hxg' := subset_generate hG hg'
      obtain ⟨e, f, hef, hint⟩ := x.intersection hxg hxg'
      refine ⟨(e, f), ⟨g, hg, g', hg', hint⟩, ?_⟩
      -- every point of `g` is above `p`, every point of `g'` is below `q`
      have hlow : ∀ m, Bet g.1 m g.2 → a - ε / 3 < m := by
        intro m hm
        rw [Relation.mem_family] at hxg
        rw [bet_iff_le] at hm hgp
        rcases le_total g.1 g.2 with h | h
        · have := hLa.le_upper ⟨g.1, h, hxg⟩
          grind
        · have := hLa.le_upper ⟨g.2, h, x.symm hxg⟩
          grind
      have hhigh : ∀ m, Bet g'.1 m g'.2 → m < b + ε / 3 := by
        intro m hm
        rw [Relation.mem_family] at hxg'
        rw [bet_iff_le] at hm hgq
        rcases le_total g'.1 g'.2 with h | h
        · have := Relation.Lower.le_upper ⟨g'.2, h, hxg'⟩ hUb
          grind
        · have := Relation.Lower.le_upper ⟨g'.1, h, x.symm hxg'⟩ hUb
          grind
      have he : e ∈ interval g.1 g.2 ∩ interval g'.1 g'.2 := hint ▸ left_mem_interval e f
      have hf : f ∈ interval g.1 g.2 ∩ interval g'.1 g'.2 := hint ▸ right_mem_interval e f
      have := hlow e he.1; have := hhigh e he.2
      have := hlow f hf.1; have := hhigh f hf.2
      show |e - f| < ε
      rw [abs_lt]; constructor <;> linarith
  exact ⟨hfine, fun h => (generate_unique h hsub).symm⟩

/-- When `F` is Archimedean, every relation is below `n̄` for some natural number `n`. -/
theorem Relation.exists_nat_gt [Archimedean F] (x : Relation F) :
    ∃ n : ℕ, x < Relation.ofPoint (n : F) := by
  obtain ⟨b, hb⟩ := x.exists_upper
  obtain ⟨n, hn⟩ := _root_.exists_nat_gt b
  exact ⟨n, lt_of_le_of_lt (Relation.upper_iff.1 hb) (Relation.ofPoint_lt_ofPoint.2 hn)⟩

end DedekindRelations
