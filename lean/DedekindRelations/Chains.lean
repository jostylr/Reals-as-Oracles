import DedekindRelations.Orientation

/-!
# Intervals, chains, blocks and density (Section 2 of the paper, continued)
-/

namespace DedekindRelations

open Classical

variable {Q : Type*} [LinearBetweenness Q]

/-! ## Intervals -/

/-- The inclusive interval `a ∣ b`. -/
def interval (a b : Q) : Set Q := {c | Bet a c b}

/-- The exclusive interval: the elements strictly between `a` and `b`. -/
def openInterval (a b : Q) : Set Q := {c | SBet a c b}

@[simp] theorem mem_interval {a b c : Q} : c ∈ interval a b ↔ Bet a c b := Iff.rfl

@[simp] theorem mem_openInterval {a b c : Q} : c ∈ openInterval a b ↔ SBet a c b := Iff.rfl

theorem interval_comm (a b : Q) : interval a b = interval b a := by
  ext c; exact bet_comm

theorem left_mem_interval (a b : Q) : a ∈ interval a b := bet_left a b

theorem right_mem_interval (a b : Q) : b ∈ interval a b := bet_right a b

/-- A singleton `a ∣ a` is the set consisting of just `a`. -/
theorem interval_self (a : Q) : interval a a = {a} := by
  ext c; simp [bet_self_iff]

/-- Lemma 2.3: if `a, b ∈ c ∣ d` then `a ∣ b ⊆ c ∣ d`. -/
theorem interval_subset_interval {a b c d : Q} (ha : a ∈ interval c d) (hb : b ∈ interval c d) :
    interval a b ⊆ interval c d := by
  obtain ⟨_, -, hB⟩ := exists_orientation Q
  intro m hm
  simp only [mem_interval, hB] at *
  grind

/-! ## Chains -/

/-- A chain: any three entries, taken in list order, satisfy betweenness. -/
def BetChain (l : List Q) : Prop := ∀ a b c, [a, b, c].Sublist l → Bet a b c

/-- A strict chain: a chain with distinct entries.  (The paper asks that consecutive entries
differ and notes that all entries are then distinct.) -/
def StrictBetChain (l : List Q) : Prop := l.Nodup ∧ BetChain l

theorem StrictBetChain.sbet {l : List Q} (h : StrictBetChain l) {a b c : Q}
    (hs : [a, b, c].Sublist l) : SBet a b c := by
  have hn : [a, b, c].Nodup := h.1.sublist hs
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hn
  exact sbet_iff_bet.2 ⟨h.2 a b c hs, hn.1.1, hn.2.1⟩

theorem BetChain.sublist {l l' : List Q} (h : BetChain l) (hs : l'.Sublist l) : BetChain l' :=
  fun a b c h' => h a b c (h'.trans hs)

theorem StrictBetChain.sublist {l l' : List Q} (h : StrictBetChain l) (hs : l'.Sublist l) :
    StrictBetChain l' := ⟨h.1.sublist hs, h.2.sublist hs⟩

/-- The reverse of a chain is a chain. -/
theorem BetChain.reverse {l : List Q} (h : BetChain l) : BetChain l.reverse := by
  intro a b c hs
  have : [c, b, a].Sublist l := by
    have := hs.reverse
    simpa using this
  exact (h c b a this).symm

theorem StrictBetChain.reverse {l : List Q} (h : StrictBetChain l) :
    StrictBetChain l.reverse := ⟨List.nodup_reverse.2 h.1, h.2.reverse⟩

/-- A strict chain is monotone for any orientation. -/
private theorem chain_pairwise_aux [LinearOrder Q]
    (hS : ∀ a b c : Q, SBet a b c ↔ (a < b ∧ b < c) ∨ (c < b ∧ b < a)) :
    ∀ (t : List Q) (a b : Q), StrictBetChain (a :: b :: t) →
      (a < b → (a :: b :: t).Pairwise (· < ·)) ∧ (b < a → (a :: b :: t).Pairwise (· > ·)) := by
  intro t
  induction t with
  | nil => intro a b _; simp
  | cons c t ih =>
    intro a b h
    have hs : SBet a b c := h.sbet (by simp)
    have htail : StrictBetChain (b :: c :: t) := h.sublist (by simp)
    obtain ⟨ih1, ih2⟩ := ih b c htail
    rw [hS] at hs
    constructor
    · intro hab
      have hbc : b < c := by grind
      have p := ih1 hbc
      refine List.pairwise_cons.2 ⟨?_, p⟩
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hy'
      · exact hab
      · exact hab.trans ((List.pairwise_cons.1 p).1 y hy')
    · intro hab
      have hbc : c < b := by grind
      have p := ih2 hbc
      refine List.pairwise_cons.2 ⟨?_, p⟩
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hy'
      · exact hab
      · exact lt_trans ((List.pairwise_cons.1 p).1 y hy') hab

/-- Proposition 2.2 (Finite chains), existence: every finite set is the set of entries of a
strict chain. -/
theorem exists_strictBetChain (S : Finset Q) :
    ∃ l : List Q, StrictBetChain l ∧ l.toFinset = S := by
  have key : ∀ l : List Q, (∀ x, x ∈ l ↔ x ∈ S) → l.toFinset = S := by
    intro l hl; ext x; simp [hl]
  obtain ⟨_, -, hB⟩ := exists_orientation Q
  refine ⟨S.sort (· ≤ ·), ⟨Finset.sort_nodup _ _, ?_⟩, ?_⟩
  swap
  · exact key _ (fun x => Finset.mem_sort _)
  intro a b c h
  have hp : (S.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have := hp.sublist h
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true] at this
  rw [hB]
  grind

/-- Proposition 2.2 (Finite chains), uniqueness: two strict chains with the same entries are
equal or reverses of each other. -/
theorem StrictBetChain.unique {l l' : List Q} (hl : StrictBetChain l) (hl' : StrictBetChain l')
    (h : l.toFinset = l'.toFinset) : l' = l ∨ l' = l.reverse := by
  have hperm : l.Perm l' := List.perm_of_nodup_nodup_toFinset_eq hl.1 hl'.1 h
  obtain ⟨_, hS, -⟩ := exists_orientation Q
  have key : ∀ m : List Q, StrictBetChain m →
      m.Pairwise (· < ·) ∨ m.Pairwise (· > ·) := by
    intro m hm
    match m, hm with
    | [], _ => left; simp
    | [a], _ => left; simp
    | a :: b :: t, hm =>
      have hab : a ≠ b := by
        have := hm.1
        simp only [List.nodup_cons, List.mem_cons, not_or] at this
        exact this.1.1
      rcases lt_or_gt_of_ne hab with h1 | h1
      · exact Or.inl ((chain_pairwise_aux hS t a b hm).1 h1)
      · exact Or.inr ((chain_pairwise_aux hS t a b hm).2 h1)
  have eqlt : ∀ m m' : List Q, m.Perm m' → m.Pairwise (· < ·) → m'.Pairwise (· < ·) →
      m = m' := fun m m' p h1 h2 =>
    List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 => absurd h2 (lt_asymm h1)) h1 h2 p
  rcases key l hl with h1 | h1 <;> rcases key l' hl' with h2 | h2
  · left; exact (eqlt _ _ hperm h1 h2).symm
  · right
    have := eqlt l l'.reverse (hperm.trans (List.reverse_perm l').symm) h1
      (List.pairwise_reverse.2 h2)
    rw [this, List.reverse_reverse]
  · right
    exact (eqlt l.reverse l' ((List.reverse_perm l).trans hperm) (List.pairwise_reverse.2 h1)
      h2).symm
  · left
    have := eqlt l.reverse l'.reverse
      (((List.reverse_perm l).trans hperm).trans (List.reverse_perm l').symm)
      (List.pairwise_reverse.2 h1) (List.pairwise_reverse.2 h2)
    exact (List.reverse_injective this).symm

/-! ## Extreme points, blocks, sides -/

/-- `e` is an extreme point of `E`: it is in `E` and not strictly between two elements. -/
def IsExtreme (E : Set Q) (e : Q) : Prop := e ∈ E ∧ ∀ b ∈ E, ∀ c ∈ E, ¬ SBet b e c

/-- `a` is a block of `E` (`E ∣ a`, "on one side of `E`"): it is not strictly between two
elements of `E`. -/
def IsBlock (E : Set Q) (a : Q) : Prop := ∀ b ∈ E, ∀ c ∈ E, ¬ SBet b a c

/-- The paper's definition: `a` is a block of `E` when it is an extreme point of `E ∪ {a}`. -/
theorem isBlock_iff_isExtreme_insert (E : Set Q) (a : Q) :
    IsBlock E a ↔ IsExtreme (insert a E) a := by
  constructor
  · intro h
    refine ⟨Set.mem_insert _ _, ?_⟩
    intro b hb c hc hs
    rcases hb with rfl | hb
    · exact hs.ne12 rfl
    rcases hc with rfl | hc
    · exact hs.ne23 rfl
    exact h b hb c hc hs
  · intro h b hb c hc
    exact h.2 b (Set.mem_insert_of_mem _ hb) c (Set.mem_insert_of_mem _ hc)

/-- `E ∣ F`: no element of either set is strictly between two elements of the other, and the
sets have at most one element in common. -/
def SetBet (E F : Set Q) : Prop :=
  (∀ e ∈ E, IsBlock F e) ∧ (∀ f ∈ F, IsBlock E f) ∧ (E ∩ F).Subsingleton

/-- `E ∤ F`: `E ∣ F` with `E` and `F` disjoint. -/
def SetSBet (E F : Set Q) : Prop := SetBet E F ∧ Disjoint E F

/-- For a singleton, `E ∣ {b}` is the same as `E ∣ b`. -/
theorem setBet_singleton (E : Set Q) (b : Q) : SetBet E {b} ↔ IsBlock E b := by
  constructor
  · intro h; exact h.2.1 b rfl
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro e _ x hx y hy hs
      rw [Set.mem_singleton_iff] at hx hy
      subst hx; subst hy
      exact hs.ne13 rfl
    · intro f hf; rw [Set.mem_singleton_iff] at hf; subst hf; exact h
    · intro x hx y hy
      rw [hx.2, hy.2]

/-- Two blocks are on the same side of `E`. -/
def SameSide (E : Set Q) (m t : Q) : Prop := IsBlock E m ∧ IsBlock E t ∧ SetBet E {m, t}

/-- When `a ≠ b`, the extreme points of `a ∣ b` are exactly `a` and `b`. -/
theorem isExtreme_interval {a b : Q} (hab : a ≠ b) (e : Q) :
    IsExtreme (interval a b) e ↔ e = a ∨ e = b := by
  obtain ⟨_, hS, hB⟩ := exists_orientation Q
  unfold IsExtreme
  simp only [mem_interval, hB, hS]
  constructor
  · rintro ⟨he, h⟩
    have h1 := h a (by grind) b (by grind)
    grind
  · rintro (rfl | rfl)
    · refine ⟨by grind, ?_⟩
      intro b' hb' c hc
      grind
    · refine ⟨by grind, ?_⟩
      intro b' hb' c hc
      grind

/-! ## Hulls -/

/-- The interval `a ∣ z` is the hull of `E`: it contains `E` and is contained in every interval
that contains `E`. -/
def IsHull (E : Set Q) (a z : Q) : Prop :=
  E ⊆ interval a z ∧ ∀ c d, E ⊆ interval c d → interval a z ⊆ interval c d

/-- Nonempty finite sets have hulls, with ends in the set. -/
theorem exists_hull_of_finite (E : Finset Q) (hE : E.Nonempty) :
    ∃ a ∈ E, ∃ z ∈ E, IsHull (E : Set Q) a z := by
  obtain ⟨_, -, hB⟩ := exists_orientation Q
  refine ⟨E.min' hE, E.min'_mem hE, E.max' hE, E.max'_mem hE, ?_, ?_⟩
  · intro e he
    rw [mem_interval, hB]
    exact Or.inl ⟨E.min'_le e he, E.le_max' e he⟩
  · intro c d h
    exact interval_subset_interval (h (E.min'_mem hE)) (h (E.max'_mem hE))

/-- A finite set with at least two elements has exactly two extreme points. -/
theorem exists_two_extreme_of_finite (E : Finset Q) (hE : 2 ≤ E.card) :
    ∃ a z, a ≠ z ∧ ∀ e, IsExtreme (E : Set Q) e ↔ e = a ∨ e = z := by
  obtain ⟨_, hS, -⟩ := exists_orientation Q
  have hne : E.Nonempty := Finset.card_pos.1 (by omega)
  have hlt : E.min' hne < E.max' hne := Finset.min'_lt_max'_of_card E hE
  refine ⟨E.min' hne, E.max' hne, hlt.ne, ?_⟩
  intro e
  unfold IsExtreme
  simp only [hS, Finset.mem_coe]
  constructor
  · rintro ⟨he, h⟩
    have h1 := h _ (E.min'_mem hne) _ (E.max'_mem hne)
    have h2 := E.min'_le e he
    have h3 := E.le_max' e he
    grind
  · rintro (rfl | rfl)
    · refine ⟨E.min'_mem hne, ?_⟩
      intro b hb c hc
      have := E.min'_le b hb
      have := E.min'_le c hc
      grind
    · refine ⟨E.max'_mem hne, ?_⟩
      intro b hb c hc
      have := E.le_max' b hb
      have := E.le_max' c hc
      grind

/-! ## Tight blocks -/

/-- `t` is a tight block of `E`: a block lying between each element of `E` and each block on
its own side. -/
def IsTightBlock (E : Set Q) (t : Q) : Prop :=
  IsBlock E t ∧ ∀ a ∈ E, ∀ m, SameSide E m t → Bet a t m

/-- A tight block is unique on its side. -/
theorem IsTightBlock.unique {E : Set Q} (hE : E.Nonempty) {t t' : Q} (ht : IsTightBlock E t)
    (ht' : IsTightBlock E t') (hs : SameSide E t t') : t = t' := by
  obtain ⟨a, ha⟩ := hE
  have hs' : SameSide E t' t := by
    refine ⟨hs.2.1, hs.1, ?_⟩
    rw [Set.pair_comm]; exact hs.2.2
  have h1 : Bet a t' t := ht'.2 a ha t hs
  have h2 : Bet a t t' := ht.2 a ha t' hs'
  obtain ⟨_, -, hB⟩ := exists_orientation Q
  rw [hB] at h1 h2
  grind

variable (Q) in
/-- The Tight Block property: every nonempty set has a tight block on the side of each of its
blocks.  This is the unordered version of the least upper bound property. -/
def TightBlockProperty : Prop :=
  ∀ E : Set Q, E.Nonempty → ∀ m, IsBlock E m → ∃ t, IsTightBlock E t ∧ SameSide E m t

/-! ## Monotonic functions -/

section Monotone

variable {P : Type*} [LinearBetweenness P]

/-- `f` is monotonic: it preserves betweenness. -/
def BetMonotone (f : Q → P) : Prop := ∀ a b c, Bet a b c → Bet (f a) (f b) (f c)

/-- `f` is strictly monotonic: it preserves strict betweenness. -/
def BetStrictMono (f : Q → P) : Prop := ∀ a b c, SBet a b c → SBet (f a) (f b) (f c)

/-- If `Q` has at least three elements, a strictly monotonic function is injective. -/
theorem BetStrictMono.injective {f : Q → P} (hf : BetStrictMono f)
    (h3 : ∃ x y z : Q, x ≠ y ∧ x ≠ z ∧ y ≠ z) : Function.Injective f := by
  intro a b hfab
  by_contra hab
  obtain ⟨x, y, z, hxy, hxz, hyz⟩ := h3
  obtain ⟨e, hea, heb⟩ : ∃ e, e ≠ a ∧ e ≠ b := by
    by_cases h1 : x ≠ a ∧ x ≠ b
    · exact ⟨x, h1⟩
    by_cases h2 : y ≠ a ∧ y ≠ b
    · exact ⟨y, h2⟩
    refine ⟨z, ?_⟩
    grind
  rcases sbet_trichotomy hab (Ne.symm hea) (Ne.symm heb) with h | h | h
  · exact (hf _ _ _ h).ne12 hfab
  · exact (hf _ _ _ h).ne12 hfab.symm
  · exact (hf _ _ _ h).ne13 hfab

/-- A strictly monotonic function reflects betweenness. -/
theorem BetStrictMono.bet_of_bet {f : Q → P} (hf : BetStrictMono f)
    (h3 : ∃ x y z : Q, x ≠ y ∧ x ≠ z ∧ y ≠ z) {c m d : Q} (h : Bet (f c) (f m) (f d)) :
    Bet c m d := by
  have hinj := hf.injective h3
  by_cases hmc : m = c
  · exact Or.inl hmc
  by_cases hmd : m = d
  · exact Or.inr (Or.inl hmd)
  by_cases hcd : c = d
  · subst hcd
    exact absurd (hinj h.eq_of_same) hmc
  rcases sbet_trichotomy (Ne.symm hmc) hcd hmd with h' | h' | h'
  · exact h'.bet
  · have h1 := hf _ _ _ h'
    have h2 : SBet (f c) (f m) (f d) :=
      sbet_iff_bet.2 ⟨h, fun e => hmc (hinj e).symm, fun e => hmd (hinj e)⟩
    exact absurd h1 h2.not_left
  · have h1 := hf _ _ _ h'
    have h2 : SBet (f c) (f m) (f d) :=
      sbet_iff_bet.2 ⟨h, fun e => hmc (hinj e).symm, fun e => hmd (hinj e)⟩
    exact absurd h1 h2.not_right

/-- The strict version: a strictly monotonic function reflects strict betweenness. -/
theorem BetStrictMono.sbet_of_sbet {f : Q → P} (hf : BetStrictMono f)
    (h3 : ∃ x y z : Q, x ≠ y ∧ x ≠ z ∧ y ≠ z) {c m d : Q} (h : SBet (f c) (f m) (f d)) :
    SBet c m d :=
  sbet_iff_bet.2 ⟨hf.bet_of_bet h3 h.bet, fun e => h.ne12 (by rw [e]),
    fun e => h.ne23 (by rw [e])⟩

end Monotone

/-! ## Density and endpoints -/

/-- Density: between two distinct points there is a third. -/
class DenseBetweenness (Q : Type*) [LinearBetweenness Q] : Prop where
  dense : ∀ {a b : Q}, a ≠ b → ∃ c, SBet a c b

/-- Unblocked: no endpoints; every element is strictly between two others. -/
class Unblocked (Q : Type*) [LinearBetweenness Q] : Prop where
  unblocked : ∀ a : Q, ∃ b c, SBet b a c

theorem exists_sbet [DenseBetweenness Q] {a b : Q} (h : a ≠ b) : ∃ c, SBet a c b :=
  DenseBetweenness.dense h

/-- Density applied twice: `a ∤ c₂ ∤ c₁ ∤ b`. -/
theorem exists_two_sbet [DenseBetweenness Q] {a b : Q} (h : a ≠ b) :
    ∃ c₁ c₂, SBet a c₂ c₁ ∧ SBet a c₂ b ∧ SBet a c₁ b ∧ SBet c₂ c₁ b := by
  obtain ⟨c₁, h1⟩ := exists_sbet h
  obtain ⟨c₂, h2⟩ := exists_sbet h1.ne12
  obtain ⟨_, hS, -⟩ := exists_orientation Q
  refine ⟨c₁, c₂, h2, ?_⟩
  rw [hS] at *
  grind

/-- Every exclusive interval with distinct ends is infinite. -/
theorem openInterval_infinite [DenseBetweenness Q] {a b : Q} (h : a ≠ b) :
    (openInterval a b).Infinite := by
  obtain ⟨_, hS, -⟩ := exists_orientation Q
  have : DenselyOrdered Q := ⟨fun x y hxy => by
    obtain ⟨c, hc⟩ := exists_sbet hxy.ne
    rw [hS] at hc
    exact ⟨c, by grind⟩⟩
  rcases lt_or_gt_of_ne h with h1 | h1
  · have : openInterval a b = Set.Ioo a b := by
      ext c; simp only [mem_openInterval, hS, Set.mem_Ioo]; grind
    rw [this]; exact Set.Ioo_infinite h1
  · have : openInterval a b = Set.Ioo b a := by
      ext c; simp only [mem_openInterval, hS, Set.mem_Ioo]; grind
    rw [this]; exact Set.Ioo_infinite h1

/-- In an unblocked space the extreme points of a set can be passed: if `E ⊆ a ∣ z` with
`a ≠ z`, there is a block `b` of `E` outside `E` with `b ∤ a ∤ z`. -/
theorem exists_block_beyond [Unblocked Q] {E : Set Q} {a z : Q} (hE : E ⊆ interval a z)
    (haz : a ≠ z) : ∃ b, SBet b a z ∧ b ∉ E ∧ IsBlock E b := by
  obtain ⟨p, r, hpr⟩ := Unblocked.unblocked a
  obtain ⟨_, hS, hB⟩ := exists_orientation Q
  have hE' : ∀ e ∈ E, (a ≤ e ∧ e ≤ z) ∨ (z ≤ e ∧ e ≤ a) := fun e he => (hB _ _ _).1 (hE he)
  rw [hS] at hpr
  rcases lt_or_gt_of_ne haz with h1 | h1
  · obtain ⟨b, hb⟩ : ∃ b, b < a := by grind
    refine ⟨b, by rw [hS]; grind, ?_, ?_⟩
    · intro hbE; have := hE' b hbE; grind
    · intro x hx y hy; rw [hS]; have := hE' x hx; have := hE' y hy; grind
  · obtain ⟨b, hb⟩ : ∃ b, a < b := by grind
    refine ⟨b, by rw [hS]; grind, ?_, ?_⟩
    · intro hbE; have := hE' b hbE; grind
    · intro x hx y hy; rw [hS]; have := hE' x hx; have := hE' y hy; grind

/-- `D` is dense in `Q`: between any two distinct points of `Q` there is a point of `D`. -/
def DenseIn (D : Set Q) : Prop := ∀ a b : Q, a ≠ b → ∃ s ∈ D, SBet a s b

end DedekindRelations
