import DedekindRelations.Examples
import DedekindRelations.FunctionExamples

/-!
# The family examples of Sections 5, 9 and 11

* the coarse family of all intervals containing `u ∣ v`, which gives the Singular
  counterexample of Section 3;
* a finite bracketing family generates a rooted relation;
* the intervals `-1 ∣ 1/n` and `-1/n ∣ 1` form a bracketing family that is not fine;
* a Cauchy sequence gives a fine family, and the sequence converges to the generated relation;
* the Intermediate Value family of a strictly monotonic function, with no continuity assumed;
* over a field that is not Archimedean, the family that should generate `x + (-x)` is coarse.
-/

namespace DedekindRelations

open Classical

set_option linter.unusedSectionVars false

section General

variable {Q : Type*} [LinearBetweenness Q]

/-- The coarse family of all intervals that contain `u ∣ v`. -/
def superFamily (u v : Q) : Set (Q × Q) := {p | Bet p.1 u p.2 ∧ Bet p.1 v p.2}

theorem isCoarse_superFamily {u v : Q} (h : u ≠ v) : IsCoarse (superFamily u v) :=
  ⟨⟨(u, v), bet_left u v, bet_right u v⟩, fun _ hp _ hq => ⟨u, hp.1, hq.1⟩, u, v, h,
    fun _ hp => hp⟩

/-- The intervals meeting every member of that family are those meeting `u ∣ v`: this is the
Singular counterexample of Section 3. -/
theorem genRel_superFamily {u v : Q} :
    genRel (superFamily u v) = singularExample u v := by
  funext a b
  apply propext
  constructor
  · intro h
    exact h (u, v) ⟨bet_left u v, bet_right u v⟩
  · rintro ⟨m, hm, hmuv⟩ p ⟨hp1, hp2⟩
    refine ⟨m, hm, ?_⟩
    obtain ⟨_, _⟩ := exists_oriented Q
    simp only [bet_iff_le] at *
    grind

/-- A bracketing family all of whose members contain `q` generates the relation rooted at
`q`. -/
theorem generate_eq_ofPoint [DenseBetweenness Q] {G : Set (Q × Q)} (hG : IsBracketing G)
    {q : Q} (h : ∀ p ∈ G, Bet p.1 q p.2) : generate G hG = Relation.ofPoint q :=
  Relation.eq_ofPoint_of_isRoot (genRel_self_iff.2 h)

theorem bet_iff_min_le_max [LinearOrder Q] [Oriented Q] {a t b : Q} :
    Bet a t b ↔ min a b ≤ t ∧ t ≤ max a b := by
  rw [bet_iff_le]
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h]
    constructor
    · rintro (h' | h')
      · exact h'
      · exact ⟨by order, by order⟩
    · exact fun h' => Or.inl h'
  · rw [min_eq_right h, max_eq_left h]
    constructor
    · rintro (h' | h')
      · exact ⟨by order, by order⟩
      · exact h'
    · exact fun h' => Or.inr h'

/-- Finitely many pairwise intersecting intervals have a common point. -/
theorem exists_common_of_finite {G : Set (Q × Q)} (hne : G.Nonempty) (hG : PairwiseMeet G)
    (hfin : G.Finite) : ∃ m, ∀ p ∈ G, Bet p.1 m p.2 := by
  obtain ⟨_, _⟩ := exists_oriented Q
  obtain ⟨p0, hp0, hmax⟩ := Set.exists_max_image G (fun p => min p.1 p.2) hfin hne
  refine ⟨min p0.1 p0.2, fun q hq => ?_⟩
  obtain ⟨t, ht0, htq⟩ := hG p0 hp0 q hq
  rw [bet_iff_min_le_max] at ht0 htq ⊢
  exact ⟨hmax q hq, ht0.1.trans htq.2⟩

/-- A finite bracketing family generates a rooted relation. -/
theorem rooted_generate_of_finite [DenseBetweenness Q] {G : Set (Q × Q)} (hG : IsBracketing G)
    (hfin : G.Finite) : (generate G hG).Rooted := by
  obtain ⟨m, hm⟩ := exists_common_of_finite hG.1 hG.2.1 hfin
  exact ⟨m, genRel_self_iff.2 hm⟩

end General

open OrderedFieldBase

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-! ## A bracketing family that is not fine -/

/-- The intervals `-1 ∣ 1/n` and `-1/n ∣ 1`, for `n ≥ 1`. -/
def lopsided : Set (F × F) :=
  {p | ∃ n : ℕ, p = (-1, 1 / ((n : F) + 1)) ∨ p = (-(1 / ((n : F) + 1)), 1)}

theorem zero_mem_lopsided : ∀ p ∈ lopsided (F := F), Bet p.1 0 p.2 := by
  rintro p ⟨n, rfl | rfl⟩
  · have : (0 : F) < 1 / ((n : F) + 1) := by positivity
    exact bet_iff_le.2 (Or.inl ⟨by simp, this.le⟩)
  · have : (0 : F) < 1 / ((n : F) + 1) := by positivity
    exact bet_iff_le.2 (Or.inl ⟨by simp only []; linarith, by simp⟩)

/-- No member of the family is shorter than `1`. -/
theorem one_le_length_lopsided : ∀ p ∈ lopsided (F := F), 1 ≤ |p.1 - p.2| := by
  rintro p ⟨n, rfl | rfl⟩
  · have : (0 : F) < 1 / ((n : F) + 1) := by positivity
    rw [abs_sub_comm, abs_of_nonneg (by simp only []; linarith)]
    simp only []
    linarith
  · have : (0 : F) < 1 / ((n : F) + 1) := by positivity
    rw [abs_sub_comm, abs_of_nonneg (by simp only []; linarith)]
    simp only []
    linarith

theorem not_isFineFamily_lopsided : ¬ IsFineFamily (lopsided (F := F)) := by
  intro h
  obtain ⟨p, hp, hlt⟩ := h.2 1 one_pos
  exact absurd (one_le_length_lopsided p hp) (not_le.2 hlt)

theorem isBracketing_lopsided [Archimedean F] : IsBracketing (lopsided (F := F)) := by
  refine ⟨⟨_, 0, Or.inl rfl⟩, fun p hp q hq =>
    ⟨0, zero_mem_lopsided p hp, zero_mem_lopsided q hq⟩, fun c d hcd => ?_⟩
  have key : ∀ e : F, e ≠ 0 → ∃ p ∈ lopsided (F := F), ¬ Bet p.1 e p.2 := by
    intro e he
    rcases lt_or_gt_of_ne he with hneg | hpos
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (neg_pos.2 hneg)
      refine ⟨_, ⟨n, Or.inr rfl⟩, fun hb => ?_⟩
      have h1 : (0 : F) < 1 / ((n : F) + 1) := by positivity
      rw [bet_iff_le] at hb
      simp only [] at hb
      rcases hb with hb | hb <;> linarith
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      refine ⟨_, ⟨n, Or.inl rfl⟩, fun hb => ?_⟩
      have h1 : (0 : F) < 1 / ((n : F) + 1) := by positivity
      rw [bet_iff_le] at hb
      simp only [] at hb
      rcases hb with hb | hb <;> linarith
  by_cases hc : c = 0
  · obtain ⟨p, hp, hn⟩ := key d (fun h => hcd (hc.trans h.symm))
    exact ⟨p, hp, fun h => hn h.2⟩
  · obtain ⟨p, hp, hn⟩ := key c hc
    exact ⟨p, hp, fun h => hn h.1⟩

/-- The family generates the relation rooted at `0`, as does the fine family `-1/n ∣ 1/n`. -/
theorem generate_lopsided [Archimedean F] :
    generate (lopsided (F := F)) isBracketing_lopsided = Relation.ofPoint 0 :=
  generate_eq_ofPoint _ zero_mem_lopsided

/-! ## Cauchy sequences -/

/-- The intervals that contain a tail of the sequence. -/
def tailFamily (s : ℕ → F) : Set (F × F) := {p | ∃ N, ∀ n ≥ N, Bet p.1 (s n) p.2}

/-- The tail intervals of a Cauchy sequence form a fine family. -/
theorem isFineFamily_tailFamily {s : ℕ → F} (hs : IsCauSeq abs s) :
    IsFineFamily (tailFamily s) := by
  refine ⟨?_, fun ε hε => ?_⟩
  · rintro p ⟨N, hN⟩ q ⟨M, hM⟩
    exact ⟨s (max N M), hN _ (le_max_left _ _), hM _ (le_max_right _ _)⟩
  · obtain ⟨i, hi⟩ := hs (ε / 3) (by positivity)
    refine ⟨(s i - ε / 3, s i + ε / 3), ⟨i, fun n hn => bet_of_abs_le (hi n hn).le⟩, ?_⟩
    rw [abs_sub_comm, abs_of_nonneg (by simp only []; linarith)]
    simp only []
    linarith

/-- The sequence converges to the relation generated by its tail intervals: for every
`ε > 0`, all `s n` from some point on are within `ε` of it. -/
theorem tailFamily_limit {s : ℕ → F} (hs : IsCauSeq abs s) {ε : F} (hε : 0 < ε) :
    ∃ N, ∀ n ≥ N,
      Near (generate (tailFamily s) (isFineFamily_tailFamily hs).isBracketing) (s n) ε := by
  obtain ⟨p, hp, hlen⟩ := (isFineFamily_tailFamily hs).2 ε hε
  obtain ⟨N, hN⟩ := id hp
  refine ⟨N, fun n hn => (near_iff_rel hε.le).2 ?_⟩
  have hrel : (generate (tailFamily s) (isFineFamily_tailFamily hs).isBracketing).rel p.1 p.2 :=
    subset_generate (isFineFamily_tailFamily hs).isBracketing hp
  refine Relation.mono (generate (tailFamily s) (isFineFamily_tailFamily hs).isBracketing) hrel
    fun t ht => ?_
  have h1 := bet_iff_min_max.1 (hN n hn)
  have h2 := bet_iff_min_max.1 ht
  rw [abs_lt] at hlen
  rw [mem_interval, bet_iff_le]
  left
  rcases le_total p.1 p.2 with hle | hle
  · rw [min_eq_left hle, max_eq_right hle] at h1 h2
    exact ⟨by linarith, by linarith⟩
  · rw [min_eq_right hle, max_eq_left hle] at h1 h2
    exact ⟨by linarith, by linarith⟩

/-! ## The Intermediate Value family, without continuity -/

/-- `f` is strictly monotonic on the interval `a ∣ b`: increasing or decreasing. -/
def StrictMonoBetween (f : F → F) (a b : F) : Prop :=
  (∀ s t, Bet a s b → Bet a t b → s < t → f s < f t) ∨
    (∀ s t, Bet a s b → Bet a t b → s < t → f t < f s)

/-- The intervals `c ∣ d` inside `a ∣ b` with `u` between `f(c)` and `f(d)`. -/
def ivtFamily (f : F → F) (u a b : F) : Set (F × F) :=
  {p | Bet a p.1 b ∧ Bet a p.2 b ∧ Bet (f p.1) u (f p.2)}

theorem StrictMonoBetween.bet {f : F → F} {a b : F} (hf : StrictMonoBetween f a b) {c m d : F}
    (hc : Bet a c b) (hm : Bet a m b) (hd : Bet a d b) (h1 : c ≤ m) (h2 : m ≤ d) :
    Bet (f c) (f m) (f d) := by
  rw [bet_iff_le]
  rcases hf with hf | hf
  · left
    constructor
    · rcases h1.lt_or_eq with h | h
      · exact (hf c m hc hm h).le
      · rw [h]
    · rcases h2.lt_or_eq with h | h
      · exact (hf m d hm hd h).le
      · rw [h]
  · right
    constructor
    · rcases h2.lt_or_eq with h | h
      · exact (hf m d hm hd h).le
      · rw [h]
    · rcases h1.lt_or_eq with h | h
      · exact (hf c m hc hm h).le
      · rw [h]

/-- The bisection step for the family. -/
theorem ivtFamily_halve {f : F → F} {u a b : F} (hf : StrictMonoBetween f a b) (k : ℕ)
    (hu : Bet (f a) u (f b)) :
    ∃ c d, c ≤ d ∧ (c, d) ∈ ivtFamily f u a b ∧ d - c = |a - b| / 2 ^ k := by
  induction k with
  | zero =>
    rcases le_total a b with h | h
    · exact ⟨a, b, h, ⟨bet_left a b, bet_right a b, hu⟩, by
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]; simp⟩
    · exact ⟨b, a, h, ⟨bet_right a b, bet_left a b, hu.symm⟩, by
        rw [abs_of_nonneg (by linarith)]; simp⟩
  | succ k ih =>
    obtain ⟨c, d, hcd, ⟨hc, hd, hbet⟩, hlen⟩ := ih
    have hm : Bet a ((c + d) / 2) b := by
      have h1 := bet_iff_min_max.1 hc
      have h2 := bet_iff_min_max.1 hd
      exact bet_iff_min_max.2 ⟨by linarith, by linarith⟩
    have hfm := hf.bet hc hm hd (by linarith) (by linarith)
    have hsplit : Bet (f c) u (f ((c + d) / 2)) ∨ Bet (f ((c + d) / 2)) u (f d) := by
      simp only [] at hbet
      rw [bet_iff_le] at hbet hfm
      simp only [bet_iff_le]
      rcases le_total u (f ((c + d) / 2)) with h | h
      · rcases hbet with hb | hb <;> rcases hfm with hm' | hm'
        · exact Or.inl (Or.inl ⟨hb.1, h⟩)
        · exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)
        · exact Or.inl (Or.inl ⟨by linarith, by linarith⟩)
        · exact Or.inr (Or.inr ⟨hb.1, h⟩)
      · rcases hbet with hb | hb <;> rcases hfm with hm' | hm'
        · exact Or.inr (Or.inl ⟨h, hb.2⟩)
        · exact Or.inl (Or.inr ⟨by linarith, by linarith⟩)
        · exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
        · exact Or.inl (Or.inr ⟨h, hb.2⟩)
    rcases hsplit with h | h
    · exact ⟨c, (c + d) / 2, by linarith, ⟨hc, hm, h⟩, by rw [pow_succ, ← div_div, ← hlen]; ring⟩
    · exact ⟨(c + d) / 2, d, by linarith, ⟨hm, hd, h⟩, by rw [pow_succ, ← div_div, ← hlen]; ring⟩

/-- For a strictly monotonic `f` on `a ∣ b` with `u` between `f(a)` and `f(b)`, the family is
fine. No continuity is assumed; at a jump the generated relation marks the spot for all the
values that are skipped. -/
theorem isFineFamily_ivtFamily [Archimedean F] {f : F → F} {u a b : F}
    (hf : StrictMonoBetween f a b) (hu : Bet (f a) u (f b)) :
    IsFineFamily (ivtFamily f u a b) := by
  refine ⟨?_, fun ε hε => ?_⟩
  · rintro ⟨c, d⟩ ⟨hc, hd, hcd⟩ ⟨m, n⟩ ⟨hm, hn, hmn⟩
    simp only [] at hc hd hcd hm hn hmn ⊢
    by_contra hno
    have h1 : ¬ Bet m c n := fun h => hno ⟨c, bet_left c d, h⟩
    have h2 : ¬ Bet m d n := fun h => hno ⟨d, bet_right c d, h⟩
    have h3 : ¬ Bet c m d := fun h => hno ⟨m, h, bet_left m n⟩
    have h4 : ¬ Bet c n d := fun h => hno ⟨n, h, bet_right m n⟩
    rw [bet_iff_le] at h1 h2 h3 h4 hcd hmn
    rcases hf with hf | hf
    · have e1 := hf c m hc hm
      have e2 := hf c n hc hn
      have e3 := hf d m hd hm
      have e4 := hf d n hd hn
      have e5 := hf m c hm hc
      have e6 := hf n c hn hc
      have e7 := hf m d hm hd
      have e8 := hf n d hn hd
      grind
    · have e1 := hf c m hc hm
      have e2 := hf c n hc hn
      have e3 := hf d m hd hm
      have e4 := hf d n hd hn
      have e5 := hf m c hm hc
      have e6 := hf n c hn hc
      have e7 := hf m d hm hd
      have e8 := hf n d hn hd
      grind
  · obtain ⟨k, hk⟩ := exists_nat_gt (|a - b| / ε)
    obtain ⟨c, d, hcd, hmem, hlen⟩ := ivtFamily_halve hf k hu
    refine ⟨(c, d), hmem, ?_⟩
    have h2 : (k : F) < 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self
    have h3 : |a - b| / 2 ^ k < ε := by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hε] at hk
      nlinarith [abs_nonneg (a - b)]
    rw [abs_sub_comm, abs_of_nonneg (by simp only []; linarith)]
    simp only []
    linarith

/-! ## A field that is not Archimedean -/

section NonArchimedean

variable {u : F} (hu : ∀ n : ℕ, (n : F) ≤ u)

/-- The relation of the proof of Proposition 9.2, between the finite and the infinite
elements. -/
noncomputable def gapRelation : Relation F :=
  cutRelation _ _ _ (isSymCut_of_not_archimedean hu)

/-- An interval of the gap relation has a finite end and an infinite end. -/
theorem gapRelation_rel {a b : F} (h : (gapRelation hu).rel a b) :
    (∃ n : ℕ, min a b < n) ∧ ∀ m : ℕ, (m : F) ≤ max a b := by
  have hlt : ∀ a ∈ {q : F | ∃ n : ℕ, q < n}, ∀ c ∈ {q : F | ∀ n : ℕ, (n : F) ≤ q}, a < c := by
    rintro a ⟨n, hn⟩ c hc
    exact hn.trans_le (hc n)
  have hchar := fun a b (hab : a ≤ b) => cutRel_iff_of_le (isSymCut_of_not_archimedean hu) hlt
    (fun b hb => absurd hb (Set.notMem_empty b)) (fun b hb => absurd hb (Set.notMem_empty b)) hab
  rcases le_total a b with hle | hle
  · rw [min_eq_left hle, max_eq_right hle]
    have := (hchar a b hle).1 h
    simpa using this
  · rw [min_eq_right hle, max_eq_left hle]
    have := (hchar b a hle).1 (cutRel_symm h)
    simpa using this

/-- The intervals `-I` for `I` an `x`-interval. -/
def negFamily (x : Relation F) : Set (F × F) := {p | x.rel (-p.1) (-p.2)}

theorem bet_neg {a t b : F} : Bet (-a) (-t) (-b) ↔ Bet a t b := by
  simp only [bet_iff_le]
  constructor <;> rintro (h | h)
  · exact Or.inr ⟨by linarith, by linarith⟩
  · exact Or.inl ⟨by linarith, by linarith⟩
  · exact Or.inr ⟨by linarith, by linarith⟩
  · exact Or.inl ⟨by linarith, by linarith⟩

theorem bet_neg_left {a t b : F} : Bet (-a) t (-b) ↔ Bet a (-t) b := by
  conv_lhs => rw [← neg_neg t]
  exact bet_neg

theorem isBracketing_negFamily (x : Relation F) : IsBracketing (negFamily x) := by
  obtain ⟨⟨p, hp⟩, hmeet, hsep⟩ := x.isBracketing_family
  refine ⟨⟨(-p.1, -p.2), by simpa [negFamily] using hp⟩, fun p hp q hq => ?_, fun c d hcd => ?_⟩
  · obtain ⟨m, h1, h2⟩ := hmeet (-p.1, -p.2) hp (-q.1, -q.2) hq
    exact ⟨-m, by rw [← bet_neg, neg_neg]; exact h1, by rw [← bet_neg, neg_neg]; exact h2⟩
  · obtain ⟨p, hp, hn⟩ := hsep (-c) (-d) (fun h => hcd (neg_injective h))
    refine ⟨(-p.1, -p.2), by simpa [negFamily] using hp, fun h => hn ?_⟩
    exact ⟨bet_neg_left.1 h.1, bet_neg_left.1 h.2⟩

/-- The negative of a relation, over any ordered field: generated by the intervals `-I`. -/
noncomputable def negRelation (x : Relation F) : Relation F :=
  generate (negFamily x) (isBracketing_negFamily x)

theorem negRelation_rel {x : Relation F} {a b : F} :
    (negRelation x).rel a b ↔ x.rel (-a) (-b) := by
  constructor
  · intro h
    rw [Relation.rel_iff_forall_inter]
    intro c d hcd
    obtain ⟨m, h1, h2⟩ := h (-c, -d) (by simpa [negFamily] using hcd)
    exact ⟨-m, bet_neg.2 h1, by have := bet_neg.2 h2; simpa using this⟩
  · intro h
    exact subset_generate (isBracketing_negFamily x) (show (a, b) ∈ negFamily x from h)

/-- The Archimedean property cannot be dropped: over a field that is not Archimedean, every
member of the image family of addition at `(x, -x)`, for the gap relation `x`, contains `-1`
and `1`. The family is coarse, and addition is not compatible there. -/
theorem isCoarse_add_gapRelation :
    IsCoarse (imageFamily (fun p : Bool → F => p true + p false)
      (tup2 (gapRelation hu) (negRelation (gapRelation hu)))) := by
  have hall : ∀ J ∈ imageFamily (fun p : Bool → F => p true + p false)
      (tup2 (gapRelation hu) (negRelation (gapRelation hu))),
      Bet J.1 (-1) J.2 ∧ Bet J.1 1 J.2 := by
    rintro J ⟨I, hI, hJ⟩
    have hx := gapRelation_rel hu (hI true)
    have hy := gapRelation_rel hu (negRelation_rel.1 (hI false))
    obtain ⟨⟨n, hn⟩, hbig⟩ := hx
    obtain ⟨⟨n', hn'⟩, hbig'⟩ := hy
    have hmin : ∀ a b : F, Bet a (min a b) b := fun a b =>
      bet_iff_min_max.2 ⟨le_rfl, min_le_max⟩
    have hmax : ∀ a b : F, Bet a (max a b) b := fun a b =>
      bet_iff_min_max.2 ⟨min_le_max, le_rfl⟩
    have e1 := hJ (tup2 (min (I true).1 (I true).2) (min (I false).1 (I false).2))
      (fun i => by cases i <;> exact hmin _ _)
    have e2 := hJ (tup2 (max (I true).1 (I true).2) (max (I false).1 (I false).2))
      (fun i => by cases i <;> exact hmax _ _)
    simp only [tup2, Bool.cond_true, Bool.cond_false] at e1 e2
    have hb1 := hbig' (n + 1)
    have hb2 := hbig (n' + 1)
    rw [max_neg_neg] at hb1
    rw [min_neg_neg] at hn'
    push_cast at hb1 hb2
    rw [bet_iff_le] at e1 e2
    simp only [bet_iff_le]
    constructor
    · rcases e1 with h | h <;> rcases e2 with h' | h'
      · exact Or.inl ⟨by linarith, by linarith⟩
      · linarith
      · linarith
      · exact Or.inr ⟨by linarith, by linarith⟩
    · rcases e1 with h | h <;> rcases e2 with h' | h'
      · exact Or.inl ⟨by linarith, by linarith⟩
      · linarith
      · linarith
      · exact Or.inr ⟨by linarith, by linarith⟩
  refine ⟨?_, pairwiseMeet_imageFamily _ _, -1, 1, by norm_num, hall⟩
  obtain ⟨a, b, hab⟩ := (gapRelation hu).isBetRel.existence
  obtain ⟨c, d, hcd⟩ := (negRelation (gapRelation hu)).isBetRel.existence
  refine ⟨(min a b + min c d, max a b + max c d), tup2 (a, b) (c, d),
    isBox_tup2.2 ⟨hab, hcd⟩, fun p hp => ?_⟩
  obtain ⟨h1, h2⟩ := mem_boxSet_tup2.1 hp
  rw [bet_iff_min_max] at h1 h2
  exact bet_iff_le.2 (Or.inl ⟨by simp only []; linarith, by simp only []; linarith⟩)

theorem not_compatible_add_gapRelation :
    ¬ Compatible (fun p : Bool → F => p true + p false)
      (tup2 (gapRelation hu) (negRelation (gapRelation hu))) := by
  have h := isCoarse_add_gapRelation hu
  exact fun hc => (isBracketing_iff_not_isCoarse h.1 h.2.1).1 hc h

end NonArchimedean

end DedekindRelations
