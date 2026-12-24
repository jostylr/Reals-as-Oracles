import Oracles.GuardHalo
import Oracles.CoarseWork
import DedekindRelations.FamilyExamples
import DedekindRelations.Limits

/-!
# Three remarks of `oracles.tex`

* Section 4.4: a library that returns short rational enclosures of a real number, such as `π`, is
  a fine generator of the relation of that number.
* Section 7.4: a coarse oracle that is compatible with values on both sides of an integer gives
  no interval for the floor shorter than `1`.
* Section 11: guarded oracles over any linear dense unblocked space.  Every relation is the
  relation of a complete guarded oracle, also over a non-Archimedean field, where the prophecies
  need not contain any short interval.
-/

namespace Oracles

open Classical DedekindRelations OrderedFieldBase
open DedekindRelations.Relation (ofPoint)
open Guarded

/-! ## Interval libraries (Section 4.4) -/

theorem exists_enclosure (r : ℝ) {ε : ℚ} (hε : 0 < ε) :
    ∃ J : Ivl ℚ, J.len < ε ∧ (J.lo : ℝ) ≤ r ∧ r ≤ (J.hi : ℝ) := by
  have h : (0 : ℝ) < ε := by exact_mod_cast hε
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show r - ε / 2 < r by linarith)
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show r < r + ε / 2 by linarith)
  refine ⟨⟨a, b, by exact_mod_cast (ha2.trans hb1).le⟩, ?_, ha2.le, hb1.le⟩
  have : (b : ℝ) - a < ε := by linarith
  simp only [Ivl.len]
  exact_mod_cast this

/-- A library for the real number `r`: whatever rational intervals `lib ε` may return, if they
are shorter than `ε` and contain `r`, the library is a fine generator. -/
noncomputable def libraryGen (r : ℝ) (lib : ℚ → Set (Ivl ℚ)) (hne : ∀ ε > 0, (lib ε).Nonempty)
    (hlen : ∀ ε > 0, ∀ J ∈ lib ε, J.len < ε)
    (hmem : ∀ ε > 0, ∀ J ∈ lib ε, (J.lo : ℝ) ≤ r ∧ r ≤ (J.hi : ℝ)) : FineGen ℚ :=
  FineGen.ofRel ((Relation.realIso (F := ℚ)).symm r) lib hne hlen fun ε hε J hJ => by
    rw [rel_iff_real J.le, (Relation.realIso (F := ℚ)).apply_symm_apply]
    exact hmem ε hε J hJ

/-- The relation of the library is the relation of `r`. -/
theorem realIso_libraryGen (r : ℝ) (lib : ℚ → Set (Ivl ℚ)) (hne : ∀ ε > 0, (lib ε).Nonempty)
    (hlen : ∀ ε > 0, ∀ J ∈ lib ε, J.len < ε)
    (hmem : ∀ ε > 0, ∀ J ∈ lib ε, (J.lo : ℝ) ≤ r ∧ r ≤ (J.hi : ℝ)) :
    Relation.realIso (libraryGen r lib hne hlen hmem).rel = r := by
  rw [libraryGen, FineGen.ofRel_rel, (Relation.realIso (F := ℚ)).apply_symm_apply]

/-- The most permissive library for `π`. -/
noncomputable def piLibrary : FineGen ℚ :=
  libraryGen Real.pi (fun ε => {J | J.len < ε ∧ (J.lo : ℝ) ≤ Real.pi ∧ Real.pi ≤ (J.hi : ℝ)})
    (fun _ hε => exists_enclosure _ hε) (fun _ _ _ hJ => hJ.1) (fun _ _ _ hJ => hJ.2)

theorem realIso_piLibrary : Relation.realIso piLibrary.rel = Real.pi :=
  realIso_libraryGen _ _ _ _ _

/-! ## The floor (Section 7.4) -/

/-- The floor on `ℚ`. -/
def floorQ (q : ℚ) : ℚ := ((⌊q⌋ : ℤ) : ℚ)

theorem compatAt_floorQ (x : Relation ℚ) : CompatAt floorQ x := compatible_floor x

/-- Below an integer `n` the extended floor is at most `n - 1`. -/
theorem fbar_floor_le {x : Relation ℚ} {n : ℤ} (hx : x < ofPoint (n : ℚ))
    (hc : CompatAt floorQ x) : fbar floorQ x hc ≤ ofPoint ((n : ℚ) - 1) := by
  obtain ⟨b, hxb, hbn⟩ := Relation.exists_ofPoint_between hx
  have hbn' := Relation.ofPoint_lt_ofPoint.1 hbn
  obtain ⟨c, d, hcd, -⟩ := x.exists_rel_superset b b
  have hcd' := rel_iff_pair.1 hcd
  set a := min (min c d) b
  have hab : a ≤ b := min_le_right _ _
  have ha : ofPoint a ≤ x := le_trans (Relation.ofPoint_le_ofPoint.2 (min_le_left _ _)) hcd'.1
  have hI : x.rel a b := (Relation.rel_iff_le_of_le hab).2 ⟨ha, hxb.le⟩
  have key : ∀ t, Bet a t b → floorQ a ≤ floorQ t ∧ floorQ t ≤ (n : ℚ) - 1 := by
    intro t ht
    rw [bet_iff_min_max, min_eq_left hab, max_eq_right hab] at ht
    have h1 : ⌊a⌋ ≤ ⌊t⌋ := Int.floor_le_floor ht.1
    have h2 : ⌊t⌋ < n := Int.floor_lt.2 (ht.2.trans_lt hbn')
    have h3 : ⌊t⌋ ≤ n - 1 := by omega
    constructor
    · unfold floorQ; exact_mod_cast h1
    · unfold floorQ; exact_mod_cast h3
  have hle := (key a (bet_left _ _)).2
  have hrel : (fbar floorQ x hc).rel (floorQ a) ((n : ℚ) - 1) :=
    ext_rel_of_box hc (I := fun _ => (a, b)) (fun _ => hI) fun p hp =>
      bet_iff_le.2 (Or.inl (key _ (hp ())))
  exact ((Relation.rel_iff_le_of_le hle).1 hrel).2

/-- From an integer `n` on the extended floor is at least `n`. -/
theorem le_fbar_floor {x : Relation ℚ} {n : ℤ} (hx : ofPoint (n : ℚ) ≤ x)
    (hc : CompatAt floorQ x) : ofPoint (n : ℚ) ≤ fbar floorQ x hc := by
  obtain ⟨c, d, hcd, -⟩ := x.exists_rel_superset (n : ℚ) n
  have hcd' := rel_iff_pair.1 hcd
  set b := max (max c d) n
  have hab : (n : ℚ) ≤ b := le_max_right _ _
  have hI : x.rel n b := (Relation.rel_iff_le_of_le hab).2
    ⟨hx, le_trans hcd'.2 (Relation.ofPoint_le_ofPoint.2 (le_max_left _ _))⟩
  have key : ∀ t, Bet (n : ℚ) t b → (n : ℚ) ≤ floorQ t ∧ floorQ t ≤ floorQ b := by
    intro t ht
    rw [bet_iff_min_max, min_eq_left hab, max_eq_right hab] at ht
    have h1 : n ≤ ⌊t⌋ := Int.le_floor.2 ht.1
    have h2 : ⌊t⌋ ≤ ⌊b⌋ := Int.floor_le_floor ht.2
    constructor
    · unfold floorQ; exact_mod_cast h1
    · unfold floorQ; exact_mod_cast h2
  have hle := (key b (bet_right _ _)).1
  have hrel : (fbar floorQ x hc).rel (n : ℚ) (floorQ b) :=
    ext_rel_of_box hc (I := fun _ => ((n : ℚ), b)) (fun _ => hI) fun p hp =>
      bet_iff_le.2 (Or.inl (key _ (hp ())))
  exact ((Relation.rel_iff_le_of_le hle).1 hrel).1

/-- The remark in Section 7.4: if an oracle is compatible with values on both sides of the
integer `n`, then an interval that is right for the floor of every compatible value has length
at least `1`. -/
theorem floor_coarse {D : Set ℚ} {R : OracleType D} {η : ℚ} {n : ℤ} {x y : Relation ℚ}
    (hx : x ∈ R.Comp η) (hy : y ∈ R.Comp η) (hxn : x < ofPoint (n : ℚ)) (hny : ofPoint (n : ℚ) ≤ y)
    {K : Ivl ℚ} (hK : ∀ z ∈ R.Comp η, (fbar floorQ z (compatAt_floorQ z)).rel K.lo K.hi) :
    1 ≤ K.len := by
  have h1 := ((Relation.rel_iff_le_of_le K.le).1 (hK x hx)).1.trans
    (fbar_floor_le hxn (compatAt_floorQ x))
  have h2 := (le_fbar_floor hny (compatAt_floorQ y)).trans
    ((Relation.rel_iff_le_of_le K.le).1 (hK y hy)).2
  have h1' := Relation.ofPoint_le_ofPoint.1 h1
  have h2' := Relation.ofPoint_le_ofPoint.1 h2
  simp only [Ivl.len]
  linarith

/-! ## Guarded oracles without short intervals (Section 11) -/

section Reflexive

variable {Q : Type*} [LinearBetweenness Q] [DenseBetweenness Q] [Unblocked Q]

omit [DenseBetweenness Q] [Unblocked Q] in
theorem not_pmeets_iff {I J : Q × Q} :
    ¬ PMeets I J ↔ Disjoint (interval I.1 I.2) (interval J.1 J.2) := by
  rw [Set.disjoint_left]
  exact ⟨fun h m h1 h2 => h ⟨m, h1, h2⟩, fun h ⟨m, h1, h2⟩ => h h1 h2⟩

/-- The guarded oracle that knows the relation `x`: it answers `(1, I)` when `I` is an
`x`-interval, and otherwise `(0, J)` with `J` an `x`-interval disjoint from `I`. -/
noncomputable def knowing (x : Relation Q) : GuardedType Q where
  out I _ := if x.rel I.1 I.2 then {GOut.yes I}
    else {o | ∃ J : Q × Q, x.rel J.1 J.2 ∧ ¬ PMeets J I ∧ o = GOut.no J}
  nonempty I G hG := by
    split_ifs with h
    · exact ⟨_, rfl⟩
    · obtain ⟨c, d, hcd, hdis⟩ := x.exists_disjoint_of_not_rel h
      exact ⟨_, (c, d), hcd, not_pmeets_iff.2 hdis, rfl⟩
  range_yes I G J hG hJ := by
    split_ifs at hJ with h
    · cases hJ
      exact ⟨⟨I.1, bet_left _ _, bet_left _ _⟩, hG.1⟩
    · obtain ⟨_, -, -, e⟩ := hJ
      cases e
  range_no I G J hG hJ := by
    split_ifs at hJ with h
    · cases hJ
    · obtain ⟨_, -, hd, e⟩ := hJ
      cases e
      exact hd
  range_bare I G hG hJ := by
    split_ifs at hJ with h
    · cases hJ
    · obtain ⟨_, -, -, e⟩ := hJ
      cases e

variable (x : Relation Q)

theorem knowing_pro {P : Q × Q} : P ∈ (knowing x).Pro ↔ x.rel P.1 P.2 := by
  constructor
  · rintro ⟨I, G, hG, h | h⟩ <;> simp only [knowing] at h <;> split_ifs at h with hI
    · cases h; exact hI
    · obtain ⟨_, -, -, e⟩ := h; cases e
    · cases h
    · obtain ⟨_, hJ, -, e⟩ := h; cases e; exact hJ
  · intro h
    obtain ⟨G, hG⟩ := exists_guard P
    exact ⟨P, G, hG, Or.inl (by simp only [knowing, ite_eq_left h]; rfl)⟩

omit [Unblocked Q] in
theorem knowing_allYes {I G : Q × Q} (h : x.rel I.1 I.2) : (knowing x).AllYes I G := by
  intro o ho
  simp only [knowing, ite_eq_left h] at ho
  cases ho
  trivial

omit [Unblocked Q] in
theorem knowing_allNo {I G : Q × Q} (h : ¬ x.rel I.1 I.2) : (knowing x).AllNo I G := by
  intro o ho
  simp only [knowing, ite_eq_right h] at ho
  obtain ⟨_, -, -, rfl⟩ := ho
  trivial

omit [Unblocked Q] in
theorem knowing_not_someNo {I G : Q × Q} (h : x.rel I.1 I.2) : ¬ (knowing x).SomeNo I G := by
  rintro ⟨o, ho, hn⟩
  exact GOut.not_yes_no (knowing_allYes x h o ho) hn

/-- Over any linear dense unblocked space, every relation has a complete guarded oracle. -/
theorem knowing_isComplete : (knowing x).IsComplete where
  existence := by
    obtain ⟨a, b, h⟩ := x.isBetRel.existence
    obtain ⟨G, hG⟩ := exists_guard (a, b)
    exact ⟨(a, b), G, hG, GOut.yes (a, b), by simp only [knowing, ite_eq_left h]; rfl, trivial⟩
  separation P hP m hm G₁ G₂ hG₁ hG₂ := by
    have hP' := (knowing_pro x).1 hP
    by_cases h1 : x.rel P.1 m
    · exact Or.inl (knowing_allYes x h1)
    · refine Or.inr (knowing_allYes x ?_)
      by_contra h2
      obtain ⟨c, d, hcd, h3⟩ := x.exists_disjoint_of_not_rel h1
      obtain ⟨c', d', hcd', h4⟩ := x.exists_disjoint_of_not_rel h2
      obtain ⟨e, f, hef, heq⟩ := x.intersection hP' hcd
      obtain ⟨t, ht1, ht2⟩ := x.inter_nonempty hef hcd'
      rw [heq] at ht1
      obtain ⟨_, _, hab⟩ := exists_oriented_le P.1 P.2
      have h3' := Set.disjoint_left.1 h3 ht1.2
      have h4' := Set.disjoint_left.1 h4 ht2
      have h5 := ht1.1
      simp only [mem_interval, bet_iff_le] at *
      grind
  disjointness J hJ I G hIJ hG hGJ :=
    knowing_allNo x (x.not_rel_of_disjoint ((knowing_pro x).1 hJ) (not_pmeets_iff.1 hIJ))
  certainty I G hG h := by
    simp only [knowing] at h
    split_ifs at h with hI
    · cases h
    · obtain ⟨_, -, -, e⟩ := h; cases e
  consistency I G hG := by
    rintro ⟨P, hP, hPI⟩
    exact knowing_not_someNo x (x.mono ((knowing_pro x).1 hP) hPI)
  closed q hq I hI G hG := by
    have hroot : x.IsRoot q := by
      by_contra h
      obtain ⟨c, d, hcd, hqd⟩ := x.closed h
      have hn : ¬ PMeets (q, q) (c, d) := by
        rintro ⟨m, h1, h2⟩
        have h1' : m ∈ interval q q := h1
        rw [interval_self, Set.mem_singleton_iff] at h1'
        exact hqd (h1' ▸ h2)
      obtain ⟨K, hK, hKd⟩ := exists_guard_disjoint hn
      obtain ⟨P, hP, hPK⟩ := hq K hK
      obtain ⟨m, h1, h2⟩ := x.inter_nonempty ((knowing_pro x).1 hP) hcd
      exact hKd ⟨m, hPK m h1, h2⟩
    refine knowing_not_someNo x (x.rel_of_root hroot ?_)
    rcases hI with rfl | rfl
    · exact bet_left _ _
    · exact bet_right _ _

theorem knowing_rel : (knowing x).rel (knowing_isComplete x).toIsProto = x := by
  symm
  exact generate_unique _ fun P hP => (knowing_pro x).1 hP

end Reflexive

/-- The remark on non-Archimedean fields: there is a complete guarded oracle all of whose
prophecies are longer than every natural number.  Its prophecies form a bracketing family that
is not fine. -/
theorem exists_guarded_without_short {F : Type*} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {u : F} (hu : ∀ n : ℕ, (n : F) ≤ u) :
    ∃ R : GuardedType F, R.IsComplete ∧ IsBracketing R.Pro ∧ ¬ IsFineFamily R.Pro ∧
      ∀ P ∈ R.Pro, ∀ n : ℕ, (n : F) ≤ |P.1 - P.2| := by
  have key : ∀ P ∈ (knowing (gapRelation hu)).Pro, ∀ n : ℕ, (n : F) ≤ |P.1 - P.2| := by
    intro P hP n
    obtain ⟨⟨k, hk⟩, h2⟩ := gapRelation_rel hu ((knowing_pro _).1 hP)
    have h3 := h2 (n + k)
    push_cast at h3
    rw [← max_sub_min_eq_abs']
    linarith
  refine ⟨knowing (gapRelation hu), knowing_isComplete _,
    (knowing_isComplete _).toIsProto.isBracketing, fun hf => ?_, key⟩
  obtain ⟨P, hP, hlt⟩ := hf.2 1 one_pos
  have := key P hP 1
  rw [Nat.cast_one] at this
  exact absurd hlt (not_lt.2 this)

end Oracles
