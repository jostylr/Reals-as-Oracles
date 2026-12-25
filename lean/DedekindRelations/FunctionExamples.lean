import DedekindRelations.DirectRoots
import DedekindRelations.Isomorphism
import DedekindRelations.BaseDependence
import DedekindRelations.IntervalArithmetic

/-!
# The examples of Section 10: functions of the rationals

A converse to `compatible_of_approx` (the criterion of the subsection "Functions of the
rationals"), then the step function, the floor and Thomae's function, which are compatible at
every relation.
-/

namespace DedekindRelations

open Classical OrderedFieldBase

set_option linter.unusedSectionVars false

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- In an ordered field, `t` is between `a` and `b` when it lies between their minimum and
maximum. -/
theorem bet_iff_min_max {a t b : F} : Bet a t b ↔ min a b ≤ t ∧ t ≤ max a b := by
  rw [bet_iff_le]
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h]
    constructor
    · rintro (h' | h')
      · exact h'
      · exact ⟨by linarith, by linarith⟩
    · exact fun h' => Or.inl h'
  · rw [min_eq_right h, max_eq_left h]
    constructor
    · rintro (h' | h')
      · exact ⟨by linarith, by linarith⟩
      · exact h'
    · exact fun h' => Or.inr h'

section General

variable {ι : Type*}

/-- If the values of `f` on small `x`-boxes are all near `v`, then `f` is compatible at `x`
and its extension there is rooted at `v`. -/
theorem ext_eq_ofPoint_of_approx (f : (ι → F) → F) (x : ι → Relation F) (v : F)
    (h : ∀ ε > 0, ∃ I : ι → F × F, IsBox x I ∧ ∀ p ∈ boxSet I, |f p - v| ≤ ε) :
    ∃ hc : Compatible f x, ext f x hc = Relation.ofPoint v := by
  have hc : Compatible f x := compatible_of_approx f x fun ε hε => by
    obtain ⟨I, hI, h'⟩ := h ε hε
    exact ⟨I, hI, v, h'⟩
  refine ⟨hc, eq_of_forall_near fun ε hε => ?_⟩
  obtain ⟨I, hI, h'⟩ := h ε hε
  exact ⟨v, near_ext hc hI h', near_ofPoint hε.le⟩

/-- A function of one variable that is constant on some `x`-interval is compatible at `x`,
and its extension is rooted at that constant. -/
theorem ext_eq_ofPoint_of_const (f : (Unit → F) → F) (x : Relation F) {a b v : F}
    (hab : x.rel a b) (h : ∀ t, Bet a t b → f (fun _ => t) = v) :
    ∃ hc : Compatible f (fun _ => x), ext f (fun _ => x) hc = Relation.ofPoint v := by
  refine ext_eq_ofPoint_of_approx f _ v fun ε hε => ⟨fun _ => (a, b), fun _ => hab, ?_⟩
  intro p hp
  have : p = fun _ => p () := funext fun _ => rfl
  rw [this, h (p ()) (hp ()), sub_self, abs_zero]
  exact hε.le

/-- The criterion of the subsection "Functions of the rationals", for any number of
variables: over an Archimedean field, `f` is compatible at `x` exactly when for every
`ε > 0` some `x`-box has its image inside an interval of length at most `ε`. -/
theorem compatible_iff_approx [Archimedean F] (f : (ι → F) → F) (x : ι → Relation F) :
    Compatible f x ↔
      ∀ ε > 0, ∃ I : ι → F × F, IsBox x I ∧ ∃ c, ∀ p ∈ boxSet I, |f p - c| ≤ ε := by
  refine ⟨fun hc ε hε => ?_, compatible_of_approx f x⟩
  obtain ⟨r, ⟨J, ⟨I, hI, hJ⟩, J', ⟨I', hI', hJ'⟩, hr⟩, hlen⟩ :=
    (isFineFamily_interFamily hc).1.2 ε hε
  obtain ⟨I'', hI'', hset⟩ := hI.inter hI'
  refine ⟨I'', hI'', r.1, fun p hp => ?_⟩
  rw [hset] at hp
  have hmem : f p ∈ interval r.1 r.2 := by
    rw [hr]
    exact ⟨hJ p hp.1, hJ' p hp.2⟩
  have h1 := bet_iff_min_max.1 hmem
  rw [abs_lt] at hlen
  rw [abs_le]
  rcases le_total r.1 r.2 with hle | hle
  · rw [min_eq_left hle, max_eq_right hle] at h1
    exact ⟨by linarith, by linarith⟩
  · rw [min_eq_right hle, max_eq_left hle] at h1
    exact ⟨by linarith, by linarith⟩

end General

/-! ## The step at a point of the base -/

/-- The step at `0`: `0` below `0`, and `1` from `0` on. -/
noncomputable def step (q : F) : F := if q < 0 then 0 else 1

/-- A relation that is not rooted at `0` has an interval on one side of `0`, and the side
tells whether the relation is below `0̄`. -/
theorem exists_rel_side {x : Relation F} (hx : ¬ x.IsRoot 0) :
    ∃ c d, x.rel c d ∧ ∀ t, Bet c t d → (t < 0 ↔ x < Relation.ofPoint 0) := by
  obtain ⟨c, d, hcd, h0⟩ := x.closed hx
  refine ⟨c, d, hcd, fun t ht => ?_⟩
  have hdis : Disjoint (interval c d) (interval (0 : F) 0) := by
    rw [Set.disjoint_left]
    intro s hs hs0
    rw [mem_interval, bet_self_iff] at hs0
    exact h0 (hs0 ▸ hs)
  exact ((Relation.lt_iff_of_disjoint (I := (c, d)) (J := ((0 : F), 0)) hcd
    (Relation.ofPoint_isRoot 0) hdis ht (bet_left 0 0)).1).symm

/-- The step is compatible at every relation. Its extension is `0̄` below `0̄` and `1̄` from
`0̄` on. -/
theorem compatible_step (x : Relation F) :
    ∃ hc : Compatible (fun p : Unit → F => step (p ())) (fun _ => x),
      ext _ _ hc = if x < Relation.ofPoint 0 then Relation.ofPoint (0 : F)
        else Relation.ofPoint 1 := by
  by_cases hx : x.IsRoot 0
  · have hx' : x = Relation.ofPoint 0 := Relation.eq_ofPoint_of_isRoot hx
    subst hx'
    refine ⟨compatible_rootedAt _ (fun _ => (0 : F)), ?_⟩
    have h1 : (if Relation.ofPoint (0 : F) < Relation.ofPoint 0 then Relation.ofPoint (0 : F)
        else Relation.ofPoint 1) = Relation.ofPoint 1 := by simp
    rw [h1]
    exact (ext_rootedAt (fun p : Unit → F => step (p ())) (fun _ => (0 : F))
      (compatible_rootedAt _ _)).trans (by simp [step])
  · obtain ⟨c, d, hcd, hside⟩ := exists_rel_side hx
    by_cases hlt : x < Relation.ofPoint 0
    · have h1 : (if x < Relation.ofPoint 0 then Relation.ofPoint (0 : F)
          else Relation.ofPoint 1) = Relation.ofPoint 0 := by simp [hlt]
      rw [h1]
      exact ext_eq_ofPoint_of_const _ x hcd fun t ht => by simp [step, (hside t ht).2 hlt]
    · have h1 : (if x < Relation.ofPoint 0 then Relation.ofPoint (0 : F)
          else Relation.ofPoint 1) = Relation.ofPoint 1 := by simp [hlt]
      rw [h1]
      exact ext_eq_ofPoint_of_const _ x hcd fun t ht => by
        have : ¬ t < 0 := fun h => hlt ((hside t ht).1 h)
        simp [step, this]

/-! ## Avoiding a discrete set -/

variable [Archimedean F]

/-- If the points of `S` are at least `δ` apart, a relation with no root in `S` has an
interval that misses `S`. This is the common step in the floor and Thomae examples. -/
theorem exists_rel_avoiding {x : Relation F} {S : Set F} {δ : F} (hδ : 0 < δ)
    (hS : ∀ s ∈ S, ∀ t ∈ S, |s - t| < δ → s = t) (hx : ∀ s ∈ S, ¬ x.IsRoot s) :
    ∃ c d, x.rel c d ∧ ∀ t, Bet c t d → t ∉ S := by
  obtain ⟨a, b, hab, hlen⟩ := x.bisection δ hδ
  by_cases hex : ∃ s, Bet a s b ∧ s ∈ S
  · obtain ⟨s, hs, hsS⟩ := hex
    obtain ⟨c, d, hcd, hsn⟩ := x.closed (hx s hsS)
    obtain ⟨e, f, hef, hint⟩ := x.intersection hab hcd
    refine ⟨e, f, hef, fun t ht htS => ?_⟩
    have ht' : t ∈ interval a b ∩ interval c d := hint ▸ ht
    have hts : t = s := by
      refine hS t htS s hsS (lt_of_le_of_lt ?_ hlen)
      have h1 := bet_iff_min_max.1 ht'.1
      have h2 := bet_iff_min_max.1 hs
      rcases le_total a b with hle | hle
      · rw [min_eq_left hle, max_eq_right hle] at h1 h2
        rw [abs_sub_comm a b, abs_of_nonneg (by linarith : (0 : F) ≤ b - a), abs_le]
        exact ⟨by linarith, by linarith⟩
      · rw [min_eq_right hle, max_eq_left hle] at h1 h2
        rw [abs_of_nonneg (by linarith : (0 : F) ≤ a - b), abs_le]
        exact ⟨by linarith, by linarith⟩
    exact hsn (hts ▸ ht'.2)
  · exact ⟨a, b, hab, fun t ht htS => hex ⟨t, ht, htS⟩⟩

/-! ## The floor and Thomae's function over the rationals -/

/-- The floor is compatible at every relation of `ℚ`: it jumps only at integers, which are
points of the base. -/
theorem compatible_floor (x : Relation ℚ) :
    Compatible (fun p : Unit → ℚ => ((⌊p ()⌋ : ℤ) : ℚ)) (fun _ => x) := by
  by_cases hx : x.Rooted
  · obtain ⟨q, hq⟩ := hx
    rw [Relation.eq_ofPoint_of_isRoot hq]
    exact compatible_rootedAt _ (fun _ => q)
  · have hS : ∀ s ∈ Set.range ((↑) : ℤ → ℚ), ∀ t ∈ Set.range ((↑) : ℤ → ℚ),
        |s - t| < 1 → s = t := by
      rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ h
      have h1 : |m - n| < 1 := by exact_mod_cast h
      have h2 := Int.abs_lt_one_iff.1 h1
      have h3 : m = n := by omega
      rw [h3]
    obtain ⟨c, d, hcd, hav⟩ := exists_rel_avoiding one_pos hS (fun s _ hs => hx ⟨s, hs⟩)
    refine (ext_eq_ofPoint_of_const _ x hcd (v := ((⌊min c d⌋ : ℤ) : ℚ)) fun t ht => ?_).1
    show ((⌊t⌋ : ℤ) : ℚ) = ((⌊min c d⌋ : ℤ) : ℚ)
    have ht' := bet_iff_min_max.1 ht
    have hle : ⌊min c d⌋ ≤ ⌊t⌋ := Int.floor_le_floor ht'.1
    by_contra hne
    have hlt : ⌊min c d⌋ + 1 ≤ ⌊t⌋ := by
      rcases hle.lt_or_eq with h | h
      · omega
      · exact absurd (by rw [h]) hne
    have h1 : min c d < ((⌊min c d⌋ + 1 : ℤ) : ℚ) := by
      push_cast; exact Int.lt_floor_add_one _
    have h2 : ((⌊min c d⌋ + 1 : ℤ) : ℚ) ≤ ⌊t⌋ := by exact_mod_cast hlt
    have h3 : ((⌊t⌋ : ℤ) : ℚ) ≤ t := Int.floor_le t
    exact hav _ (bet_iff_min_max.2 ⟨by linarith, by linarith⟩) ⟨⌊t⌋, rfl⟩

/-- Thomae's function: `1 / k` at the fraction `m / k` in lowest terms. -/
def thomae (q : ℚ) : ℚ := 1 / q.den

/-- A fraction with denominator at most `N` is an integer multiple of `1 / N!`. -/
theorem exists_int_mul_factorial {t : ℚ} {N : ℕ} (h : t.den ≤ N) :
    ∃ k : ℤ, t * (N.factorial : ℚ) = k := by
  obtain ⟨m, hm⟩ := Nat.dvd_factorial t.den_pos h
  refine ⟨t.num * m, ?_⟩
  have h2 : (N.factorial : ℚ) = t.den * m := by rw [hm]; push_cast; ring
  rw [h2, show t * ((t.den : ℚ) * m) = (t * t.den) * m by ring, Rat.mul_den_eq_num]
  push_cast
  ring

/-- Thomae's function is compatible at every unrooted relation, with extension `0̄` there. -/
theorem ext_thomae {x : Relation ℚ} (hx : ¬ x.Rooted) :
    ∃ hc : Compatible (fun p : Unit → ℚ => thomae (p ())) (fun _ => x),
      ext _ _ hc = Relation.ofPoint 0 := by
  refine ext_eq_ofPoint_of_approx _ _ 0 fun ε hε => ?_
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  have hf : (0 : ℚ) < ((N + 1).factorial : ℚ) := by positivity
  have hδ : (0 : ℚ) < 1 / ((N + 1).factorial : ℚ) := by positivity
  have hS : ∀ s ∈ {t : ℚ | t.den ≤ N + 1}, ∀ t ∈ {t : ℚ | t.den ≤ N + 1},
      |s - t| < 1 / ((N + 1).factorial : ℚ) → s = t := by
    intro s hs t ht h
    obtain ⟨k, hk⟩ := exists_int_mul_factorial hs
    obtain ⟨l, hl⟩ := exists_int_mul_factorial ht
    have h1 : |(k : ℚ) - l| < 1 := by
      rw [← hk, ← hl, ← sub_mul, abs_mul, abs_of_pos hf]
      rwa [lt_div_iff₀ hf] at h
    have h2 : |k - l| < 1 := by exact_mod_cast h1
    have h3 := Int.abs_lt_one_iff.1 h2
    have h4 : k = l := by omega
    have h5 : s * ((N + 1).factorial : ℚ) = t * ((N + 1).factorial : ℚ) := by rw [hk, hl, h4]
    exact mul_right_cancel₀ hf.ne' h5
  obtain ⟨c, d, hcd, hav⟩ := exists_rel_avoiding hδ hS (fun s _ hs => hx ⟨s, hs⟩)
  refine ⟨fun _ => (c, d), fun _ => hcd, fun p hp => ?_⟩
  have hden : N + 1 < (p ()).den := not_le.1 (hav (p ()) (hp ()))
  show |thomae (p ()) - 0| ≤ ε
  have hpos : (0 : ℚ) < (p ()).den := by exact_mod_cast (p ()).den_pos
  rw [sub_zero, thomae, abs_of_nonneg (by positivity)]
  have h1 : (1 : ℚ) / (p ()).den ≤ 1 / ((N : ℚ) + 1) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast hden.le
  linarith

/-- Thomae's function is compatible at every relation. -/
theorem compatible_thomae (x : Relation ℚ) :
    Compatible (fun p : Unit → ℚ => thomae (p ())) (fun _ => x) := by
  by_cases hx : x.Rooted
  · obtain ⟨q, hq⟩ := hx
    rw [Relation.eq_ofPoint_of_isRoot hq]
    exact compatible_rootedAt _ (fun _ => q)
  · exact (ext_thomae hx).1

/-! ## Roots, and a jump at an unrooted relation -/

theorem realIso_ofPoint (a : ℚ) : Relation.realIso (Relation.ofPoint a) = (a : ℝ) := by
  have h : Relation.ofPoint a = ((a : ℚ) : Relation ℚ) := eq_ratCast Relation.ofPointHom a
  rw [h, map_ratCast]

theorem ofPoint_le_realIso_symm {a : ℚ} {r : ℝ} :
    Relation.ofPoint a ≤ (Relation.realIso (F := ℚ)).symm r ↔ (a : ℝ) ≤ r := by
  have h1 : Relation.realIso ((Relation.realIso (F := ℚ)).symm r) = r := (Relation.realIso (F := ℚ)).apply_symm_apply r
  rw [← realIso_ofPoint a]
  conv_rhs => rw [← h1]
  exact (map_le_map_iff (Relation.realIso (F := ℚ))).symm

theorem realIso_symm_le_ofPoint {a : ℚ} {r : ℝ} :
    (Relation.realIso (F := ℚ)).symm r ≤ Relation.ofPoint a ↔ r ≤ (a : ℝ) := by
  have h1 : Relation.realIso ((Relation.realIso (F := ℚ)).symm r) = r := (Relation.realIso (F := ℚ)).apply_symm_apply r
  rw [← realIso_ofPoint a]
  conv_rhs => rw [← h1]
  exact (map_le_map_iff (Relation.realIso (F := ℚ))).symm

/-- The positive `n`-th root of `q`, taken from Mathlib's real numbers through `realIso`. -/
noncomputable def nthRoot (n : ℕ) (q : ℚ) : Relation ℚ :=
  Relation.realIso.symm ((q : ℝ) ^ ((n : ℝ)⁻¹))

theorem nthRoot_pow {n : ℕ} (hn : n ≠ 0) {q : ℚ} (hq : 0 ≤ q) :
    nthRoot n q ^ n = Relation.ofPoint q := by
  have h : Relation.realIso (nthRoot n q ^ n) = Relation.realIso (Relation.ofPoint q) := by
    rw [map_pow, nthRoot, OrderRingIso.apply_symm_apply, realIso_ofPoint,
      Real.rpow_inv_natCast_pow (by exact_mod_cast hq) hn]
  exact (Relation.realIso (F := ℚ)).injective h

/-- The description of the `n`-th root in Section 3: `a ∣ b` is an interval of the positive
`n`-th root of the positive rational `q` exactly when `q` is between `max(0, a)ⁿ` and
`max(0, b)ⁿ`. In particular that description is a `ℚ`-betweenness relation. -/
theorem nthRoot_rel {n : ℕ} (hn : n ≠ 0) {q : ℚ} (hq : 0 < q) {a b : ℚ} :
    (nthRoot n q).rel a b ↔ Bet (max 0 a ^ n) q (max 0 b ^ n) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hr0 : (0 : ℝ) < (q : ℝ) ^ ((n : ℝ)⁻¹) := Real.rpow_pos_of_pos hq' _
  have hrn : ((q : ℝ) ^ ((n : ℝ)⁻¹)) ^ n = q := Real.rpow_inv_natCast_pow hq'.le hn
  have K1 : ∀ a : ℚ, (a : ℝ) ≤ (q : ℝ) ^ ((n : ℝ)⁻¹) ↔ max 0 a ^ n ≤ q := by
    intro a
    constructor
    · intro h
      have h1 : (max 0 a : ℝ) ≤ (q : ℝ) ^ ((n : ℝ)⁻¹) := max_le hr0.le h
      have h2 := pow_le_pow_left₀ (le_max_left (0 : ℝ) a) h1 n
      rw [hrn] at h2
      exact_mod_cast h2
    · intro h
      by_contra hc
      rw [not_le] at hc
      have h2 := pow_lt_pow_left₀ hc hr0.le hn
      rw [hrn] at h2
      have h3 : max 0 a = a := max_eq_right (by exact_mod_cast (hr0.trans hc).le)
      rw [h3] at h
      have h4 : (a : ℝ) ^ n ≤ q := by exact_mod_cast h
      linarith
  have K2 : ∀ a : ℚ, (q : ℝ) ^ ((n : ℝ)⁻¹) ≤ (a : ℝ) ↔ q ≤ max 0 a ^ n := by
    intro a
    constructor
    · intro h
      have h2 := pow_le_pow_left₀ hr0.le h n
      rw [hrn] at h2
      have h3 : max 0 a = a := max_eq_right (by exact_mod_cast (hr0.trans_le h).le)
      rw [h3]
      exact_mod_cast h2
    · intro h
      by_contra hc
      rw [not_le] at hc
      have h1 : (max 0 a : ℝ) < (q : ℝ) ^ ((n : ℝ)⁻¹) := max_lt hr0 hc
      have h2 := pow_lt_pow_left₀ h1 (le_max_left (0 : ℝ) a) hn
      rw [hrn] at h2
      have h4 : (q : ℝ) ≤ (max 0 a : ℝ) ^ n := by exact_mod_cast h
      linarith
  have aux : ∀ a b : ℚ, a ≤ b →
      ((nthRoot n q).rel a b ↔ Bet (max 0 a ^ n) q (max 0 b ^ n)) := by
    intro a b hab
    have hmono : max 0 a ^ n ≤ max 0 b ^ n :=
      pow_le_pow_left₀ (le_max_left 0 a) (max_le_max le_rfl hab) n
    rw [Relation.rel_iff_le_of_le hab, nthRoot, ofPoint_le_realIso_symm,
      realIso_symm_le_ofPoint, K1, K2, bet_iff_le]
    constructor
    · exact fun h => Or.inl h
    · rintro (h | h)
      · exact h
      · exact ⟨by linarith, by linarith⟩
  rcases le_total a b with h | h
  · exact aux a b h
  · rw [Relation.rel_comm, aux b a h, bet_comm]

/-- Agreement of the five-rule construction with the root transported from ℝ.
The positive case compares the interval tests, without using either power identity. -/
theorem directNthRoot_eq_nthRoot {n : ℕ} (hn : n ≠ 0) {q : ℚ} (hq : 0 ≤ q) :
    directNthRoot hn hq = nthRoot n q := by
  rcases hq.eq_or_lt with rfl | h
  · rw [directNthRoot_zero]
    exact (eq_zero_of_pow_eq_zero (nthRoot_pow hn (le_refl (0 : ℚ)))).symm
  · apply Relation.ext
    funext a b
    exact propext ((directNthRoot_rel hn h).trans (nthRoot_rel hn h).symm)

/-- No rational has square `2`. -/
theorem rat_mul_self_ne_two (a : ℚ) : a * a ≠ 2 := by
  intro h
  have h1 : (|a| : ℚ) * |a| = 2 := by rw [abs_mul_abs_self, h]
  have h2 : Real.sqrt 2 = ((|a| : ℚ) : ℝ) := by
    have : (2 : ℝ) = ((|a| : ℚ) : ℝ) * ((|a| : ℚ) : ℝ) := by exact_mod_cast h1.symm
    rw [this, Real.sqrt_mul_self (by exact_mod_cast abs_nonneg a)]
  exact irrational_sqrt_two.ne_rat _ h2

/-- Every interval of the relation of `√2` contains a point with square below `2` and a point
with square above `2`. -/
theorem sqrtTwo_interval {a b : ℚ} (h : (nthRoot 2 2).rel a b) :
    ∃ t s, Bet a t b ∧ Bet a s b ∧ t * t < 2 ∧ 2 < s * s := by
  wlog hab : a ≤ b generalizing a b
  · obtain ⟨t, s, ht, hs, h1, h2⟩ := this ((nthRoot 2 2).symm h) (le_of_not_ge hab)
    exact ⟨t, s, ht.symm, hs.symm, h1, h2⟩
  have hrel := (nthRoot_rel two_ne_zero two_pos).1 h
  have hmono : max 0 a ^ 2 ≤ max 0 b ^ 2 :=
    pow_le_pow_left₀ (le_max_left 0 a) (max_le_max le_rfl hab) 2
  rw [bet_iff_le] at hrel
  have hboth : max 0 a ^ 2 ≤ 2 ∧ 2 ≤ max 0 b ^ 2 := by
    rcases hrel with h | h
    · exact h
    · exact ⟨by linarith, by linarith⟩
  have hb : 0 < b := by
    by_contra hc
    rw [max_eq_left (not_lt.1 hc)] at hboth
    norm_num at hboth
  rw [max_eq_right hb.le] at hboth
  refine ⟨max 0 a, b, bet_iff_le.2 (Or.inl ⟨le_max_right _ _, max_le hb.le hab⟩),
    bet_right a b, ?_, ?_⟩
  · have := rat_mul_self_ne_two (max 0 a)
    simp only [pow_two] at hboth
    exact lt_of_le_of_ne hboth.1 this
  · have := rat_mul_self_ne_two b
    simp only [pow_two] at hboth
    exact lt_of_le_of_ne hboth.2 (Ne.symm this)

/-- The function that is `0` where `q² < 2` and `1` where `q² > 2` is not compatible at the
relation of `√2`: every member of the image family contains `0` and `1`. -/
theorem not_compatible_jump :
    ¬ Compatible (fun p : Unit → ℚ => step (p () * p () - 2)) (fun _ => nthRoot 2 2) := by
  intro hc
  obtain ⟨J, ⟨I, hI, hJ⟩, hn⟩ := hc.2.2 0 1 zero_ne_one
  obtain ⟨t, s, ht, hs, ht', hs'⟩ := sqrtTwo_interval (hI ())
  have e0 : Bet J.1 (step (t * t - 2)) J.2 := hJ (fun _ => t) (fun _ => ht)
  have e1 : Bet J.1 (step (s * s - 2)) J.2 := hJ (fun _ => s) (fun _ => hs)
  have h0 : step (t * t - 2) = 0 := by simp [step, ht']
  have h1 : step (s * s - 2) = 1 := by
    have : ¬ s * s - 2 < 0 := by linarith
    simp [step, this]
  rw [h0] at e0
  rw [h1] at e1
  exact hn ⟨e0, e1⟩

/-- `q ↦ q² - 2` is compatible at the relation of `√2`, with extension `0̄`. -/
theorem ext_sq_sub_two :
    ∃ hf : Compatible (fun p : Unit → ℚ => p () * p () - 2) (fun _ => nthRoot 2 2),
      ext _ _ hf = Relation.ofPoint 0 := by
  refine ext_eq_ofPoint_of_approx _ _ 0 fun ε hε => ?_
  let e : Expr ℚ Unit := .add (.mul (.var ()) (.var ())) (.neg (.const 2))
  obtain ⟨I, hI, h⟩ := e.approx (fun _ => nthRoot 2 2) ⟨⟨trivial, trivial⟩, trivial⟩ ε hε
  refine ⟨I, hI, fun p hp => ?_⟩
  have h1 := (h p hp).2
  have hz : e.evalR (fun _ => nthRoot 2 2) = Relation.ofPoint 0 := by
    show nthRoot 2 2 * nthRoot 2 2 + -Relation.ofPoint 2 = Relation.ofPoint 0
    rw [← pow_two, nthRoot_pow two_ne_zero (by norm_num)]
    exact add_neg_cancel _
  rw [hz] at h1
  have h2 : |0 - (p () * p () + -2)| ≤ ε := abs_le_of_bet hε.le ((near_iff_rel hε.le).1 h1)
  show |p () * p () - 2 - 0| ≤ ε
  rw [abs_le] at h2 ⊢
  exact ⟨by linarith, by linarith⟩

/-- Composition can fail at a rooted inner value: with `f(q) = q² - 2` and the step `s`,
`s̄(f̄(x)) = 1̄` at the relation `x` of `√2`, while `s ∘ f` is not compatible at `x`. -/
theorem composition_counterexample :
    ∃ hf : Compatible (fun p : Unit → ℚ => p () * p () - 2) (fun _ => nthRoot 2 2),
      (∃ hs : Compatible (fun p : Unit → ℚ => step (p ())) (fun _ => ext _ _ hf),
        ext _ _ hs = Relation.ofPoint 1) ∧
      ¬ Compatible (fun p : Unit → ℚ => step (p () * p () - 2)) (fun _ => nthRoot 2 2) := by
  obtain ⟨hf, hext⟩ := ext_sq_sub_two
  refine ⟨hf, ?_, not_compatible_jump⟩
  rw [hext]
  obtain ⟨hs, h⟩ := compatible_step (Relation.ofPoint (0 : ℚ))
  exact ⟨hs, by simpa using h⟩

/-! ## Bases of the rationals -/

section Base

variable {Q : Type*} [LinearBetweenness Q] [DenseBetweenness Q]

/-- A relation rooted at `q` corresponds to a rooted relation of the base `D` exactly when
`q` is in `D`. -/
theorem IsBase.restrict_ofPoint_rooted_iff {D : Set Q} [IsBase D] {q : Q} :
    (IsBase.restrict (D := D) (Relation.ofPoint q)).Rooted ↔ q ∈ D := by
  constructor
  · rintro ⟨d, hd⟩
    have h := IsBase.restrict_isRoot.1 hd
    rw [Relation.ofPoint_isRoot_iff] at h
    exact h ▸ d.2
  · intro h
    exact ⟨⟨q, h⟩, IsBase.restrict_isRoot.2 (Relation.ofPoint_isRoot q)⟩

end Base

/-- The finite decimals. -/
def decimals : Set ℚ := {q | ∃ (m : ℤ) (k : ℕ), q = m / 10 ^ k}

theorem exists_decimal_between {a b : ℚ} (h : a < b) : ∃ s ∈ decimals, a < s ∧ s < b := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / (b - a)) (by norm_num : (1 : ℚ) < 10)
  have hp : (0 : ℚ) < 10 ^ k := by positivity
  have hba : 0 < b - a := sub_pos.2 h
  have h1 : 1 < (b - a) * 10 ^ k := by rwa [div_lt_iff₀' hba] at hk
  refine ⟨((⌊a * 10 ^ k⌋ + 1 : ℤ) : ℚ) / 10 ^ k, ⟨_, k, rfl⟩, ?_, ?_⟩
  · rw [lt_div_iff₀ hp]
    push_cast
    exact Int.lt_floor_add_one _
  · rw [div_lt_iff₀ hp]
    push_cast
    have := Int.floor_le (a * 10 ^ k)
    linarith

/-- The finite decimals are a base of the rationals. -/
instance isBase_decimals : IsBase decimals where
  dense := by
    intro a b hab
    rcases lt_or_gt_of_ne hab with h | h
    · obtain ⟨s, hs, h1, h2⟩ := exists_decimal_between h
      exact ⟨s, hs, sbet_iff_lt.2 (Or.inl ⟨h1, h2⟩)⟩
    · obtain ⟨s, hs, h1, h2⟩ := exists_decimal_between h
      exact ⟨s, hs, sbet_iff_lt.2 (Or.inr ⟨h1, h2⟩)⟩
  cover := by
    intro q
    refine ⟨((⌊q⌋ : ℤ) : ℚ), ⟨⌊q⌋, 0, by simp⟩, ((⌊q⌋ + 1 : ℤ) : ℚ), ⟨⌊q⌋ + 1, 0, by simp⟩,
      bet_iff_le.2 (Or.inl ⟨Int.floor_le q, ?_⟩)⟩
    push_cast
    exact (Int.lt_floor_add_one q).le

theorem third_not_decimal : (1 / 3 : ℚ) ∉ decimals := by
  rintro ⟨m, k, h⟩
  have hp : (0 : ℚ) < 10 ^ k := by positivity
  have h1 : (10 : ℚ) ^ k = 3 * m := by
    field_simp at h
    linarith
  have h2 : (10 : ℤ) ^ k = 3 * m := by exact_mod_cast h1
  have h3 : (10 : ℤ) ^ k ≡ 1 ^ k [ZMOD 3] := Int.ModEq.pow k (by decide)
  rw [one_pow, h2] at h3
  have h4 : (3 * m) % 3 = 1 % 3 := h3
  omega

/-- Among the decimal relations, `1/3` is unrooted. -/
theorem third_unrooted :
    ¬ (IsBase.restrict (D := decimals) (Relation.ofPoint (1 / 3 : ℚ))).Rooted := by
  rw [IsBase.restrict_ofPoint_rooted_iff]
  exact third_not_decimal

/-- Over the finite decimals, `1/3` is described without division: `c ∣ d` contains `1/3`
exactly when `I · (c ∣ d)` contains `1` for every decimal interval `I` containing `3`. -/
theorem third_rel_iff {c d : ℚ} :
    Bet c (1 / 3) d ↔
      ∀ a ∈ decimals, ∀ b ∈ decimals, Bet a 3 b → mulLo a b c d ≤ 1 ∧ 1 ≤ mulHi a b c d := by
  have h3 : Relation.ofPoint (3 : ℚ) ≠ 0 := fun h => by
    have := Relation.ofPoint_injective h
    norm_num at this
  have := Relation.inv_rel_iff_base (D := decimals) h3 (c := c) (d := d)
  rw [Relation.ofPoint_inv] at this
  rw [one_div]
  exact this

/-- The rationals that are not integers. -/
def nonIntegers : Set ℚ := {q | ∀ n : ℤ, q ≠ n}

theorem exists_nonInteger_between {a b : ℚ} (h : a < b) :
    ∃ s ∈ nonIntegers, a < s ∧ s < b := by
  have hw0 : 0 < min (b - a) 1 := lt_min (sub_pos.2 h) one_pos
  have hw1 : min (b - a) 1 ≤ 1 := min_le_right _ _
  have hwb : min (b - a) 1 ≤ b - a := min_le_left _ _
  by_cases h1 : a + min (b - a) 1 / 3 ∈ nonIntegers
  · exact ⟨_, h1, by linarith, by linarith⟩
  · refine ⟨a + 2 * min (b - a) 1 / 3, fun n hn => h1 fun m hm => ?_, by linarith,
      by linarith⟩
    have h2 : ((n - m : ℤ) : ℚ) = min (b - a) 1 / 3 := by push_cast; linarith
    have h3 : (0 : ℚ) < ((n - m : ℤ) : ℚ) := by rw [h2]; linarith
    have h4 : ((n - m : ℤ) : ℚ) < 1 := by rw [h2]; linarith
    have h5 : 0 < n - m := by exact_mod_cast h3
    have h6 : n - m < 1 := by exact_mod_cast h4
    omega

/-- `ℚ ∖ ℤ` is a base of the rationals. -/
instance isBase_nonIntegers : IsBase nonIntegers where
  dense := by
    intro a b hab
    rcases lt_or_gt_of_ne hab with h | h
    · obtain ⟨s, hs, h1, h2⟩ := exists_nonInteger_between h
      exact ⟨s, hs, sbet_iff_lt.2 (Or.inl ⟨h1, h2⟩)⟩
    · obtain ⟨s, hs, h1, h2⟩ := exists_nonInteger_between h
      exact ⟨s, hs, sbet_iff_lt.2 (Or.inr ⟨h1, h2⟩)⟩
  cover := by
    intro q
    obtain ⟨u, hu, -, hu2⟩ := exists_nonInteger_between (sub_one_lt q)
    obtain ⟨v, hv, hv1, -⟩ := exists_nonInteger_between (lt_add_one q)
    exact ⟨u, hu, v, hv, bet_iff_le.2 (Or.inl ⟨hu2.le, hv1.le⟩)⟩

/-- Over the base `ℚ ∖ ℤ` the floor is not compatible at the relation of an integer `n`:
every interval with non-integer ends around `n` has points with floor `n - 1` and points with
floor `n`, so the image family is coarse. -/
theorem not_compatible_floor_nonIntegers (n : ℤ) :
    ¬ Compatible (fun p : Unit → nonIntegers => ((⌊(p ()).1⌋ : ℤ) : ℚ))
      (fun _ => IsBase.restrict (Relation.ofPoint (n : ℚ))) := by
  intro hc
  have hne : (n : ℚ) - 1 ≠ n := by intro h; linarith
  obtain ⟨J, ⟨I, hI, hJ⟩, hn⟩ := hc.2.2 ((n : ℚ) - 1) n hne
  have hrel : Bet (I ()).1.1 (n : ℚ) (I ()).2.1 := IsBase.restrict_rel.1 (hI ())
  rw [bet_iff_min_max] at hrel
  have hlo : min (I ()).1.1 (I ()).2.1 < n := by
    refine lt_of_le_of_ne hrel.1 ?_
    rcases min_choice (I ()).1.1 (I ()).2.1 with h | h <;> rw [h]
    · exact (I ()).1.2 n
    · exact (I ()).2.2 n
  have hhi : (n : ℚ) < max (I ()).1.1 (I ()).2.1 := by
    refine lt_of_le_of_ne hrel.2 ?_
    rcases max_choice (I ()).1.1 (I ()).2.1 with h | h <;> rw [h]
    · exact ((I ()).1.2 n).symm
    · exact ((I ()).2.2 n).symm
  have key : ∀ t : ℚ, ∀ m : ℤ, min (I ()).1.1 (I ()).2.1 ≤ t → t ≤ max (I ()).1.1 (I ()).2.1 →
      (m : ℚ) < t → t < m + 1 → Bet J.1 (m : ℚ) J.2 := by
    intro t m h1 h2 h3 h4
    have ht : t ∈ nonIntegers := by
      intro k hk
      rw [hk] at h3 h4
      have h5 : m < k := by exact_mod_cast h3
      have h6 : k < m + 1 := by exact_mod_cast h4
      omega
    have hb := hJ (fun _ => ⟨t, ht⟩) (fun _ => IsBase.bet_iff.2 (bet_iff_min_max.2 ⟨h1, h2⟩))
    have hfl : ⌊t⌋ = m := Int.floor_eq_iff.2 ⟨h3.le, h4⟩
    simpa [hfl] using hb
  have hA := max_lt hlo (show (n : ℚ) - 1 < n by linarith)
  have hB := lt_min hhi (show (n : ℚ) < n + 1 by linarith)
  have e0 := key ((max (min (I ()).1.1 (I ()).2.1) ((n : ℚ) - 1) + n) / 2) (n - 1)
    (by linarith [le_max_left (min (I ()).1.1 (I ()).2.1) ((n : ℚ) - 1)]) (by linarith)
    (by push_cast; linarith [le_max_right (min (I ()).1.1 (I ()).2.1) ((n : ℚ) - 1)])
    (by push_cast; linarith)
  have e1 := key ((n + min (max (I ()).1.1 (I ()).2.1) ((n : ℚ) + 1)) / 2) n
    (by linarith) (by linarith [min_le_left (max (I ()).1.1 (I ()).2.1) ((n : ℚ) + 1)])
    (by linarith) (by linarith [min_le_right (max (I ()).1.1 (I ()).2.1) ((n : ℚ) + 1)])
  rw [Int.cast_sub, Int.cast_one] at e0
  exact hn ⟨e0, e1⟩

end DedekindRelations
