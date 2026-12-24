import Oracles.CoarseWork
import DedekindRelations.Limits
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# An integral from enclosures (Section 7.4 of `oracles.tex`)

An interval extension of `f` on `U = a ∣ b` gives, for each partition of `U`, a rational interval
containing the integral of the extended function, of width at most `(b - a) ω(h)`.
-/

namespace Oracles

open DedekindRelations DedekindRelations.OrderedFieldBase MeasureTheory Filter Topology
open DedekindRelations.Relation (ofPoint)

/-- A partition of `a ∣ b` into `n` cells of positive length at most `h`. -/
structure IsPartition (a b : ℚ) (n : ℕ) (t : ℕ → ℚ) (h : ℚ) : Prop where
  first : t 0 = a
  last : t n = b
  lt : ∀ j < n, t j < t (j + 1)
  mesh : ∀ j < n, t (j + 1) - t j ≤ h

/-- The cell `j`. -/
def cell (t : ℕ → ℚ) (j : ℕ) : Ivl ℚ := Ivl.of (t j) (t (j + 1))

/-- The lower end of `Σ |I_j| F(I_j)`. -/
def sumLo (Fx : Ivl ℚ → Ivl ℚ) (t : ℕ → ℚ) (n : ℕ) : ℚ :=
  ∑ j ∈ Finset.range n, (cell t j).len * (Fx (cell t j)).lo

/-- The upper end of `Σ |I_j| F(I_j)`. -/
def sumHi (Fx : Ivl ℚ → Ivl ℚ) (t : ℕ → ℚ) (n : ℕ) : ℚ :=
  ∑ j ∈ Finset.range n, (cell t j).len * (Fx (cell t j)).hi

section

variable {a b h : ℚ} {n : ℕ} {t : ℕ → ℚ} {Fx : Ivl ℚ → Ivl ℚ}

namespace IsPartition

theorem cell_lo (ht : IsPartition a b n t h) {j : ℕ} (hj : j < n) : (cell t j).lo = t j :=
  min_eq_left (ht.lt j hj).le

theorem cell_hi (ht : IsPartition a b n t h) {j : ℕ} (hj : j < n) : (cell t j).hi = t (j + 1) :=
  max_eq_right (ht.lt j hj).le

theorem cell_len (ht : IsPartition a b n t h) {j : ℕ} (hj : j < n) :
    (cell t j).len = t (j + 1) - t j := by rw [Ivl.len, ht.cell_lo hj, ht.cell_hi hj]

theorem mono (ht : IsPartition a b n t h) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) : t i ≤ t j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (ht.lt j (by omega)).le

theorem cell_subset (ht : IsPartition a b n t h) (hab : a ≤ b) {j : ℕ} (hj : j < n) :
    cell t j ⊆ (⟨a, b, hab⟩ : Ivl ℚ) := by
  refine ⟨?_, ?_⟩
  · rw [ht.cell_lo hj]; exact ht.first.symm.trans_le (ht.mono (Nat.zero_le j) hj.le)
  · rw [ht.cell_hi hj]; exact (ht.mono hj le_rfl).trans_eq ht.last

theorem sum_len (ht : IsPartition a b n t h) : ∑ j ∈ Finset.range n, (cell t j).len = b - a := by
  rw [Finset.sum_congr rfl fun j hj => ht.cell_len (Finset.mem_range.1 hj), Finset.sum_range_sub,
    ht.first, ht.last]

/-- The width of `J`, when the enclosure of each cell has width at most `w`. -/
theorem width (ht : IsPartition a b n t h) {w : ℚ} (hw : ∀ j < n, (Fx (cell t j)).len ≤ w) :
    sumHi Fx t n - sumLo Fx t n ≤ (b - a) * w := by
  rw [sumHi, sumLo, ← Finset.sum_sub_distrib, ← ht.sum_len, Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (hw j (Finset.mem_range.1 hj)) (Ivl.len_nonneg _)

/-- `J` encloses the integral of every integrable function whose values on each real cell lie in the
enclosure of that cell. -/
theorem encloses (ht : IsPartition a b n t h) {G : ℝ → ℝ}
    (hG : IntervalIntegrable G volume a b)
    (hF : ∀ j < n, ∀ r : ℝ, (t j : ℝ) ≤ r → r ≤ t (j + 1) →
      ((Fx (cell t j)).lo : ℝ) ≤ G r ∧ G r ≤ (Fx (cell t j)).hi) :
    (sumLo Fx t n : ℝ) ≤ ∫ r in (a : ℝ)..b, G r ∧ ∫ r in (a : ℝ)..b, G r ≤ sumHi Fx t n := by
  have hlt : ∀ j < n, (t j : ℝ) ≤ t (j + 1) := fun j hj => by exact_mod_cast (ht.lt j hj).le
  have hab : (a : ℝ) ≤ b := by
    rw [← ht.first, ← ht.last]; exact_mod_cast ht.mono (Nat.zero_le n) le_rfl
  have hint : ∀ j < n, IntervalIntegrable G volume (t j) (t (j + 1)) := fun j hj => by
    refine hG.mono_set ?_
    rw [Set.uIcc_of_le (hlt j hj), Set.uIcc_of_le hab]
    refine Set.Icc_subset_Icc ?_ ?_
    · rw [← ht.first]; exact_mod_cast ht.mono (Nat.zero_le j) hj.le
    · rw [← ht.last]; exact_mod_cast ht.mono hj le_rfl
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := fun j => (t j : ℝ)) hint
  simp only [ht.first, ht.last] at hsum
  rw [← hsum]
  simp only [sumLo, sumHi]
  push_cast
  constructor <;> refine Finset.sum_le_sum fun j hj => ?_
  · have hj := Finset.mem_range.1 hj
    have h1 := intervalIntegral.integral_mono_on (hlt j hj)
      (intervalIntegrable_const (c := ((Fx (cell t j)).lo : ℝ))) (hint j hj)
      fun r hr => (hF j hj r hr.1 hr.2).1
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    rw [ht.cell_len hj]; push_cast; exact h1
  · have hj := Finset.mem_range.1 hj
    have h1 := intervalIntegral.integral_mono_on (hlt j hj) (hint j hj)
      (intervalIntegrable_const (c := ((Fx (cell t j)).hi : ℝ)))
      fun r hr => (hF j hj r hr.1 hr.2).2
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    rw [ht.cell_len hj]; push_cast; exact h1

end IsPartition

/-- Partitions of `a ∣ b` of every mesh. -/
theorem exists_partition (hab : a < b) {h : ℚ} (hh : 0 < h) : ∃ n t, IsPartition a b n t h := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / h)
  have hn0 : (0 : ℚ) < n := lt_trans (div_pos (sub_pos.2 hab) hh) hn
  have hd : 0 < (b - a) / n := div_pos (sub_pos.2 hab) hn0
  refine ⟨n, fun j => a + j * ((b - a) / n), by simp, by field_simp; ring, fun j _ => ?_, fun j _ => ?_⟩
  · push_cast; linarith
  · push_cast
    have : (b - a) / n ≤ h := by
      rw [div_lt_iff₀ hh] at hn
      rw [div_le_iff₀ hn0]; linarith
    linarith

/-! ### The extended function -/

variable {f : ℚ → ℚ} {ω : ℚ → ℚ}

/-- `G` is the extension of `f` over the real points of `a ∣ b`. -/
def IsExtOn (f : ℚ → ℚ) (a b : ℚ) (G : ℝ → ℝ) : Prop :=
  ∀ x : Relation ℚ, x.rel a b → ∃ hc : CompatAt f x,
    G (Relation.realIso x) = Relation.realIso (fbar f x hc)

/-- The extension exists. -/
theorem exists_extOn (hab : a ≤ b) (hω : IsModulus ω) (hF : IsIntervalExt f ⟨a, b, hab⟩ ω Fx) :
    ∃ G, IsExtOn f a b G := by
  classical
  refine ⟨fun r => if h : CompatAt f ((Relation.realIso (F := ℚ)).symm r) then
    Relation.realIso (fbar f _ h) else 0, fun x hx => ?_⟩
  have hc : CompatAt f x := compatAt_of_intervalExt hω hF (K := ⟨a, b, hab⟩) hx ⟨le_rfl, le_rfl⟩
  have e : (Relation.realIso (F := ℚ)).symm (Relation.realIso x) = x :=
    (Relation.realIso (F := ℚ)).symm_apply_apply x
  refine ⟨hc, ?_⟩
  simp only [e, hc, dite_true]

/-- Each `F(I)` bounds the extended function on the whole real cell. -/
theorem ext_bounds (hab : a ≤ b) (hF : IsIntervalExt f ⟨a, b, hab⟩ ω Fx) {G : ℝ → ℝ}
    (hG : IsExtOn f a b G) {I : Ivl ℚ} (hI : I ⊆ (⟨a, b, hab⟩ : Ivl ℚ)) {r : ℝ} (h1 : (I.lo : ℝ) ≤ r)
    (h2 : r ≤ I.hi) : ((Fx I).lo : ℝ) ≤ G r ∧ G r ≤ (Fx I).hi := by
  set x := (Relation.realIso (F := ℚ)).symm r
  have e : Relation.realIso x = r := (Relation.realIso (F := ℚ)).apply_symm_apply r
  have hx : x.rel I.lo I.hi := (rel_iff_real I.le).2 (by rw [e]; exact ⟨h1, h2⟩)
  have h3 : (a : ℝ) ≤ I.lo := by exact_mod_cast hI.1
  have h4 : (I.hi : ℝ) ≤ b := by exact_mod_cast hI.2
  obtain ⟨hc, hGx⟩ := hG x ((rel_iff_real hab).2 (by rw [e]; exact ⟨h3.trans h1, h2.trans h4⟩))
  rw [e] at hGx
  rw [hGx]
  exact (rel_iff_real (Fx I).le).1 (fbar_rel_of_intervalExt hF hc hx hI)

/-- The extended function is continuous on `[a, b]`. -/
theorem ext_continuousOn (hab : a < b) (hω : IsModulus ω) (hF : IsIntervalExt f ⟨a, b, hab.le⟩ ω Fx)
    {G : ℝ → ℝ} (hG : IsExtOn f a b G) : ContinuousOn G (Set.Icc a b) := by
  intro r hr
  rw [Metric.continuousWithinAt_iff']
  intro ε hε
  obtain ⟨ε', hε0, hε'⟩ := exists_rat_btwn hε
  obtain ⟨s, hs, hωs⟩ := hω.small ε' (by exact_mod_cast hε0)
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  obtain ⟨l, hl1, hl2⟩ := exists_rat_btwn (show r - s / 2 < r by linarith)
  obtain ⟨u, hu1, hu2⟩ := exists_rat_btwn (show r < r + s / 2 by linarith)
  have hlu : max a l ≤ min b u := by
    have h1 : ((max a l : ℚ) : ℝ) ≤ r := by push_cast; exact max_le hr.1 hl2.le
    have h2 : r ≤ ((min b u : ℚ) : ℝ) := by push_cast; exact le_min hr.2 hu1.le
    exact_mod_cast h1.trans h2
  let I : Ivl ℚ := ⟨max a l, min b u, hlu⟩
  have hI : I ⊆ (⟨a, b, hab.le⟩ : Ivl ℚ) := ⟨le_max_left _ _, min_le_left _ _⟩
  have hlen : I.len ≤ s := by
    have h1 : I.len ≤ u - l := sub_le_sub (min_le_right _ _) (le_max_right _ _)
    have h2 : (u : ℝ) - l ≤ s := by linarith
    exact h1.trans (by exact_mod_cast h2)
  have hw : (((Fx I).hi : ℚ) : ℝ) - (Fx I).lo < ε := by
    have h1 : (Fx I).len < ε' := ((hF.len I hI).trans (hω.mono _ _ (Ivl.len_nonneg _) hlen)).trans_lt hωs
    have h2 : (((Fx I).hi : ℚ) : ℝ) - (Fx I).lo < ε' := by exact_mod_cast h1
    linarith
  have key : ∀ q ∈ Set.Icc (a : ℝ) b, (l : ℝ) < q → q < u →
      ((Fx I).lo : ℝ) ≤ G q ∧ G q ≤ (Fx I).hi := fun q hq h1 h2 =>
    ext_bounds hab.le hF hG hI (by change ((max a l : ℚ) : ℝ) ≤ q; push_cast; exact max_le hq.1 h1.le)
      (by change q ≤ ((min b u : ℚ) : ℝ); push_cast; exact le_min hq.2 h2.le)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hl2 hu1)] with q hq hq'
  have h1 := key q hq hq'.1 hq'.2
  have h2 := key r hr hl2 hu1
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- **An integral from enclosures.**  For a partition of mesh `h`, the interval `Σ |I_j| F(I_j)`
encloses the integral of the extension, and its width is at most `(b - a) ω(h)`. -/
theorem integral_enclosure (hab : a < b) (hω : IsModulus ω)
    (hF : IsIntervalExt f ⟨a, b, hab.le⟩ ω Fx) {G : ℝ → ℝ} (hG : IsExtOn f a b G)
    (ht : IsPartition a b n t h) :
    ((sumLo Fx t n : ℝ) ≤ ∫ r in (a : ℝ)..b, G r ∧ ∫ r in (a : ℝ)..b, G r ≤ sumHi Fx t n) ∧
      sumHi Fx t n - sumLo Fx t n ≤ (b - a) * ω h := by
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab.le
  refine ⟨ht.encloses ?_ fun j hj r h1 h2 => ?_, ht.width fun j hj => ?_⟩
  · refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab']; exact ext_continuousOn hab hω hF hG
  · exact ext_bounds hab.le hF hG (ht.cell_subset hab.le hj) (by rwa [ht.cell_lo hj])
      (by rwa [ht.cell_hi hj])
  · exact (hF.len _ (ht.cell_subset hab.le hj)).trans
      (hω.mono _ _ (Ivl.len_nonneg _) (by rw [ht.cell_len hj]; exact ht.mesh j hj))

/-- Choosing the mesh from the modulus gives intervals of every positive width: a fine generator. -/
theorem integral_fine (hab : a < b) (hω : IsModulus ω) (hF : IsIntervalExt f ⟨a, b, hab.le⟩ ω Fx)
    {G : ℝ → ℝ} (hG : IsExtOn f a b G) {ε : ℚ} (hε : 0 < ε) : ∃ n t,
    ((sumLo Fx t n : ℝ) ≤ ∫ r in (a : ℝ)..b, G r ∧ ∫ r in (a : ℝ)..b, G r ≤ sumHi Fx t n) ∧
      sumHi Fx t n - sumLo Fx t n < ε := by
  have hba := sub_pos.2 hab
  obtain ⟨h, hh, hωh⟩ := hω.small (ε / (b - a)) (div_pos hε hba)
  obtain ⟨n, t, ht⟩ := exists_partition hab hh
  obtain ⟨h1, h2⟩ := integral_enclosure hab hω hF hG ht
  refine ⟨n, t, h1, h2.trans_lt ?_⟩
  rw [lt_div_iff₀ hba] at hωh
  linarith

/-- With enclosure widths bounded only by `ω(|I|) + η` the bound becomes `(b - a) (ω(h) + η)`. -/
theorem integral_enclosure_coarse (hω : ∀ s t, 0 ≤ s → s ≤ t → ω s ≤ ω t) {η : ℚ}
    (ht : IsPartition a b n t h) (hF : ∀ j < n, (Fx (cell t j)).len ≤ ω (cell t j).len + η) {G : ℝ → ℝ}
    (hG : IntervalIntegrable G volume a b)
    (hGF : ∀ j < n, ∀ r : ℝ, (t j : ℝ) ≤ r → r ≤ t (j + 1) →
      ((Fx (cell t j)).lo : ℝ) ≤ G r ∧ G r ≤ (Fx (cell t j)).hi) :
    ((sumLo Fx t n : ℝ) ≤ ∫ r in (a : ℝ)..b, G r ∧ ∫ r in (a : ℝ)..b, G r ≤ sumHi Fx t n) ∧
      sumHi Fx t n - sumLo Fx t n ≤ (b - a) * (ω h + η) := by
  refine ⟨ht.encloses hG hGF, ht.width fun j hj => (hF j hj).trans ?_⟩
  have := hω _ h (Ivl.len_nonneg (cell t j)) (by rw [ht.cell_len hj]; exact ht.mesh j hj)
  linarith

/-- Refining alone need not remove the second term: two constant functions `c` and `c + η` lie in the
same enclosures, and their integrals differ by `(b - a) η`, whatever the partition. -/
theorem coarse_sharp (c η : ℚ) :
    (∫ _r in (a : ℝ)..b, ((c + η : ℚ) : ℝ)) - ∫ _r in (a : ℝ)..b, (c : ℝ) = (b - a) * η := by
  simp only [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring

end

end Oracles
