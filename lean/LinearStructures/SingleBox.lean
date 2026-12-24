import LinearStructures.WallCauchy

/-!
# How much a single accepted box tells us (Section 10 of `linear-structures.tex`)

A value is possible at a family if single members of the family certify it to within every error.
There is at most one possible value for every function exactly when members of the family meet in
old points.  At a puncture the ambiguity remains even for functions on the whole completion.
Allowing only boxes whose closure is a neighborhood repairs the test.
-/

namespace LinearStructures.Walls

open Set Topology

variable {S : Type*}

/-- `b` is a possible value of `f` at the family `x`. -/
def Possible (x : Set (Set S)) (f : S → ℝ) (b : ℝ) : Prop :=
  ∀ ε > 0, ∃ K ∈ x, ∀ p ∈ K, |f p - b| < ε

/-- Members of a family meet in old points exactly when no function has two possible values, and
functions with the two values `0` and `1` are enough to test this. -/
theorem single_box_tfae (x : Set (Set S)) : List.TFAE [
    ∀ K ∈ x, ∀ L ∈ x, (K ∩ L).Nonempty,
    ∀ f : S → ℝ, ∀ b b', Possible x f b → Possible x f b' → b = b',
    ∀ f : S → ℝ, (∀ p, f p = 0 ∨ f p = 1) → ∀ b b', Possible x f b → Possible x f b' → b = b'] := by
  classical
  tfae_have 1 → 2 := by
    intro h f b b' hb hb'
    by_contra hne
    have h0 : 0 < |b - b'| / 2 := half_pos (abs_pos.2 (sub_ne_zero.2 hne))
    obtain ⟨K, hK, h1⟩ := hb _ h0
    obtain ⟨L, hL, h2⟩ := hb' _ h0
    obtain ⟨p, hpK, hpL⟩ := h K hK L hL
    have := abs_sub_le b (f p) b'
    rw [abs_sub_comm b (f p)] at this
    linarith [h1 p hpK, h2 p hpL]
  tfae_have 2 → 3 := fun h f _ => h f
  tfae_have 3 → 1 := by
    intro h K hK L hL
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    have := h (fun p => if p ∈ K then 1 else 0) (fun p => by by_cases hp : p ∈ K <;> simp [hp]) 1 0
      (fun ε hε => ⟨K, hK, fun p hp => by simpa [hp] using hε⟩)
      (fun ε hε => ⟨L, hL, fun p hp => by
        have : p ∉ K := fun hpK => (hne ▸ ⟨hpK, hp⟩ : p ∈ (∅ : Set S))
        simpa [this] using hε⟩)
    exact one_ne_zero this
  tfae_finish

/-- If the members meet pairwise, a possible value exists exactly when some members have images of
arbitrarily small diameter. -/
theorem exists_possible {x : Set (Set S)} (h : ∀ K ∈ x, ∀ L ∈ x, (K ∩ L).Nonempty) (f : S → ℝ) :
    (∃ b, Possible x f b) ↔ ∀ ε > 0, ∃ K ∈ x, ∀ p ∈ K, ∀ q ∈ K, |f p - f q| < ε := by
  constructor
  · rintro ⟨b, hb⟩ ε hε
    obtain ⟨K, hK, h1⟩ := hb _ (half_pos hε)
    refine ⟨K, hK, fun p hp q hq => ?_⟩
    have := abs_sub_le (f p) b (f q)
    rw [abs_sub_comm b] at this
    linarith [h1 p hp, h1 q hq]
  · intro H
    choose K hK hd using fun n : ℕ => H (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
    choose p hp using fun n => h (K n) (hK n) (K n) (hK n)
    have key : ∀ m n, ∀ q ∈ K n, |f (p m) - f q| < 1 / ((m : ℝ) + 1) + 1 / ((n : ℝ) + 1) := by
      intro m n q hq
      obtain ⟨r, hr, hr'⟩ := h (K m) (hK m) (K n) (hK n)
      have := abs_sub_le (f (p m)) (f r) (f q)
      linarith [hd m _ (hp m).1 r hr, hd n r hr' q hq]
    have hcau : CauchySeq fun n => f (p n) := by
      refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hε)
      refine ⟨N, fun n hn => ?_⟩
      have h1 := key n N _ (hp N).1
      have h2 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := Nat.one_div_le_one_div hn
      rw [Real.dist_eq]; linarith
    obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete hcau
    refine ⟨b, fun ε hε => ?_⟩
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨K N, hK N, fun q hq => ?_⟩
    -- compare at a finer stage, inside a common point of the two members
    obtain ⟨δ, hδ, hs⟩ : ∃ δ > 0, 1 / ((N : ℝ) + 1) + δ = ε := ⟨ε - 1 / ((N : ℝ) + 1), by linarith, by ring⟩
    have h1 : ∀ m, |f (p m) - f q| ≤ 1 / ((m : ℝ) + 1) + 1 / ((N : ℝ) + 1) := fun m => (key m N q hq).le
    have h2 : Filter.Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1) + 1 / ((N : ℝ) + 1)) Filter.atTop
        (𝓝 (0 + 1 / ((N : ℝ) + 1))) := tendsto_one_div_add_atTop_nhds_zero_nat.add_const _
    have h3 := le_of_tendsto_of_tendsto' ((hb.sub_const (f q)).abs) h2 h1
    rw [abs_sub_comm]; linarith

/-! ### The puncture -/

/-- The old points: the rational plane without the origin. -/
def punct : Set (ℝ × ℝ) := {z | z ≠ 0 ∧ ∃ p : ℚ × ℚ, z = ((p.1 : ℝ), (p.2 : ℝ))}

/-- The indicator of the horizontal axis on the completed plane, with the value `c` at the
origin. -/
noncomputable def axisExt (c : ℝ) (z : ℝ × ℝ) : ℝ :=
  open Classical in if z = 0 then c else if z.2 = 0 then 1 else 0

/-- The closed rational rectangle, possibly a segment, with old points dense in it. -/
def IsRect (R : Set (ℝ × ℝ)) : Prop :=
  ∃ a b c d : ℚ, a ≤ b ∧ c ≤ d ∧ (a < b ∨ c < d) ∧ R = Icc (a : ℝ) b ×ˢ Icc (c : ℝ) d

/-- Such a rectangle is the closure of its old points. -/
theorem IsRect.closure_old {R : Set (ℝ × ℝ)} (h : IsRect R) : closure (R ∩ punct) = R := by
  obtain ⟨a, b, c, d, hab, hcd, hne, rfl⟩ := h
  refine Subset.antisymm (closure_minimal inter_subset_left (isClosed_Icc.prod isClosed_Icc)) ?_
  have dn : ∀ {a b : ℚ}, a ≤ b → ∀ t ∈ Icc (a : ℝ) b, ∀ ε > 0, ∃ q : ℚ, (q : ℝ) ∈ Icc (a : ℝ) b ∧
      |(q : ℝ) - t| < ε ∧ (a < b → q ≠ 0) := by
    intro a b hab t ht ε hε
    rcases hab.eq_or_lt with rfl | hlt
    · refine ⟨a, ⟨le_rfl, le_rfl⟩, ?_, fun h => absurd h (lt_irrefl _)⟩
      rw [le_antisymm ht.2 ht.1, sub_self, abs_zero]; exact hε
    · have hlt' : (a : ℝ) < b := by exact_mod_cast hlt
      have ho : max (a : ℝ) (t - ε) < min (b : ℝ) (t + ε) :=
        max_lt (lt_min hlt' (by linarith [ht.1])) (lt_min (by linarith [ht.2]) (by linarith))
      obtain ⟨q₁, h1, h2⟩ := exists_rat_btwn ho
      obtain ⟨q₂, h3, h4⟩ := exists_rat_btwn h2
      rw [max_lt_iff] at h1; rw [lt_min_iff] at h2 h4
      by_cases h0 : q₁ = 0
      · refine ⟨q₂, ⟨by linarith, h4.1.le⟩, by rw [abs_lt]; constructor <;> linarith, fun _ h => ?_⟩
        rw [h0, h] at h3; exact lt_irrefl _ h3
      · exact ⟨q₁, ⟨h1.1.le, h2.1.le⟩, by rw [abs_lt]; constructor <;> linarith, fun _ => h0⟩
  rintro ⟨s, t⟩ ⟨hs, ht⟩
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨q, hq, h1, h2⟩ := dn hab s hs ε hε
  obtain ⟨r, hr, h3, h4⟩ := dn hcd t ht ε hε
  refine ⟨(q, r), ⟨⟨hq, hr⟩, fun h => ?_, (q, r), rfl⟩, ?_⟩
  · have h5 : (q : ℝ) = 0 := congrArg Prod.fst h
    have h6 : (r : ℝ) = 0 := congrArg Prod.snd h
    exact hne.elim (fun h => h2 h (by exact_mod_cast h5)) fun h => h4 h (by exact_mod_cast h6)
  · rw [dist_comm, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    exact ⟨h1, h3⟩

/-- Both extensions of the indicator of the axis, with the value `1` or the value `0` at the
puncture, pass the test with single boxes at every completed point, even when the whole closure of
the box has to map to the value. -/
theorem puncture_ambiguous {c : ℝ} (hc : c = 0 ∨ c = 1) (z : ℝ × ℝ) :
    ∃ R, IsRect R ∧ z ∈ R ∧ ∀ w ∈ R, axisExt c w = axisExt c z := by
  classical
  have mem0 : ∀ {t : ℝ}, t ∈ Icc ((0 : ℚ) : ℝ) ((0 : ℚ) : ℝ) → t = 0 := fun h =>
    le_antisymm (by simpa using h.2) (by simpa using h.1)
  by_cases hz : z = 0
  · subst hz
    rcases hc with rfl | rfl
    · refine ⟨_, ⟨0, 0, -1, 1, le_rfl, by norm_num, .inr (by norm_num), rfl⟩, ?_, fun w hw => ?_⟩
      · constructor <;> constructor <;> norm_num
      · have h1 := mem0 hw.1
        by_cases h2 : w.2 = 0
        · rw [show w = 0 from Prod.ext h1 h2]
        · have : w ≠ 0 := fun h => h2 (by rw [h]; rfl)
          simp [axisExt, h2, this]
    · refine ⟨_, ⟨-1, 1, 0, 0, by norm_num, le_rfl, .inl (by norm_num), rfl⟩, ?_, fun w hw => ?_⟩
      · constructor <;> constructor <;> norm_num
      · have h2 := mem0 hw.2
        by_cases h1 : w = 0 <;> simp [axisExt, h1, h2]
  -- a rational interval about a real number, away from zero if the number is not zero
  have iv : ∀ t : ℝ, ∃ a b : ℚ, a < b ∧ t ∈ Icc (a : ℝ) b ∧ (t ≠ 0 → ∀ s ∈ Icc (a : ℝ) b, s ≠ 0) := by
    intro t
    have hpos : 0 < (if t = 0 then 1 else |t|) := by
      split_ifs with h
      · exact one_pos
      · exact abs_pos.2 h
    set r := (if t = 0 then (1 : ℝ) else |t|)
    obtain ⟨a, h1, h2⟩ := exists_rat_btwn (show t - r < t by linarith)
    obtain ⟨b, h3, h4⟩ := exists_rat_btwn (show t < t + r by linarith)
    refine ⟨a, b, by exact_mod_cast h2.trans h3, ⟨h2.le, h3.le⟩, fun ht s hs h0 => ?_⟩
    have hr : r = |t| := by simp [r, ht]
    rw [hr] at h1 h4
    subst h0
    rcases abs_cases t with ⟨h5, _⟩ | ⟨h5, _⟩ <;> rw [h5] at h1 h4 <;> linarith [hs.1, hs.2]
  obtain ⟨a, b, hab, hz1, hn1⟩ := iv z.1
  by_cases h2 : z.2 = 0
  · have h1 : z.1 ≠ 0 := fun h => hz (Prod.ext h h2)
    refine ⟨_, ⟨a, b, 0, 0, hab.le, le_rfl, .inl hab, rfl⟩, ⟨hz1, by rw [h2]; simp⟩, fun w hw => ?_⟩
    have h3 := mem0 hw.2
    have h4 : w ≠ 0 := fun h => hn1 h1 _ hw.1 (by rw [h]; rfl)
    simp [axisExt, hz, h2, h3, h4]
  · obtain ⟨c', d, hcd, hz2, hn2⟩ := iv z.2
    refine ⟨_, ⟨a, b, c', d, hab.le, hcd.le, .inl hab, rfl⟩, ⟨hz1, hz2⟩, fun w hw => ?_⟩
    have h3 := hn2 h2 _ hw.2
    have h4 : w ≠ 0 := fun h => h3 (by rw [h]; rfl)
    simp [axisExt, hz, h2, h3, h4]

/-! ### The repaired test -/

variable {𝒮 : Space S}

/-- The boxes whose closure is a neighborhood of `x` give a base of neighborhoods. -/
theorem Good.box_base (h𝒮 : Good 𝒮) {x : Fam 𝒮} {N : Set (Fam 𝒮)} (hN : N ∈ 𝓝 x) :
    ∃ K ∈ 𝒮.Box, hat 𝒮 K ∈ 𝓝 x ∧ hat 𝒮 K ⊆ N := by
  obtain ⟨K₀, hK₀, h0⟩ := h𝒮.exists_nhd x
  obtain ⟨O, hON, hO, hxO⟩ := mem_nhds_iff.1 hN
  obtain ⟨L, hL, hLO⟩ := exists_basic hO hxO
  have : ∀ C, ∃ E, C ∈ L → Prec 𝒮.W E C ∧ x ∈ U 𝒮 E := by
    intro C
    by_cases hC : C ∈ L
    · obtain ⟨D, hD, hw⟩ := hL C hC
      obtain ⟨E, h3, h4⟩ := h𝒮.interp D C hD
      exact ⟨E, fun _ => ⟨h4, D, h3, hw⟩⟩
    · exact ⟨C, fun h => (hC h).elim⟩
  choose E hE using this
  have hLE : ∀ C ∈ L.map E, x ∈ U 𝒮 C := fun C hC => by
    obtain ⟨C', hC', rfl⟩ := List.mem_map.1 hC
    exact (hE C' hC').2
  have hW : ∀ C ∈ L.map E, C ∈ 𝒮.W := fun C hC => by
    obtain ⟨C', hC', rfl⟩ := List.mem_map.1 hC
    obtain ⟨D, h, _⟩ := (hE C' hC').2
    exact h.outer_mem
  refine ⟨K₀ ∩ inter (L.map E), x.2.boxes (cut_basic (show K₀ ∈ x.1 from (mem_of_mem_nhds h0 : x ∈ hat 𝒮 K₀)) hLE), ?_, fun y hy => ?_⟩
  · filter_upwards [h0, (isOpen_basic hW).mem_nhds hLE] with y hy1 hy2
    exact cut_basic hy1 hy2
  · refine hON (hLO y fun C hC => ⟨E C, (hE C hC).1, _, hy, fun p hp => ?_⟩)
    exact hp.2 _ (List.mem_map_of_mem hC)

/-- The test with neighborhood boxes at the point `x`. -/
def NhdTest (𝒮 : Space S) (f : S → ℝ) (G : Fam 𝒮 → ℝ) (x : Fam 𝒮) : Prop :=
  ∀ ε > 0, ∃ K ∈ 𝒮.Box, hat 𝒮 K ∈ 𝓝 x ∧ ∀ p ∈ K, |f p - G x| < ε

/-- An extension passes the test with neighborhood boxes at every point of a set `T` that contains
all new points exactly when it is continuous at every point of `T`.  With `T` the new points this
is the repaired test, and with `T` everything it is continuity. -/
theorem Good.nhdTest_iff (h𝒮 : Good 𝒮) {f : S → ℝ} {G : Fam 𝒮 → ℝ} (hG : ∀ p, G (h𝒮.old p) = f p)
    {T : Set (Fam 𝒮)} (hT : ∀ x, x ∉ range h𝒮.old → x ∈ T) :
    (∀ x ∈ T, NhdTest 𝒮 f G x) ↔ ∀ x ∈ T, ContinuousAt G x := by
  constructor
  · intro h x hx
    refine Metric.continuousAt_iff'.2 fun ε hε => ?_
    obtain ⟨K, hK, hKx, h1⟩ := h x hx (ε / 2) (half_pos hε)
    filter_upwards [interior_mem_nhds.2 hKx] with y hy
    rw [Real.dist_eq]
    by_cases hyo : y ∈ range h𝒮.old
    · obtain ⟨p, rfl⟩ := hyo
      rw [hG]
      linarith [h1 p ((h𝒮.old_mem_hat hK).1 (interior_subset hy))]
    · refine lt_of_le_of_lt (le_of_forall_pos_le_add fun δ hδ => ?_) (half_lt_self hε)
      obtain ⟨K', hK', hKy, h2⟩ := h y (hT y hyo) δ hδ
      obtain ⟨_, ⟨hp1, hp2⟩, p, rfl⟩ := h𝒮.denseRange_old.inter_open_nonempty _
        (isOpen_interior.inter isOpen_interior) ⟨y, hy, mem_interior_iff_mem_nhds.2 hKy⟩
      have h3 := h1 p ((h𝒮.old_mem_hat hK).1 (interior_subset hp1))
      have h4 := h2 p ((h𝒮.old_mem_hat hK').1 (interior_subset hp2))
      have := abs_sub_le (G y) (f p) (G x)
      rw [abs_sub_comm (G y) (f p)] at this
      linarith
  · intro h x hx ε hε
    obtain ⟨K, hK, hKx, h1⟩ := h𝒮.box_base (Metric.continuousAt_iff'.1 (h x hx) ε hε)
    refine ⟨K, hK, hKx, fun p hp => ?_⟩
    have := h1 ((h𝒮.old_mem_hat hK).2 hp)
    rwa [mem_ofPred_eq, hG, Real.dist_eq] at this

/-- The test at all points, old ones too, is ordinary continuity. -/
theorem Good.nhdTest_all (h𝒮 : Good 𝒮) {f : S → ℝ} {G : Fam 𝒮 → ℝ}
    (hG : ∀ p, G (h𝒮.old p) = f p) : (∀ x, NhdTest 𝒮 f G x) ↔ Continuous G := by
  have := h𝒮.nhdTest_iff hG (T := univ) fun _ _ => mem_univ _
  simpa [continuous_iff_continuousAt] using this

end LinearStructures.Walls
