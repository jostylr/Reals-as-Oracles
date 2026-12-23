import DedekindRelations.FunctionExamples

/-!
# Compatibility in classical terms (end of the subsection "Functions of the rationals")

For `f : ℚ → ℚ` and an unrooted relation `x` over `ℚ`, with real number `r`: `f` is compatible
at `x` exactly when `f(q)` has a limit as `q` tends to `r` through the rationals, and the
extension of `f` at `x` is that limit.
-/

namespace DedekindRelations

open Classical OrderedFieldBase Filter Topology

/-- The filter of rationals tending to the real number `r`. -/
def ratNhds (r : ℝ) : Filter ℚ := comap ((↑) : ℚ → ℝ) (𝓝 r)

instance (r : ℝ) : (ratNhds r).NeBot :=
  Rat.isDenseEmbedding_coe_real.isDenseInducing.comap_nhds_neBot r

/-- An interval of a relation over `ℚ` is an interval that contains its real number. -/
theorem rel_iff_real {x : Relation ℚ} {a b : ℚ} (hab : a ≤ b) :
    x.rel a b ↔ (a : ℝ) ≤ Relation.realIso x ∧ Relation.realIso x ≤ (b : ℝ) := by
  have h : (Relation.realIso (F := ℚ)).symm (Relation.realIso x) = x :=
    (Relation.realIso (F := ℚ)).symm_apply_apply x
  rw [Relation.rel_iff_le_of_le hab, ← ofPoint_le_realIso_symm, ← realIso_symm_le_ofPoint, h]

theorem near_iff_real {z : Relation ℚ} {c δ : ℚ} :
    Near z c δ ↔ |Relation.realIso z - (c : ℝ)| ≤ (δ : ℝ) := by
  have h : (Relation.realIso (F := ℚ)).symm (Relation.realIso z) = z :=
    (Relation.realIso (F := ℚ)).symm_apply_apply z
  rw [Near, ← h, ofPoint_le_realIso_symm, realIso_symm_le_ofPoint, h, abs_le]
  push_cast
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- A relation is rooted exactly when its real number is rational. -/
theorem rooted_iff_real {x : Relation ℚ} :
    x.Rooted ↔ ∃ q : ℚ, (q : ℝ) = Relation.realIso x := by
  constructor
  · rintro ⟨q, hq⟩
    exact ⟨q, by rw [Relation.eq_ofPoint_of_isRoot hq, realIso_ofPoint]⟩
  · rintro ⟨q, hq⟩
    exact ⟨q, (rel_iff_real le_rfl).2 ⟨hq.le, hq.ge⟩⟩

/-- At an unrooted relation the intervals are neighborhoods of the real number. -/
theorem eventually_bet {x : Relation ℚ} (hx : ¬ x.Rooted) {a b : ℚ} (h : x.rel a b) :
    ∀ᶠ t in ratNhds (Relation.realIso x), Bet a t b := by
  wlog hab : a ≤ b generalizing a b
  · filter_upwards [this (x.symm h) (le_of_not_ge hab)] with t ht
    rw [bet_iff_le] at ht ⊢
    exact ht.symm
  obtain ⟨h1, h2⟩ := (rel_iff_real hab).1 h
  have h1' := lt_of_le_of_ne h1 fun e => hx (rooted_iff_real.2 ⟨a, e⟩)
  have h2' := lt_of_le_of_ne h2 fun e => hx (rooted_iff_real.2 ⟨b, e.symm⟩)
  refine mem_of_superset (preimage_mem_comap (Ioo_mem_nhds h1' h2')) fun t ht => ?_
  exact bet_iff_le.2 (Or.inl ⟨by exact_mod_cast ht.1.le, by exact_mod_cast ht.2.le⟩)

/-- Every neighborhood contains an interval of the relation. -/
theorem exists_rel_of_eventually {x : Relation ℚ} {p : ℚ → Prop}
    (h : ∀ᶠ t in ratNhds (Relation.realIso x), p t) :
    ∃ a b, x.rel a b ∧ ∀ t, Bet a t b → p t := by
  obtain ⟨V, hV, hVp⟩ := mem_comap.1 h
  obtain ⟨l, u, ⟨hl, hu⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 hV
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn hl
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn hu
  have hab : a ≤ b := by exact_mod_cast (ha2.trans hb1).le
  refine ⟨a, b, (rel_iff_real hab).2 ⟨ha2.le, hb1.le⟩, fun t ht => hVp (hsub ?_)⟩
  rw [bet_iff_min_max, min_eq_left hab, max_eq_right hab] at ht
  have h1 : (a : ℝ) ≤ t := by exact_mod_cast ht.1
  have h2 : (t : ℝ) ≤ b := by exact_mod_cast ht.2
  exact ⟨by linarith, by linarith⟩

/-- If `f` is compatible at an unrooted `x`, then `f(q)` tends to the real number of the
extension as `q` tends to the real number of `x` through the rationals. -/
theorem tendsto_ext (f : ℚ → ℚ) {x : Relation ℚ} (hx : ¬ x.Rooted)
    (hc : Compatible (fun p : Unit → ℚ => f (p ())) (fun _ => x)) :
    Tendsto (fun q => (f q : ℝ)) (ratNhds (Relation.realIso x))
      (𝓝 (Relation.realIso (ext _ _ hc))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ0, hδ⟩ := exists_rat_btwn (half_pos hε)
  have hδ0' : (0 : ℚ) < δ := by exact_mod_cast hδ0
  obtain ⟨I, hI, c, hc'⟩ := (compatible_iff_approx _ _).1 hc δ hδ0'
  have h1 := near_iff_real.1 (near_ext hc hI hc')
  filter_upwards [eventually_bet hx (hI ())] with t ht
  have h2 : |f t - c| ≤ δ := hc' (fun _ => t) fun _ => ht
  have h2' : |(f t : ℝ) - c| ≤ δ := by exact_mod_cast h2
  rw [Real.dist_eq]
  rw [abs_le] at h1 h2'
  rw [abs_lt]
  constructor <;> linarith

/-- `f` is compatible at an unrooted `x` exactly when `f(q)` has a limit as `q` tends to the
real number of `x` through the rationals. -/
theorem compatible_iff_limit (f : ℚ → ℚ) {x : Relation ℚ} (hx : ¬ x.Rooted) :
    Compatible (fun p : Unit → ℚ => f (p ())) (fun _ => x) ↔
      ∃ L : ℝ, Tendsto (fun q => (f q : ℝ)) (ratNhds (Relation.realIso x)) (𝓝 L) := by
  refine ⟨fun hc => ⟨_, tendsto_ext f hx hc⟩, ?_⟩
  rintro ⟨L, hL⟩
  refine (compatible_iff_approx _ _).2 fun ε hε => ?_
  have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
  obtain ⟨c, hc1, hc2⟩ := exists_rat_btwn (show L < L + ε / 2 by linarith)
  obtain ⟨a, b, hab, h⟩ :=
    exists_rel_of_eventually ((Metric.tendsto_nhds.1 hL) (ε / 2) (half_pos hε'))
  refine ⟨fun _ => (a, b), fun _ => hab, c, fun p hp => ?_⟩
  have h1 := h (p ()) (hp ())
  rw [Real.dist_eq, abs_lt] at h1
  have h2 : |(f (p ()) : ℝ) - c| ≤ ε := by rw [abs_le]; constructor <;> linarith
  exact_mod_cast h2

/-- The classical reading of Section 10.1: `f` is compatible at every relation exactly when
`f(q)` has a limit as `q` tends to each irrational number through the rationals. -/
theorem compatible_everywhere_iff_limits (f : ℚ → ℚ) :
    (∀ x, Compatible (fun p : Unit → ℚ => f (p ())) (fun _ => x)) ↔
      ∀ r : ℝ, Irrational r → ∃ L : ℝ, Tendsto (fun q => (f q : ℝ)) (ratNhds r) (𝓝 L) := by
  constructor
  · intro h r hr
    have e : Relation.realIso ((Relation.realIso (F := ℚ)).symm r) = r :=
      (Relation.realIso (F := ℚ)).apply_symm_apply r
    have hx : ¬ ((Relation.realIso (F := ℚ)).symm r).Rooted := by
      rw [rooted_iff_real, e]
      exact hr
    have := (compatible_iff_limit f hx).1 (h _)
    rwa [e] at this
  · intro h x
    by_cases hx : x.Rooted
    · obtain ⟨q, hq⟩ := hx
      rw [Relation.eq_ofPoint_of_isRoot hq]
      exact compatible_rootedAt _ (fun _ => q)
    · exact (compatible_iff_limit f hx).2 (h _ fun hr => hx (rooted_iff_real.2 hr))

/-- The extension at a rooted relation is the value of `f`. -/
theorem realIso_ext_rooted (f : ℚ → ℚ) (q : ℚ)
    (hc : Compatible (fun p : Unit → ℚ => f (p ())) (fun _ => Relation.ofPoint q)) :
    Relation.realIso (ext _ _ hc) = (f q : ℝ) := by
  have h := ext_rootedAt (fun p : Unit → ℚ => f (p ())) (fun _ => q) hc
  exact (congrArg Relation.realIso h).trans (realIso_ofPoint _)

/-- The extension at an unrooted relation is the limit. -/
theorem realIso_ext_unrooted (f : ℚ → ℚ) {x : Relation ℚ} (hx : ¬ x.Rooted)
    (hc : Compatible (fun p : Unit → ℚ => f (p ())) (fun _ => x)) {L : ℝ}
    (hL : Tendsto (fun q => (f q : ℝ)) (ratNhds (Relation.realIso x)) (𝓝 L)) :
    Relation.realIso (ext _ _ hc) = L :=
  tendsto_nhds_unique (tendsto_ext f hx hc) hL

end DedekindRelations
