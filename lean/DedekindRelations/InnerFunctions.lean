import DedekindRelations.BaseDependence
import DedekindRelations.Limits
import Mathlib.Analysis.BoxIntegral.Integrability
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Inner functions, integrals, and powers (Sections 10 and 12 of the paper)

Which inner functions preserve all compatible tests; Riemann integrability of a compatible
function; no algorithm for its integral from finitely many evaluations; and the intervals of a
power.
-/

namespace DedekindRelations

open Classical OrderedFieldBase Filter Topology MeasureTheory

/-! ### Which inner functions preserve all compatible tests? -/

/-- `f : ℚ → ℚ` is compatible at every relation. -/
def Everywhere (f : ℚ → ℚ) : Prop :=
  ∀ x : Relation ℚ, Compatible (fun p : Unit → ℚ => f (p ())) (fun _ => x)

/-- The extension as a function on the real numbers. -/
noncomputable def realExt (f : ℚ → ℚ) (hf : Everywhere f) (r : ℝ) : ℝ :=
  Relation.realIso (ext _ _ (hf ((Relation.realIso (F := ℚ)).symm r)))

theorem realIso_inj {x y : Relation ℚ} (h : Relation.realIso x = Relation.realIso y) : x = y :=
  (Relation.realIso (F := ℚ)).injective h

/-- The extension at a relation rooted at `c`. -/
theorem ext_of_eq_point {g : ℚ → ℚ} (hg : Everywhere g) {z : Relation ℚ} {c : ℚ}
    (hz : z = Relation.ofPoint c) : ext _ _ (hg z) = Relation.ofPoint (g c) := by
  subst hz
  exact ext_rootedAt (fun p : Unit → ℚ => g (p ())) (fun _ => c) _

theorem realIso_symm_rat (q : ℚ) :
    (Relation.realIso (F := ℚ)).symm (q : ℝ) = Relation.ofPoint q := by
  rw [← realIso_ofPoint q]; exact (Relation.realIso (F := ℚ)).symm_apply_apply _

theorem realExt_realIso {f : ℚ → ℚ} (hf : Everywhere f) (x : Relation ℚ) :
    realExt f hf (Relation.realIso x) = Relation.realIso (ext _ _ (hf x)) := by
  have h : (Relation.realIso (F := ℚ)).symm (Relation.realIso x) = x :=
    (Relation.realIso (F := ℚ)).symm_apply_apply x
  unfold realExt
  simp only [h]

theorem realExt_rat {f : ℚ → ℚ} (hf : Everywhere f) (q : ℚ) : realExt f hf q = f q := by
  rw [← realIso_ofPoint q, realExt_realIso, realIso_ext_rooted]

theorem realIso_not_rooted {r : ℝ} (hr : Irrational r) :
    ¬ ((Relation.realIso (F := ℚ)).symm r).Rooted := by
  have e : Relation.realIso ((Relation.realIso (F := ℚ)).symm r) = r :=
    (Relation.realIso (F := ℚ)).apply_symm_apply r
  rw [rooted_iff_real, e]
  exact hr

theorem realExt_tendsto {f : ℚ → ℚ} (hf : Everywhere f) {r : ℝ} (hr : Irrational r) :
    Tendsto (fun q => (f q : ℝ)) (ratNhds r) (𝓝 (realExt f hf r)) := by
  have e : Relation.realIso ((Relation.realIso (F := ℚ)).symm r) = r :=
    (Relation.realIso (F := ℚ)).apply_symm_apply r
  have := tendsto_ext f (realIso_not_rooted hr) (hf _)
  rwa [e] at this

/-- The indicator of a point is compatible everywhere. -/
theorem everywhere_indicator (c : ℚ) : Everywhere fun q => if q = c then 1 else 0 := by
  refine (compatible_everywhere_iff_limits (fun q => if q = c then 1 else 0)).2 fun r hr => ⟨0, ?_⟩
  have h : ∀ᶠ t in ratNhds r, t ≠ c := by
    refine mem_of_superset (preimage_mem_comap (isOpen_compl_singleton.mem_nhds
      (fun h : r = (c : ℝ) => hr ⟨c, h.symm⟩))) fun t ht e => ht ?_
    simp [e]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h] with t ht
  simp [ht]

/-- **Which inner functions preserve all compatible tests?**  For an everywhere compatible `f`,
composition holds at every relation for every everywhere compatible `g` exactly when the extension
of `f` is locally constant at each irrational where its value is rational. -/
theorem inner_iff {f : ℚ → ℚ} (hf : Everywhere f) :
    (∀ (g : ℚ → ℚ) (hg : Everywhere g) (x : Relation ℚ),
      ∃ h : Compatible (fun p : Unit → ℚ => g (f (p ()))) (fun _ => x),
        ext _ _ h = ext _ _ (hg (ext _ _ (hf x)))) ↔
    ∀ r : ℝ, Irrational r → ¬ Irrational (realExt f hf r) →
      ∀ᶠ s in 𝓝 r, realExt f hf s = realExt f hf r := by
  constructor
  · intro H r hr hc
    obtain ⟨c, hc⟩ := not_not.1 hc
    set x := (Relation.realIso (F := ℚ)).symm r
    have e : Relation.realIso x = r := (Relation.realIso (F := ℚ)).apply_symm_apply r
    obtain ⟨h, hh⟩ := H _ (everywhere_indicator c) x
    have h1 := tendsto_ext (fun q => if f q = c then 1 else 0) (realIso_not_rooted hr) h
    have hz : ext _ _ (hf x) = Relation.ofPoint c := by
      exact realIso_inj (hc.symm.trans (realIso_ofPoint c).symm)
    have h2 : Relation.realIso (ext _ _ h) = 1 := by
      rw [hh, ext_of_eq_point (everywhere_indicator c) hz, realIso_ofPoint]; simp
    rw [h2, e] at h1
    have h3 : ∀ᶠ t in ratNhds r, f t = c := by
      filter_upwards [h1.eventually (lt_mem_nhds one_pos)] with t ht
      by_contra hne
      simp [hne] at ht
    obtain ⟨V, hV, hVf⟩ := mem_comap.1 h3
    filter_upwards [eventually_mem_nhds_iff.2 hV] with s hs
    rw [← hc]
    by_cases hsr : Irrational s
    · refine tendsto_nhds_unique (realExt_tendsto hf hsr) (tendsto_const_nhds.congr' ?_)
      filter_upwards [preimage_mem_comap hs] with t ht
      have : f t = c := hVf ht
      rw [this]
    · obtain ⟨q, rfl⟩ := not_not.1 hsr
      rw [realExt_rat]
      have : f q = c := hVf (show (q : ℝ) ∈ V from mem_of_mem_nhds hs)
      rw [this]
  · intro H g hg x
    by_cases hx : x.Rooted
    · obtain ⟨q, hq⟩ := hx
      obtain rfl := Relation.eq_ofPoint_of_isRoot hq
      refine ⟨compatible_rootedAt _ (fun _ => q), ?_⟩
      rw [ext_of_eq_point hg (ext_of_eq_point hf rfl)]
      exact ext_rootedAt (fun p : Unit → ℚ => g (f (p ()))) (fun _ => q) _
    · by_cases hz : (ext _ _ (hf x)).Rooted
      · obtain ⟨c, hc⟩ := hz
        have hc := Relation.eq_ofPoint_of_isRoot hc
        have hv : realExt f hf (Relation.realIso x) = c := by
          rw [realExt_realIso, hc, realIso_ofPoint]
        have hr : Irrational (Relation.realIso x) := fun h => hx (rooted_iff_real.2 h)
        have h1 := H _ hr (fun h => h ⟨c, hv.symm⟩)
        have h2 : ∀ᶠ t in ratNhds (Relation.realIso x), f t = c := by
          filter_upwards [preimage_mem_comap h1] with t ht
          have h3 : realExt f hf t = realExt f hf (Relation.realIso x) := ht
          rw [hv, realExt_rat] at h3
          exact_mod_cast h3
        have hlim : Tendsto (fun q => ((g (f q) : ℚ) : ℝ)) (ratNhds (Relation.realIso x))
            (𝓝 (g c : ℝ)) := by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [h2] with t ht
          rw [ht]
        have hcomp := (compatible_iff_limit (fun q => g (f q)) hx).2 ⟨_, hlim⟩
        refine ⟨hcomp, ?_⟩
        rw [ext_of_eq_point hg hc]
        exact realIso_inj ((realIso_ext_unrooted (fun q => g (f q)) hx hcomp hlim).trans
          (realIso_ofPoint _).symm)
      · exact compatible_comp (hf x) hz (hg _)

/-! ### Integrating a compatible function -/

/-- A function on relations read as a function on the real numbers. -/
noncomputable def onReals (g : Relation ℚ → Relation ℚ) (r : ℝ) : ℝ :=
  Relation.realIso (g ((Relation.realIso (F := ℚ)).symm r))

/-- A function knowable from `D` is continuous, in the usual sense, off `D`. -/
theorem onReals_continuousAt {D : Set ℚ} [IsBase D] {g : Relation ℚ → Relation ℚ}
    (hg : KnowableFrom D g) {r : ℝ} (hr : ∀ d ∈ D, (d : ℝ) ≠ r) :
    _root_.ContinuousAt (onReals g) r := by
  set x := (Relation.realIso (F := ℚ)).symm r with hx
  have e : Relation.realIso x = r := (Relation.realIso (F := ℚ)).apply_symm_apply r
  have h1 := continuousAt_of_knowableFrom hg (x := x) fun d hd => hr d.1 d.2 (by
    rw [← e, Relation.eq_ofPoint_of_isRoot hd, realIso_ofPoint])
  rw [Metric.continuousAt_iff']
  intro ε hε
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show onReals g r - ε / 2 < onReals g r by linarith)
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show onReals g r < onReals g r + ε / 2 by linarith)
  have hab : a ≤ b := by exact_mod_cast (ha2.trans hb1).le
  have hroot : ∀ q : ℚ, (g x).IsRoot q → (q : ℝ) = onReals g r := fun q hq => by
    have h : g x = Relation.ofPoint q := Relation.eq_ofPoint_of_isRoot hq
    change _ = Relation.realIso (g x)
    rw [h, realIso_ofPoint]
  obtain ⟨c, d, hcd, hc, hd, h2⟩ := h1 a b ((rel_iff_real hab).2 ⟨ha2.le, hb1.le⟩)
    (fun h => ha2.ne (hroot _ h)) (fun h => hb1.ne' (hroot _ h))
  wlog hle : c ≤ d generalizing c d
  · exact this d c (x.symm hcd) hd hc (fun y hy => h2 y (y.symm hy)) (le_of_not_ge hle)
  have h3 := (rel_iff_real hle).1 hcd
  rw [e] at h3
  have hroot' : ∀ q : ℚ, (q : ℝ) = r → x.IsRoot q := fun q hq => by
    have : x = Relation.ofPoint q := by rw [hx, ← hq, realIso_symm_rat]
    rw [this]; exact (Relation.ofPoint_isRoot_iff).2 rfl
  have h4 : (c : ℝ) < r := lt_of_le_of_ne h3.1 fun h => hc (hroot' c h)
  have h5 : r < (d : ℝ) := lt_of_le_of_ne h3.2 fun h => hd (hroot' d h.symm)
  filter_upwards [Ioo_mem_nhds h4 h5] with s hs
  have e' : Relation.realIso ((Relation.realIso (F := ℚ)).symm s) = s :=
    (Relation.realIso (F := ℚ)).apply_symm_apply s
  have h6 := (rel_iff_real hab).1 (h2 _ ((rel_iff_real hle).2 (by rw [e']; exact ⟨hs.1.le, hs.2.le⟩)))
  rw [Real.dist_eq, abs_lt]
  have h7 : (a : ℝ) ≤ onReals g s ∧ onReals g s ≤ b := h6
  constructor <;> linarith [h7.1, h7.2]

/-- The interval `(a, b]` as a box of dimension one. -/
def ivl (a b : ℝ) (h : a < b) : BoxIntegral.Box Unit := ⟨fun _ => a, fun _ => b, fun _ => h⟩

/-- A bounded function continuous off a countable set is Riemann integrable. -/
theorem riemann_of_countable {G : ℝ → ℝ} {D : Set ℝ} (hD : D.Countable)
    (hG : ∀ r ∉ D, _root_.ContinuousAt G r) {a b : ℝ} (h : a < b)
    (hb : ∃ C, ∀ r ∈ Set.Icc a b, |G r| ≤ C) :
    BoxIntegral.HasIntegral (ivl a b h) BoxIntegral.IntegrationParams.Riemann
      (fun v : Unit → ℝ => G (v ())) volume.toBoxAdditive.toSMul (∫ r in a..b, G r) := by
  have hmp := volume_preserving_funUnique Unit ℝ
  have hae : ∀ᵐ v : Unit → ℝ, _root_.ContinuousAt (fun v : Unit → ℝ => G (v ())) v := by
    have h1 : ∀ᵐ r : ℝ, r ∉ D := measure_eq_zero_iff_ae_notMem.1 (hD.measure_zero _)
    filter_upwards [hmp.quasiMeasurePreserving.ae h1] with v hv
    have h2 : _root_.ContinuousAt G (v ()) := hG _ hv
    exact ContinuousAt.comp (f := fun v : Unit → ℝ => v ()) h2 (continuous_apply ()).continuousAt
  obtain ⟨C, hC⟩ := hb
  have key := AEContinuous.hasBoxIntegral (E := ℝ) (I := ivl a b h)
    (f := fun v : Unit → ℝ => G (v ())) volume
    ⟨C, fun v hv => hC _ ⟨hv.1 (), hv.2 ()⟩⟩ hae BoxIntegral.IntegrationParams.Riemann
  convert key using 1
  rw [intervalIntegral.integral_of_le h.le]
  have h3 := hmp.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _) G (Set.Ioc a b)
  rw [← h3]
  congr 2
  ext v
  simp only [Set.mem_preimage, BoxIntegral.Box.mem_coe, BoxIntegral.Box.mem_def]
  exact ⟨fun hv _ => hv, fun hv => hv ()⟩

/-- **Integrating a compatible function.**  A function knowable from a dense set `D` of rationals is
Riemann integrable on each interval where it is bounded. -/
theorem riemann_of_knowable {D : Set ℚ} [IsBase D] {g : Relation ℚ → Relation ℚ}
    (hg : KnowableFrom D g) {a b : ℝ} (h : a < b)
    (hb : ∃ C, ∀ r ∈ Set.Icc a b, |onReals g r| ≤ C) :
    BoxIntegral.HasIntegral (ivl a b h) BoxIntegral.IntegrationParams.Riemann
      (fun v : Unit → ℝ => onReals g (v ())) volume.toBoxAdditive.toSMul
      (∫ r in a..b, onReals g r) :=
  riemann_of_countable ((D.to_countable).image ((↑) : ℚ → ℝ))
    (fun _ hr => onReals_continuousAt hg fun d hd e => hr ⟨d, hd, e⟩) h hb

/-- The integral does not depend on the values on `D`. -/
theorem integral_congr_off {G H : ℝ → ℝ} {D : Set ℚ} (h : ∀ r, (∀ d ∈ D, (d : ℝ) ≠ r) → G r = H r)
    (a b : ℝ) : ∫ r in a..b, G r = ∫ r in a..b, H r := by
  refine intervalIntegral.integral_congr_ae ?_
  have h1 : ∀ᵐ r : ℝ, r ∉ ((↑) : ℚ → ℝ) '' D :=
    measure_eq_zero_iff_ae_notMem.1 ((D.to_countable.image _).measure_zero _)
  filter_upwards [h1] with r hr _
  exact h r fun d hd e => hr ⟨d, hd, e⟩

/-- Boundedness matters: the reciprocal, with value `0` at `0`, is not bounded on `[0, 1]`. -/
theorem reciprocal_unbounded : ¬ ∃ C, ∀ r ∈ Set.Icc (0 : ℝ) 1, |r⁻¹| ≤ C := by
  rintro ⟨C, hC⟩
  have h0 : 1 ≤ C := by simpa using hC 1 ⟨zero_le_one, le_rfl⟩
  have h1 := hC (C + 1)⁻¹ ⟨by positivity, inv_le_one_of_one_le₀ (by linarith)⟩
  rw [inv_inv, abs_of_pos (by linarith)] at h1
  linarith

/-! ### No algorithm from evaluations alone -/

/-- The minimum of finitely many V-shaped dips capped at one. -/
noncomputable def dips (S : Finset ℚ) (K : ℕ) (t : ℝ) : ℝ := S.fold min 1 fun s : ℚ => (K : ℝ) * |t - (s : ℝ)|

theorem dips_insert {S : Finset ℚ} {s : ℚ} (hs : s ∉ S) (K : ℕ) (t : ℝ) :
    dips (insert s S) K t = min (K * |t - s|) (dips S K t) := Finset.fold_insert hs

theorem dips_nonneg (S : Finset ℚ) (K : ℕ) (t : ℝ) : 0 ≤ dips S K t :=
  (Finset.le_fold_min _).2 ⟨zero_le_one, fun _ _ => by positivity⟩

theorem dips_le_one (S : Finset ℚ) (K : ℕ) (t : ℝ) : dips S K t ≤ 1 :=
  (Finset.fold_min_le _).2 (Or.inl le_rfl)

theorem dips_zero {S : Finset ℚ} {s : ℚ} (hs : s ∈ S) (K : ℕ) : dips S K s = 0 :=
  le_antisymm ((Finset.fold_min_le _).2 (Or.inr ⟨s, hs, by simp⟩)) (dips_nonneg _ _ _)

theorem dips_continuous (S : Finset ℚ) (K : ℕ) : Continuous (dips S K) := by
  induction S using Finset.induction_on with
  | empty => exact continuous_const
  | insert s S hs ih =>
    simp only [funext (dips_insert hs K)]
    exact (by fun_prop : Continuous fun t : ℝ => (K : ℝ) * |t - s|).min ih

theorem dips_rat (S : Finset ℚ) (K : ℕ) (q : ℚ) : ∃ c : ℚ, dips S K q = c := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1, by simp [dips]⟩
  | insert s S hs ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨min (K * |q - s|) c, by rw [dips_insert hs, hc]; push_cast; rfl⟩

theorem dips_integral (S : Finset ℚ) {K : ℕ} (hK : 0 < K) :
    1 - 2 * S.card / K ≤ ∫ t in (0 : ℝ)..1, dips S K t := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  let B : ℚ → Set ℝ := fun s => Metric.ball (s : ℝ) (1 / K)
  have hB : ∀ s, MeasurableSet (B s) := fun s => Metric.isOpen_ball.measurableSet
  have hI : ∀ s ∈ S, IntervalIntegrable ((B s).indicator 1) volume (0 : ℝ) 1 := fun s _ =>
    ((integrable_indicator_iff (hB s)).2 (by
      exact integrableOn_const (C := (1 : ℝ)) measure_ball_lt_top.ne (by simp))).intervalIntegrable
  have h1 : ∀ t, 1 - ∑ s ∈ S, (B s).indicator (1 : ℝ → ℝ) t ≤ dips S K t := by
    intro t
    have hnn : ∀ s ∈ S, 0 ≤ (B s).indicator (1 : ℝ → ℝ) t := fun s _ =>
      Set.indicator_nonneg (fun _ _ => zero_le_one) _
    refine (Finset.le_fold_min _).2 ⟨sub_le_self _ (Finset.sum_nonneg hnn), fun s hs => ?_⟩
    by_cases ht : t ∈ B s
    · have h2 := Finset.single_le_sum hnn hs
      rw [Set.indicator_of_mem ht, Pi.one_apply] at h2
      have : 0 ≤ (K : ℝ) * |t - s| := by positivity
      linarith
    · have h2 : 1 / (K : ℝ) ≤ |t - s| := not_lt.1 ht
      have h3 : 1 ≤ (K : ℝ) * |t - s| := by rw [div_le_iff₀ hK'] at h2; linarith
      linarith [Finset.sum_nonneg hnn]
  have h2 : ∀ s, ∫ t in (0 : ℝ)..1, (B s).indicator (1 : ℝ → ℝ) t ≤ 2 / K := by
    intro s
    rw [intervalIntegral.integral_of_le zero_le_one, integral_indicator_one (hB s)]
    refine (ENNReal.toReal_mono measure_ball_lt_top.ne
      (Measure.restrict_apply_le (Set.Ioc (0 : ℝ) 1) (B s))).trans ?_
    rw [Real.volume_ball, ENNReal.toReal_ofReal (by positivity)]
    exact le_of_eq (by ring)
  have h3 : ∫ t in (0 : ℝ)..1, (1 - ∑ s ∈ S, (B s).indicator (1 : ℝ → ℝ) t) =
      1 - ∑ s ∈ S, ∫ t in (0 : ℝ)..1, (B s).indicator (1 : ℝ → ℝ) t := by
    rw [intervalIntegral.integral_sub (by simp) (by
      simpa only [Finset.sum_fn] using IntervalIntegrable.sum S hI),
      intervalIntegral.integral_finsetSum hI]
    simp
  have h4 : ∫ t in (0 : ℝ)..1, (1 - ∑ s ∈ S, (B s).indicator (1 : ℝ → ℝ) t) ≤
      ∫ t in (0 : ℝ)..1, dips S K t := by
    refine intervalIntegral.integral_mono_on zero_le_one ?_
      ((dips_continuous S K).intervalIntegrable _ _) fun t _ => h1 t
    exact (by simp : IntervalIntegrable (fun _ => (1 : ℝ)) volume 0 1).sub (by
      simpa only [Finset.sum_fn] using IntervalIntegrable.sum S hI)
  have h5 : ∑ s ∈ S, ∫ t in (0 : ℝ)..1, (B s).indicator (1 : ℝ → ℝ) t ≤ 2 * S.card / K := by
    refine (Finset.sum_le_sum fun s _ => h2 s).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact le_of_eq (by ring)
  linarith

/-- For finitely many queried rationals there is a continuous function with values in `[0, 1]`,
taking rationals to rationals, that vanishes at all of them and has integral above `3/4`. -/
theorem fool (S : Finset ℚ) : ∃ h : ℝ → ℝ, Continuous h ∧ (∀ t, 0 ≤ h t ∧ h t ≤ 1) ∧
    (∀ q : ℚ, ∃ c : ℚ, h q = c) ∧ (∀ s ∈ S, h s = 0) ∧ 3 / 4 < ∫ t in (0 : ℝ)..1, h t := by
  have hK : (0 : ℝ) < ((8 * S.card + 1 : ℕ) : ℝ) := by positivity
  refine ⟨dips S (8 * S.card + 1), dips_continuous _ _, fun t => ⟨dips_nonneg _ _ _,
    dips_le_one _ _ _⟩, dips_rat _ _, fun s hs => dips_zero hs _, ?_⟩
  refine lt_of_lt_of_le ?_ (dips_integral S (Nat.succ_pos _))
  have : 2 * (S.card : ℝ) / ((8 * S.card + 1 : ℕ) : ℝ) < 1 / 4 := by
    rw [div_lt_iff₀ hK]; push_cast; linarith
  linarith

/-- **No algorithm from evaluations alone.**  Let `alg` assign a number to each rational function,
using only finitely many of its values when run on the zero function: any function with the same
answers there gets the same output.  Then for some continuous function with values in `[0, 1]` the
output misses the integral by at least `1/4`. -/
theorem no_algorithm (alg : (ℚ → ℚ) → ℝ)
    (hfin : ∃ S : Finset ℚ, ∀ f : ℚ → ℚ, (∀ s ∈ S, f s = 0) → alg f = alg 0) :
    ∃ (f : ℚ → ℚ) (h : ℝ → ℝ), Continuous h ∧ (∀ t, 0 ≤ h t ∧ h t ≤ 1) ∧ (∀ q : ℚ, h q = f q) ∧
      1 / 4 ≤ |alg f - ∫ t in (0 : ℝ)..1, h t| := by
  obtain ⟨S, hS⟩ := hfin
  obtain ⟨h, hc, h01, hrat, hzero, hint⟩ := fool S
  choose f hf using hrat
  by_cases h0 : 1 / 4 ≤ |alg 0|
  · exact ⟨0, fun _ => 0, continuous_const, fun _ => ⟨le_rfl, zero_le_one⟩, by simp, by simpa using h0⟩
  · refine ⟨f, h, hc, h01, hf, ?_⟩
    rw [hS f fun s hs => by have := hzero s hs; rw [hf] at this; exact_mod_cast this, abs_sub_comm]
    have := (abs_lt.1 (not_le.1 h0)).2
    exact le_trans (by linarith) (le_abs_self _)

/-! ### Powers -/

/-- The width of the interval with ends `a ^ n`, `b ^ n`. -/
theorem pow_width {M a b : ℚ} (ha : |a| ≤ M) (hb : |b| ≤ M) (n : ℕ) :
    |b ^ n - a ^ n| ≤ n * M ^ (n - 1) * |b - a| := by
  have hM : 0 ≤ M := (abs_nonneg a).trans ha
  rw [← geom_sum₂_mul b a n, abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i ∈ Finset.range n, |b ^ i * a ^ (n - 1 - i)| ≤ ∑ _i ∈ Finset.range n, M ^ (n - 1) := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [abs_mul, abs_pow, abs_pow]
        have : i + (n - 1 - i) = n - 1 := by have := Finset.mem_range.1 hi; omega
        rw [← this, pow_add, this]
        gcongr
    _ = n * M ^ (n - 1) := by simp

/-- An interval of `x` avoiding zero gives, by taking powers of the ends, an interval of `x ^ n`. -/
theorem pow_rel {x : Relation ℚ} {a b : ℚ} (h : x.rel a b) (h0 : 0 < a * b) (n : ℕ) :
    (x ^ n).rel (a ^ n) (b ^ n) := by
  wlog hab : a ≤ b generalizing a b
  · exact (x ^ n).symm (this (x.symm h) (by rwa [mul_comm]) (le_of_not_ge hab))
  obtain ⟨h1, h2⟩ := (rel_iff_real hab).1 h
  have hp : Relation.realIso (x ^ n) = Relation.realIso x ^ n := map_pow _ _ _
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos h0 with ⟨ha, -⟩ | ⟨-, hb⟩
  · have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha.le
    refine (rel_iff_real (pow_le_pow_left₀ ha.le hab n)).2 ⟨?_, ?_⟩
    · rw [hp]; push_cast; exact pow_le_pow_left₀ ha' h1 n
    · rw [hp]; push_cast; exact pow_le_pow_left₀ (ha'.trans h1) h2 n
  · have hb' : (b : ℝ) ≤ 0 := by exact_mod_cast hb.le
    have key : ∀ {s t : ℝ}, s ≤ t → t ≤ 0 → (-t) ^ n ≤ (-s) ^ n := fun h h' =>
      pow_le_pow_left₀ (by linarith) (by linarith) n
    have k1 := key h1 (h2.trans hb')
    have k2 := key h2 hb'
    rcases n.even_or_odd with hn | hn
    · simp only [hn.neg_pow] at k1 k2
      refine (x ^ n).symm ((rel_iff_real ?_).2 ⟨?_, ?_⟩)
      · exact_mod_cast k2.trans k1
      · rw [hp]; push_cast; exact k2
      · rw [hp]; push_cast; exact k1
    · simp only [hn.neg_pow, neg_le_neg_iff] at k1 k2
      refine (rel_iff_real ?_).2 ⟨?_, ?_⟩
      · exact_mod_cast k1.trans k2
      · rw [hp]; push_cast; exact k1
      · rw [hp]; push_cast; exact k2

/-- For `x ≠ 0` these intervals of `x ^ n` include arbitrarily short ones. -/
theorem pow_short {x : Relation ℚ} (hx : x ≠ 0) (n : ℕ) {ε : ℚ} (hε : 0 < ε) :
    ∃ a b, x.rel a b ∧ 0 < a * b ∧ |b ^ n - a ^ n| < ε := by
  set r := Relation.realIso x with hr
  have hr0 : r ≠ 0 := fun h => hx ((map_eq_zero (Relation.realIso (F := ℚ))).1 h)
  have h1 : ∀ᶠ z : ℝ × ℝ in 𝓝 (r, r), 0 < z.1 * z.2 ∧ |z.2 ^ n - z.1 ^ n| < ε := by
    refine ((by fun_prop : Continuous fun z : ℝ × ℝ => z.1 * z.2).continuousAt.eventually
      (lt_mem_nhds (mul_self_pos.2 hr0))).and
      ((by fun_prop : Continuous fun z : ℝ × ℝ => |z.2 ^ n - z.1 ^ n|).continuousAt.eventually
      (gt_mem_nhds ?_))
    simpa using hε
  rw [nhds_prod_eq] at h1
  obtain ⟨V, hV, W, hW, h2⟩ := mem_prod_iff.1 h1
  obtain ⟨l, u, ⟨hl, hu⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 (inter_mem hV hW)
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn hl
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn hu
  have hab : a ≤ b := by exact_mod_cast (ha2.trans hb1).le
  have h3 : ((a : ℝ), (b : ℝ)) ∈ V ×ˢ W :=
    ⟨(hsub ⟨ha1, by linarith⟩).1, (hsub ⟨by linarith, hb2⟩).2⟩
  have h4 : 0 < (a : ℝ) * b ∧ |(b : ℝ) ^ n - (a : ℝ) ^ n| < ε := h2 h3
  exact ⟨a, b, (rel_iff_real hab).2 ⟨ha2.le, hb1.le⟩, by exact_mod_cast h4.1, by exact_mod_cast h4.2⟩

/-- So they generate `x ^ n`: it is the only relation having them all as intervals. -/
theorem pow_generated {x : Relation ℚ} (hx : x ≠ 0) (n : ℕ) {z : Relation ℚ}
    (hz : ∀ a b, x.rel a b → 0 < a * b → z.rel (a ^ n) (b ^ n)) : z = x ^ n := by
  apply (Relation.realIso (F := ℚ)).injective
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨δ, hδ0, hδ⟩ := exists_rat_btwn hε
  obtain ⟨a, b, hab, h0, hlt⟩ := pow_short hx n (ε := δ) (by exact_mod_cast hδ0)
  have key : ∀ {c d : ℚ}, z.rel c d → (x ^ n).rel c d → |d - c| < δ →
      dist (Relation.realIso z) (Relation.realIso (x ^ n)) ≤ ε := by
    intro c d h1 h2 h3
    wlog hcd : c ≤ d generalizing c d
    · exact this (z.symm h1) ((x ^ n).symm h2) (by rwa [abs_sub_comm]) (le_of_not_ge hcd)
    have k1 := (rel_iff_real hcd).1 h1
    have k2 := (rel_iff_real hcd).1 h2
    have k3 : ((d : ℝ) - c) < δ := by exact_mod_cast (abs_lt.1 h3).2
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [k1.1, k1.2, k2.1, k2.2]
  exact key (hz a b hab h0) (pow_rel hab h0 n) hlt

end DedekindRelations
