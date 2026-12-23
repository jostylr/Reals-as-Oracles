import LinearStructures.WallCompare
import LinearStructures.WallDensity

/-!
# Walls from coordinates (Examples 10.4 and 10.5)

`c : S → κ → ℝ` gives finitely many real coordinates on a set `S`.  The walls are the levels
`c k = s`, for `s` in a countable dense symmetric set `L` of levels, and bounded means that the
coordinates are bounded.  If the coordinates separate points, take values densely, and every guard
leaves room beyond its inner level (`Room`), then the space of locating families is the closure of the
image of `S` in `κ → ℝ`.
-/

namespace LinearStructures.Walls

open Set Topology Filter

variable {S κ : Type*} [Fintype κ]

/-- A coordinate or its negative. -/
def sv (c : S → κ → ℝ) (b : Bool) (k : κ) (p : S) : ℝ := if b then c p k else -c p k

omit [Fintype κ] in
theorem sv_not (c : S → κ → ℝ) (b : Bool) (k : κ) (p : S) : sv c (!b) k p = -sv c b k p := by
  cases b <;> simp [sv]

/-- The cut at a level of a signed coordinate. -/
def sc (c : S → κ → ℝ) (b : Bool) (k : κ) (s : ℝ) : Cut S :=
  ⟨{p | sv c b k p ≤ s}, {p | s ≤ sv c b k p}, fun p => le_total (sv c b k p) s⟩

omit [Fintype κ] in
theorem sc_flip (c : S → κ → ℝ) (b : Bool) (k : κ) (s : ℝ) :
    (sc c b k s).flip = sc c (!b) k (-s) := by
  refine Cut.ext' ?_ ?_ <;> ext p
  · change s ≤ sv c b k p ↔ sv c (!b) k p ≤ -s
    rw [sv_not, neg_le_neg_iff]
  · change sv c b k p ≤ s ↔ -s ≤ sv c (!b) k p
    rw [sv_not, neg_le_neg_iff]

/-- A set of levels: countable, dense and symmetric. -/
structure Levels (L : Set ℝ) : Prop where
  countable : L.Countable
  dense : Dense L
  neg : ∀ s ∈ L, -s ∈ L

/-- The coordinate walls at the levels in `L`. -/
def coordSpace (c : S → κ → ℝ) {L : Set ℝ} (hL : Levels L) : Space S where
  W := {C | ∃ b k, ∃ s ∈ L, C = sc c b k s}
  flip := by
    rintro _ ⟨b, k, s, hs, rfl⟩
    exact ⟨!b, k, -s, hL.neg s hs, sc_flip c b k s⟩
  Bdd := fun K => Bornology.IsBounded (c '' K)
  mono := fun _ _ h hb => hb.subset (image_mono h)

/-- Every guard leaves room beyond the level of its inner side. -/
def Room (c : S → κ → ℝ) (L : Set ℝ) : Prop :=
  ∀ b k, ∀ s ∈ L, ∀ b' k', ∀ t ∈ L, ¬ (b = b' ∧ k = k' ∧ s = t) →
    (∀ p, sv c b k p ≤ s → sv c b' k' p < t) → ∃ s' > s, ∀ p, sv c b k p ≤ s' → sv c b' k' p < t

/-- The coordinates take values densely. -/
def DenseValues (c : S → κ → ℝ) : Prop := ∀ k s t, s < t → ∃ p, s < c p k ∧ c p k < t

omit [Fintype κ] in
theorem DenseValues.sv {c : S → κ → ℝ} (h : DenseValues c) (b : Bool) (k : κ) {s t : ℝ}
    (hst : s < t) : ∃ p, s < sv c b k p ∧ sv c b k p < t := by
  cases b
  · obtain ⟨p, h1, h2⟩ := h k (-t) (-s) (neg_lt_neg hst)
    exact ⟨p, by simp only [Walls.sv]; constructor <;> simp <;> linarith⟩
  · simpa [Walls.sv] using h k s t hst

variable {c : S → κ → ℝ} {L : Set ℝ} (hL : Levels L)

omit [Fintype κ] in
theorem sc_mem (b : Bool) (k : κ) {s : ℝ} (hs : s ∈ L) [Fintype κ] : sc c b k s ∈ (coordSpace c hL).W :=
  ⟨b, k, s, hs, rfl⟩

theorem sc_prec (hd : DenseValues c) (b : Bool) (k : κ) {s t : ℝ} (hs : s ∈ L) (ht : t ∈ L)
    (h : s < t) : Prec (coordSpace c hL).W (sc c b k s) (sc c b k t) := by
  refine ⟨sc_mem hL b k hs, sc_mem hL b k ht, fun e => ?_, fun p hp hq => ?_⟩
  · obtain ⟨p, h1, h2⟩ := hd.sv b k h
    have : p ∈ (sc c b k t).side := h2.le
    rw [← e] at this
    exact h1.not_ge this
  · exact h.not_ge (le_trans (show t ≤ sv c b k p from hq) hp)

/-- The sides `-m ≤ c k ≤ m`. -/
noncomputable def coordCube (c : S → κ → ℝ) (m : ℝ) : List (Cut S) :=
  (Finset.univ : Finset κ).toList.flatMap fun k => [sc c true k m, sc c false k m]

theorem mem_coordCube {m : ℝ} {C : Cut S} : C ∈ coordCube c m ↔ ∃ b k, C = sc c b k m := by
  simp only [coordCube, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and,
    List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨k, h | h⟩
    · exact ⟨_, k, h⟩
    · exact ⟨_, k, h⟩
  · rintro ⟨b, k, h⟩; cases b
    · exact ⟨k, .inr h⟩
    · exact ⟨k, .inl h⟩

theorem inter_coordCube {m : ℝ} {p : S} : p ∈ inter (coordCube c m) ↔ ∀ k, |c p k| ≤ m := by
  constructor
  · intro h k
    have h1 : sv c true k p ≤ m := h _ (mem_coordCube.2 ⟨true, k, rfl⟩)
    have h2 : sv c false k p ≤ m := h _ (mem_coordCube.2 ⟨false, k, rfl⟩)
    simp only [sv, ite_true, Bool.false_eq_true, ite_false] at h1 h2
    exact abs_le.2 ⟨by linarith, h1⟩
  · intro h C hC
    obtain ⟨b, k, rfl⟩ := mem_coordCube.1 hC
    have := abs_le.1 (h k)
    change sv c b k p ≤ m
    cases b <;> simp only [sv, ite_true, Bool.false_eq_true, ite_false] <;> linarith

theorem coordCube_box {m : ℝ} (hm : m ∈ L) (h : (inter (coordCube c m)).Nonempty) :
    inter (coordCube c m) ∈ (coordSpace c hL).Box := by
  refine ⟨h, ?_, _, ?_, rfl⟩
  · refine (Metric.isBounded_Icc (fun _ => -m) fun _ => m).subset ?_
    rintro _ ⟨p, hp, rfl⟩
    have := inter_coordCube.1 hp
    exact ⟨fun k => (abs_le.1 (this k)).1, fun k => (abs_le.1 (this k)).2⟩
  · intro C hC
    obtain ⟨b, k, rfl⟩ := mem_coordCube.1 hC
    exact sc_mem hL b k hm

theorem bounded_abs {K : Set S} (hK : Bornology.IsBounded (c '' K)) :
    ∃ R : ℝ, ∀ p ∈ K, ∀ k, |c p k| ≤ R := by
  obtain ⟨R, hR⟩ := hK.exists_norm_le
  exact ⟨R, fun p hp k => (norm_le_pi_norm (c p) k).trans (hR _ ⟨p, hp, rfl⟩)⟩

/-- Coordinate walls satisfy the hypotheses of Section 8.4. -/
theorem coord_good (hinj : Function.Injective c) (hd : DenseValues c) (hroom : Room c L) :
    Good (coordSpace c hL) where
  interp := by
    rintro _ _ hp
    obtain ⟨⟨b, k, s, hs, rfl⟩, ⟨b', k', t, ht, rfl⟩, hne, h⟩ := id hp
    obtain ⟨s', hs', h1⟩ := hroom b k s hs b' k' t ht
      (by rintro ⟨rfl, rfl, rfl⟩; exact hne rfl) fun p hp => not_le.1 (h p hp)
    obtain ⟨m, hm, h2, h3⟩ := hL.dense.exists_between (show s < s' from hs')
    refine ⟨sc c b k m, sc_prec hL hd b k hs hm h2, sc_mem hL b k hm, sc_mem hL b' k' ht, ?_,
      fun p hp hq => (h1 p (le_trans (show sv c b k p ≤ m from hp) h3.le)).not_ge hq⟩
    intro e
    -- a point with coordinate between `m` and `s'`
    obtain ⟨p, h4, h5⟩ := hd.sv b k h3
    have h6 : p ∈ (sc c b' k' t).side := (h1 p h5.le).le
    rw [← e] at h6
    exact h4.not_ge h6
  inBox := fun p => by
    obtain ⟨R, hR⟩ := bounded_abs (c := c) (K := {p}) (by simp)
    obtain ⟨m, hm, h, _⟩ := hL.dense.exists_between (show R < R + 1 by linarith)
    have hp : p ∈ inter (coordCube c m) := inter_coordCube.2 fun k => (hR p rfl k).trans h.le
    exact ⟨_, coordCube_box hL hm ⟨p, hp⟩, hp⟩
  shrinks := by
    rintro p _ ⟨b, k, s, hs, rfl⟩ hp
    obtain ⟨m, hm, h1, h2⟩ := hL.dense.exists_between (not_le.1 hp : sv c b k p < s)
    exact ⟨_, sc_prec hL hd b k hm hs h2, h1.le⟩
  bound := by
    intro J hJ K hK
    obtain ⟨R, hR⟩ := bounded_abs (hJ.2.1)
    obtain ⟨R', hR'⟩ := bounded_abs (hK.2.1)
    obtain ⟨m, hm, h1, h2⟩ := hL.dense.exists_between (show max R R' < max R R' + 1 by linarith)
    obtain ⟨n, hn, h3, h4⟩ := hL.dense.exists_between (show m < m + 1 by linarith)
    have hRm := (le_max_left R R').trans h1.le
    have hRm' := (le_max_right R R').trans h1.le
    obtain ⟨p, hp⟩ := hJ.1
    refine ⟨coordCube c n, coordCube_box hL hn ⟨p, inter_coordCube.2 fun k => ((hR p hp k).trans hRm).trans h3.le⟩,
      fun C hC => ?_⟩
    obtain ⟨b, k, rfl⟩ := mem_coordCube.1 hC
    refine ⟨_, sc_prec hL hd b k hm hn h3, fun p hp => ?_, fun p hp => ?_⟩
    · exact inter_coordCube.2 (fun k => (hR p hp k).trans hRm) _ (mem_coordCube.2 ⟨b, k, rfl⟩)
    · exact inter_coordCube.2 (fun k => (hR' p hp k).trans hRm') _ (mem_coordCube.2 ⟨b, k, rfl⟩)
  sep := by
    intro p q hne
    obtain ⟨k, hk⟩ : ∃ k, c p k ≠ c q k := by
      by_contra h; push Not at h; exact hne (hinj (funext h))
    obtain ⟨b, hb⟩ : ∃ b, sv c b k p < sv c b k q := by
      rcases lt_or_gt_of_ne hk with h | h
      · exact ⟨true, by simpa [sv] using h⟩
      · exact ⟨false, by simpa [sv] using h⟩
    obtain ⟨m, hm, h1, h2⟩ := hL.dense.exists_between hb
    obtain ⟨n, hn, h3, h4⟩ := hL.dense.exists_between h2
    exact ⟨_, _, sc_prec hL hd b k hm hn h3, h1.le, h4.le⟩

theorem coord_countable : (coordSpace c hL).W.Countable := by
  have : (coordSpace c hL).W ⊆ ⋃ b : Bool, ⋃ k : κ, (fun s => sc c b k s) '' L := by
    rintro _ ⟨b, k, s, hs, rfl⟩
    exact mem_iUnion₂.2 ⟨b, k, s, hs, rfl⟩
  exact (countable_iUnion fun b => countable_iUnion fun k => hL.countable.image _).mono this

omit [Fintype κ] in
theorem abs_sv_sub (b : Bool) (k : κ) (p q : S) : |sv c b k p - sv c b k q| = |c p k - c q k| := by
  cases b
  · simp only [sv, Bool.false_eq_true, ite_false]; rw [neg_sub_neg, abs_sub_comm]
  · simp [sv]

/-- A finite grid of levels on `[-R, R]` with spacing below `ε`. -/
theorem exists_grid (R : ℝ) {ε : ℝ} (hε : 0 < ε) (hL : Levels L) :
    ∃ G : List (ℝ × ℝ), (∀ g ∈ G, g.1 ∈ L ∧ g.2 ∈ L ∧ g.1 < g.2) ∧
      ∀ x y, |x| ≤ R → |y| ≤ R → x + ε ≤ y → ∃ g ∈ G, x ≤ g.1 ∧ g.2 ≤ y := by
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * R / (ε / 3))
  have hε3 : 0 < ε / 3 := by linarith
  choose a ha h1 h2 using fun j : ℕ =>
    hL.dense.exists_between (show -R + j * (ε / 3) < -R + (j + 1) * (ε / 3) by nlinarith)
  have hlt : ∀ j, a j < a (j + 1) := fun j => by
    have := h1 (j + 1); push_cast at this; linarith [h2 j]
  refine ⟨(List.range (n + 1)).map fun j => (a j, a (j + 1)), ?_, fun x y hx hy hxy => ?_⟩
  · intro g hg
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 hg
    exact ⟨ha _, ha _, hlt j⟩
  · obtain ⟨hx1, _⟩ := abs_le.1 hx
    obtain ⟨_, hy2⟩ := abs_le.1 hy
    have h0 : 0 ≤ (x + R) / (ε / 3) := div_nonneg (by linarith) hε3.le
    let j := ⌈(x + R) / (ε / 3)⌉₊
    have hj1 : (x + R) / (ε / 3) ≤ j := Nat.le_ceil _
    have hj2 : (j : ℝ) < (x + R) / (ε / 3) + 1 := Nat.ceil_lt_add_one h0
    rw [div_le_iff₀ hε3] at hj1
    have hj3 : (j : ℝ) * (ε / 3) < x + R + ε / 3 := by
      have := mul_lt_mul_of_pos_right hj2 hε3
      rwa [add_mul, div_mul_cancel₀ _ hε3.ne', one_mul] at this
    have hjn : j < n + 1 := by
      rw [div_lt_iff₀ hε3] at hn
      have : (j : ℝ) < n + 1 := by
        by_contra hc
        push Not at hc
        nlinarith
      exact_mod_cast this
    refine ⟨_, List.mem_map.2 ⟨j, List.mem_range.2 hjn, rfl⟩, ?_, ?_⟩
    · change x ≤ a j; linarith [h1 j]
    · change a (j + 1) ≤ y
      have := h2 (j + 1); push_cast at this; linarith

/-- Coordinate walls meet the tests of Theorem 11 for the maximum distance of the coordinates. -/
theorem coord_tests [MetricSpace S] (hc : Isometry c) (hd : DenseValues c) (hroom : Room c L) :
    MetricTests (coordSpace c hL) where
  resolution := by
    intro K hK ε hε
    obtain ⟨R, hR⟩ := bounded_abs hK.2.1
    obtain ⟨G, hG, h1⟩ := exists_grid R hε hL
    refine ⟨(Finset.univ : Finset κ).toList.flatMap fun k =>
      G.map fun g => (sc c true k g.1, sc c true k g.2), fun g hg => ?_, fun p hp q hq hpq => ?_⟩
    · obtain ⟨k, _, hg⟩ := List.mem_flatMap.1 hg
      obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
      obtain ⟨h1, h2, h3⟩ := hG g' hg'
      exact sc_prec hL hd true k h1 h2 h3
    · obtain ⟨k, hk⟩ : ∃ k, ε ≤ |c p k - c q k| := by
        by_contra hcon
        push Not at hcon
        rw [← hc.dist_eq] at hpq
        exact hpq.not_gt ((dist_pi_lt_iff hε).2 fun k => by rw [Real.dist_eq]; exact hcon k)
      have hmem : ∀ g ∈ G, (sc c true k g.1, sc c true k g.2) ∈
          (Finset.univ : Finset κ).toList.flatMap fun k =>
            G.map fun g => (sc c true k g.1, sc c true k g.2) := fun g hg =>
        List.mem_flatMap.2 ⟨k, by simp, List.mem_map.2 ⟨g, hg, rfl⟩⟩
      rcases le_abs'.1 hk with h | h
      · obtain ⟨g, hg, h2, h3⟩ := h1 (c p k) (c q k) (hR p hp k) (hR q hq k) (by linarith)
        exact ⟨_, hmem g hg, Or.inl ⟨by simpa [sc, sv] using h2, by simpa [sc, sv] using h3⟩⟩
      · obtain ⟨g, hg, h2, h3⟩ := h1 (c q k) (c p k) (hR q hq k) (hR p hp k) (by linarith)
        exact ⟨_, hmem g hg, Or.inr ⟨by simpa [sc, sv] using h2, by simpa [sc, sv] using h3⟩⟩
  positive := by
    rintro K _ _ _ hp
    obtain ⟨⟨b, k, s, hs, rfl⟩, ⟨b', k', t, ht, rfl⟩, hne, h⟩ := id hp
    obtain ⟨s', hs', h1⟩ := hroom b k s hs b' k' t ht
      (by rintro ⟨rfl, rfl, rfl⟩; exact hne rfl) fun p hp => not_le.1 (h p hp)
    refine ⟨s' - s, sub_pos.2 hs', fun p hp q hq => ?_⟩
    have h2 : sv c b k p ≤ s := hp.2
    have h3 : s' < sv c b k q := by
      by_contra hcon
      exact (h1 q (not_lt.1 hcon)).not_ge hq.2
    calc s' - s ≤ |sv c b k p - sv c b k q| := by rw [abs_sub_comm]; exact le_abs.2 (.inl (by linarith))
      _ = dist (c p k) (c q k) := by rw [abs_sv_sub, Real.dist_eq]
      _ ≤ dist (c p) (c q) := dist_le_pi_dist _ _ k
      _ = dist p q := hc.dist_eq p q
  tails := by
    intro p hp
    obtain ⟨R, hR⟩ := bounded_abs (c := c) (K := range p)
      ((hc.lipschitzWith.isBounded_image hp.isBounded_range))
    obtain ⟨m, hm, h, _⟩ := hL.dense.exists_between (show R < R + 1 by linarith)
    have hin : ∀ n, p n ∈ inter (coordCube c m) := fun n =>
      inter_coordCube.2 fun k => (hR _ ⟨n, rfl⟩ k).trans h.le
    exact ⟨_, coordCube_box hL hm ⟨_, hin 0⟩, 0, fun n _ => hin n⟩

/-- The metric completion of a set with an isometric map to `κ → ℝ` is the closure of the image. -/
theorem completion_closure [MetricSpace S] (hc : Isometry c) :
    ∃ Φ : UniformSpace.Completion S ≃ₜ closure (range c), ∀ p : S, (Φ p : κ → ℝ) = c p := by
  let j : S → closure (range c) := fun p => ⟨c p, subset_closure ⟨p, rfl⟩⟩
  have hj : Isometry j := Isometry.of_dist_eq fun p q => hc.dist_eq p q
  let pkg : AbstractCompletion S :=
    { space := closure (range c)
      coe := j
      uniformStruct := inferInstance
      complete := isClosed_closure.completeSpace_coe
      separation := inferInstance
      isUniformInducing := hj.isUniformInducing
      dense := by
        rintro ⟨u, hu⟩
        rw [closure_subtype, ← range_comp]
        exact hu }
  let e : UniformSpace.Completion S ≃ᵤ closure (range c) :=
    (UniformSpace.Completion.cPkg (α := S)).compareEquiv pkg
  exact ⟨e.toHomeomorph, fun p =>
    congrArg Subtype.val ((UniformSpace.Completion.cPkg (α := S)).compare_coe pkg p)⟩

/-- For coordinate walls the space of locating families is the closure of the image of the
coordinates. -/
theorem coord_homeo (hinj : Function.Injective c) (hd : DenseValues c) (hroom : Room c L) :
    ∃ Φ : Fam (coordSpace c hL) ≃ₜ closure (range c),
      ∀ p, (Φ ((coord_good hL hinj hd hroom).old p) : κ → ℝ) = c p := by
  let _ : MetricSpace S := MetricSpace.induced c hinj inferInstance
  have hc : Isometry c := Isometry.of_dist_eq fun _ _ => rfl
  obtain ⟨Φ, hΦ⟩ := ((compatible_tfae (coord_good hL hinj hd hroom) (coord_countable hL)).out 3 1).1
    (coord_tests hL hc hd hroom)
  obtain ⟨Ψ, hΨ⟩ := completion_closure hc
  refine ⟨Φ.symm.trans Ψ, fun p => ?_⟩
  rw [← hΦ, Homeomorph.trans_apply, Homeomorph.symm_apply_apply, hΨ]

end LinearStructures.Walls
