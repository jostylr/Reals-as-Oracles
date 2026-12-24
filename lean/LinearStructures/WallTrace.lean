import LinearStructures.WallCarriers
import LinearStructures.WallHoles

/-!
# The traces in Corollary 8.10 need a hypothesis

In the rational plane take the horizontal axis without the origin as a carrier.  All the
hypotheses on carriers hold, and the closure of its segment from `-1` to `1` contains the old
point `0`, which is not on the carrier.  So the trace of the completed carrier is the whole axis,
which is not a convex set of the carrier.
-/

namespace LinearStructures.Walls

open Set Topology Filter

/-- The nonzero rationals. -/
abbrev Q0 : Type := {q : ℚ // q ≠ 0}

/-- All rational points of the plane. -/
abbrev Plane : Set (Fin 2 → ℝ) := ratMinus ∅

theorem plane_good : Good (affSpace Plane) := (tails_ratMinus Bornology.isBounded_empty).good

theorem mem_plane (w : Fin 2 → ℚ) : rat w ∈ Plane := ⟨notMem_empty _, w, rfl⟩

/-- The horizontal axis without the origin. -/
def axis (q : Q0) : Plane := ⟨rat ![q.1, 0], mem_plane _⟩

theorem lin_axis (a : Fin 2 → ℚ) (q : Q0) : lin a (axis q).1 = a 0 * (q.1 : ℝ) := by
  simp [lin, axis, rat, Fin.sum_univ_two]

instance : DenselyOrdered Q0 := ⟨fun a b h => by
  obtain ⟨c, h1, h2⟩ := exists_between (show a.1 < b.1 from h)
  by_cases hc : c = 0
  · obtain ⟨d, h3, h4⟩ := exists_between h1
    exact ⟨⟨d, by rw [← hc]; exact h4.ne⟩, h3, h4.trans h2⟩
  · exact ⟨⟨c, hc⟩, h1, h2⟩⟩

theorem axis_segIn : SegIn (affSpace Plane) axis where
  inj := fun p q h => by
    have h1 := congrFun (rat_injective (Subtype.ext_iff.1 h)) 0
    exact Subtype.ext h1
  box := fun a b => by
    by_cases hab : a ≤ b
    · have hin : ∀ i, a ≤ i → i ≤ b → axis i ∈ inter (rect Plane ![a.1, 0] ![b.1, 0]) := by
        intro i h1 h2
        refine inter_rect.2 fun k => ?_
        have h1 : ((a.1 : ℚ) : ℝ) ≤ i.1 := by exact_mod_cast h1
        have h2 : ((i.1 : ℚ) : ℝ) ≤ b.1 := by exact_mod_cast h2
        fin_cases k <;> simp [axis, rat, h1, h2]
      exact ⟨_, rect_box ⟨_, hin a le_rfl hab⟩, hin⟩
    · obtain ⟨K, hK, _⟩ := plane_good.inBox (axis a)
      exact ⟨K, hK, fun i h1 h2 => (hab (h1.trans h2)).elim⟩
  conv := by
    rintro _ ⟨a, _, s, rfl⟩
    refine ⟨fun p hp q hq r hr => ?_⟩
    have hp : ¬ (s : ℝ) ≤ lin a (axis p).1 := hp
    have hq : ¬ (s : ℝ) ≤ lin a (axis q).1 := hq
    change ¬ (s : ℝ) ≤ lin a (axis r).1
    rw [lin_axis] at *
    have h1 : ((p.1 : ℚ) : ℝ) ≤ r.1 := by exact_mod_cast hr.1
    have h2 : ((r.1 : ℚ) : ℝ) ≤ q.1 := by exact_mod_cast hr.2
    rcases le_total 0 (a 0 : ℝ) with h | h
    · intro hc; exact hq (hc.trans (mul_le_mul_of_nonneg_left h2 h))
    · intro hc; exact hp (hc.trans (mul_le_mul_of_nonpos_left h1 h))
  conv' := by
    rintro _ ⟨a, _, s, rfl⟩
    refine ⟨fun p hp q hq r hr => ?_⟩
    have hp : (s : ℝ) ≤ lin a (axis p).1 := hp
    have hq : (s : ℝ) ≤ lin a (axis q).1 := hq
    change (s : ℝ) ≤ lin a (axis r).1
    rw [lin_axis] at *
    have h1 : ((p.1 : ℚ) : ℝ) ≤ r.1 := by exact_mod_cast hr.1
    have h2 : ((r.1 : ℚ) : ℝ) ≤ q.1 := by exact_mod_cast hr.2
    rcases le_total 0 (a 0 : ℝ) with h | h
    · exact hp.trans (mul_le_mul_of_nonneg_left h1 h)
    · exact hq.trans (mul_le_mul_of_nonpos_left h2 h)

/-- The strict sides meet the punctured axis in order-open sets. -/
theorem axis_open {C : Cut Plane} (hC : C ∈ (affSpace Plane).W) :
    @IsOpen Q0 (Preorder.topology Q0) (axis ⁻¹' C.oppᶜ) := by
  obtain ⟨a, _, s, rfl⟩ := hC
  let : TopologicalSpace Q0 := Preorder.topology Q0
  have : OrderTopology Q0 := ⟨rfl⟩
  have hc : Continuous (Subtype.val : Q0 → ℚ) :=
    (Subtype.val_monotone _).continuous_of_denseRange (by
      have : range (Subtype.val : Q0 → ℚ) = {0}ᶜ := by ext q; simp
      rw [DenseRange, this]; exact dense_compl_singleton 0)
  have : axis ⁻¹' (hcut Plane a s).oppᶜ = {q | (a 0 : ℝ) * ((q.1 : ℚ) : ℝ) < s} := by
    ext q
    change ¬ (s : ℝ) ≤ lin a (axis q).1 ↔ _
    rw [lin_axis, not_le]; rfl
  rw [this]
  exact isOpen_lt (continuous_const.mul (Rat.continuous_coe_real.comp hc)) continuous_const

/-- The origin is not on the punctured axis but is in the closure of one of its closed segments.
So the traces of the completed lines of Corollary 8.10 can be larger than the old lines. -/
theorem trace_fails : (⟨rat 0, mem_plane 0⟩ : Plane) ∉ range axis ∧
    plane_good.old ⟨rat 0, mem_plane 0⟩ ∈ segClosure plane_good axis := by
  constructor
  · rintro ⟨q, h⟩
    exact q.2 (congrFun (rat_injective (Subtype.ext_iff.1 h)) 0)
  · refine mem_iUnion₂.2 ⟨⟨-1, by norm_num⟩, ⟨1, one_ne_zero⟩, ?_⟩
    have hpos : ∀ n : ℕ, (0 : ℚ) < 1 / ((n : ℚ) + 1) := fun n => by positivity
    let u : ℕ → Q0 := fun n => ⟨1 / ((n : ℚ) + 1), (hpos n).ne'⟩
    refine mem_closure_of_tendsto (f := fun n => plane_good.old (axis (u n))) (b := atTop) ?_
      (.of_forall fun n => ⟨u n, ⟨?_, ?_⟩, rfl⟩)
    · refine (plane_good.tendsto_old_iff (l := map (fun n => axis (u n)) atTop)).2
        fun C hC h0 => eventually_map.2 ?_
      have h0 := (plane_good.old_mem_U hC).1 h0
      obtain ⟨a, _, s, rfl⟩ := hC
      have h0 : ¬ (s : ℝ) ≤ lin a (rat 0) := h0
      have h1 : lin a (rat (0 : Fin 2 → ℚ)) = 0 := by simp [lin, rat]
      rw [h1, not_le] at h0
      have h2 : Tendsto (fun n : ℕ => (a 0 : ℝ) * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (a 0 : ℝ)
      filter_upwards [h2.eventually_lt_const h0] with n hn
      change ¬ (s : ℝ) ≤ lin a (axis (u n)).1
      rw [lin_axis, not_le]
      simpa [u] using hn
    · change (-1 : ℚ) ≤ 1 / ((n : ℚ) + 1)
      linarith [hpos n]
    · change 1 / ((n : ℚ) + 1) ≤ (1 : ℚ)
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg n : (0 : ℚ) ≤ n)]

end LinearStructures.Walls
