import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.Instances.Real.Lemmas
import MetricBalls.SweepCompactness
import MetricBalls.Calibration
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.MetricSpace.Pseudo.Real
import Mathlib.Topology.MetricSpace.Defs

/-!
# Closed cover spaces and compactness (section 11)

The filter characterization uses positive sweeps. The last construction
keeps the simultaneous selection of tuples as a separate hypothesis.
-/
namespace MetricBalls.Rulers
open Filter Set Metric

variable {E L : Type*} [AddCommMonoid L] [LinearOrder L] [IsOrderedCancelAddMonoid L]
  [Scale L] {S : Space E L}

omit [IsOrderedCancelAddMonoid L] [Scale L] in
theorem compact_iff_metric [MetricSpace (Point S)] (c : Calibration L)
    (h : ∀ x y : Point S, ∀ r, trip x r y ↔ dist x y ≤ c.val r) :
    CompactSweeps S ↔ IsCompact (univ : Set (Point S)) := by
  constructor
  · intro hc F hn _
    obtain ⟨x,hx⟩ := hc F hn
    refine ⟨x,mem_univ _,clusterPt_iff_forall_mem_closure.mpr ?_⟩
    intro A hA
    apply Metric.mem_closure_iff.mpr
    intro ε he
    obtain ⟨r,hr,hr'⟩ := c.between 0 ε le_rfl he
    have hp : 0 < r := c.strict.lt_iff_lt.mp (by simpa using hr)
    obtain ⟨y,hy,hy'⟩ := hx A hA r hp
    exact ⟨y,hy,lt_of_le_of_lt ((h x y r).mp hy') hr'⟩
  · intro hc F hn
    obtain ⟨x,_,hx⟩ := hc (f := F) (by simp)
    refine ⟨x,?_⟩
    intro A hA r hr
    have hp : 0 < c.val r := by simpa using c.strict hr
    obtain ⟨y,hy,hy'⟩ := Metric.mem_closure_iff.mp (hx.mem_closure_of_mem A hA) _ hp
    exact ⟨y,hy,(h x y r).mpr hy'.le⟩

section
variable {X : Type*} [MetricSpace X]

/-- All ordered closed covers of a specified size. -/
def covers (X : Type*) [MetricSpace X] (k : ℕ) (r : ℝ) : Set (Fin k → X) :=
  {p | ∀ q : X, ∃ i, dist (p i) q ≤ r}

theorem covers_closed (k : ℕ) (r : ℝ) : IsClosed (covers X k r) := by
  have e : covers X k r = ⋂ q : X, ⋃ i : Fin k, {p : Fin k → X | dist (p i) q ≤ r} := by
    ext p
    simp [covers]
  rw [e]
  exact isClosed_iInter fun _ => isClosed_iUnion_of_finite fun i =>
    isClosed_le ((continuous_apply i).dist continuous_const) continuous_const

theorem covers_nonempty (ht : TotallyBounded (univ : Set X)) {r : ℝ} (hr : 0 < r) :
    ∃ k, (covers X k r).Nonempty := by
  obtain ⟨D,hD,hd⟩ := Metric.totallyBounded_iff.mp ht r hr
  let _ := hD.fintype
  let e := Fintype.equivFin D
  refine ⟨_,fun i => (e.symm i).val,?_⟩
  intro q
  obtain ⟨p,hp,hq⟩ := mem_iUnion₂.mp (hd (mem_univ q))
  refine ⟨e ⟨p,hp⟩,?_⟩
  simpa only [Equiv.symm_apply_apply,dist_comm p q] using (Metric.mem_ball.mp hq).le

/-- No change of radius is needed to cover the closure of a dense image. -/
theorem cover_dense {D : Type*} (i : D → X) (hi : DenseRange i)
    {k : ℕ} (p : Fin k → X) (r : ℝ) :
    p ∈ covers X k r ↔ ∀ d, ∃ j, dist (p j) (i d) ≤ r := by
  refine ⟨fun h d => h (i d),fun h q => ?_⟩
  let A := ⋃ j, {x | dist (p j) x ≤ r}
  have cl : IsClosed A := isClosed_iUnion_of_finite fun _ =>
    isClosed_le (continuous_const.dist continuous_id) continuous_const
  have sub : range i ⊆ A := by
    rintro _ ⟨d,rfl⟩
    obtain ⟨j,hj⟩ := h d
    exact mem_iUnion.mpr ⟨j,hj⟩
  exact mem_iUnion.mp (closure_minimal sub cl (hi q))

/-- The only simultaneous input is the choice of one member of each closed
cover space. The size of the tuple comes from Nat.find. -/
theorem dense_from_covers (ht : TotallyBounded (univ : Set X))
    (r : ℕ → ℝ) (pos : ∀ n, 0 < r n) (tiny : ∀ ε > 0, ∃ n, r n < ε)
    (select : ∀ k : ℕ → ℕ, (∀ n, (covers X (k n) (r n)).Nonempty) →
      ∃ p : ∀ n, Fin (k n) → X, ∀ n, p n ∈ covers X (k n) (r n)) :
    ∃ D : Set X, D.Countable ∧ Dense D := by
  classical
  let H := fun n => covers_nonempty ht (pos n)
  obtain ⟨p,hp⟩ := select (fun n => Nat.find (H n)) (fun n => Nat.find_spec (H n))
  refine ⟨⋃ n, range (p n),countable_iUnion fun n => countable_range _,?_⟩
  intro q
  apply Metric.mem_closure_iff.mpr
  intro ε he
  obtain ⟨n,hn⟩ := tiny ε he
  obtain ⟨j,hj⟩ := hp n q
  exact ⟨p n j,mem_iUnion.mpr ⟨n,mem_range_self j⟩,by rw [dist_comm]; exact hj.trans_lt hn⟩

end
end MetricBalls.Rulers
