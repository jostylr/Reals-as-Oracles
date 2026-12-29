import MetricBalls.ListedCovers
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Finset.Dedup
import MetricBalls.Calibration

/-! # Total boundedness (Proposition 11.1 and the second half of Theorem 15) -/
namespace MetricBalls.Rulers
open Scale Filter Set
variable {L E : Type*} [AddCommMonoid L] [LinearOrder L] [IsOrderedCancelAddMonoid L]
  [Scale L] {S : Space E L}

def TotallyBounded (S : Space E L) : Prop :=
  ∀ r : L, 0 < r → ∃ D : Set E, D.Finite ∧ ∀ q, ∃ p ∈ D, S.sweep p r q

/-- Finitely many rejected balls can be enlarged together and still be rejected. -/
theorem finite_gap (x : Point S) (r : L) {D : Set E} (hD : D.Finite)
    (no : ∀ p ∈ D, ¬ x.atBall p r) : ∃ v, r < v ∧ ∀ p ∈ D, ¬ x.atBall p v := by
  induction D, hD using Set.Finite.induction_on with
  | empty =>
    obtain ⟨t,ht⟩ := positive (L := L)
    exact ⟨r+t,by simpa using add_lt_add_of_le_of_lt (le_refl r) ht,by simp⟩
  | @insert p D _ _ ih =>
    obtain ⟨v,hv,h⟩ := ih fun q hq => no q (mem_insert_of_mem _ hq)
    have hp : ∃ u, r < u ∧ ¬ x.atBall p u := by
      by_contra! all
      exact no p (mem_insert _ _) (x.closed all)
    obtain ⟨u,hu,hp⟩ := hp
    refine ⟨min u v,lt_min hu hv,?_⟩
    rintro q (rfl|hq) k
    · exact hp (x.mono k (min_le_left _ _))
    · exact h q hq (x.mono k (min_le_right _ _))

/-- Proposition 11.1, first assertion. The radius does not change. -/
theorem finite_cover_iff {D : Set E} (hD : D.Finite) (r : L) :
    (∀ q, ∃ p ∈ D, S.sweep p r q) ↔
      ∀ x : Point S, ∃ p ∈ D, (completion S).sweep (root S p) r x := by
  constructor
  · intro h x
    by_contra! no
    obtain ⟨v,hv,hv'⟩ := finite_gap x r hD fun p hp k =>
      no p hp ((completion S).symm ((sweep_root x r p).mpr k))
    obtain ⟨t,ht,gap⟩ := room hv
    obtain ⟨q,hq⟩ := x.layer ht
    obtain ⟨p,hp,hpq⟩ := h q
    exact hv' p hp (x.move hq (S.symm hpq) (by rw [add_comm]; exact gap.le))
  · intro h q
    obtain ⟨p,hp,k⟩ := h (root S q)
    exact ⟨p,hp,(sweep_root (root S p) r q).mp k⟩

/-- Proposition 11.1, second assertion. -/
theorem totallyBounded_of_compact (hc : CompactSweeps S) : TotallyBounded S := by
  intro r hr
  by_contra! no
  let F : Filter E := {
    sets := {A | ∃ D : Set E, D.Finite ∧ ∀ q, (∀ p ∈ D, ¬ S.sweep p r q) → q ∈ A}
    univ_sets := ⟨∅,finite_empty,fun _ _ => trivial⟩
    sets_of_superset := by
      rintro _ _ ⟨D,hD,h⟩ le
      exact ⟨D,hD,fun q hq => le (h q hq)⟩
    inter_sets := by
      rintro _ _ ⟨D,hD,h⟩ ⟨C,hC,k⟩
      exact ⟨D ∪ C,hD.union hC,fun q hq =>
        ⟨h q fun p hp => hq p (Or.inl hp),k q fun p hp => hq p (Or.inr hp)⟩⟩ }
  have ne : F.NeBot := by
    apply neBot_iff.mpr
    intro e
    obtain ⟨D,hD,h⟩ := (show ∅ ∈ F from empty_mem_iff_bot.mpr e)
    obtain ⟨q,hq⟩ := no D hD
    exact h q hq
  obtain ⟨x,hx⟩ := compact_iff_clusters.mp hc F ne
  obtain ⟨t,ht,tt⟩ := small hr
  obtain ⟨p,hp⟩ := x.layer ht
  obtain ⟨q,hq,hq'⟩ := hx {q | ¬ S.sweep p r q}
    ⟨{p},finite_singleton p,fun q h => h p rfl⟩ t ht
  exact hq (S.mono (x.fine.meet hp hq') tt.le)

/-- Theorem 15, second sentence. Countable choice is the hypothesis `cc`, used once,
to supply a ruler and an ordered cover at each stage. -/
theorem compact_of_totallyBounded_cc
    (cc : ∀ R : ℕ → L × List E → Prop, (∀ n, ∃ a, R n a) → ∃ f : ℕ → L × List E, ∀ n, R n (f n))
    (h : TotallyBounded S) : CompactSweeps S := by
  obtain ⟨e,he⟩ := positive (L := L)
  obtain ⟨f,hf⟩ := cc
    (fun n a => 0 < a.1 ∧ n • a.1 < e ∧ ∀ q, ∃ p ∈ a.2, S.sweep p a.1 q) (by
      intro n
      obtain ⟨t,ht,lt⟩ := Scale.fit he n
      obtain ⟨D,hD,cov⟩ := h t ht
      refine ⟨(t,hD.toFinset.toList),ht,lt,fun q => ?_⟩
      obtain ⟨p,hp,k⟩ := cov q
      exact ⟨p,by simpa using hp,k⟩)
  apply compact_of_lists S (fun n => (f n).1) (fun n => (f n).2) (fun n => (hf n).1) _
    fun n => (hf n).2.2
  intro t ht
  obtain ⟨n,hn⟩ := overtake ht e
  exact ⟨n,lt_of_not_ge fun le =>
    lt_irrefl _ ((hn.trans_le (nsmul_le_nsmul_right le n)).trans (hf n).2.1)⟩

/-- With Lean's choice principle the two notions agree. -/
theorem compact_iff_totallyBounded : CompactSweeps S ↔ TotallyBounded S :=
  ⟨totallyBounded_of_compact,compact_of_totallyBounded_cc fun _ h =>
    ⟨fun n => (h n).choose,fun n => (h n).choose_spec⟩⟩

end MetricBalls.Rulers
