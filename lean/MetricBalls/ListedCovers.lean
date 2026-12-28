import MetricBalls.SweepCompactness

/-! # Choosing the first compatible sweep from each supplied list -/
namespace MetricBalls.Rulers
open Filter Set
open scoped Filter
variable {L E : Type*} [AddCommMonoid L] [LinearOrder L] [IsOrderedCancelAddMonoid L]
  [Scale L] (S : Space E L)

open Classical in
noncomputable def firstSweep (F : Filter E) (r : L) : List E → Filter E
  | [] => F
  | p :: ps =>
    if (F ⊓ 𝓟 {q | S.sweep p r q}).NeBot then F ⊓ 𝓟 {q | S.sweep p r q}
    else firstSweep F r ps

omit [IsOrderedCancelAddMonoid L] [Scale L] in
theorem firstSweep_ok (F : Filter E) (hn : F.NeBot) (r : L) (ps : List E)
    (h : {q | ∃ p ∈ ps, S.sweep p r q} ∈ F) :
    firstSweep S F r ps ≤ F ∧ (firstSweep S F r ps).NeBot ∧
    ∃ p, {q | S.sweep p r q} ∈ firstSweep S F r ps := by
  induction ps with
  | nil =>
    obtain ⟨q,p,hp,_⟩ := hn.nonempty_of_mem h
    simp at hp
  | cons p ps ih =>
    rw [firstSweep]
    split
    · rename_i ok
      exact ⟨inf_le_left,ok,p,le_principal_iff.mp inf_le_right⟩
    · rename_i bad
      have hc := inf_principal_eq_bot.mp (not_neBot.mp bad)
      apply ih
      apply mem_of_superset (inter_mem h hc)
      rintro q ⟨⟨a,ha,hq⟩,hno⟩
      rcases List.mem_cons.mp ha with rfl|ha
      · exact (hno hq).elim
      · exact ⟨a,ha,hq⟩

/-- Listed covers give compactness by a deterministic recursion.
The test for compatibility is classical. -/
theorem compact_of_lists (r : ℕ → L) (ps : ℕ → List E) (pos : ∀ n, 0 < r n)
    (tiny : ∀ t : L, 0 < t → ∃ n, r n < t)
    (cover : ∀ n q, ∃ p ∈ ps n, S.sweep p (r n) q) : CompactSweeps S := by
  apply compact_iff_enlarge.mpr
  intro F hn
  let seq : ℕ → Filter E := Nat.rec F (fun n G => firstSweep S G (r n) (ps n))
  have full (n) (G : Filter E) : {q | ∃ p ∈ ps n, S.sweep p (r n) q} ∈ G :=
    mem_of_superset univ_mem (fun q _ => cover n q)
  have good (n) : (seq n).NeBot := by
    induction n with
    | zero => exact hn
    | succ n ih => exact (firstSweep_ok S (seq n) ih _ _ (full n _)).2.1
  have anti : Antitone seq := antitone_nat_of_succ_le fun n =>
    (firstSweep_ok S (seq n) (good n) _ _ (full n _)).1
  have dir : Directed (· ≥ ·) seq :=
    fun i j => ⟨max i j,anti (le_max_left _ _),anti (le_max_right _ _)⟩
  refine ⟨⨅ n, seq n, iInf_le seq 0,iInf_neBot_of_directed' dir good,?_⟩
  intro t ht
  obtain ⟨n,hn'⟩ := tiny t ht
  obtain ⟨p,hp⟩ := (firstSweep_ok S (seq n) (good n) _ _ (full n _)).2.2
  exact ⟨p,r n,pos n,hn', (iInf_le seq (n+1) : (⨅ k, seq k) ≤ seq (n+1)) hp⟩

end MetricBalls.Rulers
