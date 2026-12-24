import LinearStructures.Gaps

/-!
# The Common segment lemma (Lemma 4.4 of `linear-structures.tex`)
-/

namespace LinearStructures

open Set

variable {S : Type*} {Λ : Set (Set S)} {l m : Set S}

theorem bet_symm {x y z : Set (Set S)} (h : Bet x y z) : Bet z y x := fun I hz hx => h I hx hz

/-- If a relation `u` on `m` and a relation on `l` are sent to the same point, there are points
`e₁ ≤ e₂` of both lines with `u` between them, such that every point of `m` from `e₁` to `e₂`
is in `l`. -/
theorem IsLineSystem.ends [LinearOrder S] (hΛ : IsLineSystem Λ) {u u' : Set (Set S)}
    (hu : RelP (Iv m) u) (hu' : RelP (Ivl Λ l) u')
    {p : Comp Λ} (hup : Inc Λ u p) (hu'p : Inc Λ u' p) :
    ∃ e₁ ∈ m, ∃ e₂ ∈ m, ¬ RLt u (pt (Iv m) e₁) ∧ ¬ RLt (pt (Iv m) e₂) u ∧
      ∀ c ∈ m, e₁ ≤ c → c ≤ e₂ → c ∈ l := by
  rcases hup with ⟨q, hq, rfl⟩ | ⟨hgap, ⟨⟨r, y⟩, hqr⟩, hr, hy, rfl⟩
  · rw [inc_inl_iff] at hu'p
    have hqm : q ∈ m := (hu.ivl _ hq).subset rfl
    have hql : q ∈ l := (hu'.ivl _ hu'p).subset rfl
    have hueq : u = pt (Iv m) q := hu.eq_pt (LinearStructures.ivSys m) hq
    refine ⟨q, hqm, q, hqm, ?_, ?_, fun c _ h1 h2 => ?_⟩
    · rw [hueq]; exact rlt_irrefl (pt_rel hqm)
    · rw [hueq]; exact rlt_irrefl (pt_rel hqm)
    · rw [le_antisymm h2 h1]; exact hql
  · rcases hu'p with ⟨q', -, h⟩ | ⟨-, ⟨⟨r', y'⟩, hqr'⟩, hr', hy', h⟩
    · exact absurd h (by simp)
    · simp only at hr hy hr' hy'
      rw [Sum.inr.injEq] at h
      obtain ⟨t, ht, h1, h2, h3, -, -⟩ := hΛ.pEq_of_eq h
      simp only at h1 h2 h3
      rw [hy] at h3
      have htl : t ⊆ l := h2.trans (hu'.ivl _ hr').subset
      obtain ⟨a, ha, b, hb, hab, rfl⟩ := hu.ivl t h3.1
      obtain ⟨k1, k2⟩ := (mem_iff_between hu ha hb hab).1 h3.1
      exact ⟨a, ha, b, hb, k1, k2, fun c hc hac hcb => htl ⟨⟨hac, hcb⟩, hc⟩⟩

/-- Lemma 4.4 (Common segment), first part.  Let `u ≠ v` be relations on `m` whose images are
also images of relations on `l`, and suppose every point of `m` between `u` and `v` is in `l`.
Then there is a closed line, a segment of both `m` and `l`, that is an interval of `u` and of
`v`. -/
theorem IsLineSystem.common_segment (hΛ : IsLineSystem Λ) (hm : m ∈ Λ)
    {u v u' v' : Set (Set S)} (hu : RelP (Ivl Λ m) u) (hv : RelP (Ivl Λ m) v) (huv : u ≠ v)
    (hu' : RelP (Ivl Λ l) u') (hv' : RelP (Ivl Λ l) v') {p q : Comp Λ} (hup : Inc Λ u p)
    (hu'p : Inc Λ u' p) (hvq : Inc Λ v q) (hv'q : Inc Λ v' q)
    (hbtw : ∀ c ∈ m, Bet u (pt (Ivl Λ m) c) v → c ∈ l) :
    ∃ t, IsClosedLine Λ t ∧ t ⊆ m ∧ t ⊆ l ∧ t ∈ u ∧ t ∈ v := by
  obtain ⟨o, ho⟩ := hΛ.exists_ord hm
  rw [ho.ivl_eq] at hu hv hbtw
  -- the case where `u` is below `v`
  have key : ∀ {u v u' v' : Set (Set S)} {p q : Comp Λ}, RelP (Iv m) u → RelP (Iv m) v →
      RelP (Ivl Λ l) u' → RelP (Ivl Λ l) v' → Inc Λ u p → Inc Λ u' p → Inc Λ v q → Inc Λ v' q →
      (∀ c ∈ m, Bet u (pt (Iv m) c) v → c ∈ l) → RLt u v →
      ∃ t, IsClosedLine Λ t ∧ t ⊆ m ∧ t ⊆ l ∧ t ∈ u ∧ t ∈ v := by
    intro u v u' v' p q hu hv hu' hv' hup hu'p hvq hv'q hbtw hlt
    obtain ⟨a₁, ha₁, a₂, ha₂, hua₁, hua₂, hA⟩ := hΛ.ends hu hu' hup hu'p
    obtain ⟨b₁, hb₁, b₂, hb₂, hvb₁, hvb₂, hB⟩ := hΛ.ends hv hv' hvq hv'q
    have hub₂ : RLt u (pt (Iv m) b₂) := rlt_of_rlt_of_not_rlt hv (pt_rel hb₂) hlt hvb₂
    have ha₁v : RLt (pt (Iv m) a₁) v := rlt_of_not_rlt_of_rlt (pt_rel ha₁) hu hua₁ hlt
    have hab : a₁ < b₂ := (rlt_pt_iff ha₁ hb₂).1 (rlt_of_not_rlt_of_rlt (pt_rel ha₁) hu hua₁ hub₂)
    have hIv : Iv m (Icc a₁ b₂ ∩ m) := iv_Icc ha₁ hb₂ hab.le
    have hcl : IsClosedLine Λ (Icc a₁ b₂ ∩ m) :=
      hΛ.closedLine_of_ivl hm (ho.ivl_iff.2 hIv)
        ⟨a₁, ⟨⟨le_rfl, hab.le⟩, ha₁⟩, b₂, ⟨⟨hab.le, le_rfl⟩, hb₂⟩, hab.ne⟩
    refine ⟨_, hcl, inter_subset_right, ?_, ?_, ?_⟩
    · rintro c ⟨⟨hac, hcb⟩, hc⟩
      by_cases h1 : RLt u (pt (Iv m) c)
      · by_cases h2 : RLt (pt (Iv m) c) v
        · exact hbtw c hc ((bet_iff hu (pt_rel hc) hv).2
            (Or.inl ⟨rlt_asymm hu (pt_rel hc) h1, rlt_asymm (pt_rel hc) hv h2⟩))
        · -- `v ≤ ĉ`, so `b₁ ≤ c`
          have : ¬ RLt (pt (Iv m) c) (pt (Iv m) b₁) := not_rlt_trans (pt_rel hb₁) hv hvb₁ h2
          rw [rlt_pt_iff hc hb₁] at this
          exact hB c hc (not_lt.1 this) hcb
      · -- `ĉ ≤ u`, so `c ≤ a₂`
        have : ¬ RLt (pt (Iv m) a₂) (pt (Iv m) c) := not_rlt_trans (pt_rel hc) hu h1 hua₂
        rw [rlt_pt_iff ha₂ hc] at this
        exact hA c hc hac (not_lt.1 this)
    · exact (mem_iff_between hu ha₁ hb₂ hab.le).2 ⟨hua₁, rlt_asymm hu (pt_rel hb₂) hub₂⟩
    · exact (mem_iff_between hv ha₁ hb₂ hab.le).2 ⟨rlt_asymm (pt_rel ha₁) hv ha₁v, hvb₂⟩
  rcases rlt_trichotomy hu hv huv with h | h
  · exact key hu hv hu' hv' hup hu'p hvq hv'q hbtw h
  · obtain ⟨t, h1, h2, h3, h4, h5⟩ := key hv hu hv' hu' hvq hv'q hup hu'p
      (fun c hc hb => hbtw c hc (bet_symm hb)) h
    exact ⟨t, h1, h2, h3, h5, h4⟩

end LinearStructures
