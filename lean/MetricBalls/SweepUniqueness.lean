import MetricBalls.Rulers

/-! # Uniqueness of the completed sweeps, and extensions without Shrinking

These are the last sentence of Theorem 3, parts (b) and (c) of Corollary 4.2 for
rulers, and the remark after Theorem 1. -/
namespace MetricBalls.Rulers
open Scale
universe u
variable {E : Type u} {L : Type*} [AddCommMonoid L] [LinearOrder L] [IsOrderedCancelAddMonoid L]
  [Scale L] {S : Space E L}

/-- Theorem 3, last sentence. Sweeps on the locating families that read each old
point as the family does are the completed sweeps. -/
theorem completion_unique_sweeps (T : Space (Point S) L)
    (h : ∀ x p r, T.sweep x r (root S p) ↔ x.atBall p r) (x y : Point S) (u : L) :
    T.sweep x u y ↔ (completion S).sweep x u y := by
  constructor
  · intro H p r hp q s hq
    exact (h _ _ _).mp (T.join (T.join (T.symm ((h x p r).mpr hp)) H) ((h y q s).mpr hq))
  · intro H
    apply T.closed
    intro v hv
    obtain ⟨a,ha,h1⟩ := room₂ hv
    obtain ⟨b,hb,h2⟩ := small ha
    obtain ⟨p,hp⟩ := x.layer hb
    obtain ⟨q,hq⟩ := y.layer hb
    have m := (h (root S p) q (b+u+b)).mpr (H p b hp q b hq)
    refine T.mono (T.join (T.join ((h x p b).mpr hp) m) (T.symm ((h y q b).mpr hq))) ?_
    calc
      _ = u + (b+b) + (b+b) := by simp only [add_comm, add_left_comm]
      _ ≤ u + a + a := add_le_add (add_le_add le_rfl h2.le) h2.le
      _ ≤ v := h1.le

/-- Corollary 4.2 (c). -/
theorem generate_eq_iff {F G : E → L → Prop} (f : Fine S F) (g : Fine S G) :
    f.generate = g.generate ↔ ∀ p r q s, F p r → G q s → S.sweep p (r+s) q := by
  constructor
  · intro e p r q s hp hq
    exact (e ▸ f.contains hp : g.generate.atBall p r) q s hq
  · exact fun H => g.unique _ fun q s hq p r hp => by
      rw [add_comm]; exact S.symm (H p r q s hp hq)

/-- Corollary 4.2 (b). -/
theorem maximal_point_iff {F : E → L → Prop} (f : Fine S F) :
    (∀ G, Fine S G → (∀ p r, F p r → G p r) → ∀ p r, G p r → F p r) ↔
      ∃ x : Point S, x.atBall = F := by
  constructor
  · intro H
    exact ⟨f.generate, funext fun p => funext fun r => propext
      ⟨H _ f.generate.fine (fun _ _ => f.contains) p r, f.contains⟩⟩
  · rintro ⟨x,rfl⟩ G g sub p r hp
    exact (x.test p r).mpr fun q s hq => g.meet hp (sub q s hq)

/-- The four rules left when Shrinking is dropped. -/
structure Reading (S : Space E L) where
  atBall : E → L → Prop
  exists_ball : ∃ p r, atBall p r
  meet : ∀ {p r q s}, atBall p r → atBall q s → S.sweep p (r + s) q
  move : ∀ {p r q t u}, atBall p r → S.sweep p t q → r + t ≤ u → atBall q u
  closed : ∀ {p r}, (∀ s, r < s → atBall p s) → atBall p r

namespace Reading
variable (x : Reading S)

def sweep : Option E → L → Option E → Prop
  | none, _, none => True
  | none, r, some p => x.atBall p r
  | some p, r, none => x.atBall p r
  | some p, r, some q => S.sweep p r q

/-- Adjoin a new mark when no zero ball is accepted. -/
def adjoin (new : ∀ p, ¬ x.atBall p 0) : Space (Option E) L where
  sweep := x.sweep
  zero := by
    rintro (_|p) (_|q)
    · exact iff_of_true trivial rfl
    · exact iff_of_false (new q) (by simp)
    · exact iff_of_false (new p) (by simp)
    · exact S.zero.trans (by simp)
  mono := by
    rintro (_|p) (_|q) r s h le
    · trivial
    · exact x.move h (S.zero.mpr rfl) (by simpa)
    · exact x.move h (S.zero.mpr rfl) (by simpa)
    · exact S.mono h le
  symm := by
    rintro (_|p) (_|q) r h
    · trivial
    · exact h
    · exact h
    · exact S.symm h
  reach := by
    have old (q : E) : ∃ r, x.atBall q r := by
      obtain ⟨p,r,hp⟩ := x.exists_ball
      obtain ⟨t,ht⟩ := S.reach p q
      exact ⟨r+t,x.move hp ht le_rfl⟩
    rintro (_|p) (_|q)
    · exact ⟨0,trivial⟩
    · exact old q
    · exact old p
    · exact S.reach p q
  join := by
    rintro (_|p) (_|q) (_|z) r s h k
    · trivial
    · exact x.move k (S.zero.mpr rfl)
        (by simpa only [add_zero, zero_add] using add_le_add (least r) (le_refl s))
    · trivial
    · exact x.move h k le_rfl
    · exact x.move h (S.zero.mpr rfl)
        (by simpa only [add_zero] using add_le_add (le_refl r) (least s))
    · exact x.meet h k
    · exact x.move k (S.symm h) (by rw [add_comm])
    · exact S.join h k
  closed := by
    rintro (_|p) (_|q) r H
    · trivial
    · exact x.closed H
    · exact x.closed H
    · exact S.closed H

/-- The remark after Theorem 1. Every reading obeying the four rules comes from an
extension by one marked point, with no density requirement. -/
theorem realized : ∃ (D : Type u) (T : Space D L) (old : E → D) (mark : D),
    (∀ p r q, T.sweep (old p) r (old q) ↔ S.sweep p r q) ∧
    (∀ p r, T.sweep mark r (old p) ↔ x.atBall p r) ∧
    ∀ z, z = mark ∨ ∃ p, z = old p := by
  by_cases h : ∃ p, x.atBall p 0
  · obtain ⟨p,hp⟩ := h
    refine ⟨E,S,id,p,fun _ _ _ => Iff.rfl,fun q r => ⟨fun h => x.move hp h (by simp),
      fun h => by simpa using x.meet hp h⟩,fun z => Or.inr ⟨z,rfl⟩⟩
  · refine ⟨Option E,x.adjoin (not_exists.mp h),some,none,fun _ _ _ => Iff.rfl,
      fun _ _ => Iff.rfl,?_⟩
    rintro (_|z)
    · exact Or.inl rfl
    · exact Or.inr ⟨z,rfl⟩

end Reading
end MetricBalls.Rulers
