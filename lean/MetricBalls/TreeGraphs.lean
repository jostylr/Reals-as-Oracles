import MetricBalls.Branches
/-! Extract a branch as a functional relation, without choosing any nodes. -/
namespace MetricBalls.Rulers.Tree
open Scale
variable {E L : Type*} [AddCommMonoid L] [LinearOrder L] [IsOrderedCancelAddMonoid L]
  [Scale L] {S : Space E L} (T : Tree S)

structure IsGraph (G : ℕ → E → Prop) : Prop where
  total (n : ℕ) : ∃! p, G n p
  level {n p} : G n p → T.height p = n
  coherent {m n p q} : m ≤ n → G n p → G m q → T.cut m p = q

def Tracks (G : ℕ → E → Prop) (x : Point S) := ∀ n p, G n p → x.atBall p (T.r n)

omit [IsOrderedCancelAddMonoid L] in
theorem readGraph (x : Point S) (h : ∀ p, x ≠ root S p) :
    ∃! G, T.IsGraph G ∧ T.Tracks G x := by
  let G := fun n p => ∀ q, x.atBall q (T.r (n+1)) → T.cut n q = p
  have total (n : ℕ) : ∃! p, G n p := by
    obtain ⟨c,hc⟩ := x.layer (T.pos (n+1))
    exact ⟨T.cut n c,fun q hq => (T.cylinder n q c).mp
      (S.mono (x.fine.meet hq hc) (T.twice n)),fun _ k => (k c hc).symm⟩
  have level : ∀ {n p}, G n p → T.height p = n := by
    intro n p hp
    obtain ⟨q,hq⟩ := x.layer (T.pos (n+1))
    have deep : n ≤ T.height q := by
      apply Nat.le_of_not_gt
      intro short
      apply h q
      apply (zero_iff x q).mp
      apply x.closed
      intro u hu
      obtain ⟨c,hc⟩ := x.layer (lt_min hu (T.pos (n+1)))
      have eq := T.singleton short (S.mono
        (x.fine.meet hq (x.mono hc (min_le_right _ _))) (T.twice n))
      rw [eq]
      exact x.mono hc (min_le_left _ _)
    rw [← hp q hq,T.level,min_eq_left deep]
  have graph : T.IsGraph G := by
    refine ⟨total,level,?_⟩
    intro m n p q le hp hq
    obtain ⟨c,hc⟩ := x.layer (lt_min (T.pos (m+1)) (T.pos (n+1)))
    rw [← hp c (x.mono hc (min_le_right _ _)),T.cut_cut _ le]
    exact hq c (x.mono hc (min_le_left _ _))
  refine ⟨G,⟨graph,?_⟩,?_⟩
  · intro n p hp
    apply x.closed
    intro u hu
    obtain ⟨s,hs,hs'⟩ := room hu
    obtain ⟨q,hq⟩ := x.layer (lt_min hs (T.pos (n+1)))
    have H : S.sweep q (T.r n) p := by
      rw [T.cylinder,T.fixed (level hp).le]
      exact hp q (x.mono hq (min_le_right _ _))
    exact x.move (x.mono hq (min_le_left _ _)) H (by rw [add_comm];exact hs'.le)
  · rintro B ⟨g,k⟩
    have sub : ∀ n p, B n p → G n p := by
      intro n p hp
      obtain ⟨q,hq,_⟩ := g.total (n+1)
      obtain ⟨a,ha,_⟩ := total n
      rw [← g.coherent (Nat.le_succ n) hq hp,ha q (k _ _ hq)]
      exact ha
    funext n p
    apply propext
    refine ⟨sub n p,fun hp => ?_⟩
    obtain ⟨b,hb,_⟩ := g.total n
    rw [(total n).unique hp (sub _ _ hb)]
    exact hb

theorem graphGenerates {G : ℕ → E → Prop} (g : T.IsGraph G) :
    ∃! x, T.Tracks G x := by
  let A := fun p r => ∃ n, G n p ∧ r = T.r n
  have step {m n : ℕ} {p q} (le : m ≤ n) (hp : G m p) (hq : G n q) :
      S.sweep p (T.r m) q :=
    (T.cylinder _ _ _).mpr ((T.fixed (g.level hp).le).trans (g.coherent le hq hp).symm)
  have ha : Fine S A := by
    constructor
    · intro t ht
      obtain ⟨n,hn⟩ := T.tiny t ht
      obtain ⟨p,hp,_⟩ := g.total n
      exact ⟨_,_,⟨n,hp,rfl⟩,hn⟩
    · rintro p _ q _ ⟨m,hp,rfl⟩ ⟨n,hq,rfl⟩
      rcases le_total m n with le|le
      · exact S.mono (step le hp hq)
          (by simpa only [add_zero] using add_le_add (le_refl (T.r m)) (least (T.r n)))
      · exact S.mono (S.symm (step le hq hp))
          (by simpa only [zero_add] using add_le_add (least (T.r m)) (le_refl (T.r n)))
  refine ⟨ha.generate,fun n _ hp => ha.contains ⟨n,hp,rfl⟩,?_⟩
  intro y hy
  apply ha.unique
  rintro p _ ⟨n,hp,rfl⟩
  exact hy n p hp

omit [IsOrderedCancelAddMonoid L] [Scale L] in
theorem graphNew {G : ℕ → E → Prop} (g : T.IsGraph G) {x} (hx : T.Tracks G x) (p : E) :
    x ≠ root S p := by
  rintro rfl
  obtain ⟨q,hq,_⟩ := g.total (T.height p + 1)
  have eq := T.singleton (Nat.lt_succ_self (T.height p)) (hx _ q hq)
  exact (Nat.ne_of_lt (Nat.lt_succ_self _)) ((congrArg T.height eq).trans (g.level hq))

end MetricBalls.Rulers.Tree
