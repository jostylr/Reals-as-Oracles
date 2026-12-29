import MetricBalls.Rulers

/-! # New points of a prefix tree (Proposition 11.2)

A node cut at depth n is unchanged if it is shorter. The sweep at scale n
is equality after that cut. No enumeration or finiteness of a level is assumed.
-/
namespace MetricBalls.Rulers
open Scale
variable {E L : Type*} [AddCommMonoid L] [LinearOrder L] [IsOrderedCancelAddMonoid L]
  [Scale L] {S : Space E L}

structure Tree (S : Space E L) where
  height : E → ℕ
  cut : ℕ → E → E
  cut_cut {m n : ℕ} (p : E) : m ≤ n → cut m (cut n p) = cut m p
  level (n p) : height (cut n p) = min n (height p)
  fixed {n p} : height p ≤ n → cut n p = p
  r : ℕ → L
  pos (n) : 0 < r n
  twice (n) : r (n+1) + r (n+1) ≤ r n
  tiny (t : L) : 0 < t → ∃ n, r n < t
  cylinder (n p q) : S.sweep p (r n) q ↔ cut n p = cut n q

namespace Tree
variable (T : Tree S)

structure Branch where
  node : ℕ → E
  level (n) : T.height (node n) = n
  coherent {m n} : m ≤ n → T.cut m (node n) = node m

def follows (b : T.Branch) (x : Point S) := ∀ n, x.atBall (b.node n) (T.r n)

omit [IsOrderedCancelAddMonoid L] [Scale L] in
theorem singleton {n p q} (hp : T.height p < n) (h : S.sweep p (T.r n) q) : p = q := by
  have eq := (T.cylinder n p q).mp h
  have hq : T.height q ≤ n := by
    have e := congrArg T.height eq
    rw [T.level, T.level, min_eq_right hp.le] at e
    by_contra! bad
    rw [min_eq_left bad.le] at e
    exact hp.ne e
  rwa [T.fixed hp.le,T.fixed hq] at eq

theorem generated (b : T.Branch) : ∃! x, T.follows b x := by
  let A := fun p r => ∃ n, p = b.node n ∧ r = T.r n
  have step (m n : ℕ) (le : m ≤ n) : S.sweep (b.node m) (T.r m) (b.node n) :=
    (T.cylinder _ _ _).mpr ((T.fixed (b.level m).le).trans (b.coherent le).symm)
  have ha : Fine S A := by
    constructor
    · intro t ht
      obtain ⟨n,hn⟩ := T.tiny t ht
      exact ⟨_,_,⟨n,rfl,rfl⟩,hn⟩
    · rintro _ _ _ _ ⟨m,rfl,rfl⟩ ⟨n,rfl,rfl⟩
      rcases le_total m n with le|le
      · exact S.mono (step m n le) (by simpa only [add_zero] using add_le_add (le_refl (T.r m)) (least (T.r n)))
      · exact S.mono (S.symm (step n m le)) (by simpa only [zero_add] using add_le_add (least (T.r m)) (le_refl (T.r n)))
  refine ⟨ha.generate,fun n => ha.contains ⟨n,rfl,rfl⟩,?_⟩
  intro y hy
  apply ha.unique
  rintro _ _ ⟨n,rfl,rfl⟩
  exact hy n

omit [IsOrderedCancelAddMonoid L] [Scale L] in
theorem new_point {b : T.Branch} {x : Point S} (h : T.follows b x) (p : E) :
    x ≠ root S p := by
  rintro rfl
  let n := T.height p + 1
  have he := T.singleton (show T.height p < n from Nat.lt_succ_self _) (h n)
  have e := (congrArg T.height he).trans (b.level n)
  exact (Nat.ne_of_lt (Nat.lt_succ_self _)) e

omit [IsOrderedCancelAddMonoid L] in
theorem decode (x : Point S) (h : ∀ p, x ≠ root S p) : ∃! b, T.follows b x := by
  have deep (n : ℕ) (p : E) (hp : x.atBall p (T.r (n+1))) : n ≤ T.height p := by
    by_contra! short
    apply h p
    apply (zero_iff x p).mp
    apply x.closed
    intro u hu
    obtain ⟨q,hq⟩ := x.layer (lt_min hu (T.pos (n+1)))
    have eq := T.singleton short (S.mono
      (x.fine.meet hp (x.mono hq (min_le_right _ _))) (T.twice n))
    rw [eq]
    exact x.mono hq (min_le_left _ _)
  have seg (n : ℕ) : ∃! p, ∀ q, x.atBall q (T.r (n+1)) → T.cut n q = p := by
    obtain ⟨c,hc⟩ := x.layer (T.pos (n+1))
    exact ⟨T.cut n c,fun q hq => (T.cylinder n q c).mp
      (S.mono (x.fine.meet hq hc) (T.twice n)),fun _ k => (k c hc).symm⟩
  let a := fun n => (seg n).exists.choose
  have read (n) (q) (hq : x.atBall q (T.r (n+1))) : T.cut n q = a n :=
    (seg n).exists.choose_spec q hq
  have lev (n) : T.height (a n) = n := by
    obtain ⟨q,hq⟩ := x.layer (T.pos (n+1))
    rw [← read n q hq,T.level,min_eq_left (deep n q hq)]
  have compat {m n : ℕ} (le : m ≤ n) : T.cut m (a n) = a m := by
    obtain ⟨q,hq⟩ := x.layer (lt_min (T.pos (m+1)) (T.pos (n+1)))
    rw [← read n q (x.mono hq (min_le_right _ _)),T.cut_cut _ le]
    exact read m q (x.mono hq (min_le_left _ _))
  refine ⟨⟨a,lev,@compat⟩,?_,?_⟩
  · intro n
    change x.atBall (a n) (T.r n)
    apply x.closed
    intro u hu
    obtain ⟨s,hs,hs'⟩ := room hu
    obtain ⟨q,hq⟩ := x.layer (lt_min hs (T.pos (n+1)))
    have H : S.sweep q (T.r n) (a n) := by
      rw [T.cylinder, T.fixed (lev n).le]
      exact read n q (x.mono hq (min_le_right _ _))
    apply x.move (x.mono hq (min_le_left _ _)) H
    rw [add_comm]
    exact hs'.le
  · intro b hb
    have eq : b.node = a := by
      funext n
      exact (b.coherent (Nat.le_succ n)).symm.trans (read n _ (hb (n+1)))
    cases b with
    | mk f l c =>
      change f = a at eq
      subst f
      rfl

theorem complete_iff_no_branch :
    (∀ x : Point S, ∃ p, x = root S p) ↔ IsEmpty T.Branch := by
  constructor
  · intro all
    constructor
    intro b
    obtain ⟨x,hx,_⟩ := T.generated b
    obtain ⟨p,hp⟩ := all x
    exact T.new_point hx p hp
  · intro none x
    by_contra! h
    obtain ⟨b,_,_⟩ := T.decode x h
    exact none.false b

end Tree
end MetricBalls.Rulers
