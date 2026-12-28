import MetricBalls.Rulers

/-! # Tail balls and extension by sweeps (sections 8–9)

The constructions use all valid measurements without choosing one per scale.
-/
namespace MetricBalls.Rulers.RulerMaps
open Scale
variable {E D L K : Type*} [AddCommMonoid L] [LinearOrder L] [IsOrderedCancelAddMonoid L]
  [Scale L] {S : Space E L}

/-- Use *all* certified tails, avoiding a sequence of suprema or indices. -/
def Tails (S : Space E L) (a : ℕ → E) (p : E) (r : L) :=
  ∃ n, p = a n ∧ ∀ m, n ≤ m → S.sweep p r (a m)

theorem sequence_limit (a : ℕ → E)
    (hc : ∀ r : L, 0 < r → ∃ n, ∀ i j, n ≤ i → n ≤ j → S.sweep (a i) r (a j)) :
    ∃ x : Point S, ∀ t : L, 0 < t → ∃ n, ∀ i, n ≤ i → x.atBall (a i) t := by
  have h : Fine S (Tails S a) := by
    constructor
    · intro t ht
      obtain ⟨u,hu,gap⟩ := room ht
      obtain ⟨n,hn⟩ := hc u hu
      exact ⟨a n,u,⟨n,rfl,fun j hj => hn n j le_rfl hj⟩,by simpa using gap⟩
    · rintro _ r _ s ⟨i,rfl,hi⟩ ⟨j,rfl,hj⟩
      exact S.join (hi (max i j) (le_max_left _ _)) (S.symm (hj _ (le_max_right _ _)))
  refine ⟨h.generate,?_⟩
  intro t ht
  obtain ⟨n,hn⟩ := hc t ht
  exact ⟨n,fun i hi => h.contains ⟨i,rfl,fun j hj => hn i j hi (hi.trans hj)⟩⟩

theorem cauchy_converges (completeE : ∀ x : Point S, ∃ p, x = root S p)
    (a : ℕ → E)
    (hc : ∀ r : L, 0 < r → ∃ n, ∀ i j, n ≤ i → n ≤ j → S.sweep (a i) r (a j)) :
    ∃ p, ∀ t : L, 0 < t → ∃ n, ∀ i, n ≤ i → S.sweep p t (a i) := by
  obtain ⟨x,h⟩ := sequence_limit a hc
  obtain ⟨p,rfl⟩ := completeE x
  exact ⟨p,h⟩

/-- The reverse sequential argument takes only an approximating sequence for
this particular point. It does not construct a simultaneous choice of centres. -/
theorem rooted_of_approximation (x : Point S) (a : ℕ → E)
    (ha : ∀ t : L, 0 < t → ∃ n, ∀ i, n ≤ i → x.atBall (a i) t)
    (completeE : ∀ b : ℕ → E,
      (∀ r : L, 0 < r → ∃ n, ∀ i j, n ≤ i → n ≤ j → S.sweep (b i) r (b j)) →
      ∃ p, ∀ t : L, 0 < t → ∃ n, ∀ i, n ≤ i → S.sweep p t (b i)) :
    ∃ p, x = root S p := by
  obtain ⟨p,hp⟩ := completeE a (by
    intro r hr
    obtain ⟨u,hu,uu⟩ := small hr
    obtain ⟨n,hn⟩ := ha u hu
    exact ⟨n,fun i j hi hj => S.mono (x.fine.meet (hn i hi) (hn j hj)) uu.le⟩)
  refine ⟨p,(zero_iff x p).mp ?_⟩
  apply (sweep_root x 0 p).mp
  apply (completion S).closed
  intro r hr
  obtain ⟨u,hu,uu⟩ := small hr
  obtain ⟨i,hi⟩ := ha u hu
  obtain ⟨j,hj⟩ := hp u hu
  exact (completion S).mono ((completion S).join
    ((sweep_root x u _).mpr (hi (max i j) (le_max_left _ _)))
    ((sweep_root (root S (a (max i j))) u p).mpr (S.symm (hj _ (le_max_right _ _))))) uu.le

variable [AddCommMonoid K] [LinearOrder K] [IsOrderedCancelAddMonoid K] [Scale K]
  {T : Space D K} (f : E → D)

def Uniform (S : Space E L) (T : Space D K) (f : E → D) :=
  ∀ s : K, 0 < s → ∃ r : L, 0 < r ∧ ∀ p q, S.sweep p r q → T.sweep (f p) s (f q)

def Images (T : Space D K) (x : Point S) (b : D) (s : K) :=
  ∃ p r, f p = b ∧ 0 < r ∧ x.atBall p r ∧
    ∀ q, x.atBall q r → T.sweep (f p) s (f q)

omit [IsOrderedCancelAddMonoid K] in
theorem image_fine (h : Uniform S T f) (x : Point S) : Fine T (Images f T x) := by
  constructor
  · intro t ht
    obtain ⟨s,hs,gap⟩ := room ht
    obtain ⟨r,hr,m⟩ := h s hs
    obtain ⟨u,hu,lt⟩ := small hr
    obtain ⟨p,hp⟩ := x.layer hu
    exact ⟨_,s,⟨p,u,rfl,hu,hp,fun q hq => m p q (S.mono (x.fine.meet hp hq) lt.le)⟩,
      by simpa using gap⟩
  · rintro _ s _ t ⟨p,r,rfl,hr,_,a⟩ ⟨q,u,rfl,hu,_,b⟩
    obtain ⟨c,hc⟩ := x.layer (lt_min hr hu)
    exact T.join (a c (x.mono hc (min_le_left _ _)))
      (T.symm (b c (x.mono hc (min_le_right _ _))))

def extend (h : Uniform S T f) (x : Point S) := (image_fine f h x).generate

theorem extend_root (h : Uniform S T f) (p : E) :
    extend f h (root S p) = root T (f p) := by
  apply (rooted_iff _ _).mpr
  intro q s hq
  apply T.closed
  intro u hu
  obtain ⟨t,ht,gap⟩ := room hu
  obtain ⟨r,hr,a⟩ := h t ht
  have mem : (extend f h (root S p)).atBall (f p) t :=
    (image_fine f h _).contains ⟨p,r,rfl,hr,S.mono (S.zero.mpr rfl) (least r),a p⟩
  exact T.mono ((extend f h _).fine.meet hq mem) gap.le

theorem extend_uniform (h : Uniform S T f) :
    Uniform (completion S) (completion T) (extend f h) := by
  intro s hs
  obtain ⟨t,ht,tt⟩ := small hs
  obtain ⟨v,hv,vv⟩ := small ht
  obtain ⟨r,hr,a⟩ := h v hv
  obtain ⟨u,hu,uu⟩ := small hr
  obtain ⟨w,hw,ww⟩ := small hu
  have wr : w + w ≤ r := ww.le.trans (le_trans
    (by simpa only [add_zero] using add_le_add (le_refl u) (least u)) uu.le)
  have mem : ∀ x : Point S, ∀ p, x.atBall p w → (extend f h x).atBall (f p) v := by
    intro x p hp
    exact (image_fine f h x).contains ⟨p,w,rfl,hw,hp,fun q hq =>
      a p q (S.mono (x.fine.meet hp hq) wr)⟩
  refine ⟨w,hw,?_⟩
  intro x y hxy
  obtain ⟨p,hp⟩ := x.layer hw
  obtain ⟨q,hq⟩ := y.layer hw
  have wu : w ≤ u :=
    le_trans (by simpa only [zero_add] using add_le_add (least w) (le_refl w)) ww.le
  have h' := a p q (S.mono (hxy p w hp q w hq) ((add_le_add ww.le wu).trans uu.le))
  have vt : v ≤ t :=
    le_trans (by simpa only [zero_add] using add_le_add (least v) (le_refl v)) vv.le
  have l := (sweep_root _ _ _).mpr (mem x p hp)
  have k := (sweep_root _ _ _).mpr (mem y q hq)
  have mid := (sweep_root (root T (f p)) v (f q)).mpr h'
  exact (completion T).mono ((completion T).join ((completion T).join l mid)
    ((completion T).symm k)) ((add_le_add vv.le vt).trans tt.le)

/-- Pointwise continuity at positive scales suffices for uniqueness. -/
def ContinuousAtSweeps (g : Point S → Point T) :=
  ∀ x s, 0 < s → ∃ r, 0 < r ∧ ∀ y, trip x r y → trip (g x) s (g y)

theorem unique_continuous (h : Uniform S T f) (g : Point S → Point T)
    (hg : ∀ p, g (root S p) = root T (f p)) (cont : ContinuousAtSweeps g) :
    g = extend f h := by
  funext x
  apply (completion T).zero.mp
  apply (completion T).closed
  intro s hs
  obtain ⟨t,ht,gap⟩ := small hs
  obtain ⟨u,hu,a⟩ := cont x t ht
  obtain ⟨v,hv,b⟩ := extend_uniform f h t ht
  obtain ⟨p,hp⟩ := x.layer (lt_min hu hv)
  have left := a _ ((sweep_root _ _ _).mpr (x.mono hp (min_le_left _ _)))
  have right := b _ _ ((sweep_root _ _ _).mpr (x.mono hp (min_le_right _ _)))
  rw [hg] at left
  rw [extend_root] at right
  exact (completion T).mono ((completion T).join left ((completion T).symm right)) gap.le

end MetricBalls.Rulers.RulerMaps
