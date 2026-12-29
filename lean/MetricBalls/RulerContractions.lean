import MetricBalls.RulerMaps
/-! A ruler analogue of the fixed point argument, without real division. -/
namespace MetricBalls.Rulers.Fixed
open Scale
variable {E L : Type*} [AddCommMonoid L] [LinearOrder L] [IsOrderedCancelAddMonoid L]
  [Scale L] {S : Space E L} {f : E → E} {k : L → L}

def iter {X : Type*} (g : X → X) (n : ℕ) (p : X) : X :=
  Nat.rec p (fun _ x => g x) n

structure Contracts (S : Space E L) (f : E → E) (k : L → L) : Prop where
  add (r t) : k (r+t) = k r + k t
  mono : Monotone k
  shrink (r) : 0 < r → k r < r
  maps {p q r} : S.sweep p r q → S.sweep (f p) (k r) (f q)

/-- There is room in r for the displacement and the contracted ruler. -/
def Bound (S : Space E L) (f : E → E) (k : L → L) (p : E) (r : L) :=
  ∃ a, S.sweep p a (f p) ∧ a + k r ≤ r

/-- If an iterate is still at least t, each preceding ruler has room
for an additional copy of a ruler fitting between k t and t. -/
theorem decay_of_rule (add : ∀ r t, k (r+t) = k r + k t) (mono : Monotone k)
    (shrink : ∀ r, 0 < r → k r < r) (u t : L) (ht : 0 < t) : ∃ n, iter k n u < t := by
  obtain ⟨d,hd,gap⟩ := room (shrink t ht)
  have back (v : L) (m : ℕ) (h : t + m • d ≤ k v) : t + (m+1) • d ≤ v := by
    apply le_of_not_gt
    intro bad
    have hm : k ((m+1) • d) ≤ k d + m • d := by
      clear bad h
      induction m with
      | zero => simpa only [zero_nsmul,add_zero,Nat.zero_add,one_nsmul] using le_refl (k d)
      | succ m ih =>
        rw [succ_nsmul d (m+1),add,show k d + (m+1) • d = k d + m • d + d by rw [succ_nsmul,add_assoc]]
        exact add_le_add ih (shrink d hd).le
    have lt : t + m • d < t + m • d := by
      refine lt_of_le_of_lt (h.trans (mono bad.le)) ?_
      rw [add]
      have le := (add_le_add (le_refl (k t)) hm)
      rw [← add_assoc] at le
      apply lt_of_le_of_lt le
      rw [add_comm _ (m • d), add_comm t]
      exact add_lt_add_of_le_of_lt le_rfl
        (lt_of_le_of_lt (add_le_add (le_refl (k t)) (shrink d hd).le) gap)
    exact lt_irrefl _ lt
  obtain ⟨n,hn⟩ := overtake hd u
  refine ⟨n,lt_of_not_ge ?_⟩
  intro bad
  have unwind (i j : ℕ) (h : t + j • d ≤ iter k i u) : t + (j+i) • d ≤ u := by
    induction i generalizing j with
    | zero => exact h
    | succ i ih =>
      rw [show j + (i+1) = (j+1) + i by rw [Nat.add_right_comm j 1 i, Nat.add_assoc]]
      exact ih _ (back _ _ h)
  have le := unwind n 0 (by simpa only [zero_nsmul,add_zero] using bad)
  rw [Nat.zero_add] at le
  exact hn.not_ge (le_trans (by simpa only [zero_add] using add_le_add (least t) (le_refl (n • d))) le)

/-- An arbitrarily reducible excess can be removed from a closed, upward
closed test. The test can concern any ruler, including zero. -/
theorem eliminate_excess (decays : ∀ u t, 0 < t → ∃ n, iter k n u < t)
    (P : L → Prop) (up : ∀ {a b}, P a → a ≤ b → P b)
    (closed : ∀ {a}, (∀ b, a < b → P b) → P a)
    (r : L) (start : ∃ u, P (r+u))
    (improve : ∀ u, P (r+u) → P (r+k u)) : P r := by
  obtain ⟨u,hu⟩ := start
  have est (n : ℕ) : P (r + iter k n u) := by
    induction n with
    | zero => exact hu
    | succ n ih => exact improve _ ih
  apply closed
  intro s hs
  obtain ⟨t,ht,gap⟩ := room hs
  obtain ⟨n,hn⟩ := decays u t ht
  exact up (est n) ((add_le_add le_rfl hn.le).trans gap.le)

variable (c : Contracts S f k)
include c

theorem decay (u t : L) (ht : 0 < t) : ∃ n, iter k n u < t :=
  decay_of_rule c.add c.mono c.shrink u t ht

theorem bound (p : E) : ∃ r, Bound S f k p r := by
  obtain ⟨t,ht⟩ := positive (L := L)
  obtain ⟨d,hd,gap⟩ := room (c.shrink t ht)
  obtain ⟨a,ha⟩ := S.reach p (f p)
  obtain ⟨n,hn⟩ := overtake hd a
  have est : ∀ m : ℕ, m • d + k ((m+1) • t) ≤ (m+1) • t := by
    intro m
    induction m with
    | zero => simpa only [zero_nsmul,zero_add,Nat.zero_add,one_nsmul] using (c.shrink t ht).le
    | succ m ih =>
      rw [succ_nsmul, succ_nsmul t (m+1), c.add]
      rw [show m • d + d + (k ((m+1) • t) + k t) =
        m • d + k ((m+1) • t) + (k t + d) by simp only [add_assoc,add_left_comm,add_comm]]
      exact add_le_add ih gap.le
  exact ⟨_,a,ha,(add_le_add hn.le le_rfl).trans (est n)⟩

omit [IsOrderedCancelAddMonoid L] [Scale L] in
theorem step {p r} (hp : Bound S f k p r) : Bound S f k (f p) (k r) := by
  obtain ⟨a,ha,le⟩ := hp
  exact ⟨_,c.maps ha, (c.add _ _).symm.le.trans (c.mono le)⟩

omit [IsOrderedCancelAddMonoid L] [Scale L] in
theorem steps {p r} (hp : Bound S f k p r) (n : ℕ) :
    Bound S f k (iter f n p) (iter k n r) := by
  induction n with
  | zero => exact hp
  | succ n ih => exact step c ih

theorem fine (ne : Nonempty E) : Fine S (Bound S f k) := by
  constructor
  · intro t ht
    obtain ⟨p⟩ := ne
    obtain ⟨r,hp⟩ := bound c p
    obtain ⟨n,hn⟩ := decay c r t ht
    exact ⟨_,_,steps c hp n,hn⟩
  · rintro p r q s ⟨a,ha,la⟩ ⟨b,hb,lb⟩
    obtain ⟨u,hu⟩ := S.reach p q
    apply eliminate_excess (decay c) (fun v => S.sweep p v q)
      (fun h le => S.mono h le) (fun h => S.closed h) (r+s)
    · exact ⟨u,S.mono hu (by simpa only [zero_add] using add_le_add (least (r+s)) (le_refl u))⟩
    intro v hv
    apply S.mono (S.join (S.join ha (c.maps hv)) (S.symm hb))
    rw [c.add,c.add]
    calc
      _ = a + k r + (b + k s) + k v := by simp only [add_comm,add_left_comm]
      _ ≤ _ := add_le_add (add_le_add la lb) le_rfl

/-- A fixed family carries all of its balls to their contracted images. -/
def Invariant (f : E → E) (k : L → L) (x : Point S) :=
  ∀ p r, x.atBall p r → x.atBall (f p) (k r)

def Images (f : E → E) (k : L → L) (x : Point S) (q : E) (s : L) :=
  ∃ p r, x.atBall p r ∧ f p = q ∧ k r = s

omit [IsOrderedCancelAddMonoid L] [Scale L] in
theorem imageFine (x : Point S) : Fine S (Images f k x) := by
  constructor
  · intro t ht
    obtain ⟨p,hp⟩ := x.layer ht
    exact ⟨_,_,⟨p,t,hp,rfl,rfl⟩,c.shrink t ht⟩
  · rintro _ _ _ _ ⟨p,r,hp,rfl,rfl⟩ ⟨q,s,hq,rfl,rfl⟩
    rw [← c.add]
    exact c.maps (x.fine.meet hp hq)

def lift (c : Contracts S f k) (x : Point S) := (imageFine c x).generate

theorem lift_root (p : E) : lift c (root S p) = root S (f p) := by
  have zero : k 0 = 0 := by
    have e : k 0 + k 0 = k 0 + 0 := (c.add 0 0).symm.trans (by rw [add_zero,add_zero])
    exact add_left_cancel e
  exact (zero_iff _ _).mp ((imageFine c _).contains ⟨p,0,S.zero.mpr rfl,rfl,zero⟩)

omit [IsOrderedCancelAddMonoid L] [Scale L] in
theorem uniform : RulerMaps.Uniform S S f :=
  fun s hs => ⟨s,hs,fun _ _ h => S.mono (c.maps h) (c.shrink s hs).le⟩

/-- Passing to completion preserves the very same ruler bound. -/
theorem lift_maps {x y : Point S} {r : L} (h : trip x r y) :
    trip (lift c x) (k r) (lift c y) := by
  apply (completion S).closed
  intro u hu
  obtain ⟨t,ht,ht'⟩ := room₂ hu
  obtain ⟨v,hv,vv⟩ := small ht
  obtain ⟨p,hp⟩ := x.layer hv
  obtain ⟨q,hq⟩ := y.layer hv
  have l := (sweep_root (lift c x) (k v) (f p)).mpr
    ((imageFine c x).contains ⟨p,v,hp,rfl,rfl⟩)
  have m := (sweep_root (root S (f p)) (k (v+r+v)) (f q)).mpr (c.maps (h p v hp q v hq))
  have b := (sweep_root (lift c y) (k v) (f q)).mpr
    ((imageFine c y).contains ⟨q,v,hq,rfl,rfl⟩)
  apply (completion S).mono ((completion S).join ((completion S).join l m)
    ((completion S).symm b))
  have le : k v + k v ≤ t :=
    (add_le_add (c.shrink v hv).le (c.shrink v hv).le).trans vv.le
  rw [c.add,c.add]
  calc
    _ = k r + (k v + k v) + (k v + k v) := by simp only [add_comm,add_left_comm]
    _ ≤ k r + t + t := add_le_add (add_le_add le_rfl le) le
    _ ≤ u := ht'.le

theorem lift_eq_extend : lift c = RulerMaps.extend f (uniform c) := by
  apply RulerMaps.unique_continuous f _ _ (lift_root c)
  exact fun _ s hs => ⟨s,hs,fun _ h =>
    (completion S).mono (lift_maps c h) (c.shrink s hs).le⟩

theorem fixed_iff (x : Point S) : lift c x = x ↔ Invariant f k x := by
  constructor
  · intro e p r hp
    exact e ▸ (show (lift c x).atBall (f p) (k r) from
      (imageFine c x).contains ⟨p,r,hp,rfl,rfl⟩)
  · intro h
    symm
    apply (imageFine c x).unique
    rintro _ _ ⟨p,r,hp,rfl,rfl⟩
    exact h p r hp

/-- Contract just the successful estimates. Their images are again
successful and form a fine family contained in both proposed points. -/
theorem generated_fixed (ne : Nonempty E) :
    lift c (fine c ne).generate = (fine c ne).generate := by
  let h := fine c ne
  let G := fun q s => ∃ p r, Bound S f k p r ∧ f p = q ∧ k r = s
  have sub : ∀ q s, G q s → Bound S f k q s := by
    rintro _ _ ⟨p,r,b,rfl,rfl⟩
    exact step c b
  have g : Fine S G := by
    constructor
    · intro t ht
      obtain ⟨p,r,b,lt⟩ := h.tiny t ht
      exact ⟨_,_,⟨p,r,b,rfl,rfl⟩,lt_of_le_of_lt (c.mono lt.le) (c.shrink t ht)⟩
    · exact fun hp hq => h.meet (sub _ _ hp) (sub _ _ hq)
  refine (g.unique _ ?_).trans (g.unique _ (fun _ _ b => h.contains (sub _ _ b))).symm
  rintro _ _ ⟨p,r,b,rfl,rfl⟩
  exact (imageFine c h.generate).contains ⟨p,r,h.contains b,rfl,rfl⟩

/-- The excess between fixed points can be removed all the way to zero. -/
theorem fixed_unique {x y : Point S} (hx : lift c x = x) (hy : lift c y = y) : x = y := by
  let T := completion S
  apply T.zero.mp
  apply eliminate_excess (decay c) (fun u => T.sweep x u y)
    (fun h le => T.mono h le) (fun h => T.closed h) 0
  · simpa only [zero_add] using T.reach x y
  intro u hu
  rw [zero_add] at hu ⊢
  have h := lift_maps c (x := x) (y := y) (r := u) hu
  rw [hx,hy] at h
  exact h

theorem fixed (ne : Nonempty E) : ∃! x : Point S, lift c x = x :=
  ⟨_,generated_fixed c ne,fun _ hx => fixed_unique c hx (generated_fixed c ne)⟩

theorem generated_invariant (ne : Nonempty E) : Invariant f k (fine c ne).generate :=
  (fixed_iff c _).mp (generated_fixed c ne)

theorem invariant_unique (ne : Nonempty E) : ∃! x : Point S, Invariant f k x :=
  ⟨_,generated_invariant c ne,fun _ hx =>
    fixed_unique c ((fixed_iff c _).mpr hx) (generated_fixed c ne)⟩

theorem estimate {x : Point S} (hx : lift c x = x) {p r} (b : Bound S f k p r) (n : ℕ) :
    x.atBall (iter f n p) (iter k n r) := by
  rw [fixed_unique c hx (generated_fixed c ⟨p⟩)]
  exact (fine c ⟨p⟩).contains (steps c b n)

theorem fixed_old (ne : Nonempty E) (all : ∀ x : Point S, ∃ p, x = root S p) :
    ∃! p, f p = p := by
  have inj {p q} (e : root S p = root S q) : p = q := by
    apply S.zero.mp
    change (root S p).atBall q 0
    rw [e]
    exact S.zero.mpr rfl
  obtain ⟨x,hx,un⟩ := fixed c ne
  obtain ⟨p,rfl⟩ := all x
  refine ⟨p,inj ((lift_root c p).symm.trans hx),?_⟩
  intro q hq
  exact inj (un _ ((lift_root c q).trans (congrArg (root S) hq)))

end MetricBalls.Rulers.Fixed
