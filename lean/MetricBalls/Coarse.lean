import MetricBalls.Rulers

/-!
# Forced and possible balls

The first part uses only the sweep laws needed for finite observations.
In particular it imposes neither Closed nor Room on a graduated scale.
The second part derives Generation by closing the forced family in the radius.
-/
namespace MetricBalls.Rulers.Coarse

variable {E L : Type*} [AddCommMonoid L] [LinearOrder L]

/-- The fragment of the sweep axioms used by coarse generation. -/
structure Sweeps (E L : Type*) [AddCommMonoid L] [LinearOrder L] where
  sweep : E → L → E → Prop
  refl (p : E) (r : L) : sweep p r p
  mono {p q r s} : sweep p r q → r ≤ s → sweep p s q
  symm {p q r} : sweep p r q → sweep q r p
  join {p q z r s} : sweep p r q → sweep q s z → sweep p (r + s) z

variable (S : Sweeps E L) (F X : E → L → Prop)

def Meeting : Prop := ∀ {p r q s}, F p r → F q s → S.sweep p (r + s) q

/-- The data already contain a ball at the prescribed scale in the coarse theorem. -/
structure Fits : Prop where
  contains : ∀ p r, F p r → X p r
  meet : Meeting S X
  move : ∀ {p r q t u}, X p r → S.sweep p t q → r + t ≤ u → X q u

def Forced (p : E) (r : L) : Prop :=
  ∃ a v t, F a v ∧ S.sweep a t p ∧ v + t ≤ r

def Possible (p : E) (r : L) : Prop :=
  ∀ q s, F q s → S.sweep p (r + s) q

variable {S F X} {p q : E} {r s h : L}

theorem self_forced (S : Sweeps E L) (hp : F p r) : Forced S F p r :=
  ⟨p,r,0,hp,S.refl p 0,by simp⟩

theorem Fits.forced (x : Fits S F X) (hp : Forced S F p r) : X p r := by
  obtain ⟨a,v,t,ha,ha',le⟩ := hp
  exact x.move (x.contains _ _ ha) ha' le

theorem Fits.possible (x : Fits S F X) (hp : X p r) : Possible S F p r :=
  fun _ _ hq => x.meet hp (x.contains _ _ hq)

variable [IsOrderedCancelAddMonoid L]

theorem Possible.move (hp : Possible S F p r) {t u : L}
    (hpq : S.sweep p t q) (le : r + t ≤ u) : Possible S F q u := by
  intro z v hz
  apply S.mono (S.join (S.symm hpq) (hp z v hz))
  rw [← add_assoc, add_comm t r]
  exact add_le_add le le_rfl

theorem Possible.meets_forced (hp : Possible S F p r) (hq : Forced S F q s) :
    S.sweep p (r + s) q := by
  obtain ⟨a,v,t,ha,ha',le⟩ := hq
  apply S.mono (S.join (hp a v ha) ha')
  rw [add_assoc]
  exact add_le_add le_rfl le

theorem forced_fits (m : Meeting S F) : Fits S F (Forced S F) where
  contains _ _ := self_forced S
  meet := by
    intro p r q s hp hq
    obtain ⟨a,v,t,ha,ha',le⟩ := hp
    have pa : Possible S F a v := fun _ _ hb => m ha hb
    exact (pa.move ha' le).meets_forced hq
  move := by
    rintro p r q t u ⟨a,v,w,ha,ha',le⟩ hq hu
    refine ⟨a,v,w+t,ha,S.join ha' hq,?_⟩
    rw [← add_assoc]
    exact (add_le_add le le_rfl).trans hu

theorem forced_iff (m : Meeting S F) :
    Forced S F p r ↔ ∀ Y, Fits S F Y → Y p r :=
  ⟨fun hp _ y => y.forced hp, fun all => all _ (forced_fits m)⟩

theorem possible_iff (m : Meeting S F) :
    Possible S F p r ↔ ∃ Y, Fits S F Y ∧ Y p r := by
  refine ⟨fun hp => ?_, fun ⟨_,y,hy⟩ => y.possible hy⟩
  let G := fun a v => F a v ∨ (a = p ∧ v = r)
  have mg : Meeting S G := by
    rintro a v b w (ha | ⟨rfl,rfl⟩) (hb | ⟨rfl,rfl⟩)
    · exact m ha hb
    · rw [add_comm]; exact S.symm (hp _ _ ha)
    · exact hp _ _ hb
    · exact S.refl _ _
  have y := forced_fits mg
  exact ⟨_, ⟨fun a v ha => y.contains a v (Or.inl ha), y.meet, y.move⟩,
    y.contains p r (Or.inr ⟨rfl,rfl⟩)⟩

omit [IsOrderedCancelAddMonoid L] in
theorem Possible.enlarge (hp : Possible S F p r) (loc : ∃ c, F c h) :
    Forced S F p (r + h + h) := by
  obtain ⟨c,hc⟩ := loc
  exact ⟨c,h,r+h,hc,S.symm (hp c h hc),by rw [add_comm h]⟩

/-- Intersection, union, and the two-graduation bound, pointwise. -/
theorem coarse_generation (m : Meeting S F) (loc : ∃ c, F c h) (p : E) (r : L) :
    (Forced S F p r ↔ ∀ Y, Fits S F Y → Y p r) ∧
    (Possible S F p r ↔ ∃ Y, Fits S F Y ∧ Y p r) ∧
    (Possible S F p r → Forced S F p (r + h + h)) :=
  ⟨forced_iff m, possible_iff m, fun hp => hp.enlarge loc⟩

theorem unique_iff (m : Meeting S F) :
    (∃! Y, Fits S F Y) ↔ Forced S F = Possible S F := by
  constructor
  · rintro ⟨Y,hy,uniq⟩
    funext a v
    apply propext
    refine ⟨fun h => hy.possible (hy.forced h), fun h => (forced_iff m).mpr ?_⟩
    obtain ⟨Z,hz,hz'⟩ := (possible_iff m).mp h
    intro W hw
    rw [(uniq W hw).trans (uniq Z hz).symm]
    exact hz'
  · intro eq
    refine ⟨_,forced_fits m,fun Y y => ?_⟩
    funext a v
    exact propext ⟨fun h => eq.symm ▸ y.possible h, y.forced⟩

/-- One reading at a, with b exactly one graduation away. -/
theorem sharp (a b : E) (hab : S.sweep a h b) (exactLength : ∀ t, S.sweep a t b → h ≤ t) :
    let G := fun c u => c = a ∧ u = h
    Possible S G b 0 ∧ ∀ u, Forced S G b u ↔ h + h ≤ u := by
  intro G
  constructor
  · rintro _ _ ⟨rfl,rfl⟩
    simpa using S.symm hab
  · intro u
    constructor
    · rintro ⟨_,_,t,⟨rfl,rfl⟩,ht,le⟩
      exact (add_le_add le_rfl (exactLength t ht)).trans le
    · exact fun le => ⟨a,h,h,⟨rfl,rfl⟩,hab,le⟩

/-- F includes the enlarged Yes balls and N lists the ruled-out balls. -/
theorem record_iff (N : E → L → Prop) :
    (∃ Y, Fits S F Y ∧ ∀ a v, N a v → ¬ Y a v) ↔
      Meeting S F ∧ ∀ a v, N a v → ¬ Forced S F a v := by
  constructor
  · rintro ⟨Y,y,no⟩
    constructor
    · intro a v b w ha hb
      exact y.meet (y.contains a v ha) (y.contains b w hb)
    · exact fun a v hn ha => no a v hn (y.forced ha)
  · rintro ⟨m,no⟩
    exact ⟨_,forced_fits m,no⟩

omit [IsOrderedCancelAddMonoid L] [LinearOrder L] in
/-- A common binary answer to each question forces agreement to one tolerance.
No exact distance or least accepted radius is needed. -/
theorem common_answers {Y : E → L → Prop}
    (answers : ∀ a v, (X a (v+h) ∧ Y a (v+h)) ∨ (¬ X a v ∧ ¬ Y a v)) :
    ∀ a v, (X a v → Y a (v+h)) ∧ (Y a v → X a (v+h)) := by
  intro a v
  rcases answers a v with yes | no
  · exact ⟨fun _ => yes.2, fun _ => yes.1⟩
  · exact ⟨fun hx => (no.1 hx).elim, fun hy => (no.2 hy).elim⟩

section Ideal
variable [Scale L] (T : Space E L)

omit [IsOrderedCancelAddMonoid L] in
/-- Forget the radius closure axiom. -/
def forget : Sweeps E L where
  sweep := T.sweep
  refl _ r := T.mono (T.zero.mpr rfl) (Scale.least r)
  mono := T.mono
  symm := T.symm
  join := T.join

def ClosedForced (F : E → L → Prop) (p : E) (r : L) : Prop :=
  ∀ u, r < u → Forced (forget T) F p u

variable {T}

omit [IsOrderedCancelAddMonoid L] in
theorem forced_mono (hp : Forced (forget T) F p r) (le : r ≤ s) :
    Forced (forget T) F p s := by
  obtain ⟨a,v,t,ha,ha',hv⟩ := hp
  exact ⟨a,v,t,ha,ha',hv.trans le⟩

/-- The only passage from finite precision to exact membership. -/
theorem closed_forced_iff (f : Fine T F) :
    ClosedForced T F p r ↔ Possible (forget T) F p r := by
  constructor
  · intro hp q s hq
    apply T.closed
    intro u hu
    obtain ⟨t,ht,ht'⟩ := Scale.room hu
    have m : Meeting (forget T) F := fun ha hb => f.meet ha hb
    have h := (forced_fits m).possible
      (hp (r+t) (by simpa using add_lt_add_of_le_of_lt (le_refl r) ht)) q s hq
    exact T.mono h (by rw [add_right_comm]; exact ht'.le)
  · intro hp u hu
    obtain ⟨t,ht,ht'⟩ := room₂ hu
    obtain ⟨c,v,hc,hv⟩ := f.tiny t ht
    exact forced_mono (hp.enlarge ⟨c,hc⟩)
      ((add_le_add (add_le_add le_rfl hv.le) hv.le).trans ht'.le)

/-- Reconstruct the point directly from the coarse bounds. -/
def fromPossible (f : Fine T F) : Point T where
  atBall := Possible (forget T) F
  fine := by
    constructor
    · intro t ht
      obtain ⟨a,v,ha,hv⟩ := f.tiny t ht
      exact ⟨a,v,fun _ _ hb => f.meet ha hb,hv⟩
    · intro a v b w ha hb
      apply T.closed
      intro u hu
      obtain ⟨t,ht,ht'⟩ := Scale.room hu
      have h := (closed_forced_iff f).mpr hb (w+t)
        (by simpa using add_lt_add_of_le_of_lt (le_refl w) ht)
      exact T.mono (ha.meets_forced h) (by rw [← add_assoc]; exact ht'.le)
  move := fun ha hq le => ha.move hq le
  closed := by
    intro a v h
    apply (closed_forced_iff f).mp
    intro u hu
    obtain ⟨t,ht,ht'⟩ := Scale.room hu
    exact (closed_forced_iff f).mpr
      (h (v+t) (by simpa using add_lt_add_of_le_of_lt (le_refl v) ht)) u ht'

theorem generation_from_coarse (f : Fine T F) :
    ∃! x : Point T, ∀ a v, F a v → x.atBall a v := by
  refine ⟨fromPossible f, fun _ _ ha _ _ hb => f.meet ha hb, ?_⟩
  intro x sub
  have fits : Fits (forget T) F x.atBall := ⟨sub,fun ha hb => x.fine.meet ha hb,
    fun ha hq le => x.move ha hq le⟩
  apply Point.ext
  intro a v
  exact ⟨fits.possible, fun hp => x.closed fun u hu =>
    fits.forced ((closed_forced_iff f).mpr hp u hu)⟩

/-- Grades need not be nested. Agreement is required between all pairs of grades. -/
theorem graded {I : Type*} (G : I → E → L → Prop)
    (cross : ∀ i j a v b w, G i a v → G j b w → T.sweep a (v+w) b)
    (short : ∀ t : L, 0 < t → ∃ i a v, G i a v ∧ v < t) :
    ∃! x : Point T, ∀ a v, (∃ i, G i a v) → x.atBall a v := by
  apply generation_from_coarse
  constructor
  · intro t ht
    obtain ⟨i,a,v,ha,hv⟩ := short t ht
    exact ⟨a,v,⟨i,ha⟩,hv⟩
  · rintro a v b w ⟨i,ha⟩ ⟨j,hb⟩
    exact cross i j a v b w ha hb

end Ideal
end MetricBalls.Rulers.Coarse
