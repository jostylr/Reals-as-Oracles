import DedekindRelations.Completion

/-!
# The Intermediate Value example (Section 3 of the paper)

For a strictly monotonic `f : Q → P` and `u : P` with `f(a) ∣ u ∣ f(b)`, the paper defines a
relation locating where `f` passes `u`, and shows it is a `Q`-betweenness relation.
-/

namespace DedekindRelations

open Classical

set_option linter.unusedSectionVars false

variable {Q : Type*} [LinearBetweenness Q] [DenseBetweenness Q]
  {P : Type*} [LinearBetweenness P]

theorem exists_three : ∃ x y z : Q, x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  obtain ⟨a, b, hab⟩ := LinearBetweenness.exists_pair (Q := Q)
  obtain ⟨c, hc⟩ := exists_sbet hab
  exact ⟨a, c, b, hc.ne12, hc.ne13, hc.ne23⟩

/-- A strictly monotonic function is strictly increasing for suitable orientations. -/
theorem BetStrictMono.exists_strictMono {f : Q → P} (hf : BetStrictMono f) [LinearOrder Q]
    [Oriented Q] : ∃ _ : LinearOrder P, Oriented P ∧ StrictMono f := by
  have hinj := hf.injective exists_three
  obtain ⟨a0, b0, hab⟩ : ∃ a0 b0 : Q, a0 < b0 := by
    obtain ⟨a, b, hab⟩ := LinearBetweenness.exists_pair (Q := Q)
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨a, b, h⟩
    · exact ⟨b, a, h⟩
  obtain ⟨_, _, h0⟩ := exists_oriented_of_ne (fun h => hab.ne (hinj h))
  refine ⟨_, ‹_›, ?_⟩
  have T : ∀ p q r : Q, p < q → q < r →
      (f p < f q ∧ f q < f r) ∨ (f r < f q ∧ f q < f p) := fun p q r h1 h2 =>
    sbet_iff_lt.1 (hf p q r (sbet_iff_lt.2 (Or.inl ⟨h1, h2⟩)))
  have C : ∀ x y lo hi : Q, x < y → lo ≤ x → y ≤ hi → (f x < f y ↔ f lo < f hi) := by
    intro x y lo hi hxy h1 h2
    rcases eq_or_lt_of_le h1 with rfl | h1 <;> rcases eq_or_lt_of_le h2 with rfl | h2
    · rfl
    · have := T lo y hi hxy h2; grind
    · have := T lo x y h1 hxy; grind
    · have := T lo x y h1 hxy; have := T lo y hi (h1.trans hxy) h2; grind
  intro x y hxy
  exact (C x y (min x a0) (max y b0) hxy (min_le_left _ _) (le_max_left _ _)).2
    ((C a0 b0 (min x a0) (max y b0) hab (min_le_right _ _) (le_max_right _ _)).1 h0)

theorem exactlyOne_sides₁ {A D L U : Prop} (hA : A) (hD : D) (h : L ∨ U) :
    ExactlyOne ((A ∧ U) ∧ ¬ (L ∧ D)) ((L ∧ D) ∧ ¬ (A ∧ U)) (L ∧ U) := by
  unfold ExactlyOne; tauto

theorem exactlyOne_sides₂ {A D L U : Prop} (hA : A) (hD : D) (h : L ∨ U) :
    ExactlyOne ((L ∧ D) ∧ ¬ (A ∧ U)) ((A ∧ U) ∧ ¬ (L ∧ D)) (L ∧ U) := by
  unfold ExactlyOne; tauto

/-- `c` is an edge point: no `f(m)` other than `f(c)` lies between `f(c)` and `u`. -/
def IsEdge (f : Q → P) (u : P) (c : Q) : Prop := ¬ ∃ m, f c ≠ f m ∧ Bet (f c) (f m) u

/-- The relation of the example. -/
def ivtRel (f : Q → P) (u : P) (c d : Q) : Prop :=
  IsEdge f u c ∨ IsEdge f u d ∨ Bet (f c) u (f d)

/-- The relation of the Intermediate Value example is a `Q`-betweenness relation, and its
roots are the edge points. -/
theorem ivtRel_isBetRel {f : Q → P} (hf : BetStrictMono f) {u : P} {a b : Q}
    (hab : Bet (f a) u (f b)) :
    IsBetRel (ivtRel f u) ∧ ∀ c, ivtRel f u c c ↔ IsEdge f u c := by
  obtain ⟨_, _⟩ := exists_oriented Q
  obtain ⟨_, _, hmono⟩ := hf.exists_strictMono
  have hlt : ∀ {x y : Q}, f x < f y ↔ x < y := hmono.lt_iff_lt
  have hle : ∀ {x y : Q}, f x ≤ f y ↔ x ≤ y := hmono.le_iff_le
  have hedge : ∀ c, IsEdge f u c ↔
      ¬ ∃ m, (f c < f m ∧ f m ≤ u) ∨ (u ≤ f m ∧ f m < f c) := by
    intro c
    unfold IsEdge
    simp only [bet_iff_le]
    constructor
    · rintro h ⟨m, hm⟩
      exact h ⟨m, by grind⟩
    · rintro h ⟨m, hm⟩
      exact h ⟨m, by grind⟩
  -- the two closed sides
  set Lw : Q → Prop := fun c => f c ≤ u ∨ IsEdge f u c with hLw
  set Up : Q → Prop := fun c => u ≤ f c ∨ IsEdge f u c with hUp
  have hLdown : ∀ c c', c' ≤ c → Lw c → Lw c' := by
    intro c c' hcc h
    rcases eq_or_lt_of_le hcc with rfl | hcc
    · exact h
    rcases h with h | h
    · exact Or.inl (le_trans (hle.2 hcc.le) h)
    · left
      by_contra hn
      exact (hedge c).1 h ⟨c', Or.inr ⟨(not_le.1 hn).le, hlt.2 hcc⟩⟩
  have hUup : ∀ c c', c ≤ c' → Up c → Up c' := by
    intro c c' hcc h
    rcases eq_or_lt_of_le hcc with rfl | hcc
    · exact h
    rcases h with h | h
    · exact Or.inl (le_trans h (hle.2 hcc.le))
    · left
      by_contra hn
      exact (hedge c).1 h ⟨c', Or.inl ⟨hlt.2 hcc, (not_le.1 hn).le⟩⟩
  have htot : ∀ m, Lw m ∨ Up m := fun m => by
    rcases le_total (f m) u with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)
  have hboth : ∀ m, Lw m ∧ Up m ↔ IsEdge f u m := by
    intro m
    constructor
    · rintro ⟨h1 | h1, h2 | h2⟩
      · rw [hedge]; rintro ⟨m', hm'⟩; grind
      · exact h2
      · exact h1
      · exact h1
    · exact fun h => ⟨Or.inr h, Or.inr h⟩
  have hchar : ∀ c d, c ≤ d → (ivtRel f u c d ↔ Lw c ∧ Up d) := by
    intro c d hcd
    constructor
    · rintro (h | h | h)
      · exact ⟨Or.inr h, hUup c d hcd (Or.inr h)⟩
      · exact ⟨hLdown d c hcd (Or.inr h), Or.inr h⟩
      · rw [bet_iff_le] at h
        have := hle.2 hcd
        rcases h with h | h
        · exact ⟨Or.inl h.1, Or.inl h.2⟩
        · exact ⟨Or.inl (by order), Or.inl (by order)⟩
    · rintro ⟨h1 | h1, h2 | h2⟩
      · exact Or.inr (Or.inr (bet_iff_le.2 (Or.inl ⟨h1, h2⟩)))
      · exact Or.inr (Or.inl h2)
      · exact Or.inl h1
      · exact Or.inl h1
  have hsymm : ∀ c d, ivtRel f u c d ↔ ivtRel f u d c := by
    intro c d
    unfold ivtRel
    constructor <;> rintro (h | h | h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h.symm)
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h.symm)
  have hroot : ∀ c, ivtRel f u c c ↔ IsEdge f u c := fun c => by
    rw [hchar c c le_rfl, hboth]
  have hsym : Rel.Symm (ivtRel f u) := fun c d h => (hsymm c d).1 h
  have hex : Rel.Existence (ivtRel f u) := ⟨a, b, Or.inr (Or.inr hab)⟩
  have hsep : Rel.Separation (ivtRel f u) := by
    intro c d m hcd hs
    rw [sbet_iff_lt] at hs
    have h1 := htot m
    rcases hs with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · rw [hchar c d (by order)] at hcd
      rw [hchar c m h2.le, hchar m d h3.le, hchar m m le_rfl]
      exact exactlyOne_sides₁ hcd.1 hcd.2 h1
    · rw [hsymm c d, hchar d c (by order)] at hcd
      rw [hsymm c m, hsymm m d, hchar m c h3.le, hchar d m h2.le, hchar m m le_rfl]
      exact exactlyOne_sides₂ hcd.1 hcd.2 h1
  have hcons : Rel.Consistency (ivtRel f u) := by
    intro c d c' d' hch hcd
    rw [betChain_four] at hch
    simp only [bet_iff_le] at hch
    have key : ∀ c d c' d', c ≤ d → c' ≤ c → d ≤ d' → ivtRel f u c d → ivtRel f u c' d' := by
      intro c d c' d' h1 h2 h3 h
      rw [hchar c d h1] at h
      rw [hchar c' d' (by order)]
      exact ⟨hLdown c c' h2 h.1, hUup d d' h3 h.2⟩
    rcases le_total c d with h | h
    · rcases le_total c' d' with h' | h'
      · exact key c d c' d' h (by grind) (by grind) hcd
      · exact (hsymm _ _).1 (key c d d' c' h (by grind) (by grind) hcd)
    · rcases le_total c' d' with h' | h'
      · exact key d c c' d' h (by grind) (by grind) ((hsymm _ _).1 hcd)
      · exact (hsymm _ _).1 (key d c d' c' h (by grind) (by grind) ((hsymm _ _).1 hcd))
  have hsing : Rel.Singular (ivtRel f u) := by
    intro c d hc hd
    rw [hroot] at hc hd
    by_contra hne
    have key : ∀ c d, c < d → IsEdge f u c → IsEdge f u d → False := by
      intro c d hcd hc hd
      obtain ⟨m, hm⟩ := exists_sbet hcd.ne
      rw [sbet_iff_lt] at hm
      have hm' : c < m ∧ m < d := by grind
      have h1 := hlt.2 hm'.1
      have h2 := hlt.2 hm'.2
      have h3 := (hedge c).1 hc
      have h4 := (hedge d).1 hd
      rcases le_total (f m) u with h | h
      · exact h3 ⟨m, Or.inl ⟨h1, h⟩⟩
      · exact h4 ⟨m, Or.inr ⟨h, h2⟩⟩
    rcases lt_or_gt_of_ne hne with h | h
    · exact key c d h hc hd
    · exact key d c h hd hc
  have hcl : Rel.Closed (ivtRel f u) := by
    intro c hc
    rw [hroot] at hc
    obtain ⟨lo, hlo⟩ : ∃ lo, Lw lo := by
      rw [bet_iff_le] at hab
      rcases hab with h | h
      · exact ⟨a, Or.inl h.1⟩
      · exact ⟨b, Or.inl h.1⟩
    obtain ⟨hi, hhi⟩ : ∃ hi, Up hi := by
      rw [bet_iff_le] at hab
      rcases hab with h | h
      · exact ⟨b, Or.inl h.2⟩
      · exact ⟨a, Or.inl h.2⟩
    have hc' : ∃ m, (f c < f m ∧ f m ≤ u) ∨ (u ≤ f m ∧ f m < f c) := by
      by_contra hn; exact hc ((hedge c).2 hn)
    obtain ⟨m, hm | hm⟩ := hc'
    · have hcm := hlt.1 hm.1
      refine ⟨m, max m hi, (hchar _ _ (le_max_left _ _)).2
        ⟨Or.inl hm.2, hUup hi _ (le_max_right _ _) hhi⟩, ?_⟩
      rw [mem_interval, bet_iff_le]
      have := le_max_left m hi
      grind
    · have hmc := hlt.1 hm.2
      refine ⟨min m lo, m, (hchar _ _ (min_le_left _ _)).2
        ⟨hLdown lo _ (min_le_right _ _) hlo, Or.inl hm.1⟩, ?_⟩
      rw [mem_interval, bet_iff_le]
      have := min_le_left m lo
      grind
  exact ⟨⟨hsym, hex, hsep, hcons, hsing, Rel.inward_of_closed hsym hsep hcons hsing hcl⟩, hroot⟩

end DedekindRelations
