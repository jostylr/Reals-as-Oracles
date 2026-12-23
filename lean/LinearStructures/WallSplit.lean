import LinearStructures.WallMetric
import LinearStructures.Systems

/-!
# When a gap splits (Section 8.5: Lemma 8.1, Proposition 8.8, Theorem 6)

A line is given by a linear order `I` and a map `φ : I → S`.  What is used of the walls is that
every strict side, and its complement, meets the line in an order-convex set.  Lemma 8.1 gives
this for walls that are convex in a line system.
-/

namespace LinearStructures.Walls

open Set Topology Filter

variable {S : Type*} {𝒮 : Space S}

/-! ### Convex walls (Lemma 8.1) -/

/-- A set is convex when it contains every closed line with both ends in it.  The closed lines
are given with their order: the intervals `[a, b]` of the lines `l`. -/
def ConvexIn (Λ : Set (Set S)) (A : Set S) : Prop :=
  ∀ l ∈ Λ, ∀ a ∈ l, ∀ b ∈ l, a ∈ A → b ∈ A → between Λ l a b ⊆ A

/-- The five parts of a wall are convex. -/
structure ConvexWall (Λ : Set (Set S)) (c : Cut S) : Prop where
  left : ConvexIn Λ c.oppᶜ
  right : ConvexIn Λ c.sideᶜ
  middle : ConvexIn Λ (c.side ∩ c.opp)
  side : ConvexIn Λ c.side
  opp : ConvexIn Λ c.opp

/-- Lemma 8.1, first statement: each part of a wall meets a line in a convex set. -/
theorem ConvexWall.line_convex [LinearOrder S] {Λ : Set (Set S)}
    {A : Set S} (hA : ConvexIn Λ A) {l : Set S} (hl : l ∈ Λ) (h : OrdLine Λ l) {a b q : S}
    (ha : a ∈ l) (hb : b ∈ l) (hq : q ∈ l) (h1 : a ≤ q) (h2 : q ≤ b) (haA : a ∈ A) (hbA : b ∈ A) :
    q ∈ A := by
  rcases (h1.trans h2).eq_or_lt with e | hlt
  · subst e; rwa [← le_antisymm h1 h2]
  · refine hA l hl a ha b hb haA hbA ?_
    rw [h.between_eq ha hb hlt]
    exact ⟨⟨h1, h2⟩, hq⟩

/-- Lemma 8.1, second statement: a middle point of a line is between a point of one side and a
point of the other. -/
theorem ConvexWall.middle_between [LinearOrder S] {Λ : Set (Set S)} {c : Cut S}
    (hc : ConvexWall Λ c) {l : Set S} (hl : l ∈ Λ) (h : OrdLine Λ l) {a m b : S}
    (ha : a ∈ l) (hm : m ∈ l) (hb : b ∈ l) (haA : a ∉ c.opp) (hmM : m ∈ c.side ∩ c.opp)
    (hbB : b ∉ c.side) : (a ≤ m ∧ m ≤ b) ∨ (b ≤ m ∧ m ≤ a) := by
  have hbo := (c.cover b).resolve_left hbB
  have has := (c.cover a).resolve_right haA
  have h1 : ∀ {p q r}, p ∈ l → q ∈ l → r ∈ l → p ≤ q → q ≤ r → p ∈ c.opp → r ∈ c.opp → q ∈ c.opp :=
    fun hp hq hr => line_convex hc.opp hl h hp hr hq
  have h2 : ∀ {p q r}, p ∈ l → q ∈ l → r ∈ l → p ≤ q → q ≤ r → p ∈ c.side → r ∈ c.side →
      q ∈ c.side := fun hp hq hr => line_convex hc.side hl h hp hr hq
  rcases le_total a m with h3 | h3 <;> rcases le_total m b with h4 | h4
  · exact Or.inl ⟨h3, h4⟩
  · rcases le_total a b with h5 | h5
    · exact (hbB (h2 ha hb hm h5 h4 has hmM.1)).elim
    · exact (haA (h1 hb ha hm h5 h3 hbo hmM.2)).elim
  · rcases le_total a b with h5 | h5
    · exact (haA (h1 hm ha hb h3 h5 hmM.2 hbo)).elim
    · exact (hbB (h2 hm hb ha h4 h5 hmM.1 has)).elim
  · exact Or.inr ⟨h4, h3⟩

/-- For convex walls, betweenness on a line implies the relation `Btw` used for the metric of
Theorem 10. -/
theorem btw_of_line [LinearOrder S] {Λ : Set (Set S)} (hW : ∀ c ∈ 𝒮.W, ConvexWall Λ c)
    {l : Set S} (hl : l ∈ Λ) (h : OrdLine Λ l) {p q r : S} (hp : p ∈ l) (hq : q ∈ l) (hr : r ∈ l)
    (h1 : p ≤ q) (h2 : q ≤ r) : Btw 𝒮 p q r := fun C hC =>
  ⟨fun hp' hr' => ConvexWall.line_convex (hW C hC).opp hl h hp hr hq h1 h2 hp' hr',
    fun hp' hr' => ConvexWall.line_convex (hW C hC).left hl h hp hr hq h1 h2 hp' hr'⟩

/-! ### Limits of filters decided by the walls -/

/-- Eventually on one side of every wall. -/
def Decided (𝒮 : Space S) (l : Filter S) : Prop :=
  ∀ C ∈ 𝒮.W, (∀ᶠ p in l, p ∉ C.opp) ∨ ∀ᶠ p in l, p ∈ C.opp

namespace Good

variable (h𝒮 : Good 𝒮)
include h𝒮

theorem tendsto_old_iff {l : Filter S} {x : Fam 𝒮} : Tendsto h𝒮.old l (𝓝 x) ↔
    ∀ C ∈ 𝒮.W, x ∈ U 𝒮 C → ∀ᶠ p in l, p ∉ C.opp := by
  constructor
  · intro h C hC hx
    filter_upwards [h ((isOpen_U hC).mem_nhds hx)] with p hp using (h𝒮.old_mem_U hC).1 hp
  · intro h O hO
    obtain ⟨O', h1, h2, h3⟩ := mem_nhds_iff.1 hO
    obtain ⟨L, h4, h5⟩ := exists_basic h2 h3
    have hW : ∀ C ∈ L, C ∈ 𝒮.W := fun C hC => by obtain ⟨D, h, _⟩ := h4 C hC; exact h.outer_mem
    have : ∀ M : List (Cut S), (∀ C ∈ M, C ∈ L) → ∀ᶠ p in l, ∀ C ∈ M, h𝒮.old p ∈ U 𝒮 C := by
      intro M
      induction M with
      | nil => simp
      | cons a M ih =>
        intro hM
        filter_upwards [ih fun C hC => hM C (by simp [hC]),
          h a (hW a (hM a (by simp))) (h4 a (hM a (by simp)))] with p h6 h7 C hC
        rcases List.mem_cons.1 hC with rfl | hC
        · exact (h𝒮.old_mem_U (hW _ (hM _ (by simp)))).2 h7
        · exact h6 C hC
    exact mem_map.2 (mem_of_superset (this L fun _ h => h) fun p hp => h1 (h5 _ hp))

/-- Proposition 8.8, first statement, for a filter of old points in a box decided by the walls. -/
theorem exists_limit_of_decided {l : Filter S} [l.NeBot] (hd : Decided 𝒮 l) {K : Set S}
    (hK : K ∈ 𝒮.Box) (hl : ∀ᶠ p in l, p ∈ K) : ∃! x, Tendsto h𝒮.old l (𝓝 x) := by
  have := h𝒮.t2
  have hev : ∀ᶠ p in l, h𝒮.old p ∈ hat 𝒮 K := hl.mono fun p hp => (h𝒮.old_mem_hat hK).2 hp
  obtain ⟨x, _, hx⟩ := (h𝒮.isCompact_hat K).exists_mapClusterPt (tendsto_principal.2 hev)
  refine ⟨x, h𝒮.tendsto_old_iff.2 fun C hC hxC => (hd C hC).resolve_right fun h => ?_,
    fun y hy => ?_⟩
  · obtain ⟨p, hp, hp'⟩ := ((hx.frequently ((isOpen_U hC).mem_nhds hxC)).and_eventually h).exists
    exact (h𝒮.old_mem_U hC).1 hp hp'
  · by_contra hne
    obtain ⟨s, t, hs, ht, h1, h2, h3⟩ := t2_separation hne
    obtain ⟨p, hp, hp'⟩ := ((hx.frequently (ht.mem_nhds h2)).and_eventually
      (hy (hs.mem_nhds h1))).exists
    exact disjoint_left.1 h3 hp' hp

theorem limit_mem_V {l : Filter S} [l.NeBot] {x : Fam 𝒮} (hx : Tendsto h𝒮.old l (𝓝 x))
    {D : Cut S} (hD : D ∈ 𝒮.W) (h : ∀ᶠ p in l, p ∈ D.side) : x ∈ V 𝒮 D :=
  (h𝒮.isClosed_V hD).mem_of_tendsto hx (h.mono fun _ hp => (h𝒮.old_mem_V hD).2 hp)

/-- Proposition 8.8, second statement: two limits differ exactly when a guard separates the
approaches. -/
theorem limits_ne_iff {l l' : Filter S} [l.NeBot] [l'.NeBot] {x y : Fam 𝒮}
    (hx : Tendsto h𝒮.old l (𝓝 x)) (hy : Tendsto h𝒮.old l' (𝓝 y)) :
    x ≠ y ↔ ∃ D C, Prec 𝒮.W D C ∧ (∀ᶠ p in l, p ∈ D.side) ∧ ∀ᶠ p in l', p ∈ C.opp := by
  constructor
  · intro hne
    obtain ⟨D, C, h, A, hA, B, hB, h1, h2⟩ := h𝒮.sep_nhds hne
    exact ⟨D, C, h, (hx.eventually_mem hA).mono fun p hp => (h𝒮.old_mem_V h.inner_mem).1 (h1 hp),
      (hy.eventually_mem hB).mono fun p hp => (h𝒮.old_mem_V (𝒮.flip _ h.outer_mem)).1 (h2 hp)⟩
  · rintro ⟨D, C, h, h1, h2⟩ rfl
    exact disjoint_left.1 (V_disjoint h) (h𝒮.limit_mem_V hx h.inner_mem h1)
      (h𝒮.limit_mem_V hy (𝒮.flip _ h.outer_mem) h2)

end Good

/-! ### The two approaches to a cut of a line -/

section Line

variable {I : Type*} [LinearOrder I]

/-- The tails toward the upper end of a lower set `A`. -/
def low (A : LowerSet I) : Filter I := map Subtype.val (atTop : Filter A)

/-- The tails toward the lower end of the complement of `A`. -/
def upp (A : LowerSet I) : Filter I := map Subtype.val (atBot : Filter ((A : Set I)ᶜ : Set I))

theorem ev_low {A : LowerSet I} (hA : (A : Set I).Nonempty) {P : I → Prop} :
    (∀ᶠ x in low A, P x) ↔ ∃ a ∈ A, ∀ x ∈ A, a ≤ x → P x := by
  have : Nonempty A := hA.to_subtype
  rw [low, eventually_map, eventually_atTop]
  constructor
  · rintro ⟨⟨a, ha⟩, h⟩; exact ⟨a, ha, fun x hx hax => h ⟨x, hx⟩ hax⟩
  · rintro ⟨a, ha, h⟩; exact ⟨⟨a, ha⟩, fun x hx => h x x.2 hx⟩

theorem ev_upp {A : LowerSet I} (hA : ((A : Set I)ᶜ).Nonempty) {P : I → Prop} :
    (∀ᶠ x in upp A, P x) ↔ ∃ a, a ∉ A ∧ ∀ x, x ∉ A → x ≤ a → P x := by
  have : Nonempty ((A : Set I)ᶜ : Set I) := hA.to_subtype
  rw [upp, eventually_map, eventually_atBot]
  constructor
  · rintro ⟨⟨a, ha⟩, h⟩; exact ⟨a, ha, fun x hx hax => h ⟨x, hx⟩ hax⟩
  · rintro ⟨a, ha, h⟩; exact ⟨⟨a, ha⟩, fun x hx => h x x.2 hx⟩

theorem low_neBot {A : LowerSet I} (hA : (A : Set I).Nonempty) : (low A).NeBot := by
  have : Nonempty A := hA.to_subtype
  unfold low; infer_instance

theorem upp_neBot {A : LowerSet I} (hA : ((A : Set I)ᶜ).Nonempty) : (upp A).NeBot := by
  have : Nonempty ((A : Set I)ᶜ : Set I) := hA.to_subtype
  unfold upp; infer_instance

/-- A convex set with convex complement contains a tail or misses one. -/
theorem low_decided {A : LowerSet I} (hA : (A : Set I).Nonempty) {P : Set I}
    (hP : P.OrdConnected) : (∀ᶠ x in low A, x ∈ P) ∨ ∀ᶠ x in low A, x ∉ P := by
  rw [ev_low hA, ev_low hA]
  by_contra h
  push Not at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb, _, hbP⟩ := h2 a ha
  obtain ⟨c, hc, hbc, hcP⟩ := h1 b hb
  obtain ⟨e, _, hce, heP⟩ := h2 c hc
  exact hcP (hP.out hbP heP ⟨hbc, hce⟩)

theorem upp_decided {A : LowerSet I} (hA : ((A : Set I)ᶜ).Nonempty) {P : Set I}
    (hP : P.OrdConnected) : (∀ᶠ x in upp A, x ∈ P) ∨ ∀ᶠ x in upp A, x ∉ P := by
  rw [ev_upp hA, ev_upp hA]
  by_contra h
  push Not at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb, _, hbP⟩ := h2 a ha
  obtain ⟨c, hc, hbc, hcP⟩ := h1 b hb
  obtain ⟨e, _, hce, heP⟩ := h2 c hc
  exact hcP (hP.out heP hbP ⟨hce, hbc⟩)

/-- A line whose closed segments are in boxes and whose points are cut convexly by the walls. -/
structure SegIn (𝒮 : Space S) (φ : I → S) : Prop where
  inj : Function.Injective φ
  box : ∀ a b, ∃ K ∈ 𝒮.Box, ∀ i, a ≤ i → i ≤ b → φ i ∈ K
  conv : ∀ C ∈ 𝒮.W, (φ ⁻¹' C.oppᶜ).OrdConnected
  conv' : ∀ C ∈ 𝒮.W, (φ ⁻¹' C.opp).OrdConnected

variable {φ : I → S}

theorem SegIn.low_decided (hφ : SegIn 𝒮 φ) {A : LowerSet I} (hA : (A : Set I).Nonempty) :
    Decided 𝒮 (map φ (low A)) := fun C hC => by
  rw [eventually_map, eventually_map]
  exact (Walls.low_decided hA (hφ.conv C hC)).imp_right fun h => h.mono fun x hx => not_not.1 hx

theorem SegIn.upp_decided (hφ : SegIn 𝒮 φ) {A : LowerSet I} (hA : ((A : Set I)ᶜ).Nonempty) :
    Decided 𝒮 (map φ (upp A)) := fun C hC => by
  rw [eventually_map, eventually_map]
  exact (Walls.upp_decided hA (hφ.conv C hC)).imp_right fun h => h.mono fun x hx => not_not.1 hx

theorem lowerSet_exists {A B : LowerSet I} (h : A < B) : ∃ q ∈ B, q ∉ A := by
  by_contra hc
  push Not at hc
  exact h.not_ge fun q hq => hc q hq

/-- A gap of the line: a cut into two nonempty parts without a greatest and a least element. -/
structure IsGap (A : LowerSet I) : Prop where
  lower : (A : Set I).Nonempty
  upper : ((A : Set I)ᶜ).Nonempty
  no_max : ∀ a ∈ A, ∃ b ∈ A, a < b
  no_min : ∀ a, a ∉ A → ∃ b, b ∉ A ∧ b < a

/-- Proposition 8.8 for a gap of a line with closed segments in boxes: each side has a unique limit. -/
theorem SegIn.exists_limits (h𝒮 : Good 𝒮) (hφ : SegIn 𝒮 φ) {A : LowerSet I} (hA : IsGap A) :
    (∃! x, Tendsto (fun i => h𝒮.old (φ i)) (low A) (𝓝 x)) ∧
      ∃! x, Tendsto (fun i => h𝒮.old (φ i)) (upp A) (𝓝 x) := by
  obtain ⟨a, ha⟩ := hA.lower
  obtain ⟨b, hb⟩ := hA.upper
  obtain ⟨K, hK, h⟩ := hφ.box a b
  have hle : ∀ {x y : I}, x ∈ A → y ∉ A → x ≤ y := fun hx hy =>
    le_of_not_ge fun h => hy (A.lower h hx)
  have := low_neBot hA.lower
  have := upp_neBot hA.upper
  exact ⟨h𝒮.exists_limit_of_decided (hφ.low_decided hA.lower) hK (eventually_map.2
      ((ev_low ⟨a, ha⟩).2 ⟨a, ha, fun x hx h1 => h x h1 (hle hx hb)⟩)),
    h𝒮.exists_limit_of_decided (hφ.upp_decided hA.upper) hK (eventually_map.2
      ((ev_upp ⟨b, hb⟩).2 ⟨b, hb, fun x hx h1 => h x (hle ha hx) h1⟩))⟩

/-- A gap splits when a guard puts a tail on one side in `D` and a tail on the other in the side
opposite to `C`. -/
def Splits (𝒮 : Space S) (φ : I → S) (A : LowerSet I) : Prop :=
  ∃ D C, Prec 𝒮.W D C ∧ (∀ᶠ i in low A, φ i ∈ D.side) ∧ ∀ᶠ i in upp A, φ i ∈ C.opp

/-- The points of the completed line: the old points (as principal lower sets), the gaps, and a
second copy above each gap that splits. -/
def IsPt (𝒮 : Space S) (φ : I → S) (p : LowerSet I ×ₗ Bool) : Prop :=
  ((ofLex p).2 = false ∧ ((∃ i, (ofLex p).1 = LowerSet.Iic i) ∨ IsGap (ofLex p).1)) ∨
    ((ofLex p).2 = true ∧ IsGap (ofLex p).1 ∧ Splits 𝒮 φ (ofLex p).1)

/-- The ordinary order completion of the line with each split gap doubled. -/
def Doubled (𝒮 : Space S) (φ : I → S) : Type _ := {p : LowerSet I ×ₗ Bool // IsPt 𝒮 φ p}

noncomputable instance : LinearOrder (Doubled 𝒮 φ) :=
  inferInstanceAs (LinearOrder {p : LowerSet I ×ₗ Bool // IsPt 𝒮 φ p})

noncomputable instance : TopologicalSpace (Doubled 𝒮 φ) := Preorder.topology _

instance : OrderTopology (Doubled 𝒮 φ) := ⟨rfl⟩

/-- An old point in the doubled completion. -/
def Doubled.old (𝒮 : Space S) (φ : I → S) (i : I) : Doubled 𝒮 φ :=
  ⟨toLex (LowerSet.Iic i, false), Or.inl ⟨rfl, Or.inl ⟨i, rfl⟩⟩⟩

/-- The lower approach to a gap. -/
def Doubled.below {A : LowerSet I} (hA : IsGap A) : Doubled 𝒮 φ :=
  ⟨toLex (A, false), Or.inl ⟨rfl, Or.inr hA⟩⟩

/-- The upper approach to a gap that splits. -/
def Doubled.above {A : LowerSet I} (hA : IsGap A) (hs : Splits 𝒮 φ A) : Doubled 𝒮 φ :=
  ⟨toLex (A, true), Or.inr ⟨rfl, hA, hs⟩⟩

/-- The approach belonging to a pair. -/
def appr (A : LowerSet I) (b : Bool) : Filter I := if b then upp A else low A

/-- The approach of a point of the doubled completion. -/
def Doubled.fil (j : Doubled 𝒮 φ) : Filter I := appr (ofLex j.1).1 (ofLex j.1).2

/-- The lower set of a point of the doubled completion. -/
def Doubled.lw (j : Doubled 𝒮 φ) : LowerSet I := (ofLex j.1).1

theorem Doubled.lw_nonempty (j : Doubled 𝒮 φ) : (j.lw : Set I).Nonempty := by
  rcases j.2 with ⟨_, ⟨i, h⟩ | h⟩ | ⟨_, h, _⟩
  · exact ⟨i, by rw [Doubled.lw, h]; exact le_refl i⟩
  · exact h.lower
  · exact h.lower

theorem Doubled.upp_nonempty (j : Doubled 𝒮 φ) (h : (ofLex j.1).2 = true) :
    ((j.lw : Set I)ᶜ).Nonempty := by
  rcases j.2 with ⟨h', _⟩ | ⟨_, h, _⟩
  · rw [h] at h'; cases h'
  · exact h.upper

theorem Doubled.fil_neBot (j : Doubled 𝒮 φ) : j.fil.NeBot := by
  unfold Doubled.fil appr
  split_ifs with h
  · exact upp_neBot (j.upp_nonempty h)
  · exact low_neBot j.lw_nonempty

theorem Doubled.fil_old (i : I) : (Doubled.old 𝒮 φ i).fil = pure i := by
  change low (LowerSet.Iic i) = _
  refine le_antisymm ?_ ?_
  · rw [le_pure_iff]
    exact (ev_low ⟨i, le_refl i⟩).2 ⟨i, le_refl i, fun x hx h => le_antisymm hx h⟩
  · intro P hP
    obtain ⟨a, ha, h⟩ := (ev_low (P := (· ∈ P)) ⟨i, le_refl i⟩).1 hP
    exact h i (le_refl i) ha

theorem Doubled.ge (j : Doubled 𝒮 φ) {q : I} (hq : q ∈ j.lw) : ∀ᶠ x in j.fil, q ≤ x := by
  unfold Doubled.fil appr
  split_ifs with h
  · obtain ⟨a, ha⟩ := j.upp_nonempty h
    exact (ev_upp ⟨a, ha⟩).2 ⟨a, ha, fun x hx _ => le_of_not_ge fun h' => hx (j.lw.lower h' hq)⟩
  · exact (ev_low j.lw_nonempty).2 ⟨q, hq, fun x _ h => h⟩

theorem Doubled.le (j : Doubled 𝒮 φ) {q : I} (hq : q ∉ j.lw) : ∀ᶠ x in j.fil, x ≤ q := by
  unfold Doubled.fil appr
  split_ifs with h
  · exact (ev_upp (j.upp_nonempty h)).2 ⟨q, hq, fun x _ h => h⟩
  · obtain ⟨a, ha⟩ := j.lw_nonempty
    exact (ev_low ⟨a, ha⟩).2 ⟨a, ha, fun x hx _ => le_of_not_ge fun h' => hq (j.lw.lower h' hx)⟩

theorem Doubled.lt_iff {j k : Doubled 𝒮 φ} : j < k ↔ j.lw < k.lw ∨
    (j.lw = k.lw ∧ (ofLex j.1).2 = false ∧ (ofLex k.1).2 = true) := by
  change j.1 < k.1 ↔ _
  rw [Prod.Lex.lt_iff]
  refine or_congr_right (and_congr_right fun _ => ?_)
  generalize (ofLex j.1).2 = a
  generalize (ofLex k.1).2 = b
  cases a <;> cases b <;> simp

/-- Smaller points have smaller approaches. -/
theorem Doubled.fil_le {j k : Doubled 𝒮 φ} (h : j < k) :
    ∀ᶠ x in j.fil, ∀ᶠ y in k.fil, x ≤ y := by
  rcases Doubled.lt_iff.1 h with h | ⟨h, h1, h2⟩
  · obtain ⟨q, hq, hq'⟩ := lowerSet_exists h
    exact (j.le hq').mono fun x hx => (k.ge hq).mono fun y hy => hx.trans hy
  · have h3 : ∀ᶠ x in j.fil, x ∈ j.lw := by
      rw [Doubled.fil, h1]
      obtain ⟨a, ha⟩ := j.lw_nonempty
      exact (ev_low ⟨a, ha⟩).2 ⟨a, ha, fun x hx _ => hx⟩
    exact h3.mono fun x hx => k.ge (h ▸ hx)

theorem Doubled.fil_decided (hφ : SegIn 𝒮 φ) (j : Doubled 𝒮 φ) : Decided 𝒮 (map φ j.fil) := by
  unfold Doubled.fil appr
  split_ifs with h
  · exact hφ.upp_decided (j.upp_nonempty h)
  · exact hφ.low_decided j.lw_nonempty

theorem Doubled.exists_segment (j : Doubled 𝒮 φ) : ∃ a b, ∀ᶠ x in j.fil, a ≤ x ∧ x ≤ b := by
  obtain ⟨a, ha⟩ := j.lw_nonempty
  rcases j.2 with ⟨h1, ⟨i, h⟩ | h⟩ | ⟨_, h, _⟩
  · have e : j = Doubled.old 𝒮 φ i := Subtype.ext (congrArg toLex (Prod.ext h h1))
    exact ⟨i, i, by rw [e, Doubled.fil_old]; exact ⟨le_rfl, le_rfl⟩⟩
  · obtain ⟨b, hb⟩ := h.upper; exact ⟨a, b, (j.ge ha).and (j.le hb)⟩
  · obtain ⟨b, hb⟩ := h.upper; exact ⟨a, b, (j.ge ha).and (j.le hb)⟩

theorem Doubled.exists_lim (h𝒮 : Good 𝒮) (hφ : SegIn 𝒮 φ) (j : Doubled 𝒮 φ) :
    ∃! x, Tendsto (fun i => h𝒮.old (φ i)) j.fil (𝓝 x) := by
  obtain ⟨a, b, hab⟩ := j.exists_segment
  obtain ⟨K, hK, h⟩ := hφ.box a b
  have := j.fil_neBot
  exact h𝒮.exists_limit_of_decided (j.fil_decided hφ) hK
    (eventually_map.2 (hab.mono fun x hx => h x hx.1 hx.2))

/-- The family of a point of the doubled completion. -/
noncomputable def Doubled.lim (h𝒮 : Good 𝒮) (hφ : SegIn 𝒮 φ) (j : Doubled 𝒮 φ) : Fam 𝒮 :=
  (j.exists_lim h𝒮 hφ).choose

variable (h𝒮 : Good 𝒮) (hφ : SegIn 𝒮 φ)
include h𝒮 hφ

theorem Doubled.tendsto_lim (j : Doubled 𝒮 φ) :
    Tendsto (fun i => h𝒮.old (φ i)) j.fil (𝓝 (j.lim h𝒮 hφ)) :=
  (j.exists_lim h𝒮 hφ).choose_spec.1

theorem Doubled.lim_unique (j : Doubled 𝒮 φ) {x : Fam 𝒮}
    (h : Tendsto (fun i => h𝒮.old (φ i)) j.fil (𝓝 x)) : j.lim h𝒮 hφ = x :=
  (j.exists_lim h𝒮 hφ).unique (j.tendsto_lim h𝒮 hφ) h

theorem Doubled.lim_old (i : I) : (Doubled.old 𝒮 φ i).lim h𝒮 hφ = h𝒮.old (φ i) :=
  Doubled.lim_unique h𝒮 hφ _ (by rw [Doubled.fil_old]; exact tendsto_pure_nhds _ _)

theorem Doubled.lim_mem_V {j : Doubled 𝒮 φ} {D : Cut S} (hD : D ∈ 𝒮.W)
    (h : ∀ᶠ i in j.fil, φ i ∈ D.side) : j.lim h𝒮 hφ ∈ V 𝒮 D := by
  have := j.fil_neBot
  exact h𝒮.limit_mem_V (l := map φ j.fil) (j.tendsto_lim h𝒮 hφ) hD (eventually_map.2 h)

/-- Distinct points of the doubled completion have distinct families. -/
theorem Doubled.lim_ne [DenselyOrdered I] {j k : Doubled 𝒮 φ} (h : j < k) :
    j.lim h𝒮 hφ ≠ k.lim h𝒮 hφ := by
  have := j.fil_neBot
  have := k.fil_neBot
  refine (h𝒮.limits_ne_iff (l := map φ j.fil) (l' := map φ k.fil)
    (j.tendsto_lim h𝒮 hφ) (k.tendsto_lim h𝒮 hφ)).2 ?_
  simp only [eventually_map]
  rcases Doubled.lt_iff.1 h with h | ⟨h, h1, h2⟩
  · -- two old points strictly between
    obtain ⟨q, hq, hq'⟩ := lowerSet_exists h
    obtain ⟨p, hp, hpq⟩ : ∃ p, p ∉ j.lw ∧ p < q := by
      rcases j.2 with ⟨_, ⟨i, hi⟩ | hA⟩ | ⟨_, hA, _⟩
      · have hi : j.lw = LowerSet.Iic i := hi
        rw [hi] at hq' ⊢
        obtain ⟨p, h1, h2⟩ := exists_between (not_le.1 fun h => hq' h : i < q)
        exact ⟨p, fun h => h1.not_ge h, h2⟩
      · exact hA.no_min q hq'
      · exact hA.no_min q hq'
    obtain ⟨D, C, hDC, h1, h2⟩ := h𝒮.sep (φ p) (φ q) fun e => hpq.ne (hφ.inj e)
    refine ⟨D, C, hDC, (j.le hp).mono fun x hx => ?_, (k.ge hq).mono fun x hx => ?_⟩
    · by_contra hxD
      have hqD : φ q ∉ D.side := fun h => hDC.gap _ h h2
      exact (hφ.conv D.flip (𝒮.flip _ hDC.inner_mem)).out hxD hqD ⟨hx, hpq.le⟩ h1
    · by_contra hxC
      exact (hφ.conv C hDC.outer_mem).out (hDC.gap _ h1) hxC ⟨hpq.le, hx⟩ h2
  · -- the two copies of a gap
    rcases k.2 with ⟨h3, _⟩ | ⟨_, _, hs⟩
    · rw [h2] at h3; cases h3
    · have e1 : j.fil = low k.lw := by rw [← h, Doubled.fil, h1]; rfl
      have e2 : k.fil = upp k.lw := by rw [Doubled.fil, h2]; rfl
      rw [e1, e2]; exact hs

theorem Doubled.lim_injective [DenselyOrdered I] : Function.Injective (Doubled.lim h𝒮 hφ) := by
  intro j k h
  rcases lt_trichotomy j k with h' | h' | h'
  · exact (Doubled.lim_ne h𝒮 hφ h' h).elim
  · exact h'
  · exact (Doubled.lim_ne h𝒮 hφ h' h.symm).elim

/-- Betweenness and the open sides. -/
theorem Doubled.between_V {j m k : Doubled 𝒮 φ} (h1 : j < m) (h2 : m ≤ k) {E : Cut S}
    (hE : E ∈ 𝒮.W) (hj : j.lim h𝒮 hφ ∈ U 𝒮 E) (hk : k.lim h𝒮 hφ ∈ U 𝒮 E) :
    m.lim h𝒮 hφ ∈ V 𝒮 E := by
  have := j.fil_neBot
  have := k.fil_neBot
  rcases h2.eq_or_lt with rfl | h2
  · exact U_subset_V hk
  have hev : ∀ n : Doubled 𝒮 φ, n.lim h𝒮 hφ ∈ U 𝒮 E → ∀ᶠ i in n.fil, φ i ∉ E.opp := fun n hn =>
    ((n.tendsto_lim h𝒮 hφ).eventually_mem ((isOpen_U hE).mem_nhds hn)).mono fun i hi => (h𝒮.old_mem_U hE).1 hi
  obtain ⟨x, hx, hx'⟩ := ((hev j hj).and (Doubled.fil_le h1)).exists
  have h3 : ∃ y, φ y ∉ E.opp ∧ ∀ᶠ z in m.fil, z ≤ y := by
    rcases Doubled.lt_iff.1 h2 with h | ⟨h, h4, h5⟩
    · obtain ⟨q, hq, hq'⟩ := lowerSet_exists h
      obtain ⟨y, hy, hy'⟩ := ((hev k hk).and (k.ge hq)).exists
      exact ⟨y, hy, (m.le hq').mono fun z hz => hz.trans hy'⟩
    · have hk' : ∀ᶠ y in k.fil, y ∉ k.lw := by
        rw [Doubled.fil, h5]
        obtain ⟨a, ha⟩ := k.upp_nonempty h5
        exact (ev_upp ⟨a, ha⟩).2 ⟨a, ha, fun x hx _ => hx⟩
      obtain ⟨y, hy, hy'⟩ := ((hev k hk).and hk').exists
      exact ⟨y, hy, m.le (h ▸ hy')⟩
  obtain ⟨y, hy, hy'⟩ := h3
  refine Doubled.lim_mem_V h𝒮 hφ hE ?_
  filter_upwards [hx', hy'] with z h4 h5
  exact (E.cover _).resolve_right ((hφ.conv E hE).out hx hy ⟨h4, h5⟩)

/-- The points of the doubled completion are the points of the closures of the closed segments of
the line. -/
theorem Doubled.lim_range_segments [DenselyOrdered I] [TopologicalSpace I]
    [OrderTopology I] (hopen : ∀ C ∈ 𝒮.W, IsOpen (φ ⁻¹' C.oppᶜ)) :
    range (Doubled.lim h𝒮 hφ) = ⋃ a, ⋃ b, closure ((fun i => h𝒮.old (φ i)) '' Icc a b) := by
  have := h𝒮.t2
  apply Subset.antisymm
  · rintro _ ⟨j, rfl⟩
    have := j.fil_neBot
    obtain ⟨a, b, hab⟩ := j.exists_segment
    exact mem_iUnion₂.2 ⟨a, b, mem_closure_of_tendsto (j.tendsto_lim h𝒮 hφ)
      (hab.mono fun i hi => ⟨i, hi, rfl⟩)⟩
  · intro y hy
    obtain ⟨s, t, hy⟩ := mem_iUnion₂.1 hy
    obtain ⟨u, hu, huy⟩ := mem_closure_iff_ultrafilter.1 hy
    have hnb : (comap (fun i => h𝒮.old (φ i)) (u : Filter (Fam 𝒮)) ⊓ 𝓟 (Icc s t)).NeBot := by
      rw [inf_principal_neBot_iff]
      rintro P ⟨Q, hQ, hQP⟩
      obtain ⟨_, h1, p, hp, rfl⟩ := u.nonempty_of_mem (u.inter_mem hQ hu)
      exact ⟨p, hQP h1, hp⟩
    let v : Ultrafilter I :=
      Ultrafilter.of (comap (fun i => h𝒮.old (φ i)) (u : Filter (Fam 𝒮)) ⊓ 𝓟 (Icc s t))
    have hvle : (v : Filter I) ≤ _ := Ultrafilter.of_le _
    have hv : Tendsto (fun i => h𝒮.old (φ i)) v (𝓝 y) :=
      (tendsto_comap.mono_left (hvle.trans inf_le_left)).trans huy
    have hvst : ∀ᶠ k in (v : Filter I), k ∈ Icc s t := hvle.trans inf_le_right (mem_principal_self _)
    -- converging to an old point in the order
    have hold : ∀ m : I, (∀ a < m, ∀ᶠ k in (v : Filter I), a < k) →
        (∀ b > m, ∀ᶠ k in (v : Filter I), k < b) → y = h𝒮.old (φ m) := by
      intro m h1 h2
      have h3 : Tendsto id (v : Filter I) (𝓝 m) := tendsto_order.2 ⟨h1, h2⟩
      refine tendsto_nhds_unique hv
        ((h𝒮.tendsto_old_iff (l := map φ v)).2 fun C hC hm => eventually_map.2 ?_)
      exact h3 ((hopen C hC).mem_nhds ((h𝒮.old_mem_U hC).1 hm))
    let A : LowerSet I := ⟨{i | ∀ᶠ k in (v : Filter I), i ≤ k}, fun a b hab h =>
      h.mono fun k hk => hab.trans hk⟩
    have hA : ∀ {i}, i ∈ A ↔ ∀ᶠ k in (v : Filter I), i ≤ k := Iff.rfl
    have hA' : ∀ {i}, i ∉ A → ∀ᶠ k in (v : Filter I), k < i := fun {i} hi => by
      have := Ultrafilter.eventually_not.2 hi
      exact this.mono fun k hk => not_le.1 hk
    have hbot : s ∈ A := hvst.mono fun _ h => h.1
    by_cases hmax : ∃ m ∈ A, ∀ a ∈ A, a ≤ m
    · obtain ⟨m, hm, h⟩ := hmax
      refine ⟨Doubled.old 𝒮 φ m, ?_⟩
      rw [Doubled.lim_old]
      exact (hold m (fun a ha => (hA.1 hm).mono fun k hk => ha.trans_le hk)
        fun b hb => hA' fun hbA => (h b hbA).not_gt hb).symm
    push Not at hmax
    have hcompl : ((A : Set I)ᶜ).Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty, compl_empty_iff] at h
      obtain ⟨a, haA, ha⟩ := hmax t (h ▸ mem_univ t : t ∈ (A : Set I))
      obtain ⟨k, hk, hk'⟩ := ((hA.1 haA).and hvst).exists
      exact (ha.trans_le hk).not_ge hk'.2
    by_cases hmin : ∃ m, m ∉ A ∧ ∀ a, a ∉ A → m ≤ a
    · obtain ⟨m, hm, h⟩ := hmin
      refine ⟨Doubled.old 𝒮 φ m, ?_⟩
      rw [Doubled.lim_old]
      refine (hold m (fun a ha => ?_) fun b hb => ?_).symm
      · have haA : a ∈ A := by by_contra h'; exact (h a h').not_gt ha
        obtain ⟨b, hb, hab⟩ := hmax a haA
        exact (hA.1 hb).mono fun k hk => hab.trans_le hk
      · exact (hA' hm).mono fun k hk => hk.trans hb
    push Not at hmin
    have hgap : IsGap A := ⟨⟨s, hbot⟩, hcompl, hmax, hmin⟩
    by_cases hvA : ∀ᶠ k in (v : Filter I), k ∈ A
    · refine ⟨Doubled.below hgap, Doubled.lim_unique h𝒮 hφ _ ?_⟩
      -- the ultrafilter refines the lower approach
      have hle : (v : Filter I) ≤ low A := fun P hP => by
        obtain ⟨a, ha, h⟩ := (ev_low (P := (· ∈ P)) hgap.lower).1 hP
        filter_upwards [hvA, hA.1 ha] with k h1 h2 using h k h1 h2
      have h1 := (Doubled.below (𝒮 := 𝒮) (φ := φ) hgap).tendsto_lim h𝒮 hφ
      have h2 : (Doubled.below (𝒮 := 𝒮) (φ := φ) hgap).fil = low A := rfl
      rw [h2] at h1 ⊢
      rwa [tendsto_nhds_unique hv (h1.mono_left hle)]
    · have hvA' : ∀ᶠ k in (v : Filter I), k ∉ A := Ultrafilter.eventually_not.2 hvA
      have hle : (v : Filter I) ≤ upp A := fun P hP => by
        obtain ⟨a, ha, h⟩ := (ev_upp (P := (· ∈ P)) hgap.upper).1 hP
        filter_upwards [hvA', hA' ha] with k h1 h2 using h k h1 h2.le
      have h3 : Tendsto (fun i => h𝒮.old (φ i)) (upp A) (𝓝 y) := by
        obtain ⟨x, hx, _⟩ := (hφ.exists_limits h𝒮 hgap).2
        have hx : Tendsto (fun i => h𝒮.old (φ i)) (upp A) (𝓝 x) := hx
        rwa [tendsto_nhds_unique hv (hx.mono_left hle)]
      by_cases hs : Splits 𝒮 φ A
      · exact ⟨Doubled.above hgap hs, Doubled.lim_unique h𝒮 hφ _ h3⟩
      · refine ⟨Doubled.below hgap, ?_⟩
        by_contra hne
        have := low_neBot hgap.lower
        have := upp_neBot hgap.upper
        have h1 := (Doubled.below (𝒮 := 𝒮) (φ := φ) hgap).tendsto_lim h𝒮 hφ
        have h2 : (Doubled.below (𝒮 := 𝒮) (φ := φ) hgap).fil = low A := rfl
        rw [h2] at h1
        exact hs ((h𝒮.limits_ne_iff (l := map φ (low A)) (l' := map φ (upp A)) h1 h3).1 hne)

/-- Every point of the closure of a closed line is a point of the doubled completion. -/
theorem Doubled.lim_range [DenselyOrdered I] [BoundedOrder I] [TopologicalSpace I]
    [OrderTopology I] (hopen : ∀ C ∈ 𝒮.W, IsOpen (φ ⁻¹' C.oppᶜ)) :
    range (Doubled.lim h𝒮 hφ) = closure (range fun i => h𝒮.old (φ i)) := by
  rw [Doubled.lim_range_segments h𝒮 hφ hopen]
  apply Subset.antisymm
  · exact iUnion₂_subset fun a b => closure_mono (image_subset_range _ _)
  · refine fun y hy => mem_iUnion₂.2 ⟨⊥, ⊤, ?_⟩
    rwa [Icc_bot_top, image_univ]

/-- Theorem 6: the closure of a dense closed line in a box is the ordinary order completion with
every split gap doubled, lower approach first, in its order topology.  The homeomorphism fixes
the old points and sends each other point to the limit of its approach. -/
theorem closure_of_segment [DenselyOrdered I] [BoundedOrder I] [TopologicalSpace I]
    [OrderTopology I] (hopen : ∀ C ∈ 𝒮.W, IsOpen (φ ⁻¹' C.oppᶜ)) :
    ∃ Φ : Doubled 𝒮 φ ≃ₜ closure (range fun i => h𝒮.old (φ i)),
      (∀ i, (Φ (Doubled.old 𝒮 φ i) : Fam 𝒮) = h𝒮.old (φ i)) ∧
      ∀ j : Doubled 𝒮 φ, Tendsto (fun i => h𝒮.old (φ i)) j.fil (𝓝 (Φ j : Fam 𝒮)) := by
  have := h𝒮.t2
  have hr := Doubled.lim_range h𝒮 hφ hopen
  let e : Doubled 𝒮 φ ≃ closure (range fun i => h𝒮.old (φ i)) :=
    Equiv.ofBijective (fun j => ⟨j.lim h𝒮 hφ, hr ▸ mem_range_self j⟩)
      ⟨fun j k h => Doubled.lim_injective h𝒮 hφ (Subtype.ext_iff.1 h), fun y => by
        obtain ⟨j, hj⟩ : y.1 ∈ range (Doubled.lim h𝒮 hφ) := by rw [hr]; exact y.2
        exact ⟨j, Subtype.ext hj⟩⟩
  have hcomp : CompactSpace (closure (range fun i => h𝒮.old (φ i))) := by
    obtain ⟨K, hK, h⟩ := hφ.box ⊥ ⊤
    refine isCompact_iff_compactSpace.1 ((h𝒮.isCompact_hat K).of_isClosed_subset isClosed_closure ?_)
    refine closure_minimal ?_ (h𝒮.isClosed_hat hK)
    rintro _ ⟨i, rfl⟩
    exact (h𝒮.old_mem_hat hK).2 (h i bot_le le_top)
  have hcont : Continuous e.symm := by
    refine continuous_generateFrom_iff.2 ?_
    rintro s ⟨k, rfl | rfl⟩
    · -- the points above `k`
      rw [isOpen_iff_mem_nhds]
      intro y hy
      obtain ⟨j, rfl⟩ := e.surjective y
      have hkj : k < j := by simpa using hy
      obtain ⟨D, C, hDC, h1, h2⟩ := h𝒮.separated (Doubled.lim_ne h𝒮 hφ hkj).symm
      obtain ⟨E, h3, h4⟩ := h𝒮.interp D C hDC
      have hop : IsOpen (Subtype.val ⁻¹' U 𝒮 E : Set (closure (range fun i => h𝒮.old (φ i)))) :=
        (isOpen_U h3.outer_mem).preimage continuous_subtypeVal
      refine mem_of_superset (hop.mem_nhds (show j.lim h𝒮 hφ ∈ U 𝒮 E from ⟨D, h3, h1⟩)) ?_
      intro z hz
      obtain ⟨m, rfl⟩ := e.surjective z
      have hz : m.lim h𝒮 hφ ∈ U 𝒮 E := hz
      change k < e.symm (e m)
      rw [Equiv.symm_apply_apply]
      by_contra hmk
      have hkE : k.lim h𝒮 hφ ∈ V 𝒮 E := by
        rcases (not_lt.1 hmk).eq_or_lt with rfl | hmk
        · exact U_subset_V hz
        · exact Doubled.between_V h𝒮 hφ hmk hkj.le h3.outer_mem hz ⟨D, h3, h1⟩
      exact disjoint_left.1 (V_disjoint h4) hkE h2
    · rw [isOpen_iff_mem_nhds]
      intro y hy
      obtain ⟨j, rfl⟩ := e.surjective y
      have hjk : j < k := by simpa using hy
      obtain ⟨D, C, hDC, h1, h2⟩ := h𝒮.separated (Doubled.lim_ne h𝒮 hφ hjk)
      obtain ⟨E, h3, h4⟩ := h𝒮.interp D C hDC
      have hop : IsOpen (Subtype.val ⁻¹' U 𝒮 E : Set (closure (range fun i => h𝒮.old (φ i)))) :=
        (isOpen_U h3.outer_mem).preimage continuous_subtypeVal
      refine mem_of_superset (hop.mem_nhds (show j.lim h𝒮 hφ ∈ U 𝒮 E from ⟨D, h3, h1⟩)) ?_
      intro z hz
      obtain ⟨m, rfl⟩ := e.surjective z
      have hz : m.lim h𝒮 hφ ∈ U 𝒮 E := hz
      change e.symm (e m) < k
      rw [Equiv.symm_apply_apply]
      by_contra hmk
      have hkE : k.lim h𝒮 hφ ∈ V 𝒮 E :=
        Doubled.between_V h𝒮 hφ hjk (not_lt.1 hmk) h3.outer_mem ⟨D, h3, h1⟩ hz
      exact disjoint_left.1 (V_disjoint h4) hkE h2
  let Φ := hcont.homeoOfEquivCompactToT2 (f := e.symm)
  exact ⟨Φ.symm, fun i => Doubled.lim_old h𝒮 hφ i, fun j => j.tendsto_lim h𝒮 hφ⟩

end Line

end LinearStructures.Walls
