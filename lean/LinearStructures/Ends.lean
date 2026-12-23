import LinearStructures.Splicing
import LinearStructures.Common

/-!
# Gaps as joined pairs of ends (Proposition 5.2 of `linear_structures.tex`)

A ray is a line with exactly one endpoint, and an end is a class of rays with a common tail.  The
two sides of a gap are ends, they do not depend on the line and the interval used to describe
them, and a gap of the system is determined by the pair of its sides.
-/

namespace LinearStructures

open Set

variable {S : Type*} {Λ : Set (Set S)} {l : Set S} {x : Set (Set S)} {a b : S}

/-- `κ` is a line whose only endpoint is `p`. -/
def IsRay (Λ : Set (Set S)) (κ : Set S) (p : S) : Prop :=
  κ ∈ Λ ∧ IsEnd Λ κ p ∧ ∀ q, IsEnd Λ κ q → q = p

/-- The tail from `a` of the ray `κ` with endpoint `p`: the points `q` with `a` between `p`
and `q`. -/
def Tail (Λ : Set (Set S)) (κ : Set S) (p a : S) : Set S :=
  {q ∈ κ | a = p ∨ p ≠ q ∧ a ∈ between Λ κ p q}

/-- Two rays with a tail in common. -/
def RayEq (Λ : Set (Set S)) (k k' : Set S × S) : Prop :=
  ∃ a ∈ k.1, ∃ a' ∈ k'.1, Tail Λ k.1 k.2 a = Tail Λ k'.1 k'.2 a'

/-- The end of a ray: the class of rays with a tail in common with it. -/
def endOf (Λ : Set (Set S)) (k : Set S × S) : Set (Set S × S) := {k' | IsRay Λ k'.1 k'.2 ∧ RayEq Λ k k'}

/-- The points of the `x`-interval between `a` and `b` that are between `a` and `x`. -/
def sideRay (Λ : Set (Set S)) (l : Set S) (x : Set (Set S)) (a b : S) : Set S :=
  {q ∈ between Λ l a b | q ≠ b ∧ between Λ l q b ∈ x}

/-- The pair of sides of `x`, computed with the points `a` and `b`. -/
def sides (Λ : Set (Set S)) (l : Set S) (x : Set (Set S)) (a b : S) : Sym2 (Set (Set S × S)) :=
  s(endOf Λ (sideRay Λ l x a b, a), endOf Λ (sideRay Λ l x b a, b))

/-- `x` is a gap of the line `l`, and the points of `l` between `a` and `b` form an
`x`-interval. -/
structure GapAt (Λ : Set (Set S)) (l : Set S) (x : Set (Set S)) (a b : S) : Prop where
  line : l ∈ Λ
  rel : RelP (Ivl Λ l) x
  gap : ∀ p, {p} ∉ x
  left : a ∈ l
  right : b ∈ l
  ne : a ≠ b
  mem : between Λ l a b ∈ x

/-- Two ends are joined if they are the two sides of a gap of some line. -/
def Joined (Λ : Set (Set S)) (s : Sym2 (Set (Set S × S))) : Prop :=
  ∃ l x a b, GapAt Λ l x a b ∧ s = sides Λ l x a b

theorem GapAt.symm (h : GapAt Λ l x a b) : GapAt Λ l x b a :=
  ⟨h.line, h.rel, h.gap, h.right, h.left, h.ne.symm, by rw [between_comm]; exact h.mem⟩

theorem sides_comm : sides Λ l x a b = sides Λ l x b a := Sym2.eq_swap

/-! ### Rays -/

section Ordered

variable [LinearOrder S] {κ : Set S} {p : S}

theorem OrdLine.sub (h : OrdLine Λ l) (hΛ : IsLineSystem Λ) {m : Set S} (hm : m ∈ Λ) (hml : m ⊆ l) :
    OrdLine Λ m := by
  intro n hn hn2
  rw [h n (hn.trans hml) hn2]
  exact ⟨fun h1 a ha b hb c hc => h1 a ha b hb c (hml hc), fun h1 a ha b hb c hc hac hcb =>
    h1 a ha b hb c (h.convex hΛ hm hml a (hn ha) b (hn hb) c hc hac hcb) hac hcb⟩

theorem isRay_of_ord (ho : OrdLine Λ κ) (hκ : κ ∈ Λ) (hp : p ∈ κ) (h1 : ∀ q ∈ κ, p ≤ q)
    (h2 : ∀ q ∈ κ, ∃ r ∈ κ, q < r) : IsRay Λ κ p := by
  refine ⟨hκ, ⟨hp, fun a ha b hb hab h => ?_⟩, fun q hq => ?_⟩
  · rcases lt_or_gt_of_ne hab with hlt | hlt
    · rw [ho.between_eq ha hb hlt] at h; exact Or.inl (le_antisymm (h1 a ha) h.1.1)
    · rw [between_comm, ho.between_eq hb ha hlt] at h
      exact Or.inr (le_antisymm (h1 b hb) h.1.1)
  · by_contra hne
    obtain ⟨r, hr, hqr⟩ := h2 q hq.1
    have hpq := lt_of_le_of_ne (h1 q hq.1) (Ne.symm hne)
    have := hq.2 p hp r hr (hpq.trans hqr).ne (by
      rw [ho.between_eq hp hr (hpq.trans hqr)]; exact ⟨⟨hpq.le, hqr.le⟩, hq.1⟩)
    rcases this with e | e
    · exact hne e
    · exact hqr.ne e

theorem tail_ord (ho : OrdLine Λ κ) (hp : p ∈ κ) (h1 : ∀ q ∈ κ, p ≤ q) (ha : a ∈ κ) :
    Tail Λ κ p a = {q ∈ κ | a ≤ q} := by
  ext q
  refine and_congr_right fun hq => ?_
  constructor
  · rintro (rfl | ⟨h2, h3⟩)
    · exact h1 q hq
    · rw [ho.between_eq hp hq (lt_of_le_of_ne (h1 q hq) h2)] at h3; exact h3.1.2
  · intro h
    by_cases hap : a = p
    · exact Or.inl hap
    · have hlt := (lt_of_le_of_ne (h1 a ha) (Ne.symm hap)).trans_le h
      exact Or.inr ⟨hlt.ne, by rw [ho.between_eq hp hq hlt]; exact ⟨⟨h1 a ha, h⟩, ha⟩⟩

theorem tail_ord' (ho : OrdLine Λ κ) (hp : p ∈ κ) (h1 : ∀ q ∈ κ, q ≤ p) (ha : a ∈ κ) :
    Tail Λ κ p a = {q ∈ κ | q ≤ a} := by
  ext q
  refine and_congr_right fun hq => ?_
  constructor
  · rintro (rfl | ⟨h2, h3⟩)
    · exact h1 q hq
    · rw [between_comm, ho.between_eq hq hp (lt_of_le_of_ne (h1 q hq) h2.symm)] at h3
      exact h3.1.1
  · intro h
    by_cases hap : a = p
    · exact Or.inl hap
    · have hlt := h.trans_lt (lt_of_le_of_ne (h1 a ha) hap)
      exact Or.inr ⟨hlt.ne', by
        rw [between_comm, ho.between_eq hq hp hlt]; exact ⟨⟨h, h1 a ha⟩, ha⟩⟩

end Ordered

theorem IsRay.exists_ord (hΛ : IsLineSystem Λ) {κ : Set S} {p : S} (h : IsRay Λ κ p) :
    ∃ o : LinearOrder S, @OrdLine S o Λ κ ∧ (∀ q ∈ κ, o.le p q) ∧ ∀ q ∈ κ, ∃ r ∈ κ, o.lt q r := by
  obtain ⟨o, ho, h1⟩ := (h.2.1.exists_ord hΛ h.1).2
  refine ⟨o, ho, h1, fun q hq => ?_⟩
  by_contra hc
  push Not at hc
  have hqp : q = p := h.2.2 q ⟨hq, fun a ha b hb hab hqb => by
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · rw [ho.between_eq ha hb hlt] at hqb; exact Or.inr (le_antisymm hqb.1.2 (hc b hb))
    · rw [between_comm, ho.between_eq hb ha hlt] at hqb
      exact Or.inl (le_antisymm hqb.1.2 (hc a ha))⟩
  subst hqp
  obtain ⟨u, hu, v, hv, huv⟩ := hΛ.two _ h.1
  exact huv ((le_antisymm (hc u hu) (h1 u hu)).trans (le_antisymm (h1 v hv) (hc v hv)))

/-- A tail is a ray, and its tails are tails of the ray. -/
theorem IsRay.tail (hΛ : IsLineSystem Λ) {κ : Set S} {p : S} (h : IsRay Λ κ p) (ha : a ∈ κ) :
    IsRay Λ (Tail Λ κ p a) a ∧ ∀ c ∈ Tail Λ κ p a, Tail Λ κ p c = Tail Λ (Tail Λ κ p a) a c := by
  obtain ⟨o, ho, h1, h2⟩ := h.exists_ord hΛ
  have e := tail_ord ho h.2.1.1 h1 ha
  rw [e]
  have hT : {q ∈ κ | a ≤ q} ∈ Λ := by
    obtain ⟨r, hr, har⟩ := h2 a ha
    refine (ho _ (sep_subset _ _) ⟨a, ⟨ha, le_rfl⟩, r, ⟨hr, har.le⟩, har.ne⟩).2 ?_
    exact fun u hu v hv c hc huc _ => ⟨hc, hu.2.trans huc⟩
  have ho' := ho.sub hΛ hT fun q hq => hq.1
  refine ⟨isRay_of_ord ho' hT ⟨ha, le_rfl⟩ (fun q hq => hq.2) fun q hq => ?_, fun c hc => ?_⟩
  · obtain ⟨r, hr, hqr⟩ := h2 q hq.1
    exact ⟨r, ⟨hr, hq.2.trans hqr.le⟩, hqr⟩
  · rw [tail_ord ho h.2.1.1 h1 hc.1, tail_ord ho' ⟨ha, le_rfl⟩ (fun q hq => hq.2) hc]
    ext q
    exact ⟨fun hq => ⟨⟨hq.1, hc.2.trans hq.2⟩, hq.2⟩, fun hq => ⟨hq.1.1, hq.2⟩⟩

/-- Equal tails start at the same point. -/
theorem IsRay.tail_start (hΛ : IsLineSystem Λ) {κ κ' : Set S} {p p' a' : S} (h : IsRay Λ κ p)
    (h' : IsRay Λ κ' p') (ha : a ∈ κ) (ha' : a' ∈ κ') (e : Tail Λ κ p a = Tail Λ κ' p' a') :
    a = a' :=
  (h'.tail hΛ ha').1.2.2 a (e ▸ (h.tail hΛ ha).1.2.1)

theorem RayEq.symm' {k k' : Set S × S} (h : RayEq Λ k k') : RayEq Λ k' k := by
  obtain ⟨a, ha, a', ha', e⟩ := h; exact ⟨a', ha', a, ha, e.symm⟩

/-- Having a common tail is transitive. -/
theorem RayEq.trans' (hΛ : IsLineSystem Λ) {k k' k'' : Set S × S} (hk : IsRay Λ k.1 k.2)
    (hk' : IsRay Λ k'.1 k'.2) (hk'' : IsRay Λ k''.1 k''.2) (h : RayEq Λ k k') (h' : RayEq Λ k' k'') :
    RayEq Λ k k'' := by
  obtain ⟨a, ha, a', ha', e⟩ := h
  obtain ⟨b, hb, b', hb', e'⟩ := h'
  obtain rfl := hk.tail_start hΛ hk' ha ha' e
  obtain rfl := hk'.tail_start hΛ hk'' hb hb' e'
  have hc : b ∈ Tail Λ k'.1 k'.2 a ∨ a ∈ Tail Λ k'.1 k'.2 b := by
    obtain ⟨o, ho, h1, _⟩ := hk'.exists_ord hΛ
    rw [tail_ord ho hk'.2.1.1 h1 ha', tail_ord ho hk'.2.1.1 h1 hb]
    rcases le_total a b with h | h
    · exact Or.inl ⟨hb, h⟩
    · exact Or.inr ⟨ha', h⟩
  rcases hc with hc | hc
  · have hc' : b ∈ Tail Λ k.1 k.2 a := e ▸ hc
    exact ⟨b, hc'.1, b, hb', by
      rw [(hk.tail hΛ ha).2 b hc', e, ← (hk'.tail hΛ ha').2 b hc, e']⟩
  · have hc' : a ∈ Tail Λ k''.1 k''.2 b := e' ▸ hc
    exact ⟨a, ha, a, hc'.1, by
      rw [(hk''.tail hΛ hb').2 a hc', ← e', ← (hk'.tail hΛ hb).2 a hc, e]⟩

theorem RayEq.refl' {k : Set S × S} (hk : IsRay Λ k.1 k.2) : RayEq Λ k k :=
  ⟨k.2, hk.2.1.1, k.2, hk.2.1.1, rfl⟩

theorem endOf_eq_iff (hΛ : IsLineSystem Λ) {k k' : Set S × S} (hk : IsRay Λ k.1 k.2)
    (hk' : IsRay Λ k'.1 k'.2) : endOf Λ k = endOf Λ k' ↔ RayEq Λ k k' := by
  constructor
  · intro h
    have : k' ∈ endOf Λ k := h ▸ ⟨hk', RayEq.refl' hk'⟩
    exact this.2
  · intro h
    ext j
    exact and_congr_right fun hj => ⟨fun h1 => RayEq.trans' hΛ hk' hk hj h.symm' h1,
      fun h1 => RayEq.trans' hΛ hk hk' hj h h1⟩

/-! ### The sides of a gap -/

section Ordered

variable [LinearOrder S]

theorem gap_mem_iff (hx : RelP (Iv l) x) (hg : ∀ p, {p} ∉ x) {u v : S} (hu : u ∈ l) (hv : v ∈ l)
    (huv : u ≤ v) : Icc u v ∩ l ∈ x ↔ RLt (pt (Iv l) u) x ∧ RLt x (pt (Iv l) v) := by
  have hne : ∀ w ∈ l, x ≠ pt (Iv l) w := fun w hw e => hg w (e ▸ singleton_mem_pt hw)
  rw [mem_iff_between hx hu hv huv]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(rlt_trichotomy hx (pt_rel hu) (hne u hu)).resolve_left h1,
      (rlt_trichotomy hx (pt_rel hv) (hne v hv)).resolve_right h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨rlt_asymm (pt_rel hu) hx h1, rlt_asymm hx (pt_rel hv) h2⟩

theorem low_lt_up (hx : RelP (Iv l) x) {u v : S} (hu : u ∈ l) (hv : v ∈ l)
    (h1 : RLt (pt (Iv l) u) x) (h2 : RLt x (pt (Iv l) v)) : u < v :=
  (rlt_pt_iff hu hv).1 (rlt_trans hx h1 h2)

theorem low_down {u v : S} (hu : u ∈ l) (hv : v ∈ l) (huv : u ≤ v)
    (h : RLt (pt (Iv l) v) x) : RLt (pt (Iv l) u) x := by
  rcases huv.eq_or_lt with rfl | huv
  · exact h
  · exact rlt_trans (pt_rel hv) ((rlt_pt_iff hu hv).2 huv) h

theorem up_up {u v : S} (hu : u ∈ l) (hv : v ∈ l) (huv : u ≤ v)
    (h : RLt x (pt (Iv l) u)) : RLt x (pt (Iv l) v) := by
  rcases huv.eq_or_lt with rfl | huv
  · exact h
  · exact rlt_trans (pt_rel hu) h ((rlt_pt_iff hu hv).2 huv)

theorem low_no_max (hx : RelP (Iv l) x) (hg : ∀ p, {p} ∉ x) {u : S} (hu : u ∈ l)
    (h : RLt (pt (Iv l) u) x) : ∃ v ∈ l, u < v ∧ RLt (pt (Iv l) v) x := by
  by_contra hc
  push Not at hc
  refine hg u (hx.closed _ (iv_singleton hu) fun J hJ => ⟨u, rfl, ?_⟩)
  obtain ⟨c, hc', d, hd, hcd, rfl⟩ := hx.ivl J hJ
  obtain ⟨h1, h2⟩ := (gap_mem_iff hx hg hc' hd hcd).1 hJ
  exact ⟨⟨not_lt.1 fun hlt => hc c hc' hlt h1, (low_lt_up hx hu hd h h2).le⟩, hu⟩

variable (ho : OrdLine Λ l) (h : GapAt Λ l x a b) (hab : a < b)
include ho h hab

theorem GapAt.lowup : RLt (pt (Iv l) a) x ∧ RLt x (pt (Iv l) b) := by
  have hx : RelP (Iv l) x := ho.ivl_eq ▸ h.rel
  rw [← gap_mem_iff hx h.gap h.left h.right hab.le, ← ho.between_eq h.left h.right hab]
  exact h.mem

theorem GapAt.side_low : sideRay Λ l x a b = {q ∈ l | a ≤ q ∧ RLt (pt (Iv l) q) x} := by
  have hx : RelP (Iv l) x := ho.ivl_eq ▸ h.rel
  have hb := (h.lowup ho hab).2
  ext q
  constructor
  · rintro ⟨h1, h2, h3⟩
    rw [ho.between_eq h.left h.right hab] at h1
    rw [ho.between_eq h1.2 h.right (lt_of_le_of_ne h1.1.2 h2)] at h3
    exact ⟨h1.2, h1.1.1, ((gap_mem_iff hx h.gap h1.2 h.right h1.1.2).1 h3).1⟩
  · rintro ⟨h1, h2, h3⟩
    have hlt := low_lt_up hx h1 h.right h3 hb
    refine ⟨?_, hlt.ne, ?_⟩
    · rw [ho.between_eq h.left h.right hab]; exact ⟨⟨h2, hlt.le⟩, h1⟩
    · rw [ho.between_eq h1 h.right hlt]
      exact (gap_mem_iff hx h.gap h1 h.right hlt.le).2 ⟨h3, hb⟩

theorem GapAt.side_up : sideRay Λ l x b a = {q ∈ l | q ≤ b ∧ RLt x (pt (Iv l) q)} := by
  have hx : RelP (Iv l) x := ho.ivl_eq ▸ h.rel
  have ha := (h.lowup ho hab).1
  ext q
  constructor
  · rintro ⟨h1, h2, h3⟩
    rw [between_comm, ho.between_eq h.left h.right hab] at h1
    rw [between_comm, ho.between_eq h.left h1.2 (lt_of_le_of_ne h1.1.1 h2.symm)] at h3
    exact ⟨h1.2, h1.1.2, ((gap_mem_iff hx h.gap h.left h1.2 h1.1.1).1 h3).2⟩
  · rintro ⟨h1, h2, h3⟩
    have hlt := low_lt_up hx h.left h1 ha h3
    refine ⟨?_, hlt.ne', ?_⟩
    · rw [between_comm, ho.between_eq h.left h.right hab]; exact ⟨⟨hlt.le, h2⟩, h1⟩
    · rw [between_comm, ho.between_eq h.left h1 hlt]
      exact (gap_mem_iff hx h.gap h.left h1 hlt.le).2 ⟨ha, h3⟩

theorem GapAt.ray_low (hΛ : IsLineSystem Λ) : IsRay Λ (sideRay Λ l x a b) a ∧
    OrdLine Λ (sideRay Λ l x a b) := by
  have hx : RelP (Iv l) x := ho.ivl_eq ▸ h.rel
  have ha := (h.lowup ho hab).1
  rw [h.side_low ho hab]
  have ha' : a ∈ {q ∈ l | a ≤ q ∧ RLt (pt (Iv l) q) x} := ⟨h.left, le_rfl, ha⟩
  have hno : ∀ q ∈ {q ∈ l | a ≤ q ∧ RLt (pt (Iv l) q) x},
      ∃ r ∈ {q ∈ l | a ≤ q ∧ RLt (pt (Iv l) q) x}, q < r := by
    rintro q ⟨h1, h2, h3⟩
    obtain ⟨r, hr, hqr, h4⟩ := low_no_max hx h.gap h1 h3
    exact ⟨r, ⟨hr, h2.trans hqr.le, h4⟩, hqr⟩
  have hκ : {q ∈ l | a ≤ q ∧ RLt (pt (Iv l) q) x} ∈ Λ := by
    obtain ⟨r, hr, har⟩ := hno a ha'
    refine (ho _ (sep_subset _ _) ⟨a, ha', r, hr, har.ne⟩).2 ?_
    exact fun u hu v hv c hc huc hcv => ⟨hc, hu.2.1.trans huc, low_down hc hv.1 hcv hv.2.2⟩
  have ho' := ho.sub hΛ hκ fun q hq => hq.1
  exact ⟨isRay_of_ord ho' hκ ha' (fun q hq => hq.2.1) hno, ho'⟩

theorem GapAt.tail_low (hΛ : IsLineSystem Λ) {c : S} (hc : c ∈ sideRay Λ l x a b) :
    Tail Λ (sideRay Λ l x a b) a c = {q ∈ l | c ≤ q ∧ RLt (pt (Iv l) q) x} := by
  obtain ⟨h1, h2⟩ := h.ray_low ho hab hΛ
  have e := h.side_low ho hab
  rw [tail_ord h2 h1.2.1.1 (fun q hq => by rw [e] at hq; exact hq.2.1) hc]
  rw [e] at hc ⊢
  ext q
  exact ⟨fun hq => ⟨hq.1.1, hq.2, hq.1.2.2⟩, fun hq => ⟨⟨hq.1, hc.2.1.trans hq.2.1, hq.2.2⟩, hq.2.1⟩⟩

end Ordered

/-- An order of the line with `a` below `b`. -/
theorem GapAt.exists_ord (hΛ : IsLineSystem Λ) (h : GapAt Λ l x a b) :
    ∃ o : LinearOrder S, @OrdLine S o Λ l ∧ o.lt a b := by
  obtain ⟨o, ho⟩ := hΛ.exists_ord h.line
  rcases lt_or_gt_of_ne h.ne with hlt | hlt
  · exact ⟨o, ho, hlt⟩
  · refine ⟨inferInstanceAs (LinearOrder Sᵒᵈ), fun n hn hn2 => (ho n hn hn2).trans ?_, hlt⟩
    exact ⟨fun h a ha b hb c hc h1 h2 => h b hb a ha c hc h2 h1,
      fun h a ha b hb c hc h1 h2 => h b hb a ha c hc h2 h1⟩

/-- The two parts of an `x`-interval are rays. -/
theorem GapAt.ray (hΛ : IsLineSystem Λ) (h : GapAt Λ l x a b) : IsRay Λ (sideRay Λ l x a b) a := by
  obtain ⟨o, ho, hab⟩ := h.exists_ord hΛ
  exact (h.ray_low ho hab hΛ).1

theorem GapAt.rayEq_of_ord (hΛ : IsLineSystem Λ) (o : LinearOrder S) (ho : OrdLine Λ l) {a' b' : S}
    (h : GapAt Λ l x a b) (h' : GapAt Λ l x a' b') (hab : a < b) (hab' : a' < b') :
    RayEq Λ (sideRay Λ l x a b, a) (sideRay Λ l x a' b', a') := by
  have h1 := h.lowup ho hab
  have h1' := h'.lowup ho hab'
  have hc : max a a' ∈ sideRay Λ l x a b := by
    rw [h.side_low ho hab]
    rcases max_choice a a' with e | e <;> rw [e]
    · exact ⟨h.left, le_rfl, h1.1⟩
    · exact ⟨h'.left, max_eq_right_iff.1 e, h1'.1⟩
  have hc' : max a a' ∈ sideRay Λ l x a' b' := by
    rw [h'.side_low ho hab']
    rcases max_choice a a' with e | e <;> rw [e]
    · exact ⟨h.left, max_eq_left_iff.1 e, h1.1⟩
    · exact ⟨h'.left, le_rfl, h1'.1⟩
  exact ⟨_, hc, _, hc', by
    simp only [h.tail_low ho hab hΛ hc, h'.tail_low ho hab' hΛ hc']⟩

/-- The sides do not depend on the points chosen. -/
theorem GapAt.sides_eq (hΛ : IsLineSystem Λ) {a' b' : S} (h : GapAt Λ l x a b)
    (h' : GapAt Λ l x a' b') : sides Λ l x a b = sides Λ l x a' b' := by
  have key : ∀ {a b a' b' : S}, GapAt Λ l x a b → GapAt Λ l x a' b' →
      (∃ o : LinearOrder S, @OrdLine S o Λ l ∧ o.lt a b ∧ o.lt a' b') →
      sides Λ l x a b = sides Λ l x a' b' := by
    rintro a b a' b' h h' ⟨o, ho, h1, h2⟩
    have e1 := (endOf_eq_iff hΛ (h.ray hΛ) (h'.ray hΛ)).2 (h.rayEq_of_ord hΛ o ho h' h1 h2)
    have hd : @OrdLine S (inferInstanceAs (LinearOrder Sᵒᵈ)) Λ l := fun n hn hn2 =>
      (ho n hn hn2).trans ⟨fun h a ha b hb c hc h1 h2 => h b hb a ha c hc h2 h1,
        fun h a ha b hb c hc h1 h2 => h b hb a ha c hc h2 h1⟩
    have e2 := (endOf_eq_iff hΛ (h.symm.ray hΛ) (h'.symm.ray hΛ)).2
      (h.symm.rayEq_of_ord hΛ (inferInstanceAs (LinearOrder Sᵒᵈ)) hd h'.symm h1 h2)
    simp only [sides, e1, e2]
  obtain ⟨o, ho, h1⟩ := h.exists_ord hΛ
  rcases lt_or_gt_of_ne h'.ne with h2 | h2
  · exact key h h' ⟨o, ho, h1, h2⟩
  · rw [key h h'.symm ⟨o, ho, h1, h2⟩, sides_comm]

/-- Restricting to a closed line in the gap does not change the sides. -/
theorem GapAt.restrict (hΛ : IsLineSystem Λ) (h : GapAt Λ l x a b) {t : Set S}
    (ht : IsClosedLine Λ t) (htl : t ⊆ l) (htx : t ∈ x) (ha : a ∈ t) (hb : b ∈ t) :
    GapAt Λ t (restr x t) a b ∧ sides Λ t (restr x t) a b = sides Λ l x a b := by
  have key : ∀ {a b : S}, a ≠ b → a ∈ t → b ∈ t →
      sideRay Λ t (restr x t) a b = sideRay Λ l x a b := by
    intro a b hab ha hb
    ext q
    simp only [sideRay, mem_ofPred_eq, hΛ.between_sub h.line ht.1 htl ha hb hab]
    refine and_congr_right fun hq => and_congr_right fun hqb => ?_
    have hqt : q ∈ t := by
      rw [← hΛ.between_sub h.line ht.1 htl ha hb hab] at hq; exact between_subset hq
    rw [hΛ.between_sub h.line ht.1 htl hqt hb hqb]
    refine ⟨fun h1 => h1.1, fun h1 => ⟨h1, ?_⟩⟩
    rw [← hΛ.between_sub h.line ht.1 htl hqt hb hqb]; exact between_subset
  have e := hΛ.between_sub h.line ht.1 htl ha hb h.ne
  refine ⟨⟨ht.1, hΛ.restr_rel h.line h.rel ht htx, fun p hp => h.gap p hp.1, ha, hb, h.ne, ?_⟩, ?_⟩
  · exact ⟨e ▸ h.mem, between_subset⟩
  · simp only [sides, key h.ne ha hb, key h.ne.symm hb ha]

theorem IsClosedLine.exists_ends (hΛ : IsLineSystem Λ) {t : Set S} (ht : IsClosedLine Λ t) :
    ∃ u ∈ t, ∃ v ∈ t, u ≠ v ∧ between Λ t u v = t := by
  rcases ht.2 with ⟨p, _, e⟩ | ⟨u, hu, v, hv, huv, e⟩
  · obtain ⟨u, hu, v, hv, huv⟩ := hΛ.two _ ht.1
    rw [e] at hu hv
    exact (huv (hu.trans hv.symm)).elim
  · exact ⟨u, hu, v, hv, huv, e.symm⟩

/-- Gaps sent to the same point of the completion have the same sides. -/
theorem sides_eq_of_inc (hΛ : IsLineSystem Λ) {l' : Set S} {x' : Set (Set S)} {a' b' : S}
    (h : GapAt Λ l x a b) (h' : GapAt Λ l' x' a' b') {p : Comp Λ} (hp : Inc Λ x p)
    (hp' : Inc Λ x' p) : sides Λ l x a b = sides Λ l' x' a' b' := by
  obtain ⟨t, ht, htl, htl', htx, htx', e⟩ :=
    (hΛ.same_point_iff h.line h.rel h'.rel h.gap h'.gap).1 ⟨p, hp, hp'⟩
  obtain ⟨u, hu, v, hv, huv, e1⟩ := ht.exists_ends hΛ
  have g : GapAt Λ l x u v := ⟨h.line, h.rel, h.gap, htl hu, htl hv, huv, by
    rw [← hΛ.between_sub h.line ht.1 htl hu hv huv, e1]; exact htx⟩
  have g' : GapAt Λ l' x' u v := ⟨h'.line, h'.rel, h'.gap, htl' hu, htl' hv, huv, by
    rw [← hΛ.between_sub h'.line ht.1 htl' hu hv huv, e1]; exact htx'⟩
  rw [h.sides_eq hΛ g, h'.sides_eq hΛ g', ← (g.restrict hΛ ht htl htx hu hv).2,
    ← (g'.restrict hΛ ht htl' htx' hu hv).2, e]

/-- The intervals of a gap and a cofinal piece of it, in terms of tails of its two rays. -/
theorem GapAt.pieces (hΛ : IsLineSystem Λ) (h : GapAt Λ l x a b) {c d : S}
    (hc : c ∈ sideRay Λ l x a b) (hd : d ∈ sideRay Λ l x b a) :
    between Λ l c d = Tail Λ (sideRay Λ l x a b) a c ∪ Tail Λ (sideRay Λ l x b a) b d ∧
    (∀ u ∈ Tail Λ (sideRay Λ l x a b) a c, ∀ v ∈ Tail Λ (sideRay Λ l x b a) b d,
      u ∈ l ∧ v ∈ l ∧ u ≠ v ∧ between Λ l u v ∈ x) ∧
    ∀ I ∈ x, I ⊆ between Λ l c d → ∃ u ∈ Tail Λ (sideRay Λ l x a b) a c,
      ∃ v ∈ Tail Λ (sideRay Λ l x b a) b d, I = between Λ l u v := by
  obtain ⟨o, ho, hab⟩ := h.exists_ord hΛ
  have hx : RelP (Iv l) x := ho.ivl_eq ▸ h.rel
  have e1 := h.tail_low ho hab hΛ hc
  have e2 : Tail Λ (sideRay Λ l x b a) b d = {q ∈ l | q ≤ d ∧ RLt x (pt (Iv l) q)} := by
    have h1 := h.symm.ray hΛ
    have h2 := ho.sub hΛ h1.1 (fun q hq => between_subset hq.1)
    have e := h.side_up ho hab
    rw [tail_ord' h2 h1.2.1.1 (fun q hq => by rw [e] at hq; exact hq.2.1) hd]
    rw [e] at hd ⊢
    ext q
    exact ⟨fun hq => ⟨hq.1.1, hq.2, hq.1.2.2⟩,
      fun hq => ⟨⟨hq.1, hq.2.1.trans hd.2.1, hq.2.2⟩, hq.2.1⟩⟩
  rw [e1, e2]
  rw [h.side_low ho hab] at hc
  rw [h.side_up ho hab] at hd
  have hcd := low_lt_up hx hc.1 hd.1 hc.2.2 hd.2.2
  have ecd := ho.between_eq hc.1 hd.1 hcd
  have hlu : ∀ q ∈ l, RLt (pt (Iv l) q) x ∨ RLt x (pt (Iv l) q) := fun q hq =>
    (rlt_trichotomy hx (pt_rel hq) fun e => h.gap q (e ▸ singleton_mem_pt hq)).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [ecd]
    ext q
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      rcases hlu q h3 with h4 | h4
      · exact Or.inl ⟨h3, h1, h4⟩
      · exact Or.inr ⟨h3, h2, h4⟩
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · exact ⟨⟨h2, (low_lt_up hx h1 hd.1 h3 hd.2.2).le⟩, h1⟩
      · exact ⟨⟨(low_lt_up hx hc.1 h1 hc.2.2 h3).le, h2⟩, h1⟩
  · rintro u ⟨hu, _, hu2⟩ v ⟨hv, _, hv2⟩
    have huv := low_lt_up hx hu hv hu2 hv2
    exact ⟨hu, hv, huv.ne, by
      rw [ho.between_eq hu hv huv]; exact (gap_mem_iff hx h.gap hu hv huv.le).2 ⟨hu2, hv2⟩⟩
  · intro I hI hsub
    obtain ⟨u, hu, v, hv, huv, rfl⟩ := hx.ivl I hI
    obtain ⟨h1, h2⟩ := (gap_mem_iff hx h.gap hu hv huv).1 hI
    rw [ecd] at hsub
    exact ⟨u, ⟨hu, (hsub ⟨⟨le_rfl, huv⟩, hu⟩).1.1, h1⟩, v, ⟨hv, (hsub ⟨⟨huv, le_rfl⟩, hv⟩).1.2, h2⟩,
      (ho.between_eq hu hv (low_lt_up hx hu hv h1 h2)).symm⟩

/-- Gaps with the same sides share a closed segment on which they agree. -/
theorem common_of_rayEq (hΛ : IsLineSystem Λ) {l' : Set S} {x' : Set (Set S)} {a' b' : S}
    (h : GapAt Λ l x a b) (h' : GapAt Λ l' x' a' b')
    (h1 : RayEq Λ (sideRay Λ l x a b, a) (sideRay Λ l' x' a' b', a'))
    (h2 : RayEq Λ (sideRay Λ l x b a, b) (sideRay Λ l' x' b' a', b')) :
    ∃ p : Comp Λ, Inc Λ x p ∧ Inc Λ x' p := by
  obtain ⟨c, hc, c', hc', e1⟩ := h1
  obtain ⟨d, hd, d', hd', e2⟩ := h2
  obtain rfl := (h.ray hΛ).tail_start hΛ (h'.ray hΛ) hc hc' e1
  obtain rfl := (h.symm.ray hΛ).tail_start hΛ (h'.symm.ray hΛ) hd hd' e2
  dsimp only at hc hd hc' hd' e1 e2
  obtain ⟨f1, f2, f3⟩ := h.pieces hΛ hc hd
  obtain ⟨f1', f2', f3'⟩ := h'.pieces hΛ hc' hd'
  rw [← e1, ← e2] at f1' f2' f3'
  have hcT : c ∈ Tail Λ (sideRay Λ l x a b) a c := ((h.ray hΛ).tail hΛ hc).1.2.1.1
  have hdT : d ∈ Tail Λ (sideRay Λ l x b a) b d := ((h.symm.ray hΛ).tail hΛ hd).1.2.1.1
  obtain ⟨hcl, hdl, hcd, hm⟩ := f2 c hcT d hdT
  obtain ⟨hcl', hdl', _, hm'⟩ := f2' c hcT d hdT
  have et : between Λ l c d = between Λ l' c d := f1.trans f1'.symm
  have ht := hΛ.closedLine_of_mem_gap h.line h.rel h.gap hm
  have hbet : ∀ u ∈ Tail Λ (sideRay Λ l x a b) a c, ∀ v ∈ Tail Λ (sideRay Λ l x b a) b d,
      between Λ l u v = between Λ l' u v := by
    intro u hu v hv
    have hut : u ∈ between Λ l c d := f1 ▸ Or.inl hu
    have hvt : v ∈ between Λ l c d := f1 ▸ Or.inr hv
    have huv := (f2 u hu v hv).2.2.1
    rw [← hΛ.between_sub h.line ht.1 between_subset hut hvt huv,
      ← hΛ.between_sub h'.line ht.1 (et ▸ between_subset) hut hvt huv]
  refine (hΛ.same_point_iff h.line h.rel h'.rel h.gap h'.gap).2
    ⟨between Λ l c d, ht, between_subset, et ▸ between_subset, hm, et ▸ hm', ?_⟩
  ext I
  constructor
  · rintro ⟨hI, hsub⟩
    obtain ⟨u, hu, v, hv, rfl⟩ := f3 I hI hsub
    exact ⟨by rw [hbet u hu v hv]; exact (f2' u hu v hv).2.2.2, hsub⟩
  · rintro ⟨hI, hsub⟩
    obtain ⟨u, hu, v, hv, rfl⟩ := f3' I hI (et ▸ hsub)
    exact ⟨by rw [← hbet u hu v hv]; exact (f2 u hu v hv).2.2.2, hsub⟩

/-- Proposition 5.2: sending a gap of the system to the pair of its sides is well defined and is a
bijection from the added points to the joined pairs of ends. -/
theorem gaps_are_joined_pairs (hΛ : IsLineSystem Λ) :
    ∃ f : Quot (PEq Λ) → Sym2 (Set (Set S × S)), Function.Injective f ∧
      range f = {s | Joined Λ s} ∧
      ∀ l x a b, GapAt Λ l x a b → ∀ c, Inc Λ x (Sum.inr c) → f c = sides Λ l x a b := by
  have hrep : ∀ c : Quot (PEq Λ), ∃ l x a b, GapAt Λ l x a b ∧ Inc Λ x (Sum.inr c) := by
    intro c
    obtain ⟨q, rfl⟩ := Quot.exists_rep c
    obtain ⟨u, hu, v, hv, huv, e⟩ := q.2.1.exists_ends hΛ
    exact ⟨q.1.1, q.1.2, u, v, ⟨q.2.1.1, q.2.2.1, q.2.2.2, hu, hv, huv,
      e.symm ▸ q.2.2.1.self_mem q.2.1⟩,
      inc_gap q.2.2.2 q (q.2.2.1.self_mem q.2.1) q.2.2.1.restr_self.symm⟩
  choose L X A B hG hI using hrep
  have hf : ∀ l x a b, GapAt Λ l x a b → ∀ c, Inc Λ x (Sum.inr c) →
      sides Λ (L c) (X c) (A c) (B c) = sides Λ l x a b :=
    fun l x a b h c hc => sides_eq_of_inc hΛ (hG c) h (hI c) hc
  refine ⟨fun c => sides Λ (L c) (X c) (A c) (B c), ?_, ?_, hf⟩
  · intro c c' hcc
    have hP : ∃ p : Comp Λ, Inc Λ (X c) p ∧ Inc Λ (X c') p := by
      rcases Sym2.eq_iff.1 hcc with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact common_of_rayEq hΛ (hG c) (hG c')
          ((endOf_eq_iff hΛ ((hG c).ray hΛ) ((hG c').ray hΛ)).1 e1)
          ((endOf_eq_iff hΛ ((hG c).symm.ray hΛ) ((hG c').symm.ray hΛ)).1 e2)
      · exact common_of_rayEq hΛ (hG c) (hG c').symm
          ((endOf_eq_iff hΛ ((hG c).ray hΛ) ((hG c').symm.ray hΛ)).1 e1)
          ((endOf_eq_iff hΛ ((hG c).symm.ray hΛ) ((hG c').ray hΛ)).1 e2)
    obtain ⟨p, hp, hp'⟩ := hP
    have e1 := hΛ.inc_unique (hG c).line (hG c).rel hp (hI c)
    have e2 := hΛ.inc_unique (hG c').line (hG c').rel hp' (hI c')
    exact Sum.inr.inj (e1.symm.trans e2)
  · ext s
    constructor
    · rintro ⟨c, rfl⟩; exact ⟨_, _, _, _, hG c, rfl⟩
    · rintro ⟨l, x, a, b, h, rfl⟩
      obtain ⟨p, hp⟩ := hΛ.inc_exists h.line h.rel
      rcases p with q | c
      · exact (h.gap q (inc_inl_iff.1 hp)).elim
      · exact ⟨c, hf l x a b h c hp⟩

/-- Each end of a joined pair is the end of a ray. -/
theorem GapAt.rays (hΛ : IsLineSystem Λ) (h : GapAt Λ l x a b) :
    IsRay Λ (sideRay Λ l x a b) a ∧ IsRay Λ (sideRay Λ l x b a) b := ⟨h.ray hΛ, h.symm.ray hΛ⟩

end LinearStructures
