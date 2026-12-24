import LinearStructures.Common

/-!
# Completion along lines (Theorem 1 of `linear-structures.tex`)

The lines of the completed space are the images `ι_λ(J)` of the convex sets `J` of relations on
a line `λ` with at least two members.  Parts (a) to (e) of the theorem are
`isLineSystem_cLines`, `complete_cLines`, `inl_preimage_mem` with `line_arises` and
`dense_cLines`, `same_point_iff`, and `no_gaps`.
-/

namespace LinearStructures

open Set

variable {S : Type*} {Λ : Set (Set S)} {l m : Set S}

/-- A convex set of relations on the line `l`. -/
def ConvRel (Λ : Set (Set S)) (l : Set S) (J : Set (Set (Set S))) : Prop :=
  ∀ x ∈ J, ∀ z ∈ J, ∀ y, RelP (Ivl Λ l) y → Bet x y z → y ∈ J

/-- The image `ι(J)` of a set of relations. -/
def img (Λ : Set (Set S)) (J : Set (Set (Set S))) : Set (Comp Λ) := {p | ∃ x ∈ J, Inc Λ x p}

/-- The lines of the completed space. -/
def CLines (Λ : Set (Set S)) : Set (Set (Comp Λ)) :=
  {L | ∃ l ∈ Λ, ∃ J : Set (Set (Set S)), (∀ x ∈ J, RelP (Ivl Λ l) x) ∧ J.Nontrivial ∧
    ConvRel Λ l J ∧ L = img Λ J}

variable {J K : Set (Set (Set S))}

/-- The heart of part (a): a line of the completed space contained in another is convex in it.
If `a` and `b` are in `ι_μ(K) ⊆ ι_λ(J)` and `c ∈ ι_λ(J)` is between them, then `c ∈ ι_μ(K)`. -/
theorem IsLineSystem.sub_convex (hΛ : IsLineSystem Λ) (hl : l ∈ Λ) (hm : m ∈ Λ)
    (hJ : ∀ x ∈ J, RelP (Ivl Λ l) x) (hK : ∀ x ∈ K, RelP (Ivl Λ m) x) (hKc : ConvRel Λ m K)
    (hsub : img Λ K ⊆ img Λ J) {xa w' xb : Set (Set S)} (hxa : xa ∈ J) (hw' : w' ∈ J)
    (hxb : xb ∈ J) (hbet : Bet xa w' xb) {a b c : Comp Λ} (ha : Inc Λ xa a) (hb : Inc Λ xb b)
    (hc : Inc Λ w' c) (haN : a ∈ img Λ K) (hbN : b ∈ img Λ K) : c ∈ img Λ K := by
  have hPl := hΛ.ivSys hl
  have hPm := hΛ.ivSys hm
  obtain ⟨u, huK, hua⟩ := haN
  obtain ⟨v, hvK, hvb⟩ := hbN
  by_cases huv : u = v
  · subst huv
    have hab : a = b := hΛ.inc_unique hm (hK u huK) hua hvb
    subst hab
    have hx : xa = xb := hΛ.inc_injective hl (hJ xa hxa) (hJ xb hxb) ha hb
    subst hx
    have : xa = w' := RelP.eq_of_subset hPl (hJ xa hxa) (hJ w' hw') fun I hI => hbet I hI hI
    subst this
    rw [hΛ.inc_unique hl (hJ xa hxa) hc ha]
    exact ⟨u, huK, hua⟩
  · have hbtw : ∀ c0 ∈ m, Bet u (pt (Ivl Λ m) c0) v → c0 ∈ l := by
      intro c0 hc0 hb0
      have hsing : Ivl Λ m {c0} := Or.inl ⟨c0, hc0, rfl⟩
      have hptK : pt (Ivl Λ m) c0 ∈ K := hKc u huK v hvK _ (pt_isRel hPm hsing) hb0
      obtain ⟨x0, hx0, hx0c⟩ := hsub ⟨_, hptK, inc_inl_iff.2 ⟨hsing, rfl⟩⟩
      rw [inc_inl_iff] at hx0c
      exact ((hJ x0 hx0).ivl _ hx0c).subset rfl
    obtain ⟨t, ht, htm, htl, htu, htv⟩ := hΛ.common_segment hm (hK u huK) (hK v hvK) huv
      (hJ xa hxa) (hJ xb hxb) hua ha hvb hb hbtw
    -- the relations on `l` with the same restrictions to `t` as `u` and `v` are `xa` and `xb`
    obtain ⟨hgu, htgu, hresu, hincu⟩ := hΛ.inc_transfer hl hm ht htl (hK u huK) htu
    obtain ⟨hgv, htgv, hresv, hincv⟩ := hΛ.inc_transfer hl hm ht htl (hK v hvK) htv
    have exa : gen (Ivl Λ l) (restr u t) = xa :=
      hΛ.inc_injective hl hgu (hJ xa hxa) (hincu a hua) ha
    have exb : gen (Ivl Λ l) (restr v t) = xb :=
      hΛ.inc_injective hl hgv (hJ xb hxb) (hincv b hvb) hb
    rw [exa] at htgu hresu
    rw [exb] at htgv hresv
    have htw' : t ∈ w' := hbet t htgu htgv
    -- transfer `w'` to `m`
    obtain ⟨hgw, htgw, hresw, hincw⟩ := hΛ.inc_transfer hm hl ht htm (hJ w' hw') htw'
    refine ⟨gen (Ivl Λ m) (restr w' t), ?_, hincw c hc⟩
    refine hKc u huK v hvK _ hgw ?_
    rw [← bet_restr_iff hgw htu htv (hK u huK) (hK v hvK), hresw, ← hresu, ← hresv]
    exact (bet_restr_iff (hJ w' hw') htgu htgv (hJ xa hxa) (hJ xb hxb)).2 hbet

section Ordered

variable [LinearOrder S]

/-- The order of the line `ι(J)` carried over from the order of the relations. -/
def imgLe (Λ : Set (Set S)) (J : Set (Set (Set S))) (p q : Comp Λ) : Prop :=
  ∃ x ∈ J, ∃ y ∈ J, Inc Λ x p ∧ Inc Λ y q ∧ ¬ RLt y x

theorem IsLineSystem.imgLe_iff (hΛ : IsLineSystem Λ) (hl : l ∈ Λ)
    (hJ : ∀ x ∈ J, RelP (Ivl Λ l) x) {x y : Set (Set S)} (hx : x ∈ J) (hy : y ∈ J)
    {p q : Comp Λ} (hp : Inc Λ x p) (hq : Inc Λ y q) : imgLe Λ J p q ↔ ¬ RLt y x := by
  constructor
  · rintro ⟨x', hx', y', hy', hp', hq', h⟩
    rw [hΛ.inc_injective hl (hJ x hx) (hJ x' hx') hp hp',
      hΛ.inc_injective hl (hJ y hy) (hJ y' hy') hq hq']
    exact h
  · exact fun h => ⟨x, hx, y, hy, hp, hq, h⟩

theorem IsLineSystem.linOn_imgLe (hΛ : IsLineSystem Λ) (hl : l ∈ Λ) (ho : OrdLine Λ l)
    (hJ : ∀ x ∈ J, RelP (Ivl Λ l) x) : LinOn (imgLe Λ J) (img Λ J) := by
  have hJ' : ∀ x ∈ J, RelP (Iv l) x := fun x hx => ho.ivl_eq ▸ hJ x hx
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro a ⟨x, hx, hxa⟩
    exact ⟨x, hx, x, hx, hxa, hxa, rlt_irrefl (hJ' x hx)⟩
  · rintro a ⟨x, hx, hxa⟩ b ⟨y, hy, hyb⟩ c ⟨z, hz, hzc⟩ hab hbc
    rw [hΛ.imgLe_iff hl hJ hx hy hxa hyb] at hab
    rw [hΛ.imgLe_iff hl hJ hy hz hyb hzc] at hbc
    exact (hΛ.imgLe_iff hl hJ hx hz hxa hzc).2 (not_rlt_trans (hJ' x hx) (hJ' y hy) hab hbc)
  · rintro a ⟨x, hx, hxa⟩ b ⟨y, hy, hyb⟩ hab hba
    rw [hΛ.imgLe_iff hl hJ hx hy hxa hyb] at hab
    rw [hΛ.imgLe_iff hl hJ hy hx hyb hxa] at hba
    have hxy : x = y := by
      by_contra hne
      rcases rlt_trichotomy (hJ' x hx) (hJ' y hy) hne with h | h
      · exact hba h
      · exact hab h
    subst hxy
    exact hΛ.inc_unique hl (hJ x hx) hxa hyb
  · rintro a ⟨x, hx, hxa⟩ b ⟨y, hy, hyb⟩
    by_cases h : RLt y x
    · exact Or.inr ((hΛ.imgLe_iff hl hJ hy hx hyb hxa).2 (rlt_asymm (hJ' y hy) (hJ' x hx) h))
    · exact Or.inl ((hΛ.imgLe_iff hl hJ hx hy hxa hyb).2 h)

/-- (L2) for the completed space: a subset with at least two points of the line `ι_λ(J)` is a
line exactly when it is convex. -/
theorem IsLineSystem.cLines_seg (hΛ : IsLineSystem Λ) (hl : l ∈ Λ) (ho : OrdLine Λ l)
    (hJ : ∀ x ∈ J, RelP (Ivl Λ l) x) (hJc : ConvRel Λ l J) {N : Set (Comp Λ)}
    (hN : N ⊆ img Λ J) (hN2 : N.Nontrivial) :
    N ∈ CLines Λ ↔ ConvIn (imgLe Λ J) (img Λ J) N := by
  have hJ' : ∀ x ∈ J, RelP (Iv l) x := fun x hx => ho.ivl_eq ▸ hJ x hx
  constructor
  · rintro ⟨m, hm, K, hK, -, hKc, rfl⟩ a ha b hb c ⟨w', hw', hw'c⟩ hac hcb
    obtain ⟨xa, hxa, hxaa⟩ := hN ha
    obtain ⟨xb, hxb, hxbb⟩ := hN hb
    rw [hΛ.imgLe_iff hl hJ hxa hw' hxaa hw'c] at hac
    rw [hΛ.imgLe_iff hl hJ hw' hxb hw'c hxbb] at hcb
    have hbet : Bet xa w' xb :=
      (bet_iff (hJ' xa hxa) (hJ' w' hw') (hJ' xb hxb)).2 (Or.inl ⟨hac, hcb⟩)
    exact hΛ.sub_convex hl hm hJ hK hKc hN hxa hw' hxb hbet hxaa hxbb hw'c ha hb
  · intro hconv
    refine ⟨l, hl, {x | x ∈ J ∧ ∃ p ∈ N, Inc Λ x p}, fun x hx => hJ x hx.1, ?_, ?_, ?_⟩
    · obtain ⟨a, ha, b, hb, hab⟩ := hN2
      obtain ⟨xa, hxa, hxaa⟩ := hN ha
      obtain ⟨xb, hxb, hxbb⟩ := hN hb
      refine ⟨xa, ⟨hxa, a, ha, hxaa⟩, xb, ⟨hxb, b, hb, hxbb⟩, fun h => hab ?_⟩
      subst h
      exact hΛ.inc_unique hl (hJ xa hxa) hxaa hxbb
    · rintro x ⟨hx, px, hpx, hxp⟩ z ⟨hz, pz, hpz, hzp⟩ y hy hbet
      have hyJ : y ∈ J := hJc x hx z hz y hy hbet
      obtain ⟨s, hs⟩ := hΛ.inc_exists hl hy
      refine ⟨hyJ, s, ?_, hs⟩
      rcases (bet_iff (hJ' x hx) (hJ' y hyJ) (hJ' z hz)).1 hbet with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hconv px hpx pz hpz s ⟨y, hyJ, hs⟩ ((hΛ.imgLe_iff hl hJ hx hyJ hxp hs).2 h1)
          ((hΛ.imgLe_iff hl hJ hyJ hz hs hzp).2 h2)
      · exact hconv pz hpz px hpx s ⟨y, hyJ, hs⟩ ((hΛ.imgLe_iff hl hJ hz hyJ hzp hs).2 h1)
          ((hΛ.imgLe_iff hl hJ hyJ hx hs hxp).2 h2)
    · ext p
      constructor
      · intro hp
        obtain ⟨x, hx, hxp⟩ := hN hp
        exact ⟨x, ⟨hx, p, hp, hxp⟩, hxp⟩
      · rintro ⟨x, ⟨hx, p0, hp0, hxp0⟩, hxp⟩
        rw [hΛ.inc_unique hl (hJ x hx) hxp hxp0]; exact hp0

/-- An order of the completed set that realizes (L2) for the line `ι_λ(J)` and agrees on it
with the order of the relations. -/
theorem IsLineSystem.exists_ord_img (hΛ : IsLineSystem Λ) (hl : l ∈ Λ) (ho : OrdLine Λ l)
    (hJ : ∀ x ∈ J, RelP (Ivl Λ l) x) (hJc : ConvRel Λ l J) :
    ∃ o' : LinearOrder (Comp Λ), @OrdLine _ o' (CLines Λ) (img Λ J) ∧
      ∀ x ∈ J, ∀ y ∈ J, ∀ p q, Inc Λ x p → Inc Λ y q → (o'.le p q ↔ ¬ RLt y x) := by
  obtain ⟨o', ho'⟩ := (hΛ.linOn_imgLe hl ho hJ).exists_linearOrder
  refine ⟨o', fun N hN hN2 => ?_, fun x hx y hy p q hp hq => ?_⟩
  · rw [hΛ.cLines_seg hl ho hJ hJc hN hN2]
    constructor
    · intro h a ha b hb c hc hac hcb
      exact h a ha b hb c hc ((ho' a (hN ha) c hc).1 hac) ((ho' c hc b (hN hb)).1 hcb)
    · intro h a ha b hb c hc hac hcb
      exact h a ha b hb c hc ((ho' a (hN ha) c hc).2 hac) ((ho' c hc b (hN hb)).2 hcb)
  · rw [ho' p ⟨x, hx, hp⟩ q ⟨y, hy, hq⟩, hΛ.imgLe_iff hl hJ hx hy hp hq]

/-- In a convex set of relations on a dense line there is a rooted relation strictly between
any two members. -/
theorem IsDense.exists_root_between (hd : IsDense Λ) (hl : l ∈ Λ)
    (ho : OrdLine Λ l) (hJ : ∀ x ∈ J, RelP (Ivl Λ l) x) (hJc : ConvRel Λ l J)
    {x y : Set (Set S)} (hx : x ∈ J) (hy : y ∈ J) (h : RLt x y) :
    ∃ c ∈ l, pt (Iv l) c ∈ J ∧ RLt x (pt (Iv l) c) ∧ RLt (pt (Iv l) c) y := by
  have hJ' : ∀ x ∈ J, RelP (Iv l) x := fun x hx => ho.ivl_eq ▸ hJ x hx
  obtain ⟨c, hc, h1, h2⟩ := exists_pt_between (hd.ord hl ho) (hJ' x hx) (hJ' y hy) h
  refine ⟨c, hc, hJc x hx y hy _ (ho.ivl_eq ▸ pt_rel hc) ?_, h1, h2⟩
  exact (bet_iff (hJ' x hx) (pt_rel hc) (hJ' y hy)).2
    (Or.inl ⟨rlt_asymm (hJ' x hx) (pt_rel hc) h1, rlt_asymm (pt_rel hc) (hJ' y hy) h2⟩)

end Ordered

/-- Theorem 1 (a): the completed space is a line system. -/
theorem IsLineSystem.isLineSystem_cLines (hΛ : IsLineSystem Λ) : IsLineSystem (CLines Λ) where
  two := by
    rintro _ ⟨l, hl, J, hJ, ⟨x, hx, y, hy, hxy⟩, -, rfl⟩
    obtain ⟨p, hp⟩ := hΛ.inc_exists hl (hJ x hx)
    obtain ⟨q, hq⟩ := hΛ.inc_exists hl (hJ y hy)
    refine ⟨p, ⟨x, hx, hp⟩, q, ⟨y, hy, hq⟩, fun hpq => hxy ?_⟩
    subst hpq
    exact hΛ.inc_injective hl (hJ x hx) (hJ y hy) hp hq
  seg := by
    rintro _ ⟨l, hl, J, hJ, -, hJc, rfl⟩
    obtain ⟨o, ho⟩ := hΛ.exists_ord hl
    exact ⟨imgLe Λ J, hΛ.linOn_imgLe hl ho hJ, fun N hN hN2 =>
      hΛ.cLines_seg hl ho hJ hJc hN hN2⟩

/-- Theorem 1 (b) and (c): the completed space is dense, and between two points of one of its
lines there is a point of `S` on that line. -/
theorem IsLineSystem.dense_cLines (hΛ : IsLineSystem Λ) (hd : IsDense Λ) {L : Set (Comp Λ)}
    (hL : L ∈ CLines Λ) {a b : Comp Λ} (ha : a ∈ L) (hb : b ∈ L) (hab : a ≠ b) :
    ∃ c : S, Sum.inl c ∈ between (CLines Λ) L a b ∧ Sum.inl c ≠ a ∧ Sum.inl c ≠ b := by
  obtain ⟨l, hl, J, hJ, -, hJc, rfl⟩ := hL
  obtain ⟨o, ho⟩ := hΛ.exists_ord hl
  obtain ⟨o', ho', hle⟩ := hΛ.exists_ord_img hl ho hJ hJc
  -- the case `a < b`
  have key : ∀ a ∈ img Λ J, ∀ b ∈ img Λ J, a < b →
      ∃ c : S, Sum.inl c ∈ Icc a b ∩ img Λ J ∧ Sum.inl c ≠ a ∧ Sum.inl c ≠ b := by
    rintro a ⟨x, hx, hxa⟩ b ⟨y, hy, hyb⟩ hlt
    have hxy : RLt x y := by
      by_contra h
      exact absurd ((hle y hy x hx b a hyb hxa).2 h) (not_le.2 hlt)
    obtain ⟨c, hc, hcJ, h1, h2⟩ := hd.exists_root_between hl ho hJ hJc hx hy hxy
    have hinc : Inc Λ (pt (Iv l) c) (Sum.inl c) := inc_inl_iff.2 (singleton_mem_pt hc)
    have hac : a < Sum.inl c := by
      rw [← not_le, hle _ hcJ x hx _ _ hinc hxa]; exact fun h => h h1
    have hcb : (Sum.inl c : Comp Λ) < b := by
      rw [← not_le, hle y hy _ hcJ _ _ hyb hinc]; exact fun h => h h2
    exact ⟨c, ⟨⟨hac.le, hcb.le⟩, _, hcJ, hinc⟩, hac.ne', hcb.ne⟩
  rcases lt_or_gt_of_ne hab with hlt | hlt
  · rw [ho'.between_eq ha hb hlt]; exact key a ha b hb hlt
  · rw [between_comm, ho'.between_eq hb ha hlt]
    obtain ⟨c, h1, h2, h3⟩ := key b hb a ha hlt
    exact ⟨c, h1, h3, h2⟩

theorem IsLineSystem.isDense_cLines (hΛ : IsLineSystem Λ) (hd : IsDense Λ) :
    IsDense (CLines Λ) := fun _ hL _ ha _ hb hab =>
  let ⟨c, h1, h2, h3⟩ := hΛ.dense_cLines hd hL ha hb hab
  ⟨Sum.inl c, h1, h2, h3⟩

/-- Theorem 1 (b): every relation on a line of the completed space is rooted. -/
theorem IsLineSystem.complete_cLines (hΛ : IsLineSystem Λ) {L : Set (Comp Λ)}
    (hL : L ∈ CLines Λ) {X : Set (Set (Comp Λ))} (hX : RelP (Ivl (CLines Λ) L) X) :
    ∃ p, {p} ∈ X := by
  obtain ⟨l, hl, J, hJ, -, hJc, rfl⟩ := hL
  obtain ⟨o, ho⟩ := hΛ.exists_ord hl
  obtain ⟨o', ho', hle⟩ := hΛ.exists_ord_img hl ho hJ hJc
  have hJ' : ∀ x ∈ J, RelP (Iv l) x := fun x hx => ho.ivl_eq ▸ hJ x hx
  rw [ho'.ivl_eq] at hX
  -- the relations at the lower ends and at the upper ends of the members of `X`
  let A : Set (Set (Set S)) := {x | x ∈ J ∧ ∃ p q, Inc Λ x p ∧ Icc p q ∩ img Λ J ∈ X}
  let B : Set (Set (Set S)) := {z | z ∈ J ∧ ∃ p q, Inc Λ z q ∧ Icc p q ∩ img Λ J ∈ X}
  have hmem : ∀ I ∈ X, ∃ p q, ∃ x ∈ A, ∃ z ∈ B, Inc Λ x p ∧ Inc Λ z q ∧ I = Icc p q ∩ img Λ J := by
    intro I hI
    obtain ⟨p, ⟨x, hx, hxp⟩, q, ⟨z, hz, hzq⟩, -, rfl⟩ := hX.ivl I hI
    exact ⟨p, q, x, ⟨hx, p, q, hxp, hI⟩, z, ⟨hz, p, q, hzq, hI⟩, hxp, hzq, rfl⟩
  obtain ⟨I0, hI0⟩ := hX.nonempty
  obtain ⟨p0, q0, x0, hx0, z0, hz0, -, -, -⟩ := hmem I0 hI0
  have hAB : ∀ x ∈ A, ∀ z ∈ B, ¬ RLt z x := by
    rintro x ⟨hx, p, q, hxp, hI⟩ z ⟨hz, p', q', hzq', hI'⟩
    obtain ⟨s, hs, hs'⟩ := hX.meet (LinearStructures.ivSys _) hI hI'
    exact (hle x hx z hz p q' hxp hzq').1 (hs.1.1.trans hs'.1.2)
  obtain ⟨w, hw, hwA, hwB⟩ := exists_between_sets (A := A) (B := B) (fun u hu => hJ' u hu.1)
    (fun v hv => hJ' v hv.1) ⟨x0, hx0⟩ ⟨z0, hz0⟩ hAB
  have hwJ : w ∈ J := hJc x0 hx0.1 z0 hz0.1 w (ho.ivl_eq ▸ hw)
    ((bet_iff (hJ' x0 hx0.1) hw (hJ' z0 hz0.1)).2 (Or.inl ⟨hwA x0 hx0, hwB z0 hz0⟩))
  obtain ⟨s, hs⟩ := hΛ.inc_exists hl (hJ w hwJ)
  have hsL : s ∈ img Λ J := ⟨w, hwJ, hs⟩
  refine ⟨s, hX.closed {s} (iv_singleton hsL) fun I hI => ?_⟩
  obtain ⟨p, q, x, hx, z, hz, hxp, hzq, rfl⟩ := hmem I hI
  exact ⟨s, rfl, ⟨(hle x hx.1 w hwJ p s hxp hs).2 (hwA x hx),
    (hle w hwJ z hz.1 s q hs hzq).2 (hwB z hz)⟩, hsL⟩

/-- Theorem 1 (c): the points of `S` on a line of the completed space form a line of `Λ`. -/
theorem IsLineSystem.inl_preimage_mem (hΛ : IsLineSystem Λ) (hd : IsDense Λ)
    {L : Set (Comp Λ)} (hL : L ∈ CLines Λ) : Sum.inl ⁻¹' L ∈ Λ := by
  obtain ⟨l, hl, J, hJ, ⟨x, hx, y, hy, hxy⟩, hJc, rfl⟩ := hL
  obtain ⟨o, ho⟩ := hΛ.exists_ord hl
  have hJ' : ∀ x ∈ J, RelP (Iv l) x := fun x hx => ho.ivl_eq ▸ hJ x hx
  have hmemM : ∀ c, c ∈ Sum.inl ⁻¹' img Λ J ↔ ∃ x ∈ J, {c} ∈ x := fun c =>
    ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, inc_inl_iff.1 h⟩, fun ⟨x, hx, h⟩ => ⟨x, hx, inc_inl_iff.2 h⟩⟩
  have hsub : Sum.inl ⁻¹' img Λ J ⊆ l := fun c hc => by
    obtain ⟨x, hx, h⟩ := (hmemM c).1 hc
    exact ((hJ x hx).ivl _ h).subset rfl
  have hpt : ∀ c ∈ l, pt (Iv l) c ∈ J → c ∈ Sum.inl ⁻¹' img Λ J := fun c hc h =>
    (hmemM c).2 ⟨_, h, singleton_mem_pt hc⟩
  -- two points
  have two : ∀ {x y : Set (Set S)}, x ∈ J → y ∈ J → RLt x y →
      (Sum.inl ⁻¹' img Λ J : Set S).Nontrivial := by
    intro x y hx hy h
    obtain ⟨c₁, hc₁, hc₁J, -, h2⟩ := hd.exists_root_between hl ho hJ hJc hx hy h
    obtain ⟨c₂, hc₂, hc₂J, h3, -⟩ := hd.exists_root_between hl ho hJ hJc hc₁J hy h2
    exact ⟨c₁, hpt c₁ hc₁ hc₁J, c₂, hpt c₂ hc₂ hc₂J, ((rlt_pt_iff hc₁ hc₂).1 h3).ne⟩
  have h2 : (Sum.inl ⁻¹' img Λ J : Set S).Nontrivial := by
    rcases rlt_trichotomy (hJ' x hx) (hJ' y hy) hxy with h | h
    · exact two hx hy h
    · exact two hy hx h
  rw [ho _ hsub h2]
  intro a ha b hb c hc hac hcb
  obtain ⟨xa, hxa, hxaa⟩ := (hmemM a).1 ha
  obtain ⟨xb, hxb, hxbb⟩ := (hmemM b).1 hb
  have ea : xa = pt (Iv l) a := (hJ' xa hxa).eq_pt (LinearStructures.ivSys l) hxaa
  have eb : xb = pt (Iv l) b := (hJ' xb hxb).eq_pt (LinearStructures.ivSys l) hxbb
  have hal : a ∈ l := hsub ha
  have hbl : b ∈ l := hsub hb
  refine hpt c hc (hJc xa hxa xb hxb _ (ho.ivl_eq ▸ pt_rel hc) ?_)
  rw [ea, eb, bet_iff (pt_rel hal) (pt_rel hc) (pt_rel hbl)]
  left
  rw [rlt_pt_iff hc hal, rlt_pt_iff hbl hc]
  exact ⟨not_lt.2 hac, not_lt.2 hcb⟩

/-- Theorem 1 (c): every line of `Λ` is the set of points of `S` on a line of the completed
space, namely on the image of all its relations. -/
theorem IsLineSystem.line_arises (hΛ : IsLineSystem Λ) (hl : l ∈ Λ) :
    img Λ {x | RelP (Ivl Λ l) x} ∈ CLines Λ ∧ Sum.inl ⁻¹' img Λ {x | RelP (Ivl Λ l) x} = l := by
  have hP := hΛ.ivSys hl
  have hsing : ∀ c ∈ l, Ivl Λ l {c} := fun c hc => Or.inl ⟨c, hc, rfl⟩
  constructor
  · refine ⟨l, hl, _, fun x hx => hx, ?_, fun x _ z _ y hy _ => hy, rfl⟩
    obtain ⟨a, ha, b, hb, hab⟩ := hΛ.two l hl
    refine ⟨pt (Ivl Λ l) a, pt_isRel hP (hsing a ha), pt (Ivl Λ l) b, pt_isRel hP (hsing b hb),
      fun h => hab ?_⟩
    have : {a} ∈ pt (Ivl Λ l) b := h ▸ ⟨hsing a ha, rfl⟩
    exact (mem_singleton_iff.1 this.2).symm
  · ext c
    constructor
    · rintro ⟨x, hx, h⟩
      exact ((RelP.ivl hx) _ (inc_inl_iff.1 h)).subset rfl
    · exact fun hc => ⟨pt (Ivl Λ l) c, pt_isRel hP (hsing c hc), inc_inl_iff.2 ⟨hsing c hc, rfl⟩⟩

/-- Theorem 1 (d): gaps `x` of `l` and `y` of `m` give the same point of the completed space
exactly when a closed line, a segment of both, is an interval of both on which they restrict
to the same relation. -/
theorem IsLineSystem.same_point_iff (hΛ : IsLineSystem Λ) (hl : l ∈ Λ)
    {x y : Set (Set S)} (hx : RelP (Ivl Λ l) x) (hy : RelP (Ivl Λ m) y) (hgx : ∀ p, {p} ∉ x)
    (hgy : ∀ p, {p} ∉ y) :
    (∃ p, Inc Λ x p ∧ Inc Λ y p) ↔
      ∃ t, IsClosedLine Λ t ∧ t ⊆ l ∧ t ⊆ m ∧ t ∈ x ∧ t ∈ y ∧ restr x t = restr y t := by
  constructor
  · rintro ⟨p, hxp, hyp⟩
    rcases hxp with ⟨q, hq, -⟩ | ⟨-, ⟨⟨r, u⟩, hq⟩, hr, hu, rfl⟩
    · exact absurd hq (hgx q)
    · rcases hyp with ⟨q', hq', -⟩ | ⟨-, ⟨⟨r', u'⟩, hq'⟩, hr', hu', h⟩
      · exact absurd hq' (hgy q')
      · simp only at hr hu hr' hu'
        subst hu hu'
        rw [Sum.inr.injEq] at h
        obtain ⟨t, ht, h1, h2, h3, h4, h5⟩ := hΛ.pEq_of_eq h
        simp only at h1 h2 h3 h4 h5
        rw [restr_restr h1, restr_restr h2] at h5
        exact ⟨t, ht, h1.trans (hx.ivl _ hr).subset, h2.trans (hy.ivl _ hr').subset, h3.1, h4.1,
          h5⟩
  · rintro ⟨t, ht, -, -, htx, hty, hres⟩
    exact ⟨Sum.inr (Quot.mk _ ⟨(t, restr x t), hΛ.pseg_of hl hx hgx htx⟩),
      inc_gap hgx _ htx rfl, inc_gap hgy _ hty hres⟩

/-- Theorem 1 (e): the completed space has no gaps, so completing again adds no points. -/
theorem IsLineSystem.no_gaps (hΛ : IsLineSystem Λ) : IsEmpty (PSeg (CLines Λ)) :=
  ⟨fun ⟨⟨_, _⟩, hr, hy, hgap⟩ =>
    let ⟨p, hp⟩ := hΛ.complete_cLines hr.1 hy
    hgap p hp⟩

theorem IsLineSystem.inl_bijective (hΛ : IsLineSystem Λ) :
    Function.Bijective (Sum.inl : Comp Λ → Comp (CLines Λ)) := by
  refine ⟨Sum.inl_injective, fun p => ?_⟩
  rcases p with p | g
  · exact ⟨p, rfl⟩
  · induction g using Quot.ind with
    | mk q => exact (hΛ.no_gaps.false q).elim

/-- Theorem 1 (e), structural part. Under the canonical bijection, line
membership is preserved and reflected on the second completion. -/
theorem IsLineSystem.cLines_twice_iff (hΛ : IsLineSystem Λ) (hd : IsDense Λ)
    (A : Set (Comp (CLines Λ))) :
    A ∈ CLines (CLines Λ) ↔ Sum.inl ⁻¹' A ∈ CLines Λ := by
  have hc := hΛ.isLineSystem_cLines
  constructor
  · exact fun hA => hc.inl_preimage_mem (hΛ.isDense_cLines hd) hA
  · intro hA
    obtain ⟨hL, heq⟩ := hc.line_arises hA
    have hinj : Function.Injective
        (fun B : Set (Comp (CLines Λ)) => (Sum.inl : Comp Λ → Comp (CLines Λ)) ⁻¹' B) := by
      intro B D hBD
      apply Set.ext
      intro p
      obtain ⟨q, rfl⟩ := hΛ.inl_bijective.2 p
      exact Set.ext_iff.mp hBD q
    rw [← hinj heq]
    exact hL

end LinearStructures
