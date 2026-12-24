import LinearStructures.ShareSide

/-!
# Point extensions (Section 6.4 of `linear-structures.tex`)

Proposition 6.4: two different gaps share a side exactly when some line of the completed space
has the two of them as point extensions at one end.
-/

namespace LinearStructures

open Set

variable {S : Type*} {Λ : Set (Set S)} {l m : Set S} {x y : Set (Set S)}

/-- The relations on `l` between the point `p` and the relation `x`. -/
def upTo (Λ : Set (Set S)) (l : Set S) (p : S) (x : Set (Set S)) : Set (Set (Set S)) :=
  {u | RelP (Ivl Λ l) u ∧ Bet (pt (Ivl Λ l) p) u x}

/-- The relation of a point of the line. -/
theorem IsLineSystem.ptRel (hΛ : IsLineSystem Λ) (hl : l ∈ Λ) {p : S} (hp : p ∈ l) :
    RelP (Ivl Λ l) (pt (Ivl Λ l) p) := pt_isRel (hΛ.ivSys hl) (Or.inl ⟨p, hp, rfl⟩)

theorem singleton_mem_ptI {p : S} (hp : p ∈ l) : {p} ∈ pt (Ivl Λ l) p := ⟨Or.inl ⟨p, hp, rfl⟩, rfl⟩

theorem mem_side_iff_bet (hx : RelP (Ivl Λ l) x) {p q : S} (hq : q ∈ l) :
    q ∈ side l p x ↔ Bet (pt (Ivl Λ l) p) (pt (Ivl Λ l) q) x :=
  ⟨fun h I hI hI' => ⟨hI.1, h.2 I hI' hI.2⟩, fun h => ⟨hq, fun I hI hp => (h I ⟨hx.ivl I hI, hp⟩ hI).2⟩⟩

/-- An order of the line in which `upTo` is an order interval. -/
theorem IsLineSystem.upTo_ord (hΛ : IsLineSystem Λ) (hl : l ∈ Λ) (hx : IsGapOf Λ l x) {p : S}
    (hp : p ∈ l) : ∃ o : LinearOrder S, @OrdLine S o Λ l ∧ @RLt S o (pt (Ivl Λ l) p) x ∧
      ∀ u, RelP (Ivl Λ l) u →
        (Bet (pt (Ivl Λ l) p) u x ↔ ¬ @RLt S o u (pt (Ivl Λ l) p) ∧ ¬ @RLt S o x u) := by
  obtain ⟨o, ho, h⟩ := hΛ.exists_ord_low hl hx hp
  have hlt : RLt (pt (Ivl Λ l) p) x := by
    obtain ⟨I, hI, h⟩ := h
    exact ⟨{p}, singleton_mem_ptI hp, I, hI, fun a ha b hb => by
      rw [mem_singleton_iff.1 ha]; exact h b hb⟩
  refine ⟨o, ho, hlt, fun u hu => ?_⟩
  have hp' := hΛ.ptRel hl hp
  have hx' := hx.1
  rw [ho.ivl_eq] at hu hp' hx' hlt ⊢
  rw [bet_iff hp' hu hx']
  constructor
  · rintro (h | h)
    · exact h
    · exact (h.1 (rlt_of_not_rlt_of_rlt hu hp' h.2 hlt)).elim
  · exact Or.inl

theorem IsLineSystem.upTo_conv (hΛ : IsLineSystem Λ) (hl : l ∈ Λ) (hx : IsGapOf Λ l x) {p : S}
    (hp : p ∈ l) : ConvRel Λ l (upTo Λ l p x) ∧ ConvRel Λ l (upTo Λ l p x \ {x}) := by
  obtain ⟨o, ho, hlt, h⟩ := hΛ.upTo_ord hl hx hp
  have hp' := hΛ.ptRel hl hp
  have hx' := hx.1
  have key : ∀ u ∈ upTo Λ l p x, ∀ w ∈ upTo Λ l p x, ∀ v, RelP (Ivl Λ l) v → Bet u v w →
      ¬ RLt w u → v ∈ upTo Λ l p x ∧ (w ≠ x → v ≠ x) := by
    rintro u ⟨hu, hu'⟩ w ⟨hw, hw'⟩ v hv hb hle
    have hu' := (h u hu).1 hu'
    have hw' := (h w hw).1 hw'
    refine ⟨⟨hv, (h v hv).2 ?_⟩, ?_⟩
    all_goals
      clear h
      rw [ho.ivl_eq] at hu hw hv hp' hx' hu' hw'
      have hb' : ¬ RLt v u ∧ ¬ RLt w v := by
        rcases (bet_iff hu hv hw).1 hb with h | h
        · exact h
        · by_cases huw : u = w
          · subst huw; exact h
          · rcases rlt_trichotomy hu hw huw with h1 | h1
            · exact (h.1 (rlt_of_not_rlt_of_rlt hv hu h.2 h1)).elim
            · exact (hle h1).elim
    · rw [ho.ivl_eq]
      exact ⟨not_rlt_trans hp' hu hu'.1 hb'.1, not_rlt_trans hv hw hb'.2 hw'.2⟩
    · rintro hwx rfl
      rcases rlt_trichotomy hw hx' hwx with h1 | h1
      · exact hb'.2 h1
      · exact hw'.2 h1
  have key' : ∀ u ∈ upTo Λ l p x, ∀ w ∈ upTo Λ l p x, ∀ v, RelP (Ivl Λ l) v → Bet u v w →
      v ∈ upTo Λ l p x ∧ (u ≠ x → w ≠ x → v ≠ x) := by
    intro u hu w hw v hv hb
    by_cases hle : RLt w u
    · have h1 := key w hw u hu v hv (bet_symm hb) (by
        have h1 := hu.1
        have h2 := hw.1
        rw [ho.ivl_eq] at h1 h2
        exact rlt_asymm h2 h1 hle)
      exact ⟨h1.1, fun h _ => h1.2 h⟩
    · have h1 := key u hu w hw v hv hb hle
      exact ⟨h1.1, fun _ h => h1.2 h⟩
  exact ⟨fun u hu w hw v hv hb => (key' u hu w hw v hv hb).1, fun u hu w hw v hv hb =>
    ⟨(key' u hu.1 w hw.1 v hv hb).1, (key' u hu.1 w hw.1 v hv hb).2 hu.2 hw.2⟩⟩

/-- The side of a gap has a second point. -/
theorem IsLineSystem.exists_side_ne (hΛ : IsLineSystem Λ) (hl : l ∈ Λ) (hx : IsGapOf Λ l x) {p : S}
    (hp : p ∈ l) {t : Set S} (ht : ∃ I ∈ x, ∀ q ∈ I, q ∉ t) : ∃ q ∈ side l p x, q ∉ t := by
  obtain ⟨I, hI, h⟩ := ht
  obtain ⟨q, hq, hqI⟩ := hΛ.side_meets hl hx hp hI
  exact ⟨q, hq, h q hqI⟩

theorem self_mem_side {p : S} (hp : p ∈ l) : p ∈ side l p x := ⟨hp, fun _ _ h => h⟩

/-- A gap differs from each point. -/
theorem exists_omit (hx : IsGapOf Λ l x) {p : S}
    (hp : p ∈ l) : ∃ I ∈ x, ∀ q ∈ I, q ∉ ({p} : Set S) := by
  by_contra hcon
  push Not at hcon
  refine hx.2 p (hx.1.closed _ (Or.inl ⟨p, hp, rfl⟩) fun J hJ => ?_)
  obtain ⟨q, hq, h⟩ := hcon J hJ
  exact ⟨q, h, hq⟩

theorem IsLineSystem.upTo_nontrivial (hΛ : IsLineSystem Λ) (hl : l ∈ Λ) (hx : IsGapOf Λ l x)
    {p : S} (hp : p ∈ l) : (upTo Λ l p x \ {x}).Nontrivial := by
  have hne : ∀ q ∈ l, pt (Ivl Λ l) q ≠ x := fun q hq h => hx.2 q (h ▸ singleton_mem_ptI hq)
  obtain ⟨q, hq, hqp⟩ := hΛ.exists_side_ne hl hx hp (exists_omit hx hp)
  refine ⟨_, ⟨⟨hΛ.ptRel hl hp, (mem_side_iff_bet hx.1 hp).1 (self_mem_side hp)⟩, hne p hp⟩,
    _, ⟨⟨hΛ.ptRel hl hq.1, (mem_side_iff_bet hx.1 hq.1).1 hq⟩, hne q hq.1⟩, fun e => hqp ?_⟩
  exact ((e ▸ singleton_mem_ptI hp : {p} ∈ pt (Ivl Λ l) q).2 : q ∈ ({p} : Set S))

/-- A relation of one line between `p` and the gap is a relation of the other line, when the
sides agree. -/
theorem IsLineSystem.upTo_transfer (hΛ : IsLineSystem Λ) (hd : IsDense Λ) (hl : l ∈ Λ) (hm : m ∈ Λ)
    (hx : IsGapOf Λ l x) (hy : IsGapOf Λ m y) {p : S} (hp : p ∈ l)
    (h : side l p x = side m p y) {u : Set (Set S)} (hu : u ∈ upTo Λ l p x \ {x}) {ζ : Comp Λ}
    (hζ : Inc Λ u ζ) : ∃ u' ∈ upTo Λ m p y \ {y}, Inc Λ u' ζ := by
  obtain ⟨⟨hu, hbet⟩, hux⟩ := hu
  by_cases hroot : ∃ q, {q} ∈ u
  · obtain ⟨q, hq⟩ := hroot
    have hql : q ∈ l := (hu.ivl _ hq).subset rfl
    have e := hu.eq_pt (hΛ.ivSys hl) hq
    have hqs : q ∈ side l p x := (mem_side_iff_bet hx.1 hql).2 (e ▸ hbet)
    have hqm := h ▸ hqs
    refine ⟨pt (Ivl Λ m) q, ⟨⟨hΛ.ptRel hm hqm.1, (mem_side_iff_bet hy.1 hqm.1).1 hqm⟩,
      fun e => hy.2 q (e ▸ singleton_mem_ptI hqm.1)⟩, ?_⟩
    rw [hΛ.inc_unique hl hu hζ (Or.inl ⟨q, hq, rfl⟩)]
    exact Or.inl ⟨q, singleton_mem_ptI hqm.1, rfl⟩
  push Not at hroot
  obtain ⟨o, ho, hlt, hb⟩ := hΛ.upTo_ord hl hx hp
  have hbet' := (hb u hu).1 hbet
  have hx' := hx.1
  have hu' := hu
  have hp' := hΛ.ptRel hl hp
  rw [ho.ivl_eq] at hx' hu' hp' hbet' hlt
  have hux' : RLt u x := (rlt_trichotomy hu' hx' hux).resolve_right hbet'.2
  have hpu : RLt (pt (Iv l) p) u := (rlt_trichotomy hp' hu' fun e =>
    hroot p (e ▸ singleton_mem_pt hp)).resolve_right hbet'.1
  obtain ⟨q, hq, hq1, hq2⟩ := exists_pt_between (hd.ord hl ho) hu' hx' hux'
  have hpq : p < q := (rlt_pt_iff hp hq).1 (rlt_trans hu' hpu hq1)
  have htu : Icc p q ∩ l ∈ u := (mem_iff_between hu' hp hq hpq.le).2
    ⟨rlt_asymm hp' hu' hpu, rlt_asymm hu' (pt_rel hq) hq1⟩
  have hlowq : Low x q := by
    obtain ⟨I, hI, J, hJ, h⟩ := hq2
    exact ⟨J, hJ, h q hI.2⟩
  have hlowp : Low x p := hlowq.mono hpq.le
  have htR : Icc p q ∩ l ⊆ side l p x := fun c hc =>
    (mem_side_iff hx' hx.2 hp hlowp).2 ⟨hc.2, hc.1.1, hlowq.mono hc.1.2⟩
  have htc := hΛ.closedLine_of_mem_gap hl hu hroot htu
  have htm : Icc p q ∩ l ⊆ m := fun c hc => (h ▸ htR hc : c ∈ side m p y).1
  obtain ⟨h1, h2, _, h4⟩ := hΛ.inc_transfer hm hl htc htm hu htu
  refine ⟨_, ⟨⟨h1, fun I hI hIy => h1.cons _ h2 I hI.1 fun c hc =>
    (h ▸ htR hc : c ∈ side m p y).2 I hIy hI.2⟩, fun e => ?_⟩, h4 ζ hζ⟩
  rw [mem_singleton_iff] at e
  rw [e] at h2
  obtain ⟨J, hJ, hJ'⟩ := hlowq
  obtain ⟨r, hr, hrt⟩ := hΛ.exists_side_ne hl hx hp (t := Icc p q ∩ l)
    ⟨J, hJ, fun r hr hrt => (hJ' r hr).not_ge hrt.1.2⟩
  exact hrt ((h ▸ hr : r ∈ side m p y).2 _ h2 ⟨⟨le_rfl, hpq.le⟩, hp⟩)

/-- The image of the relations from `p` to the gap is a closed line of the completed space. -/
theorem IsLineSystem.upTo_joins (hΛ : IsLineSystem Λ) (hl : l ∈ Λ) (hx : IsGapOf Λ l x)
    {p : S} (hp : p ∈ l) {ξ : Comp Λ} (hξ : Inc Λ x ξ) :
    img Λ (upTo Λ l p x \ {x}) ∈ CLines Λ ∧ ξ ∉ img Λ (upTo Λ l p x \ {x}) ∧
      insert ξ (img Λ (upTo Λ l p x \ {x})) = img Λ (upTo Λ l p x) ∧
      Joins (CLines Λ) (img Λ (upTo Λ l p x)) (Sum.inl p) ξ := by
  have hxu : x ∈ upTo Λ l p x := ⟨hx.1, fun _ _ h => h⟩
  have hpu : pt (Ivl Λ l) p ∈ upTo Λ l p x := ⟨hΛ.ptRel hl hp, fun _ h _ => h⟩
  have hc := hΛ.upTo_conv hl hx hp
  have hnt := hΛ.upTo_nontrivial hl hx hp
  have hpi : Inc Λ (pt (Ivl Λ l) p) (Sum.inl p) := Or.inl ⟨p, singleton_mem_ptI hp, rfl⟩
  have hne : pt (Ivl Λ l) p ≠ x := fun e => hx.2 p (e ▸ singleton_mem_ptI hp)
  have hJ : ∀ u ∈ upTo Λ l p x, RelP (Ivl Λ l) u := fun u hu => hu.1
  have hL : img Λ (upTo Λ l p x) ∈ CLines Λ :=
    ⟨l, hl, _, hJ, hnt.mono sdiff_subset, hc.1, rfl⟩
  refine ⟨⟨l, hl, _, fun u (hu : u ∈ upTo Λ l p x \ {x}) => hu.1.1, hnt, hc.2, rfl⟩, ?_, ?_, hL, ⟨_, hpu, hpi⟩, ⟨x, hxu, hξ⟩,
    ?_, ?_⟩
  · rintro ⟨u, hu, h⟩
    exact hu.2 (hΛ.inc_injective hl hu.1.1 hx.1 h hξ)
  · ext ζ
    constructor
    · rintro (rfl | ⟨u, hu, h⟩)
      exacts [⟨x, hxu, hξ⟩, ⟨u, hu.1, h⟩]
    · rintro ⟨u, hu, h⟩
      by_cases e : u = x
      · subst e; exact Or.inl (hΛ.inc_unique hl hx.1 h hξ)
      · exact Or.inr ⟨u, ⟨hu, e⟩, h⟩
  · rintro rfl
    exact hx.2 p (inc_inl_iff.1 hξ)
  · refine Subset.antisymm (fun ζ hζ => ⟨hζ, ?_⟩) between_subset
    rintro M ⟨l', hl', K, hK, _, hKc, rfl⟩ hM h1 h2
    obtain ⟨u, hu, h⟩ := hζ
    exact hΛ.sub_convex hl hl' hJ hK hKc hM hpu hu hxu hu.2 hpi hξ h h1 h2

/-- The old points of a line of the completed space that ends at `p` and at a gap. -/
theorem IsLineSystem.exists_line_side (hΛ : IsLineSystem Λ) {L : Set (Comp Λ)} {p : S} {ξ : Comp Λ}
    (hξ : ∀ q, ξ ≠ Sum.inl q) (hj : Joins (CLines Λ) (insert ξ L) (Sum.inl p) ξ) :
    ∃ l ∈ Λ, ∃ x, IsGapOf Λ l x ∧ Inc Λ x ξ ∧ p ∈ l ∧ side l p x = {c | Sum.inl c ∈ L} := by
  obtain ⟨⟨l, hl, J, hJ, hJ2, hJc, e⟩, h1, h2, -, h3⟩ := hj
  rw [e] at h1 h2
  obtain ⟨u, hu, hup⟩ := h1
  obtain ⟨x, hx, hxξ⟩ := h2
  have hpu := inc_inl_iff.1 hup
  have hp : p ∈ l := ((hJ u hu).ivl _ hpu).subset rfl
  have hxg : IsGapOf Λ l x := ⟨hJ x hx, fun q hq =>
    hξ q (hΛ.inc_unique hl (hJ x hx) hxξ (inc_inl_iff.2 hq))⟩
  have eu : u = pt (Ivl Λ l) p := (hJ u hu).eq_pt (hΛ.ivSys hl) hpu
  refine ⟨l, hl, x, hxg, hxξ, hp, ?_⟩
  ext c
  constructor
  · intro hc
    have h4 : pt (Ivl Λ l) c ∈ J := hJc u hu x hx _ (hΛ.ptRel hl hc.1)
      (eu ▸ (mem_side_iff_bet hxg.1 hc.1).1 hc)
    have h5 : (Sum.inl c : Comp Λ) ∈ insert ξ L := by
      rw [e]; exact ⟨_, h4, inc_inl_iff.2 (singleton_mem_ptI hc.1)⟩
    exact h5.resolve_left fun h => hξ c h.symm
  · intro hc
    have hc' : (Sum.inl c : Comp Λ) ∈ insert ξ L := Or.inr hc
    obtain ⟨h4, _, _, h5⟩ := hΛ.upTo_joins hl hxg hp hxξ
    have hsub : img Λ (upTo Λ l p x) ⊆ insert ξ L := by
      rw [e]
      rintro ζ ⟨w, hw, h⟩
      exact ⟨w, hJc u hu x hx w hw.1 (eu ▸ hw.2), h⟩
    rw [h3] at hc'
    obtain ⟨w, hw, h⟩ := hc'.2 _ h5.1 hsub h5.2.1 h5.2.2.1
    have h6 := inc_inl_iff.1 h
    have hcl : c ∈ l := (hw.1.ivl _ h6).subset rfl
    exact (mem_side_iff_bet hxg.1 hcl).2 (hw.1.eq_pt (hΛ.ivSys hl) h6 ▸ hw.2)

/-- Two descriptions of one gap have the same sides near the gap. -/
theorem side_eq_of_restr {l l' : Set S} {x x' : Set (Set S)} {t : Set S} (htl : t ⊆ l)
    (htl' : t ⊆ l') {P P' : Set S → Prop} (hx : RelP P x) (hx' : RelP P' x') (ht : t ∈ x)
    (ht' : t ∈ x') (h : restr x t = restr x' t) {q : S} (hq : q ∈ t) :
    side l q x = side l' q x' := by
  have key : ∀ {l l' : Set S} {x x' : Set (Set S)} {P : Set S → Prop}, t ⊆ l' → RelP P x' →
      t ∈ x → t ∈ x' → restr x t = restr x' t → side l q x ⊆ side l' q x' := by
    intro l l' x x' P h1 h2 h3 h4 h5 c hc
    have hct := hc.2 t h3 hq
    refine ⟨h1 hct, fun I hI hqI => ?_⟩
    have h6 : I ∩ t ∈ restr x t := h5 ▸ ⟨h2.inter I hI t h4, inter_subset_right⟩
    exact (hc.2 _ h6.1 ⟨hqI, hq⟩).1
  exact (key htl' hx' ht ht' h).antisymm (key htl hx ht' ht h.symm)

/-- Proposition 6.4: two different gaps share a side exactly when a line `L` of the completed
space has both of them as point extensions at one end, the other end being an old point. -/
theorem IsLineSystem.point_extension_iff (hΛ : IsLineSystem Λ) (hs : Straight Λ) (hd : IsDense Λ)
    (hl : l ∈ Λ) (hm : m ∈ Λ) (hx : IsGapOf Λ l x) (hy : IsGapOf Λ m y) {ξ η : Comp Λ}
    (hξ : Inc Λ x ξ) (hη : Inc Λ y η) :
    ShareSide l m x y ↔ ∃ p : S, ∃ L ∈ CLines Λ, ξ ∉ L ∧ η ∉ L ∧
      Joins (CLines Λ) (insert ξ L) (Sum.inl p) ξ ∧ Joins (CLines Λ) (insert η L) (Sum.inl p) η := by
  constructor
  · rintro ⟨p, hp, hp', h⟩
    obtain ⟨h1, h2, h3, h4⟩ := hΛ.upTo_joins hl hx hp hξ
    obtain ⟨_, k2, k3, k4⟩ := hΛ.upTo_joins hm hy hp' hη
    have e : img Λ (upTo Λ l p x \ {x}) = img Λ (upTo Λ m p y \ {y}) := by
      ext ζ
      constructor
      · rintro ⟨u, hu, hζ⟩; exact hΛ.upTo_transfer hd hl hm hx hy hp h hu hζ
      · rintro ⟨u, hu, hζ⟩; exact hΛ.upTo_transfer hd hm hl hy hx hp' h.symm hu hζ
    refine ⟨p, _, h1, h2, ?_, by rw [h3]; exact h4, ?_⟩
    · rw [e]; exact k2
    · rw [e, k3]; exact k4
  · rintro ⟨p, L, _, -, -, h3, h4⟩
    have hξ' : ∀ q, ξ ≠ Sum.inl q := by rintro q rfl; exact hx.2 q (inc_inl_iff.1 hξ)
    have hη' : ∀ q, η ≠ Sum.inl q := by rintro q rfl; exact hy.2 q (inc_inl_iff.1 hη)
    obtain ⟨l', hl', x', hx', hxi, hp, e1⟩ := hΛ.exists_line_side hξ' h3
    obtain ⟨m', hm', y', hy', hyi, hp', e2⟩ := hΛ.exists_line_side hη' h4
    have hside := e1.trans e2.symm
    obtain ⟨t, _, a1, a2, a3, a4, a5⟩ := (hΛ.same_point_iff hl hx.1 hx'.1 hx.2 hx'.2).1 ⟨ξ, hξ, hxi⟩
    obtain ⟨t', _, b1, b2, b3, b4, b5⟩ := (hΛ.same_point_iff hm hy.1 hy'.1 hy.2 hy'.2).1 ⟨η, hη, hyi⟩
    obtain ⟨q, hq, hqt⟩ := hΛ.side_meets hl' hx' hp a4
    obtain ⟨r, hr, hrt⟩ := hΛ.side_meets hm' hy' hp' b4
    have key : ∀ q ∈ side l' p x', q ∈ t → q ∈ t' → ShareSide l m x y := fun q hq h h' =>
      ⟨q, a1 h, b1 h', by
        rw [side_eq_of_restr a1 a2 hx.1 hx'.1 a3 a4 a5 h,
          side_eq_of_restr b1 b2 hy.1 hy'.1 b3 b4 b5 h',
          hΛ.side_tail_eq hs hl' hm' hx' hy' hp hp' hside hq]⟩
    have hr' : r ∈ side l' p x' := hside ▸ hr
    rcases hΛ.side_total hl' hx' hp hq hr' with h | h
    · rw [hΛ.side_tail_eq hs hl' hm' hx' hy' hp hp' hside hr'] at h
      exact key q hq hqt (h.2 t' b4 hrt)
    · exact key r hr' (h.2 t a4 hqt) hrt

end LinearStructures
