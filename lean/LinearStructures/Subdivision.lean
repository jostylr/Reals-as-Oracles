import LinearStructures.OneLine

/-!
# Subdividing a discrete line (Proposition 3.3 of `linear-structures.tex`)

The points and the links of a discrete line form a discrete line again, and repeating the step
without end gives a dense line.
-/

namespace LinearStructures

open Set

variable {Q : Type*} [LinearOrder Q]

/-- The points of `Q`, written `(a, false)`, and the links of `Q`, written `(a, true)` for the link
of `a` with its successor. -/
def Subdiv (Q : Type*) [LinearOrder Q] : Type _ :=
  {p : Q ×ₗ Bool // (ofLex p).2 = true → ∃ b, (ofLex p).1 ⋖ b}

noncomputable instance : LinearOrder (Subdiv Q) :=
  inferInstanceAs (LinearOrder {p : Q ×ₗ Bool // (ofLex p).2 = true → ∃ b, (ofLex p).1 ⋖ b})

namespace Subdiv

/-- An old point. -/
def old (a : Q) : Subdiv Q := ⟨toLex (a, false), by simp⟩

/-- The link of `a` and its successor `b`. -/
def link {a b : Q} (h : a ⋖ b) : Subdiv Q := ⟨toLex (a, true), fun _ => ⟨b, h⟩⟩

theorem cases (p : Subdiv Q) : (∃ a, p = old a) ∨ ∃ (a b : Q) (h : a ⋖ b), p = link h := by
  obtain ⟨⟨a, c⟩, h⟩ := p
  cases c
  · exact Or.inl ⟨a, rfl⟩
  · obtain ⟨b, hb⟩ := h rfl
    exact Or.inr ⟨a, b, hb, rfl⟩

theorem lt_iff {p q : Subdiv Q} : p < q ↔ (ofLex p.1).1 < (ofLex q.1).1 ∨
    (ofLex p.1).1 = (ofLex q.1).1 ∧ (ofLex p.1).2 < (ofLex q.1).2 := Prod.Lex.lt_iff

/-- The old points keep their order, hence their betweenness. -/
theorem old_lt_old {a b : Q} : old a < old b ↔ a < b := by
  rw [lt_iff]; simp [old]

theorem old_injective : Function.Injective (old : Q → Subdiv Q) := by
  intro a b h
  by_contra hne
  rcases lt_or_gt_of_ne hne with h1 | h1
  · exact (h ▸ old_lt_old.2 h1).false
  · exact (h ▸ old_lt_old.2 h1).false

theorem fst_le {p q : Subdiv Q} (h : p ≤ q) : (ofLex p.1).1 ≤ (ofLex q.1).1 := by
  by_contra hcon
  exact h.not_gt (lt_iff.2 (Or.inl (not_le.1 hcon)))

/-- A link is next to its first point. -/
theorem old_covBy_link {a b : Q} (h : a ⋖ b) : old a ⋖ link h := by
  refine ⟨lt_iff.2 (Or.inr ⟨rfl, by simp [old, link]⟩), fun p h1 h2 => ?_⟩
  have e : (ofLex p.1).1 = a := le_antisymm (fst_le h2.le) (fst_le h1.le)
  rcases lt_iff.1 h1 with h3 | ⟨_, h3⟩
  · exact (h3.trans_eq e).false
  rcases lt_iff.1 h2 with h4 | ⟨_, h4⟩
  · exact (e.symm.trans_lt h4).false
  simp only [old, link, ofLex_toLex] at h3 h4
  cases h5 : (ofLex p.1).2 <;> simp [h5] at h3 h4

/-- A link is next to its second point. -/
theorem link_covBy_old {a b : Q} (h : a ⋖ b) : link h ⋖ old b := by
  refine ⟨lt_iff.2 (Or.inl h.lt), fun p h1 h2 => ?_⟩
  have h3 : a ≤ (ofLex p.1).1 := fst_le h1.le
  rcases h3.lt_or_eq with h4 | h4
  · have h5 : (ofLex p.1).1 = b := le_antisymm (fst_le h2.le) (not_lt.1 (h.2 h4))
    rcases lt_iff.1 h2 with h6 | ⟨_, h6⟩
    · exact (h5.symm.trans_lt h6).false
    · exact absurd h6 (by simp [old])
  · rcases lt_iff.1 h1 with h6 | ⟨_, h6⟩
    · exact (h6.trans_eq h4.symm).false
    · exact absurd h6 (by simp [link])

/-- The subdivision is discrete. -/
theorem finite_Icc (hfin : ∀ a b : Q, (Icc a b).Finite) (p q : Subdiv Q) : (Icc p q).Finite := by
  have h := ((hfin (ofLex p.1).1 (ofLex q.1).1).prod (finite_univ (α := Bool)))
  refine Finite.of_finite_image (f := fun r : Subdiv Q => ofLex r.1) (h.subset ?_) ?_
  · rintro _ ⟨r, hr, rfl⟩; exact ⟨⟨fst_le hr.1, fst_le hr.2⟩, mem_univ _⟩
  · intro r _ s _ h; exact Subtype.ext (ofLex.injective h)

open Classical in
/-- The prime interval filter of a point or a link. -/
noncomputable def filter (p : Subdiv Q) : Set (Set Q) :=
  if h : (ofLex p.1).2 = true then linkFilter (ofLex p.1).1 (p.2 h).choose
  else pointFilter (ofLex p.1).1

theorem filter_old (a : Q) : filter (old a) = pointFilter a := by simp [filter, old]

theorem filter_link {a b : Q} (h : a ⋖ b) : filter (link h) = linkFilter a b := by
  have h1 : (ofLex (link h).1).2 = true := rfl
  have h2 : a ⋖ ((link h).2 h1).choose := ((link h).2 h1).choose_spec
  rw [filter, dite_eq_left h1, h2.unique_right h]; rfl

/-- The new line is the set of prime interval filters of the old one. -/
theorem filter_bijective (hfin : ∀ a b : Q, (Icc a b).Finite) :
    Function.Injective (filter (Q := Q)) ∧ range (filter (Q := Q)) = {x | IsPrime x} := by
  constructor
  · intro p q h
    rcases cases p with ⟨a, rfl⟩ | ⟨a, b, hab, rfl⟩ <;> rcases cases q with ⟨c, rfl⟩ | ⟨c, d, hcd, rfl⟩
    · rw [filter_old, filter_old] at h
      have : ({a} : Set Q) ∈ pointFilter c := h ▸ ⟨isIvl_singleton a, rfl⟩
      rw [mem_singleton_iff.1 this.2]
    · rw [filter_old, filter_link] at h
      exact (not_closed_linkFilter hcd.lt (h ▸ (isRel_pointFilter a).2)).elim
    · rw [filter_old, filter_link] at h
      exact (not_closed_linkFilter hab.lt (h ▸ (isRel_pointFilter c).2)).elim
    · rw [filter_link, filter_link] at h
      have h1 : Icc a b ∈ linkFilter c d :=
        h ▸ ⟨isIvl_Icc hab.le, left_mem_Icc.2 hab.le, right_mem_Icc.2 hab.le⟩
      have h2 : Icc c d ∈ linkFilter a b :=
        h ▸ ⟨isIvl_Icc hcd.le, left_mem_Icc.2 hcd.le, right_mem_Icc.2 hcd.le⟩
      obtain rfl : a = c := le_antisymm h1.2.1.1 h2.2.1.1
      rfl
  · ext x
    constructor
    · rintro ⟨p, rfl⟩
      rcases cases p with ⟨a, rfl⟩ | ⟨a, b, hab, rfl⟩
      · rw [filter_old]; exact (isRel_pointFilter a).isPrime
      · rw [filter_link]; exact isPrime_linkFilter hab
    · intro hx
      rcases hx.point_or_link hfin with ⟨p, rfl⟩ | ⟨a, b, hab, rfl⟩
      · exact ⟨old p, filter_old p⟩
      · exact ⟨link hab, filter_link hab⟩

end Subdiv

/-- The repeated subdivisions. -/
noncomputable def Iter (Q : Type*) [LinearOrder Q] : ℕ → LinOrd
  | 0 => .of Q
  | k + 1 => .of (Subdiv (Iter Q k))

theorem Iter.finite (hfin : ∀ a b : Q, (Icc a b).Finite) :
    ∀ (k : ℕ) (a b : Iter Q k), (Icc a b).Finite
  | 0 => hfin
  | k + 1 => Subdiv.finite_Icc (Iter.finite hfin k)

/-- Proposition 3.3: a linear order that is the increasing union of the repeated subdivisions of
a discrete line is dense. -/
theorem Iter.dense_union (hfin : ∀ a b : Q, (Icc a b).Finite) {P : Type*} [LinearOrder P]
    (f : ∀ k, Iter Q k → P) (hf : ∀ k, StrictMono (f k))
    (hc : ∀ k (a : Iter Q k), f (k + 1) (Subdiv.old a) = f k a) (hu : ∀ p, ∃ k a, f k a = p) :
    DenselyOrdered P := by
  have up : ∀ k m (a : Iter Q k), ∃ a' : Iter Q (k + m), f (k + m) a' = f k a := by
    intro k m a
    induction m with
    | zero => exact ⟨a, rfl⟩
    | succ m ih => obtain ⟨a', h⟩ := ih; exact ⟨Subdiv.old a', (hc _ a').trans h⟩
  refine ⟨fun p q hpq => ?_⟩
  obtain ⟨i, a, rfl⟩ := hu p
  obtain ⟨j, b, rfl⟩ := hu q
  obtain ⟨a', ha⟩ := up i j a
  obtain ⟨b', hb⟩ := up j i b
  obtain ⟨b'', hb'⟩ : ∃ b'' : Iter Q (i + j), f (i + j) b'' = f j b := by
    rw [add_comm]; exact ⟨b', hb⟩
  rw [← ha, ← hb'] at hpq ⊢
  have hlt := (hf (i + j)).lt_iff_lt.1 hpq
  -- a next point after `a'`
  have hfin' := Iter.finite hfin (i + j) a' b''
  obtain ⟨c, ⟨hc1, hc2⟩, hmin⟩ := (hfin'.subset Ioc_subset_Icc_self).exists_minimal
    (s := Ioc a' b'') ⟨b'', hlt, le_rfl⟩
  have hcov : a' ⋖ c := ⟨hc1, fun d h1 h2 =>
    h2.not_ge (hmin ⟨h1, h2.le.trans hc2⟩ h2.le)⟩
  refine ⟨f (i + j + 1) (Subdiv.link hcov), ?_, ?_⟩
  · rw [← hc]; exact hf _ (Subdiv.old_covBy_link hcov).lt
  · refine lt_of_lt_of_le ?_ ((hf _).monotone hc2)
    rw [← hc]; exact hf _ (Subdiv.link_covBy_old hcov).lt

open Classical in
/-- Extend a map to the links by midpoints. -/
noncomputable def Subdiv.ext (e : Q → ℚ) (p : Subdiv Q) : ℚ :=
  if h : (ofLex p.1).2 = true then (e (ofLex p.1).1 + e (p.2 h).choose) / 2 else e (ofLex p.1).1

theorem Subdiv.ext_old (e : Q → ℚ) (a : Q) : Subdiv.ext e (old a) = e a := by simp [Subdiv.ext, old]

theorem Subdiv.ext_link (e : Q → ℚ) {a b : Q} (h : a ⋖ b) :
    Subdiv.ext e (link h) = (e a + e b) / 2 := by
  have h1 : (ofLex (link h).1).2 = true := rfl
  have h2 : a ⋖ ((link h).2 h1).choose := ((link h).2 h1).choose_spec
  rw [Subdiv.ext, dite_eq_left h1, h2.unique_right h]; rfl

theorem Subdiv.ext_strictMono {e : Q → ℚ} (he : StrictMono e) : StrictMono (Subdiv.ext e) := by
  have h1 : ∀ (p : Subdiv Q) (c : Q), (ofLex p.1).1 < c →
      e (ofLex p.1).1 ≤ Subdiv.ext e p ∧ Subdiv.ext e p < e c := by
    intro p c hc
    rcases cases p with ⟨a, rfl⟩ | ⟨a, b, h, rfl⟩
    · rw [ext_old]; exact ⟨le_rfl, he hc⟩
    · rw [ext_link]
      have h2 := he h.lt
      have h3 : e b ≤ e c := he.monotone (not_lt.1 fun h' => h.2 hc h')
      change e a ≤ _ ∧ _
      constructor <;> linarith
  have h2 : ∀ p : Subdiv Q, e (ofLex p.1).1 ≤ Subdiv.ext e p := by
    intro p
    rcases cases p with ⟨a, rfl⟩ | ⟨a, b, h, rfl⟩
    · rw [ext_old]; exact le_rfl
    · exact (h1 (link h) b h.lt).1
  intro p q hpq
  rcases lt_iff.1 hpq with h | ⟨h, h'⟩
  · exact (h1 p _ h).2.trans_le (h2 q)
  · rcases cases p with ⟨a, rfl⟩ | ⟨a, b, hab, rfl⟩ <;> rcases cases q with ⟨c, rfl⟩ | ⟨c, d, hcd, rfl⟩
    · exact absurd h' (by simp [old])
    · obtain rfl : a = c := h
      rw [ext_old, ext_link]
      have := he hcd.lt
      linarith
    · exact absurd h' (by simp [old, link])
    · exact absurd h' (by simp [link])

/-- A discrete line embeds in the integers, by counting. -/
theorem exists_count (hfin : ∀ a b : Q, (Icc a b).Finite) : ∃ e : Q → ℚ, StrictMono e := by
  rcases isEmpty_or_nonempty Q with _ | ⟨⟨a⟩⟩
  · exact ⟨fun _ => 0, fun a => isEmptyElim a⟩
  have hf : ∀ a b : Q, (Ico a b).Finite := fun a b => (hfin a b).subset Ico_subset_Icc_self
  refine ⟨fun q => ((Ico a q).ncard : ℚ) - (Ico q a).ncard, fun q r hqr => ?_⟩
  have h1 : (Ico a q).ncard ≤ (Ico a r).ncard :=
    ncard_le_ncard (Ico_subset_Ico_right hqr.le) (hf _ _)
  have h2 : (Ico r a).ncard ≤ (Ico q a).ncard :=
    ncard_le_ncard (Ico_subset_Ico_left hqr.le) (hf _ _)
  have h3 : (Ico a q).ncard < (Ico a r).ncard ∨ (Ico r a).ncard < (Ico q a).ncard := by
    rcases le_or_gt a q with h | h
    · exact Or.inl (ncard_lt_ncard ⟨Ico_subset_Ico_right hqr.le, fun h' =>
        (h' ⟨h, hqr⟩ : q ∈ Ico a q).2.false⟩ (hf _ _))
    · exact Or.inr (ncard_lt_ncard ⟨Ico_subset_Ico_left hqr.le, fun h' =>
        (h' ⟨le_rfl, h⟩ : q ∈ Ico r a).1.not_gt hqr⟩ (hf _ _))
  have h1' : ((Ico a q).ncard : ℚ) ≤ (Ico a r).ncard := by exact_mod_cast h1
  have h2' : ((Ico r a).ncard : ℚ) ≤ (Ico q a).ncard := by exact_mod_cast h2
  rcases h3 with h3 | h3
  · have h3' : ((Ico a q).ncard : ℚ) < (Ico a r).ncard := by exact_mod_cast h3
    change ((Ico a q).ncard : ℚ) - _ < (Ico a r).ncard - _
    linarith
  · have h3' : ((Ico r a).ncard : ℚ) < (Ico q a).ncard := by exact_mod_cast h3
    change ((Ico a q).ncard : ℚ) - _ < (Ico a r).ncard - _
    linarith

/-- The maps of the repeated subdivisions to the rationals. -/
noncomputable def Iter.toRat (e : Q → ℚ) : ∀ k, Iter Q k → ℚ
  | 0 => e
  | k + 1 => Subdiv.ext (Iter.toRat e k)

/-- Proposition 3.3: the union exists, for instance as a set of rational numbers in which each
link is the midpoint of its two points. -/
theorem Iter.exists_union (hfin : ∀ a b : Q, (Icc a b).Finite) :
    ∃ f : ∀ k, Iter Q k → ℚ, (∀ k, StrictMono (f k)) ∧
      (∀ k (a : Iter Q k), f (k + 1) (Subdiv.old a) = f k a) ∧
      ∀ k (a b : Iter Q k) (h : a ⋖ b), f (k + 1) (Subdiv.link h) = (f k a + f k b) / 2 := by
  obtain ⟨e, he⟩ := exists_count hfin
  refine ⟨Iter.toRat e, fun k => ?_, fun k a => Subdiv.ext_old _ a, fun k a b h => Subdiv.ext_link _ h⟩
  induction k with
  | zero => exact he
  | succ k ih => exact Subdiv.ext_strictMono ih

/-- For `ℤ`, placed at the integers, the `k`-th subdivision is `2⁻ᵏℤ`. -/
theorem Iter.range_int (k : ℕ) :
    range (Iter.toRat (Q := ℤ) (fun n => (n : ℚ)) k) = {q : ℚ | ∃ n : ℤ, q = n / 2 ^ k} := by
  suffices h : range (Iter.toRat (Q := ℤ) (fun n => (n : ℚ)) k) = {q : ℚ | ∃ n : ℤ, q = n / 2 ^ k} ∧
      ∀ a b : Iter ℤ k, a ⋖ b → Iter.toRat (Q := ℤ) (fun n => (n : ℚ)) k b =
        Iter.toRat (Q := ℤ) (fun n => (n : ℚ)) k a + 1 / 2 ^ k from h.1
  have hmono : ∀ k, StrictMono (Iter.toRat (Q := ℤ) (fun n => (n : ℚ)) k) := by
    intro k
    induction k with
    | zero => exact Int.cast_strictMono
    | succ k ih => exact Subdiv.ext_strictMono ih
  induction k with
  | zero =>
    refine ⟨?_, fun a b h => ?_⟩
    · ext q
      constructor
      · rintro ⟨n, rfl⟩; exact ⟨n, by simp [Iter.toRat]⟩
      · rintro ⟨n, rfl⟩; exact ⟨n, by simp [Iter.toRat]⟩
    · have h' : ∀ a b : ℤ, a ⋖ b → (b : ℚ) = a + 1 / 2 ^ 0 := fun a b h => by
        rw [← Order.covBy_iff_add_one_eq.1 h]; push_cast; ring
      exact h' a b h
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    have hr : range (Iter.toRat (Q := ℤ) (fun n => (n : ℚ)) (k + 1)) =
        {q : ℚ | ∃ n : ℤ, q = n / 2 ^ (k + 1)} := by
      ext q
      constructor
      · rintro ⟨p, rfl⟩
        rcases Subdiv.cases p with ⟨a, rfl⟩ | ⟨a, b, h, rfl⟩
        · obtain ⟨n, hn⟩ := h1.subset ⟨a, rfl⟩
          refine ⟨2 * n, (Subdiv.ext_old _ a).trans (hn.trans ?_)⟩
          rw [pow_succ]; push_cast; field_simp
        · obtain ⟨n, hn⟩ := h1.subset ⟨a, rfl⟩
          refine ⟨2 * n + 1, (Subdiv.ext_link _ h).trans ?_⟩
          rw [h2 a b h, hn, pow_succ]; push_cast; field_simp; ring
      · rintro ⟨n, rfl⟩
        obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' n
        · obtain ⟨a, ha⟩ := h1.superset ⟨m, rfl⟩
          refine ⟨Subdiv.old a, (Subdiv.ext_old _ a).trans (ha.trans ?_)⟩
          rw [pow_succ]; push_cast; field_simp
        · obtain ⟨a, ha⟩ := h1.superset ⟨m, rfl⟩
          obtain ⟨b, hb⟩ := h1.superset ⟨m + 1, rfl⟩
          have hlt : a < b := (hmono k).lt_iff_lt.1 (by
            rw [ha, hb]; push_cast; gcongr; linarith)
          have hab : a ⋖ b := by
            refine ⟨hlt, fun c h3 h4 => ?_⟩
            obtain ⟨n, hn⟩ := h1.subset ⟨c, rfl⟩
            have h3 := hmono k h3
            have h4 := hmono k h4
            rw [ha, hn, div_lt_div_iff_of_pos_right (by positivity)] at h3
            rw [hb, hn, div_lt_div_iff_of_pos_right (by positivity)] at h4
            have h3' : m < n := by exact_mod_cast h3
            have h4' : n < m + 1 := by exact_mod_cast h4
            omega
          refine ⟨Subdiv.link hab, (Subdiv.ext_link _ hab).trans ?_⟩
          rw [ha, hb, pow_succ]; push_cast; field_simp; ring
    refine ⟨hr, fun p q hpq => ?_⟩
    obtain ⟨n, hn⟩ := hr.subset ⟨p, rfl⟩
    obtain ⟨m, hm⟩ := hr.subset ⟨q, rfl⟩
    obtain ⟨r, hr'⟩ := hr.superset ⟨n + 1, rfl⟩
    have h3 := hmono (k + 1) hpq.lt
    have hpos : (0 : ℚ) < 2 ^ (k + 1) := by positivity
    rw [hn, hm, div_lt_div_iff_of_pos_right hpos] at h3
    have h3' : n < m := by exact_mod_cast h3
    have h4 : p < r := (hmono (k + 1)).lt_iff_lt.1 (by
      rw [hn, hr', div_lt_div_iff_of_pos_right hpos]; push_cast; linarith)
    have h5 : q ≤ r := not_lt.1 (hpq.2 h4)
    have h6 := (hmono (k + 1)).monotone h5
    rw [hm, hr', div_le_div_iff_of_pos_right hpos] at h6
    have h6' : m ≤ n + 1 := by exact_mod_cast h6
    obtain rfl : m = n + 1 := by omega
    rw [hm, hn]; push_cast; ring

end LinearStructures
