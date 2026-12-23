import LinearStructures.WallCompact

/-!
# A Cauchy test without distances, and the scale of a guard (Sections 10.2 and 10.3)
-/

namespace LinearStructures.Walls

open Set Topology Filter

variable {S : Type*} {𝒮 : Space S}

/-- A guard separates two old points. -/
def Sep (D C : Cut S) (p q : S) : Prop :=
  (p ∈ D.side ∧ q ∈ C.opp) ∨ (q ∈ D.side ∧ p ∈ C.opp)

/-- A sequence of old points that is Cauchy with respect to the walls. -/
def WallCauchy (𝒮 : Space S) (p : ℕ → S) : Prop :=
  (∃ K ∈ 𝒮.Box, ∃ N, ∀ n ≥ N, p n ∈ K) ∧
  ∀ D C, Prec 𝒮.W D C → ∃ N, ∀ m ≥ N, ∀ n ≥ N, ¬ Sep D C (p m) (p n)

theorem V_disjoint {D C : Cut S} (h : Prec 𝒮.W D C) : Disjoint (V 𝒮 D) (V 𝒮 C.flip) := by
  rw [disjoint_left]
  exact fun x hx hx' => x.2.not_both h hx hx'

theorem V_subset_U {D C : Cut S} (h : Prec 𝒮.W D C) : V 𝒮 D ⊆ U 𝒮 C := fun _ hx => ⟨D, h, hx⟩

theorem U_subset_V {C : Cut S} : U 𝒮 C ⊆ V 𝒮 C :=
  fun _ ⟨_, h, A, hA, hAD⟩ => ⟨A, hA, hAD.trans h.sub⟩

theorem U_mono {D C : Cut S} (h : Prec 𝒮.W D C) : U 𝒮 D ⊆ U 𝒮 C := fun _ hx => ⟨D, h, U_subset_V hx⟩

/-- `≺` is transitive with no side condition. -/
theorem Prec.trans {W : Set (Cut S)} {D E C : Cut S} (h : Prec W D E) (h' : Prec W E C) :
    Prec W D C := by
  refine ⟨h.inner_mem, h'.outer_mem, fun e => h.ne ?_, fun p hp => h'.gap p (h.sub hp)⟩
  subst e
  have e1 : D.side = E.side := h.sub.antisymm h'.sub
  refine Cut.ext' e1 (Subset.antisymm (fun p hp => ?_) h.sub_opp)
  exact h'.sub_opp hp

namespace Good

variable (h𝒮 : Good 𝒮)
include h𝒮

/-- The families with a witness in a closed side form the closure of its old points. -/
theorem closure_side {D : Cut S} (hD : D ∈ 𝒮.W) : closure (h𝒮.old '' D.side) = V 𝒮 D := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨K, hK, hKx⟩ := h𝒮.exists_nhd x
    obtain ⟨O, hOK, hO, hxO⟩ := mem_nhds_iff.1 hKx
    have h1 : x ∈ closure (h𝒮.old '' (K ∩ D.side)) := by
      rw [mem_closure_iff]
      intro O' hO' hx'
      obtain ⟨_, ⟨hp1, hp2⟩, p, hp, rfl⟩ := mem_closure_iff.1 hx _ (hO.inter hO') ⟨hxO, hx'⟩
      exact ⟨_, hp2, p, ⟨(h𝒮.old_mem_hat hK).1 (hOK hp1), hp⟩, rfl⟩
    have hne : (K ∩ D.side).Nonempty := by
      rcases eq_empty_or_nonempty (K ∩ D.side) with h | h
      · rw [h] at h1; simp at h1
      · exact h
    rw [h𝒮.closure_old (Space.box_side hK hD hne)] at h1
    exact ⟨_, h1, inter_subset_right⟩
  · rintro x ⟨A, hA, hAD⟩
    have h1 : x ∈ hat 𝒮 A := hA
    rw [← h𝒮.closure_old (x.2.boxes hA)] at h1
    exact closure_mono (image_mono hAD) h1

theorem isClosed_V {D : Cut S} (hD : D ∈ 𝒮.W) : IsClosed (V 𝒮 D) :=
  h𝒮.closure_side hD ▸ isClosed_closure

/-- Distinct families have neighborhoods whose old points are separated by one guard. -/
theorem sep_nhds {x y : Fam 𝒮} (hne : x ≠ y) : ∃ D C, Prec 𝒮.W D C ∧
    ∃ A ∈ 𝓝 x, ∃ B ∈ 𝓝 y, A ⊆ V 𝒮 D ∧ B ⊆ V 𝒮 C.flip := by
  obtain ⟨D, C, h, hx, hy⟩ := h𝒮.separated hne
  obtain ⟨E, h1, h2⟩ := h𝒮.interp D C h
  obtain ⟨F, h3, h4⟩ := h𝒮.interp E C h2
  exact ⟨E, F, h3, U 𝒮 E, (isOpen_U h1.outer_mem).mem_nhds ⟨D, h1, hx⟩, U 𝒮 F.flip,
    (isOpen_U (𝒮.flip _ h3.outer_mem)).mem_nhds ⟨C.flip, Space.prec_flip h4, hy⟩,
    U_subset_V, U_subset_V⟩

theorem sep_iff {D C : Cut S} (h : Prec 𝒮.W D C) {p q : S} : Sep D C p q ↔
    (h𝒮.old p ∈ V 𝒮 D ∧ h𝒮.old q ∈ V 𝒮 C.flip) ∨
    (h𝒮.old q ∈ V 𝒮 D ∧ h𝒮.old p ∈ V 𝒮 C.flip) := by
  rw [h𝒮.old_mem_V h.inner_mem, h𝒮.old_mem_V h.inner_mem,
    h𝒮.old_mem_V (𝒮.flip _ h.outer_mem), h𝒮.old_mem_V (𝒮.flip _ h.outer_mem)]
  rfl

/-- A convergent sequence is Cauchy with respect to the walls. -/
theorem wallCauchy_of_tendsto {p : ℕ → S} {x : Fam 𝒮}
    (hp : Tendsto (fun n => h𝒮.old (p n)) atTop (𝓝 x)) : WallCauchy 𝒮 p := by
  constructor
  · obtain ⟨K, hK, hx⟩ := h𝒮.exists_nhd x
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hp hx)
    exact ⟨K, hK, N, fun n hn => (h𝒮.old_mem_hat hK).1 (hN n hn)⟩
  · intro D C h
    by_cases hx : x ∈ V 𝒮 D
    · have : (V 𝒮 C.flip)ᶜ ∈ 𝓝 x := (h𝒮.isClosed_V (𝒮.flip _ h.outer_mem)).isOpen_compl.mem_nhds
        fun h' => disjoint_left.1 (V_disjoint h) hx h'
      obtain ⟨N, hN⟩ := eventually_atTop.1 (hp this)
      refine ⟨N, fun m hm n hn hs => ?_⟩
      rcases (h𝒮.sep_iff h).1 hs with ⟨_, h1⟩ | ⟨_, h1⟩
      · exact hN n hn h1
      · exact hN m hm h1
    · have : (V 𝒮 D)ᶜ ∈ 𝓝 x := (h𝒮.isClosed_V h.inner_mem).isOpen_compl.mem_nhds hx
      obtain ⟨N, hN⟩ := eventually_atTop.1 (hp this)
      refine ⟨N, fun m hm n hn hs => ?_⟩
      rcases (h𝒮.sep_iff h).1 hs with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hN m hm h1
      · exact hN n hn h1

theorem tendsto_of_wallCauchy {p : ℕ → S} (hp : WallCauchy 𝒮 p) :
    ∃ x, Tendsto (fun n => h𝒮.old (p n)) atTop (𝓝 x) := by
  obtain ⟨⟨K, hK, N, hN⟩, hc⟩ := hp
  have hev : ∀ᶠ n in atTop, h𝒮.old (p n) ∈ hat 𝒮 K :=
    eventually_atTop.2 ⟨N, fun n hn => (h𝒮.old_mem_hat hK).2 (hN n hn)⟩
  obtain ⟨x, hx, hcl⟩ := (h𝒮.isCompact_hat K).exists_mapClusterPt (tendsto_principal.2 hev)
  refine ⟨x, (h𝒮.isCompact_hat K).tendsto_nhds_of_unique_mapClusterPt hev fun y _ hy => ?_⟩
  by_contra hne
  obtain ⟨D, C, h, A, hA, B, hB, h1, h2⟩ := h𝒮.sep_nhds hne
  obtain ⟨M, hM⟩ := hc D C h
  obtain ⟨m, hm, hmA⟩ := frequently_atTop.1 (hy.frequently hA) M
  obtain ⟨n, hn, hnB⟩ := frequently_atTop.1 (hcl.frequently hB) M
  exact hM m hm n hn ((h𝒮.sep_iff h).2 (Or.inl ⟨h1 hmA, h2 hnB⟩))

/-- Proposition 10.1, first statement. -/
theorem converges_iff {p : ℕ → S} :
    (∃ x, Tendsto (fun n => h𝒮.old (p n)) atTop (𝓝 x)) ↔ WallCauchy 𝒮 p :=
  ⟨fun ⟨_, h⟩ => h𝒮.wallCauchy_of_tendsto h, h𝒮.tendsto_of_wallCauchy⟩

omit h𝒮 in
/-- The interleaving of two sequences. -/
def _root_.LinearStructures.Walls.interleave {α : Type*} (p q : ℕ → α) (n : ℕ) : α :=
  if n % 2 = 0 then p (n / 2) else q (n / 2)

omit h𝒮 in
theorem _root_.LinearStructures.Walls.tendsto_interleave {α : Type*} [TopologicalSpace α]
    {p q : ℕ → α} {x : α} :
    Tendsto (interleave p q) atTop (𝓝 x) ↔ Tendsto p atTop (𝓝 x) ∧ Tendsto q atTop (𝓝 x) := by
  constructor
  · intro h
    have h1 : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
      tendsto_atTop_mono (fun n => by simp only [id]; omega) tendsto_id
    have h2 : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop :=
      tendsto_atTop_mono (fun n => by simp only [id]; omega) tendsto_id
    refine ⟨(h.comp h1).congr fun n => ?_, (h.comp h2).congr fun n => ?_⟩
    · simp [interleave]
    · simp [interleave, Nat.add_mod, show (2 * n + 1) / 2 = n by omega]
  · rintro ⟨h1, h2⟩ O hO
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h1 hO)
    obtain ⟨M, hM⟩ := eventually_atTop.1 (h2 hO)
    refine eventually_atTop.2 ⟨2 * (N + M) + 1, fun n hn => ?_⟩
    simp only [interleave]
    split_ifs
    · exact hN _ (by omega)
    · exact hM _ (by omega)

/-- Proposition 10.1, second statement. -/
theorem same_limit_iff {p q : ℕ → S} {x y : Fam 𝒮}
    (hp : Tendsto (fun n => h𝒮.old (p n)) atTop (𝓝 x))
    (hq : Tendsto (fun n => h𝒮.old (q n)) atTop (𝓝 y)) :
    x = y ↔ WallCauchy 𝒮 (interleave p q) := by
  have := h𝒮.t2
  have e : (fun n => h𝒮.old (interleave p q n)) =
      interleave (fun n => h𝒮.old (p n)) (fun n => h𝒮.old (q n)) := by
    funext n; simp only [interleave]; split_ifs <;> rfl
  constructor
  · rintro rfl
    refine h𝒮.wallCauchy_of_tendsto (x := x) ?_
    rw [e]
    exact tendsto_interleave.2 ⟨hp, hq⟩
  · intro h
    obtain ⟨z, hz⟩ := h𝒮.tendsto_of_wallCauchy h
    rw [e] at hz
    obtain ⟨h1, h2⟩ := tendsto_interleave.1 hz
    exact (tendsto_nhds_unique hp h1).trans (tendsto_nhds_unique hq h2).symm

omit h𝒮 in
/-- With countably many walls the space of families is second countable. -/
theorem secondCountable (hc : 𝒮.W.Countable) : SecondCountableTopology (Fam 𝒮) := by
  refine ⟨⟨_, ?_, rfl⟩⟩
  have : {O | ∃ C ∈ 𝒮.W, O = U 𝒮 C} = U 𝒮 '' 𝒮.W := by
    ext O; simp [eq_comm]
  rw [this]
  exact hc.image _

/-- With countably many walls every family is the limit of a sequence of old points. -/
theorem exists_seq (hc : 𝒮.W.Countable) (x : Fam 𝒮) :
    ∃ p : ℕ → S, Tendsto (fun n => h𝒮.old (p n)) atTop (𝓝 x) := by
  have := secondCountable hc
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 (h𝒮.denseRange_old x)
  choose p hp using hu
  exact ⟨p, by simpa [hp] using hlim⟩

end Good

/-! ### The scale of a guard -/

/-- `q` is between `p` and `r` as far as the walls can tell: every strict side and its
complement that contain `p` and `r` contain `q`.  For convex walls this holds whenever `q` is
between `p` and `r` on a line (`Wall.btw`). -/
def Btw (𝒮 : Space S) (p q r : S) : Prop :=
  ∀ C ∈ 𝒮.W, (p ∈ C.opp → r ∈ C.opp → q ∈ C.opp) ∧ (p ∉ C.opp → r ∉ C.opp → q ∉ C.opp)

section Scale

open Classical in
/-- An intermediate side. -/
noncomputable def mid (𝒮 : Space S) (D C : Cut S) : Cut S :=
  if h : ∃ E, Prec 𝒮.W D E ∧ Prec 𝒮.W E C then h.choose else D

theorem mid_spec (hint : Interpolates 𝒮) {D C : Cut S} (h : Prec 𝒮.W D C) :
    Prec 𝒮.W D (mid 𝒮 D C) ∧ Prec 𝒮.W (mid 𝒮 D C) C := by
  have := hint D C h
  rw [mid, dite_eq_left this]
  exact this.choose_spec

/-- The dyadic subdivision of a guard: `lev j i` stands for the level `i / 2 ^ j`. -/
noncomputable def lev (𝒮 : Space S) (D C : Cut S) : ℕ → ℕ → Cut S
  | 0, i => if i = 0 then D else C
  | j + 1, i => if i % 2 = 0 then lev 𝒮 D C j (i / 2)
      else mid 𝒮 (lev 𝒮 D C j (i / 2)) (lev 𝒮 D C j (i / 2 + 1))

variable {D C : Cut S}

theorem lev_double (j i : ℕ) : lev 𝒮 D C (j + 1) (2 * i) = lev 𝒮 D C j i := by
  simp [lev]

theorem lev_pow (j k i : ℕ) : lev 𝒮 D C (j + k) (2 ^ k * i) = lev 𝒮 D C j i := by
  induction k with
  | zero => simp
  | succ k ih => rw [← add_assoc, pow_succ', mul_assoc, lev_double, ih]

theorem lev_zero (j : ℕ) : lev 𝒮 D C j 0 = D := by
  have := lev_pow (𝒮 := 𝒮) (D := D) (C := C) 0 j 0
  simpa [lev] using this

theorem lev_top (j : ℕ) : lev 𝒮 D C j (2 ^ j) = C := by
  have := lev_pow (𝒮 := 𝒮) (D := D) (C := C) 0 j 1
  simpa [lev] using this

theorem lev_succ (hint : Interpolates 𝒮) (h : Prec 𝒮.W D C) (j : ℕ) :
    ∀ i < 2 ^ j, Prec 𝒮.W (lev 𝒮 D C j i) (lev 𝒮 D C j (i + 1)) := by
  induction j with
  | zero => intro i hi; obtain rfl : i = 0 := by simpa using hi
            simpa [lev] using h
  | succ j ih =>
    intro i hi
    have hi' : i / 2 < 2 ^ j := by rw [pow_succ] at hi; omega
    have := mid_spec hint (ih _ hi')
    rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
    · have e1 : (2 * k + 1) / 2 = k := by omega
      have e2 : 2 * k / 2 = k := by omega
      rw [e2] at this
      simpa [lev, Nat.add_mod, e1] using this.1
    · have e1 : (2 * k + 1) / 2 = k := by omega
      have e3 : (2 * k + 1 + 1) = 2 * (k + 1) := by ring
      rw [e1] at this
      rw [e3, lev_double]
      simpa [lev, Nat.add_mod, e1] using this.2

theorem lev_lt (hint : Interpolates 𝒮) (h : Prec 𝒮.W D C) (j : ℕ) {i k : ℕ} (hik : i < k)
    (hk : k ≤ 2 ^ j) : Prec 𝒮.W (lev 𝒮 D C j i) (lev 𝒮 D C j k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hik with h' | rfl
    · exact (ih h' (by omega)).trans (lev_succ hint h j k (by omega))
    · exact lev_succ hint h j i (by omega)

/-- The dyadic number `i / 2 ^ j`. -/
noncomputable def dy (j i : ℕ) : ℝ := (i : ℝ) / 2 ^ j

/-- The sides of the subdivision are ordered as their levels. -/
theorem lev_dy (hint : Interpolates 𝒮) (h : Prec 𝒮.W D C) {j i l k : ℕ}
    (hlt : dy j i < dy l k) (hk : k ≤ 2 ^ l) :
    Prec 𝒮.W (lev 𝒮 D C j i) (lev 𝒮 D C l k) := by
  rw [← lev_pow j l i, ← lev_pow l j k, add_comm l j]
  refine lev_lt hint h (j + l) ?_ ?_
  · rw [dy, dy, div_lt_div_iff₀ (by positivity) (by positivity)] at hlt
    have : (i * 2 ^ l : ℕ) < k * 2 ^ j := by exact_mod_cast hlt
    linarith [mul_comm i (2 ^ l), mul_comm k (2 ^ j)]
  · rw [pow_add]; exact Nat.mul_le_mul_left _ hk

/-- The levels whose open set contains `x`. -/
def levels (𝒮 : Space S) (D C : Cut S) (x : Fam 𝒮) : Set ℝ :=
  {t | ∃ j i, 0 < i ∧ i < 2 ^ j ∧ t = dy j i ∧ x ∈ U 𝒮 (lev 𝒮 D C j i)}

/-- The reading of a guard. -/
noncomputable def scale (𝒮 : Space S) (D C : Cut S) (x : Fam 𝒮) : ℝ :=
  sInf (insert 1 (levels 𝒮 D C x))

theorem dy_pos {j i : ℕ} (hi : 0 < i) : 0 < dy j i := by unfold dy; positivity

theorem dy_lt_one {j i : ℕ} (hi : i < 2 ^ j) : dy j i < 1 := by
  rw [dy, div_lt_one (by positivity)]; exact_mod_cast hi

theorem levels_bdd (x : Fam 𝒮) : BddBelow (insert 1 (levels 𝒮 D C x)) := by
  refine ⟨0, ?_⟩
  rintro t (rfl | ⟨j, i, hi, _, rfl, _⟩)
  · exact zero_le_one
  · exact (dy_pos hi).le

theorem scale_nonneg (x : Fam 𝒮) : 0 ≤ scale 𝒮 D C x := by
  refine le_csInf ⟨1, by simp⟩ ?_
  rintro t (rfl | ⟨j, i, hi, _, rfl, _⟩)
  · exact zero_le_one
  · exact (dy_pos hi).le

theorem scale_le_one (x : Fam 𝒮) : scale 𝒮 D C x ≤ 1 := csInf_le (levels_bdd x) (by simp)

theorem scale_le {x : Fam 𝒮} {j i : ℕ} (hi : 0 < i) (hi' : i < 2 ^ j)
    (hx : x ∈ U 𝒮 (lev 𝒮 D C j i)) : scale 𝒮 D C x ≤ dy j i :=
  csInf_le (levels_bdd x) (Or.inr ⟨j, i, hi, hi', rfl, hx⟩)

/-- Between two reals in `[0, 1]` there is a dyadic level. -/
theorem exists_dy {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ j i, 0 < i ∧ i < 2 ^ j ∧ a < dy j i ∧ dy j i < b := by
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (1 / (b - a)) (one_lt_two (α := ℝ))
  have h2 : (0 : ℝ) < 2 ^ j := by positivity
  have hj' : 1 < (b - a) * 2 ^ j := by
    rwa [div_lt_iff₀ (by linarith), mul_comm] at hj
  refine ⟨j, ⌊a * 2 ^ j⌋₊ + 1, by omega, ?_, ?_, ?_⟩
  · have h1 : ((⌊a * 2 ^ j⌋₊ : ℕ) : ℝ) ≤ a * 2 ^ j := Nat.floor_le (by positivity)
    have : ((⌊a * 2 ^ j⌋₊ + 1 : ℕ) : ℝ) < 2 ^ j := by push_cast; nlinarith
    exact_mod_cast this
  · rw [dy, lt_div_iff₀ h2]; push_cast; exact Nat.lt_floor_add_one _
  · rw [dy, div_lt_iff₀ h2]
    have h1 : ((⌊a * 2 ^ j⌋₊ : ℕ) : ℝ) ≤ a * 2 ^ j := Nat.floor_le (by positivity)
    push_cast; nlinarith

theorem mem_of_scale_lt (hint : Interpolates 𝒮) (h : Prec 𝒮.W D C) {x : Fam 𝒮} {l k : ℕ}
    (hk : k ≤ 2 ^ l) (hlt : scale 𝒮 D C x < dy l k) : x ∈ U 𝒮 (lev 𝒮 D C l k) := by
  obtain ⟨t, ht, htl⟩ := exists_lt_of_csInf_lt ⟨1, by simp⟩ hlt
  rcases ht with rfl | ⟨j, i, hi, hi', rfl, hx⟩
  · have : dy l k ≤ 1 := by
      rw [dy, div_le_one (by positivity)]; exact_mod_cast hk
    linarith
  · exact U_mono (lev_dy hint h htl hk) hx

theorem not_mem_of_lt_scale {x : Fam 𝒮} {l k : ℕ} (hk0 : 0 < k)
    (hk : k < 2 ^ l) (hlt : dy l k < scale 𝒮 D C x) : x ∉ U 𝒮 (lev 𝒮 D C l k) :=
  fun hx => (scale_le hk0 hk hx).not_gt hlt

variable (h𝒮 : Good 𝒮)
include h𝒮

/-- Lemma 10.2: the reading of a guard is continuous. -/
theorem continuous_scale (h : Prec 𝒮.W D C) : Continuous (scale 𝒮 D C) := by
  have hint := h𝒮.interp
  rw [continuous_iff_lower_upperSemicontinuous]
  constructor
  · intro x a ha
    rcases lt_or_ge a 0 with h0 | h0
    · exact Eventually.of_forall fun y => h0.trans_le (scale_nonneg y)
    obtain ⟨j, i, hi, hi', h1, h2⟩ := exists_dy h0 ha (scale_le_one x)
    obtain ⟨l, k, hk, hk', h3, h4⟩ := exists_dy h0 h1 (dy_lt_one hi').le
    have hp := lev_dy hint h h4 hi'.le
    have hx : x ∉ V 𝒮 (lev 𝒮 D C l k) := fun hx =>
      not_mem_of_lt_scale hi hi' h2 (V_subset_U hp hx)
    filter_upwards [(h𝒮.isClosed_V hp.inner_mem).isOpen_compl.mem_nhds hx] with y hy
    by_contra hcon
    have := mem_of_scale_lt hint h hk'.le ((not_lt.1 hcon).trans_lt h3)
    exact hy (U_subset_V this)
  · intro x a ha
    rcases lt_or_ge 1 a with h0 | h0
    · exact Eventually.of_forall fun y => (scale_le_one y).trans_lt h0
    obtain ⟨j, i, hi, hi', h1, h2⟩ := exists_dy (scale_nonneg x) ha h0
    have hx := mem_of_scale_lt hint h hi'.le h1
    obtain ⟨_, h3, _⟩ := id hx
    filter_upwards [(isOpen_U h3.outer_mem).mem_nhds hx] with y hy
    exact (scale_le hi hi' hy).trans_lt h2

/-- Lemma 10.2: the reading is zero on `V D`. -/
theorem scale_eq_zero (h : Prec 𝒮.W D C) {x : Fam 𝒮} (hx : x ∈ V 𝒮 D) : scale 𝒮 D C x = 0 := by
  refine le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) (scale_nonneg x)
  obtain ⟨j, i, hi, hi', h1, h2⟩ := exists_dy le_rfl (lt_min hε one_pos) (min_le_right ε 1)
  have h3 : x ∈ U 𝒮 (lev 𝒮 D C j i) := by
    refine ⟨D, ?_, hx⟩
    have := lev_lt h𝒮.interp h j hi hi'.le
    rwa [lev_zero] at this
  rw [zero_add]
  exact (scale_le hi hi' h3).trans_lt (h2.trans_le (min_le_left _ _))

/-- Lemma 10.2: the reading is one outside `U C`. -/
theorem scale_eq_one (h : Prec 𝒮.W D C) {x : Fam 𝒮} (hx : x ∉ U 𝒮 C) : scale 𝒮 D C x = 1 := by
  refine le_antisymm (scale_le_one x) (not_lt.1 fun hlt => hx ?_)
  have := mem_of_scale_lt h𝒮.interp h (l := 0) (k := 1) (by simp) (by simpa [dy] using hlt)
  simpa [lev] using this

theorem scale_eq_one_of_V (h : Prec 𝒮.W D C) {x : Fam 𝒮} (hx : x ∈ V 𝒮 C.flip) :
    scale 𝒮 D C x = 1 :=
  scale_eq_one h𝒮 h fun hU => not_V_opp_of_U hU hx

/-- Lemma 10.2: a point between two others on an old line has a reading between theirs. -/
theorem scale_between (h : Prec 𝒮.W D C) {p q r : S} (hb : Btw 𝒮 p q r) :
    min (scale 𝒮 D C (h𝒮.old p)) (scale 𝒮 D C (h𝒮.old r)) ≤ scale 𝒮 D C (h𝒮.old q) ∧
    scale 𝒮 D C (h𝒮.old q) ≤ max (scale 𝒮 D C (h𝒮.old p)) (scale 𝒮 D C (h𝒮.old r)) := by
  have hint := h𝒮.interp
  have hW : ∀ {j i}, i < 2 ^ j → lev 𝒮 D C j i ∈ 𝒮.W := fun h' =>
    (lev_succ hint h _ _ h').inner_mem
  constructor
  · by_contra hcon
    push Not at hcon
    obtain ⟨j, i, hi, hi', h1, h2⟩ := exists_dy (scale_nonneg _) hcon
      ((min_le_left _ _).trans (scale_le_one _))
    have hq := (h𝒮.old_mem_U (hW hi')).1 (mem_of_scale_lt hint h hi'.le h1)
    have hp : p ∈ (lev 𝒮 D C j i).opp := by
      by_contra hn
      exact not_mem_of_lt_scale hi hi' (h2.trans_le (min_le_left _ _))
        ((h𝒮.old_mem_U (hW hi')).2 hn)
    have hr : r ∈ (lev 𝒮 D C j i).opp := by
      by_contra hn
      exact not_mem_of_lt_scale hi hi' (h2.trans_le (min_le_right _ _))
        ((h𝒮.old_mem_U (hW hi')).2 hn)
    exact hq ((hb _ (hW hi')).1 hp hr)
  · by_contra hcon
    push Not at hcon
    obtain ⟨j, i, hi, hi', h1, h2⟩ := exists_dy
      ((scale_nonneg _).trans (le_max_left _ _)) hcon (scale_le_one _)
    have hp := (h𝒮.old_mem_U (hW hi')).1
      (mem_of_scale_lt hint h hi'.le ((le_max_left _ _).trans_lt h1))
    have hr := (h𝒮.old_mem_U (hW hi')).1
      (mem_of_scale_lt hint h hi'.le ((le_max_right _ _).trans_lt h1))
    exact not_mem_of_lt_scale hi hi' h2 ((h𝒮.old_mem_U (hW hi')).2 ((hb _ (hW hi')).2 hp hr))

/-- So the difference of two readings adds along old lines. -/
theorem scale_add (h : Prec 𝒮.W D C) {p q r : S} (hb : Btw 𝒮 p q r) :
    |scale 𝒮 D C (h𝒮.old p) - scale 𝒮 D C (h𝒮.old r)| =
      |scale 𝒮 D C (h𝒮.old p) - scale 𝒮 D C (h𝒮.old q)| +
      |scale 𝒮 D C (h𝒮.old q) - scale 𝒮 D C (h𝒮.old r)| := by
  obtain ⟨h1, h2⟩ := scale_between h𝒮 h hb
  rcases le_total (scale 𝒮 D C (h𝒮.old p)) (scale 𝒮 D C (h𝒮.old r)) with h3 | h3
  · rw [min_eq_left h3] at h1; rw [max_eq_right h3] at h2
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    ring
  · rw [min_eq_right h3] at h1; rw [max_eq_left h3] at h2
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    ring

open Classical in
/-- The number of strict sides at stage `j` containing `p`. -/
noncomputable def count (𝒮 : Space S) (D C : Cut S) (j : ℕ) (p : S) : ℕ :=
  ((Finset.Ioo 0 (2 ^ j)).filter fun i => p ∉ (lev 𝒮 D C j i).opp).card

theorem count_bounds (h : Prec 𝒮.W D C) (j : ℕ) (p : S) :
    2 ^ j * (1 - scale 𝒮 D C (h𝒮.old p)) - 1 ≤ count 𝒮 D C j p ∧
    (count 𝒮 D C j p : ℝ) ≤ 2 ^ j * (1 - scale 𝒮 D C (h𝒮.old p)) := by
  classical
  have hint := h𝒮.interp
  set F := scale 𝒮 D C (h𝒮.old p) with hF
  have h2 : (0 : ℝ) < 2 ^ j := by positivity
  have hF0 : 0 ≤ F := scale_nonneg _
  have hF1 : F ≤ 1 := scale_le_one _
  have hW : ∀ {i}, i < 2 ^ j → lev 𝒮 D C j i ∈ 𝒮.W := fun h' =>
    (lev_succ hint h _ _ h').inner_mem
  constructor
  · have hsub : Finset.Ioo ⌊2 ^ j * F⌋₊ (2 ^ j) ⊆
        (Finset.Ioo 0 (2 ^ j)).filter fun i => p ∉ (lev 𝒮 D C j i).opp := by
      intro i hi
      rw [Finset.mem_Ioo] at hi
      rw [Finset.mem_filter, Finset.mem_Ioo]
      refine ⟨⟨by omega, hi.2⟩, (h𝒮.old_mem_U (hW hi.2)).1 (mem_of_scale_lt hint h hi.2.le ?_)⟩
      rw [dy, lt_div_iff₀ h2, mul_comm]
      exact (Nat.floor_lt (by positivity)).1 hi.1
    have := Finset.card_le_card hsub
    rw [Nat.card_Ioo] at this
    have h3 : ((⌊2 ^ j * F⌋₊ : ℕ) : ℝ) ≤ 2 ^ j * F := Nat.floor_le (by positivity)
    have h4 : (2 ^ j : ℕ) ≤ count 𝒮 D C j p + ⌊2 ^ j * F⌋₊ + 1 := by
      unfold count; omega
    have h5 : ((2 : ℝ) ^ j) ≤ count 𝒮 D C j p + ⌊2 ^ j * F⌋₊ + 1 := by exact_mod_cast h4
    linarith
  · have hsub : ((Finset.Ioo 0 (2 ^ j)).filter fun i => p ∉ (lev 𝒮 D C j i).opp) ⊆
        Finset.Ico ⌈2 ^ j * F⌉₊ (2 ^ j) := by
      intro i hi
      rw [Finset.mem_filter, Finset.mem_Ioo] at hi
      rw [Finset.mem_Ico]
      refine ⟨Nat.ceil_le.2 ?_, hi.1.2⟩
      by_contra hcon
      push Not at hcon
      refine not_mem_of_lt_scale hi.1.1 hi.1.2 (x := h𝒮.old p) ?_
        ((h𝒮.old_mem_U (hW hi.1.2)).2 hi.2)
      rw [dy, div_lt_iff₀ h2, mul_comm]
      exact hcon
    have := Finset.card_le_card hsub
    rw [Nat.card_Ico] at this
    have hle : ⌈2 ^ j * F⌉₊ ≤ 2 ^ j := by
      rw [Nat.ceil_le]; push_cast; nlinarith
    have h3 : (2 : ℝ) ^ j * F ≤ ⌈2 ^ j * F⌉₊ := Nat.le_ceil _
    have h4 : count 𝒮 D C j p + ⌈2 ^ j * F⌉₊ ≤ 2 ^ j := by
      unfold count; omega
    have h5 : (count 𝒮 D C j p : ℝ) + ⌈2 ^ j * F⌉₊ ≤ 2 ^ j := by exact_mod_cast h4
    linarith

/-- Lemma 10.2, last statement: the scaled count of the sides containing exactly one of two
old points approximates the difference of the readings within `2 ^ (1 - j)`.  (The proof gives
`2 ^ (-j)`.)  The sides containing a point form a final stretch, so the number containing
exactly one of `p`, `r` is `|count p - count r|` (`count_symmDiff`). -/
theorem count_approx (h : Prec 𝒮.W D C) (j : ℕ) (p r : S) :
    abs (|(count 𝒮 D C j p : ℝ) - count 𝒮 D C j r| / 2 ^ j -
      |scale 𝒮 D C (h𝒮.old p) - scale 𝒮 D C (h𝒮.old r)|) ≤ 1 / 2 ^ j := by
  obtain ⟨h1, h2⟩ := count_bounds h𝒮 h j p
  obtain ⟨h3, h4⟩ := count_bounds h𝒮 h j r
  have h5 : (0 : ℝ) < 2 ^ j := by positivity
  set a := scale 𝒮 D C (h𝒮.old p)
  set b := scale 𝒮 D C (h𝒮.old r)
  have e : |a - b| = |(2 : ℝ) ^ j * (1 - a) - 2 ^ j * (1 - b)| / 2 ^ j := by
    rw [show (2 : ℝ) ^ j * (1 - a) - 2 ^ j * (1 - b) = 2 ^ j * (b - a) by ring, abs_mul,
      abs_of_pos h5, mul_div_cancel_left₀ _ h5.ne', abs_sub_comm]
  rw [e, ← sub_div, abs_div, abs_of_pos h5]
  gcongr
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
  rw [abs_le]
  constructor <;> linarith

open Classical in
/-- The sides at stage `j` containing exactly one of two points are counted by the difference
of the two counts. -/
theorem count_symmDiff (h : Prec 𝒮.W D C) (j : ℕ) (p r : S) :
    ((((Finset.Ioo 0 (2 ^ j)).filter fun i =>
      ¬ (p ∈ (lev 𝒮 D C j i).opp ↔ r ∈ (lev 𝒮 D C j i).opp)).card : ℕ) : ℤ) =
      |(count 𝒮 D C j p : ℤ) - count 𝒮 D C j r| := by
  have hint := h𝒮.interp
  set I := Finset.Ioo 0 (2 ^ j)
  have hup : ∀ q : S, ∀ i ∈ I, ∀ k ∈ I, i < k → q ∉ (lev 𝒮 D C j i).opp →
      q ∉ (lev 𝒮 D C j k).opp := by
    intro q i _ k hk hik hq
    have := lev_lt hint h j hik (Finset.mem_Ioo.1 hk).2.le
    exact fun hc => hq (this.sub_opp hc)
  have key : ∀ p r : S, (∀ i ∈ I, p ∉ (lev 𝒮 D C j i).opp → r ∉ (lev 𝒮 D C j i).opp) →
      (((I.filter fun i => ¬ (p ∈ (lev 𝒮 D C j i).opp ↔ r ∈ (lev 𝒮 D C j i).opp)).card : ℕ) : ℤ)
        = (count 𝒮 D C j r : ℤ) - count 𝒮 D C j p := by
    intro p r hpr
    have hsub : (I.filter fun i => p ∉ (lev 𝒮 D C j i).opp) ⊆
        I.filter fun i => r ∉ (lev 𝒮 D C j i).opp := by
      intro i hi
      rw [Finset.mem_filter] at hi ⊢
      exact ⟨hi.1, hpr i hi.1 hi.2⟩
    have e : (I.filter fun i => ¬ (p ∈ (lev 𝒮 D C j i).opp ↔ r ∈ (lev 𝒮 D C j i).opp)) =
        (I.filter fun i => r ∉ (lev 𝒮 D C j i).opp) \
          (I.filter fun i => p ∉ (lev 𝒮 D C j i).opp) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · rintro ⟨hi, hne⟩
        have := hpr i hi
        tauto
      · rintro ⟨⟨hi, h1⟩, h2⟩
        tauto
    rw [e, Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]
    rfl
  have hle : ∀ p r : S, (∀ i ∈ I, p ∉ (lev 𝒮 D C j i).opp → r ∉ (lev 𝒮 D C j i).opp) →
      (count 𝒮 D C j p : ℤ) ≤ count 𝒮 D C j r := by
    intro p r hpr
    have := key p r hpr
    have h0 := Int.natCast_nonneg
      ((I.filter fun i => ¬ (p ∈ (lev 𝒮 D C j i).opp ↔ r ∈ (lev 𝒮 D C j i).opp)).card)
    omega
  by_cases hpr : ∀ i ∈ I, p ∉ (lev 𝒮 D C j i).opp → r ∉ (lev 𝒮 D C j i).opp
  · rw [key p r hpr, abs_of_nonpos (by linarith [hle p r hpr])]; ring
  · have hrp : ∀ i ∈ I, r ∉ (lev 𝒮 D C j i).opp → p ∉ (lev 𝒮 D C j i).opp := by
      push Not at hpr
      obtain ⟨i, hi, hp, hr⟩ := hpr
      intro k hk hrk
      rcases lt_trichotomy i k with h' | rfl | h'
      · exact hup p i hi k hk h' hp
      · exact hp
      · exact (hup r k hk i hi h' hrk hr).elim
    have := key r p hrp
    rw [abs_of_nonneg (by linarith [hle r p hrp]), ← this]
    congr 2
    ext i; simp only [Finset.mem_filter]; tauto

end Scale

end LinearStructures.Walls
