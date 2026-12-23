import LinearStructures.WallCrossing

/-!
# Subdividing the lattice with its walls

This file is not in the paper.  It is the analog of Proposition 3.3 for the lattice `ℤⁿ`.

The walls are the coordinate levels `z i = n` at integers `n`, and a box is a product of
finite intervals.  A family of boxes that satisfies Existence, Consistency, closure under
intersection and Separation at these walls is the set of boxes that contain a cell: a product of
points and links (`cells`).  So the lattice gains the middle of every edge, square, cube, and so
on, while subdividing the lines alone would add only the middles of the edges.  The cells form a
lattice again, of half the mesh (`cellEquiv`, `cell_old`, `cell_sides`).  Repeating the step
without end gives the points with dyadic coordinates (`dyadic_union`), and the completion of
these by the coordinate walls is `ℝⁿ` (`dyadic_completion`).
-/

namespace LinearStructures.Walls

open Set

section Cells

variable {ι : Type*}

/-- The locating families of the lattice with walls at the integer levels. -/
structure LatticeFam (x : Set (Set (ι → ℤ))) : Prop where
  boxes : ∀ K ∈ x, ∃ a b, a ≤ b ∧ K = Icc a b
  existence : x.Nonempty
  consistency : ∀ K ∈ x, ∀ a b, K ⊆ Icc a b → Icc a b ∈ x
  inter : ∀ K ∈ x, ∀ L ∈ x, K ∩ L ∈ x
  separation : ∀ K ∈ x, ∀ i n, K ∩ {z | z i ≤ n} ∈ x ∨ K ∩ {z | n ≤ z i} ∈ x

/-- The boxes that contain the cell with corners `u` and `v`. -/
def cellFam (u v : ι → ℤ) : Set (Set (ι → ℤ)) := {K | (∃ a b, K = Icc a b) ∧ Icc u v ⊆ K}

/-- In each direction the cell is a point or a link. -/
def IsCell (u v : ι → ℤ) : Prop := ∀ i, v i = u i ∨ v i = u i + 1

theorem IsCell.le {u v : ι → ℤ} (h : IsCell u v) : u ≤ v := fun i => by
  change u i ≤ v i
  rcases h i with h | h <;> omega

theorem cellFam_injective {u v u' v' : ι → ℤ} (h : IsCell u v) (h' : IsCell u' v')
    (e : cellFam u v = cellFam u' v') : u = u' ∧ v = v' := by
  have h1 : Icc u v ∈ cellFam u' v' := e ▸ ⟨⟨u, v, rfl⟩, le_rfl⟩
  have h2 : Icc u' v' ∈ cellFam u v := e ▸ ⟨⟨u', v', rfl⟩, le_rfl⟩
  have h3 := (Icc_subset_Icc_iff h'.le).1 h1.2
  have h4 := (Icc_subset_Icc_iff h.le).1 h2.2
  exact ⟨le_antisymm h3.1 h4.1, le_antisymm h4.2 h3.2⟩

variable [DecidableEq ι]

theorem Icc_inter_le (a b : ι → ℤ) (i : ι) (n : ℤ) :
    Icc a b ∩ {z | z i ≤ n} = Icc a (Function.update b i (min (b i) n)) := by
  ext z
  simp only [mem_inter_iff, mem_Icc, mem_ofPred_eq, le_update_iff, le_min_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, ⟨h2 i, h3⟩, fun j _ => h2 j⟩
  · rintro ⟨h1, ⟨h2, h3⟩, h4⟩
    exact ⟨⟨h1, fun j => if e : j = i then e ▸ h2 else h4 j e⟩, h3⟩

theorem Icc_inter_ge (a b : ι → ℤ) (i : ι) (n : ℤ) :
    Icc a b ∩ {z | n ≤ z i} = Icc (Function.update a i (max (a i) n)) b := by
  ext z
  simp only [mem_inter_iff, mem_Icc, mem_ofPred_eq, update_le_iff, max_le_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨⟨h1 i, h3⟩, fun j _ => h1 j⟩, h2⟩
  · rintro ⟨⟨⟨h2, h3⟩, h4⟩, h1⟩
    exact ⟨⟨fun j => if e : j = i then e ▸ h2 else h4 j e, h1⟩, h3⟩

theorem latticeFam_cellFam {u v : ι → ℤ} (h : IsCell u v) : LatticeFam (cellFam u v) where
  boxes := by
    rintro _ ⟨⟨a, b, rfl⟩, hs⟩
    exact ⟨a, b, nonempty_Icc.1 ((nonempty_Icc.2 h.le).mono hs), rfl⟩
  existence := ⟨Icc u v, ⟨u, v, rfl⟩, le_rfl⟩
  consistency := fun _ hK a b hs => ⟨⟨a, b, rfl⟩, hK.2.trans hs⟩
  inter := by
    rintro _ ⟨⟨a, b, rfl⟩, h1⟩ _ ⟨⟨a', b', rfl⟩, h2⟩
    exact ⟨⟨a ⊔ a', b ⊓ b', Icc_inter_Icc⟩, subset_inter h1 h2⟩
  separation := by
    rintro _ ⟨⟨a, b, rfl⟩, h1⟩ i n
    rcases le_or_gt (v i) n with hn | hn
    · exact .inl ⟨⟨_, _, Icc_inter_le a b i n⟩, subset_inter h1 fun z hz => (hz.2 i).trans hn⟩
    · refine .inr ⟨⟨_, _, Icc_inter_ge a b i n⟩, subset_inter h1 fun z hz => ?_⟩
      have h2 : u i ≤ z i := hz.1 i
      change n ≤ z i
      rcases h i with h | h <;> omega

/-- The locating families of the lattice with integer walls are its cells. -/
theorem cells [Finite ι] {x : Set (Set (ι → ℤ))} :
    LatticeFam x ↔ ∃ u v, IsCell u v ∧ x = cellFam u v := by
  have := Fintype.ofFinite ι
  refine ⟨fun hx => ?_, ?_⟩
  · -- a member with the least number of points
    obtain ⟨K, hK, hmin⟩ : ∃ K ∈ x, ∀ L ∈ x, K.ncard ≤ L.ncard := by
      obtain ⟨K, hK, h⟩ := (InvImage.wf ncard wellFounded_lt).has_min x hx.existence
      exact ⟨K, hK, fun L hL => not_lt.1 (h L hL)⟩
    obtain ⟨u, v, huv, rfl⟩ := hx.boxes K hK
    have hfin : (Icc u v).Finite := finite_Icc u v
    have hsub : ∀ L ∈ x, Icc u v ⊆ L := fun L hL =>
      inter_eq_left.1 (eq_of_subset_of_ncard_le inter_subset_left
        (hmin _ (hx.inter _ hK L hL)) hfin)
    refine ⟨u, v, fun i => ?_, Subset.antisymm (fun L hL => ?_) ?_⟩
    · by_contra hc
      have h1 : u i ≤ v i := huv i
      rcases hx.separation _ hK i (u i + 1) with h | h
      · have h2 : v i ≤ u i + 1 := (hsub _ h ⟨huv, le_rfl⟩).2
        omega
      · have h2 : u i + 1 ≤ u i := (hsub _ h ⟨le_rfl, huv⟩).2
        omega
    · obtain ⟨a, b, -, rfl⟩ := hx.boxes L hL
      exact ⟨⟨a, b, rfl⟩, hsub _ hL⟩
    · rintro _ ⟨⟨a, b, rfl⟩, h⟩
      exact hx.consistency _ hK a b h
  · rintro ⟨u, v, h, rfl⟩
    exact latticeFam_cellFam h

/-! ### The cells form a lattice of half the mesh -/

/-- The lower and upper corner of the cell with doubled center `w`. -/
def lowC (w : ι → ℤ) : ι → ℤ := fun i => w i / 2
def upC (w : ι → ℤ) : ι → ℤ := fun i => (w i + 1) / 2

omit [DecidableEq ι] in
theorem isCell_center (w : ι → ℤ) : IsCell (lowC w) (upC w) := fun i => by
  simp only [lowC, upC]; omega

/-- The locating families of `ℤⁿ` correspond to `ℤⁿ`, the point `w` standing for `w / 2`. -/
noncomputable def cellEquiv [Finite ι] : (ι → ℤ) ≃ {x : Set (Set (ι → ℤ)) // LatticeFam x} :=
  Equiv.ofBijective (fun w => ⟨cellFam (lowC w) (upC w), latticeFam_cellFam (isCell_center w)⟩) <| by
    constructor
    · intro w w' e
      obtain ⟨h1, h2⟩ := cellFam_injective (isCell_center w) (isCell_center w')
        (congrArg Subtype.val e)
      funext i
      have h3 := congrFun h1 i
      have h4 := congrFun h2 i
      simp only [lowC, upC] at h3 h4
      omega
    · rintro ⟨x, hx⟩
      obtain ⟨u, v, h, rfl⟩ := cells.1 hx
      refine ⟨u + v, Subtype.ext ?_⟩
      have h1 : lowC (u + v) = u := by
        funext i; have := h i; simp only [lowC, Pi.add_apply]; omega
      have h2 : upC (u + v) = v := by
        funext i; have := h i; simp only [upC, Pi.add_apply]; omega
      change cellFam (lowC (u + v)) (upC (u + v)) = _
      rw [h1, h2]

/-- The old point `p` is the point `2 p` of the new lattice. -/
theorem cell_old [Finite ι] (p : ι → ℤ) :
    (cellEquiv (2 * p)).1 = {K | (∃ a b, K = Icc a b) ∧ p ∈ K} := by
  have h1 : lowC (2 * p) = p := by
    funext i; simp only [lowC, Pi.mul_apply, Pi.ofNat_apply]; omega
  have h2 : upC (2 * p) = p := by
    funext i; simp only [upC, Pi.mul_apply, Pi.ofNat_apply]; omega
  change cellFam (lowC (2 * p)) (upC (2 * p)) = _
  rw [h1, h2]
  simp [cellFam]

/-- The old wall at the level `n` is the wall of the new lattice at the level `2 n`: a new point
is on a closed side of it exactly when some member of the family is. -/
theorem cell_sides [Finite ι] (w : ι → ℤ) (i : ι) (n : ℤ) :
    ((∃ K ∈ (cellEquiv w).1, K ⊆ {z | z i ≤ n}) ↔ w i ≤ 2 * n) ∧
      ((∃ K ∈ (cellEquiv w).1, K ⊆ {z | n ≤ z i}) ↔ 2 * n ≤ w i) := by
  have hc := isCell_center w
  have hK : Icc (lowC w) (upC w) ∈ (cellEquiv w).1 := ⟨⟨_, _, rfl⟩, le_rfl⟩
  refine ⟨⟨?_, fun h => ⟨_, hK, fun z hz => ?_⟩⟩, ⟨?_, fun h => ⟨_, hK, fun z hz => ?_⟩⟩⟩
  · rintro ⟨K, hK, hs⟩
    have : upC w i ≤ n := hs (hK.2 ⟨hc.le, le_rfl⟩)
    simp only [upC] at this; omega
  · have := hz.2 i
    simp only [upC] at this
    change z i ≤ n; omega
  · rintro ⟨K, hK, hs⟩
    have : n ≤ lowC w i := hs (hK.2 ⟨le_rfl, hc.le⟩)
    simp only [lowC] at this; omega
  · have := hz.1 i
    simp only [lowC] at this
    change n ≤ z i; omega

end Cells

/-! ### Repeating the step without end -/

section Limit

variable {ι : Type*}

/-- The lattice after `N` steps, inside `ℝⁿ`. -/
noncomputable def mesh (N : ℕ) (p : ι → ℤ) : ι → ℝ := fun i => p i / 2 ^ N

/-- Its points stay in place at the next step. -/
theorem mesh_succ (N : ℕ) (p : ι → ℤ) : mesh (N + 1) (2 * p) = mesh N p := by
  funext i
  simp only [mesh, Pi.mul_apply, Pi.ofNat_apply, Int.cast_mul, Int.cast_ofNat, pow_succ]
  field_simp

/-- The points with dyadic coordinates. -/
def dyPts (ι : Type*) : Set (ι → ℝ) := {p | ∀ i, p i ∈ dyadics}

/-- The union of all steps consists of the points with dyadic coordinates. -/
theorem dyadic_union [Finite ι] : ⋃ N, range (mesh (ι := ι) N) = dyPts ι := by
  have := Fintype.ofFinite ι
  ext p
  simp only [mem_iUnion, mem_range]
  constructor
  · rintro ⟨N, q, rfl⟩ i; exact ⟨q i, N, rfl⟩
  · intro h
    choose m n hmn using h
    let N := Finset.univ.sup n
    refine ⟨N, fun i => m i * 2 ^ (N - n i), funext fun i => ?_⟩
    have hN : n i ≤ N := Finset.le_sup (Finset.mem_univ i)
    rw [hmn i, mesh]
    push_cast
    rw [div_eq_div_iff (by positivity) (by positivity), mul_assoc, ← pow_add,
      Nat.sub_add_cancel hN]

theorem dyPts_exists [DecidableEq ι] {k k' : ι} (h : k ≠ k') {s s' : ℝ} (hs : s ∈ dyadics)
    (hs' : s' ∈ dyadics) : ∃ p : dyPts ι, p.1 k = s ∧ p.1 k' = s' := by
  have h0 : (0 : ℝ) ∈ dyadics := ⟨0, 0, by simp⟩
  refine ⟨⟨fun i => if i = k then s else if i = k' then s' else 0, fun i => ?_⟩, by simp,
    by simp [h.symm]⟩
  change (if i = k then s else if i = k' then s' else 0) ∈ dyadics
  split_ifs <;> assumption

variable [Fintype ι]

omit [Fintype ι] in
theorem dyPts_dense : DenseValues (coords (dyPts ι)) := by
  intro k s t hst
  obtain ⟨m, hm, h1, h2⟩ := levels_dyadics.dense.exists_between hst
  exact ⟨⟨fun _ => m, fun _ => hm⟩, h1, h2⟩

omit [Fintype ι] in
theorem dyPts_room : Room (coords (dyPts ι)) dyadics := by
  classical
  intro b k s hs b' k' t ht hne h
  have hd := dyPts_dense (ι := ι)
  have hk : k = k' := by
    by_contra hk
    -- a point on both levels
    have h1 : (if b then s else -s) ∈ dyadics := by
      split_ifs; exacts [hs, levels_dyadics.neg s hs]
    have h2 : (if b' then t else -t) ∈ dyadics := by
      split_ifs; exacts [ht, levels_dyadics.neg t ht]
    obtain ⟨p, h3, h4⟩ := dyPts_exists hk h1 h2
    have h5 : sv (coords (dyPts ι)) b k p = s := by
      cases b <;> simp [sv, coords, h3]
    have h6 : sv (coords (dyPts ι)) b' k' p = t := by
      cases b' <;> simp [sv, coords, h4]
    exact (h p h5.le).ne h6
  subst hk
  have hb : b = b' := by
    by_contra hb
    have hb' : b' = !b := by cases b <;> cases b' <;> simp_all
    subst hb'
    obtain ⟨p, -, h2⟩ := hd.sv b k (sub_one_lt (min s (-t)))
    have := h p (h2.le.trans (min_le_left _ _))
    rw [sv_not] at this
    linarith [h2.trans_le (min_le_right _ _)]
  subst hb
  have hst : s < t := by
    refine lt_of_le_of_ne ?_ fun e => hne ⟨rfl, rfl, e⟩
    by_contra hc
    obtain ⟨p, h3, h4⟩ := hd.sv b k (not_le.1 hc)
    exact (h p h4.le).not_gt h3
  exact ⟨(s + t) / 2, by simp only [gt_iff_lt]; linarith, fun p hp => by linarith⟩

omit [Fintype ι] in
theorem closure_dyPts : closure (dyPts ι) = univ := by
  have : dyPts ι = pi univ fun _ => dyadics := by ext; simp [dyPts]
  rw [this, closure_pi_set]
  simp [levels_dyadics.dense.closure_eq]

/-- The limit of the subdivisions, completed by its coordinate walls, is `ℝⁿ`. -/
theorem dyadic_completion :
    ∃ (h𝒮 : Good (coordSpace (coords (dyPts ι)) levels_dyadics))
      (Φ : Fam (coordSpace (coords (dyPts ι)) levels_dyadics) ≃ₜ (ι → ℝ)),
      ∀ p : dyPts ι, Φ (h𝒮.old p) = p.1 := by
  have hinj : Function.Injective (coords (dyPts ι)) := Subtype.val_injective
  obtain ⟨Φ, hΦ⟩ := coord_homeo levels_dyadics hinj dyPts_dense dyPts_room
  have e : closure (range (coords (dyPts ι))) = univ := by
    rw [coords, Subtype.range_coe, closure_dyPts]
  exact ⟨_, (Φ.trans (Homeomorph.setCongr e)).trans (Homeomorph.Set.univ _), hΦ⟩

end Limit

end LinearStructures.Walls
