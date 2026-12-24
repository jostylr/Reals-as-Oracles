import MedianConvex.Boxes

/-!
# Lattices, trees and the rank (Sections 2 and 5 of `median-convex.tex`)
-/

namespace MedianConvex

open Set

/-! ### Distributive lattices -/

/-- A distributive lattice with `(a ∧ b) ∨ (b ∧ c) ∨ (a ∧ c)` is a median algebra. -/
@[reducible] def latticeMedianAlgebra (L : Type*) [DistribLattice L] : MedianAlgebra L where
  med a b c := a ⊓ b ⊔ b ⊓ c ⊔ a ⊓ c
  med_self a b := by
    rw [inf_idem, sup_assoc, sup_idem, sup_inf_self]
  med_comm12 a b c := by rw [inf_comm b a, sup_assoc, sup_assoc, sup_comm (b ⊓ c)]
  med_comm23 a b c := by
    rw [inf_comm c b, sup_assoc, sup_assoc, sup_comm (a ⊓ b), sup_comm (a ⊓ c), sup_assoc,
      sup_assoc, sup_comm (a ⊓ b)]
  med_dist a b c d e := by
    have key : ∀ x : L, x ⊓ d ⊔ d ⊓ e ⊔ x ⊓ e = x ⊓ (d ⊔ e) ⊔ d ⊓ e := fun x => by
      rw [inf_sup_left, sup_assoc, sup_assoc, sup_comm (d ⊓ e)]
    rw [key, key, key]
    have hle : d ⊓ e ≤ d ⊔ e := inf_le_left.trans le_sup_left
    apply le_antisymm
    · refine sup_le ?_ ?_
      · rw [inf_sup_right, inf_sup_right]
        refine sup_le (sup_le ?_ ?_) ?_
        · exact le_sup_of_le_left (le_sup_of_le_left (le_inf (inf_le_left.trans inf_le_left)
            (le_sup_of_le_left (le_inf (inf_le_left.trans inf_le_right) inf_le_right))))
        · exact le_sup_of_le_left (le_sup_of_le_right (le_inf
            (le_sup_of_le_left (le_inf (inf_le_left.trans inf_le_left) inf_le_right))
            (le_sup_of_le_left (le_inf (inf_le_left.trans inf_le_right) inf_le_right))))
        · exact le_sup_of_le_right (le_inf (inf_le_left.trans inf_le_left)
            (le_sup_of_le_left (le_inf (inf_le_left.trans inf_le_right) inf_le_right)))
      · exact le_sup_of_le_left (le_sup_of_le_right (le_inf le_sup_right le_sup_right))
    · refine sup_le (sup_le ?_ ?_) ?_
      · rw [inf_sup_left]
        refine sup_le (le_sup_of_le_left (le_inf ?_ (inf_le_right.trans inf_le_right)))
          (le_sup_of_le_right inf_le_right)
        exact le_sup_of_le_left (le_sup_of_le_left (le_inf inf_le_left
          (inf_le_right.trans inf_le_left)))
      · rw [← sup_inf_right]
        refine sup_le_sup_right (le_inf ?_ (inf_le_left.trans inf_le_right)) _
        exact le_sup_of_le_left (le_sup_of_le_right (le_inf (inf_le_left.trans inf_le_left)
          (inf_le_right.trans inf_le_left)))
      · rw [inf_sup_left]
        refine sup_le (le_sup_of_le_left (le_inf ?_ (inf_le_right.trans inf_le_right)))
          (le_sup_of_le_right inf_le_right)
        exact le_sup_of_le_right (le_inf inf_le_left (inf_le_right.trans inf_le_left))

/-- For a linear order this is the median of the line. -/
theorem lattice_med_eq_line {Q : Type*} [LinearOrder Q] :
    latticeMedianAlgebra Q = lineMedianAlgebra Q := by
  unfold latticeMedianAlgebra lineMedianAlgebra
  congr 1
  funext a b c
  change max (max (min a b) (min b c)) (min a c) = max (min a b) (min (max a b) c)
  rw [min_max_distrib_right, max_assoc, max_comm (min b c)]

/-! ### The rank -/

/-- The median of three truth values. -/
instance : MedianAlgebra Bool := lineMedianAlgebra Bool

/-- A map that preserves the median. -/
def IsHom {M N : Type*} [MedianAlgebra M] [MedianAlgebra N] (h : M → N) : Prop :=
  ∀ a b c, h (med a b c) = med (h a) (h b) (h c)

/-- The cube with `n` directions embeds in `M`. -/
def HasCube (M : Type*) [MedianAlgebra M] (n : ℕ) : Prop :=
  ∃ h : (Fin n → Bool) → M, Function.Injective h ∧ IsHom h

/-- The rank of `M` is `n`: the cube with `n` directions embeds and no larger one does. -/
def HasRank (M : Type*) [MedianAlgebra M] (n : ℕ) : Prop := HasCube M n ∧ ∀ m, HasCube M m → m ≤ n

theorem IsHom.seg {M N : Type*} [MedianAlgebra M] [MedianAlgebra N] {h : M → N} (hh : IsHom h)
    {a b c : M} (hc : c ∈ seg a b) : h c ∈ seg (h a) (h b) := by
  rw [mem_seg, ← hh, mem_seg.1 hc]

/-- In a square, two opposite corners are between the other two. -/
theorem square_seg {ι : Type*} [DecidableEq ι] (u : ι → Bool) {j k : ι} (hjk : j ≠ k) :
    u ∈ seg (Function.update u j (!u j)) (Function.update u k (!u k)) := by
  rw [mem_seg]
  funext i
  change lineMed _ _ _ = _
  by_cases h1 : i = j
  · subst h1; simp only [Function.update_self, Function.update_of_ne hjk]
    cases u i <;> rfl
  · by_cases h2 : i = k
    · subst h2; simp only [Function.update_self, Function.update_of_ne h1]
      cases u i <;> rfl
    · simp only [Function.update_of_ne h1, Function.update_of_ne h2]
      cases u i <;> rfl

attribute [local instance] lineMedianAlgebra in
/-- Four points of a line cannot be a proper square. -/
theorem line_no_square {Q : Type*} [LinearOrder Q] {o p q s : Q} (h1 : o ∈ seg p q)
    (h3 : p ∈ seg o s) (h4 : q ∈ seg o s) : o = p ∨ o = q := by
  rw [line_seg, mem_uIcc] at h1 h3 h4
  by_contra hc
  obtain ⟨_, _⟩ := not_or.1 hc
  rcases h1 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases h3 with ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases h4 with ⟨_, _⟩ | ⟨_, _⟩ <;> order

attribute [local instance] lineMedianAlgebra in
/-- A homomorphism from a cube to a line depends on at most one direction. -/
theorem hom_line_one {Q : Type*} [LinearOrder Q] {ι : Type*} [DecidableEq ι]
    {h : (ι → Bool) → Q} (hh : IsHom h) (u : ι → Bool) {j k : ι} (hjk : j ≠ k)
    (hj : h (Function.update u j (!u j)) ≠ h u) : h (Function.update u k (!u k)) = h u := by
  -- the four corners `u`, `p`, `q`, `s`
  set p := Function.update u j (!u j) with hp
  set q := Function.update u k (!u k) with hq
  set s := Function.update p k (!p k) with hs
  have hs' : s = Function.update q j (!q j) := by
    rw [hs, hp, hq, Function.update_of_ne hjk.symm, Function.update_of_ne hjk,
      Function.update_comm hjk]
  have e1 : Function.update p j (!p j) = u := by simp [hp]
  have e2 : Function.update q k (!q k) = u := by simp [hq]
  have h1 : u ∈ seg p q := square_seg u hjk
  have h2 : p ∈ seg u s := by have := square_seg p hjk; rwa [e1, ← hs] at this
  have h3 : q ∈ seg u s := by
    have := square_seg q hjk; rwa [e2, ← hs', seg_comm] at this
  exact ((line_no_square (hh.seg h1) (hh.seg h2) (hh.seg h3)).resolve_left
    fun e => hj e.symm).symm

attribute [local instance] lineMedianAlgebra in
/-- A homomorphism from a cube to a line that moves in the direction `j` at one corner does not
move in any other direction at any corner. -/
theorem hom_line_direction {Q : Type*} [LinearOrder Q] {ι : Type*} [DecidableEq ι]
    {h : (ι → Bool) → Q} (hh : IsHom h) (u v : ι → Bool) {j : ι}
    (hj : h (Function.update u j (!u j)) = h u) : h (Function.update v j (!v j)) = h v := by
  -- the edge at `v` is the projection of the edge at `u`
  have key : ∀ b : Bool, Function.update v j b =
      med (Function.update v j false) (Function.update v j true) (Function.update u j b) := by
    intro b
    funext i
    change _ = lineMed _ _ _
    by_cases hi : i = j
    · subst hi; simp only [Function.update_self]; cases b <;> rfl
    · simp only [Function.update_of_ne hi]; cases v i <;> cases u i <;> rfl
  have h1 : ∀ b c : Bool, h (Function.update u j b) = h (Function.update u j c) := by
    have h2 : h (Function.update u j (!u j)) = h (Function.update u j (u j)) := by
      rw [hj, Function.update_eq_self]
    intro b c
    cases b <;> cases c <;> cases hu : u j <;> simp_all
  rw [key, hh, h1 _ (v j), ← hh, ← key, Function.update_eq_self]

section Rank

attribute [local instance] lineMedianAlgebra

/-- Every median algebra with two points contains an edge. -/
theorem hasCube_one {M : Type*} [MedianAlgebra M] [Nontrivial M] : HasCube M 1 := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne M
  refine ⟨fun u => if u 0 then b else a, fun u v h => funext fun i => ?_, fun u v w => ?_⟩
  · rw [Subsingleton.elim i 0]
    simp only at h
    cases hu : u 0 <;> cases hv : v 0 <;> simp only [hu, hv] at h ⊢ <;> simp at h
    · exact (hab h).elim
    · exact (hab h.symm).elim
  · change (if lineMed (u 0) (v 0) (w 0) then b else a) = _
    cases hu : u 0 <;> cases hv : v 0 <;> cases hw : w 0 <;> simp [lineMed, hu, hv, hw]

/-- The product of `n` lines with at least two points has rank `n`. -/
theorem hasRank_pi {n : ℕ} {Q : Fin n → Type*} [∀ i, LinearOrder (Q i)] [∀ i, Nontrivial (Q i)] :
    HasRank (∀ i, Q i) n := by
  constructor
  · -- choose two points on every line
    have : ∀ i, ∃ a b : Q i, a < b := fun i => exists_pair_lt (Q i)
    choose a b hab using this
    refine ⟨fun u i => if u i then b i else a i, fun u v h => ?_, fun u v w => ?_⟩
    · funext i
      have h1 := congrFun h i
      simp only at h1
      cases hu : u i <;> cases hv : v i <;> simp only [hu, hv] at h1 ⊢ <;> simp at h1
      · exact ((hab i).ne h1).elim
      · exact ((hab i).ne' h1).elim
    · funext i
      change (if lineMed (u i) (v i) (w i) then b i else a i) = lineMed _ _ _
      have := (hab i).le
      cases hu : u i <;> cases hv : v i <;> cases hw : w i <;> simp [lineMed, hu, hv, hw, this]
  · rintro m ⟨h, hinj, hh⟩
    -- every direction of the cube moves some coordinate
    have hmove : ∀ j : Fin m, ∃ i, h (Function.update (fun _ => false) j true) i ≠
        h (fun _ => false) i := by
      intro j
      by_contra hcon
      push Not at hcon
      have := congrFun (hinj (funext hcon)) j
      simp at this
    choose c hc using hmove
    have hc_inj : Function.Injective c := by
      intro j k hjk
      by_contra hne
      have hhom : IsHom fun u => h u (c j) := fun u v w => congrFun (hh u v w) (c j)
      have h1 := hom_line_one hhom (fun _ => false) hne (by simpa using hc j)
      have h2 := hc k
      rw [← hjk] at h2
      exact h2 (by simpa using h1)
    simpa using Fintype.card_le_of_injective c hc_inj

/-- A line with at least two points has rank `1`. -/
theorem hasRank_line {Q : Type*} [LinearOrder Q] [Nontrivial Q] : HasRank Q 1 :=
  ⟨hasCube_one, fun m ⟨g, g1, g2⟩ => (hasRank_pi (n := 1) (Q := fun _ => Q)).2 m
    ⟨fun u _ => g u, fun _ _ e => g1 (congrFun e 0), fun a b c => funext fun _ => g2 a b c⟩⟩

end Rank

end MedianConvex
