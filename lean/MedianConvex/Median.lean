import Mathlib

/-!
# Median algebras (Section 2 of `median-convex.tex`)

The axioms (M1) to (M3), intervals, projections, and the standard facts (F1) to (F6) that the
paper quotes from the literature.  Here they are derived from the axioms.
-/

namespace MedianConvex

open Set

/-- A median algebra: a ternary operation with (M1), (M2), (M3). -/
class MedianAlgebra (M : Type*) where
  /-- The median. -/
  med : M → M → M → M
  /-- (M1) -/
  med_self : ∀ a b, med a a b = a
  /-- (M2), first generator of the permutations. -/
  med_comm12 : ∀ a b c, med a b c = med b a c
  /-- (M2), second generator of the permutations. -/
  med_comm23 : ∀ a b c, med a b c = med a c b
  /-- (M3) -/
  med_dist : ∀ a b c d e, med (med a b c) d e = med a (med b d e) (med c d e)

export MedianAlgebra (med)

variable {M : Type*} [MedianAlgebra M]

theorem med_comm12 (a b c : M) : med a b c = med b a c := MedianAlgebra.med_comm12 a b c
theorem med_comm23 (a b c : M) : med a b c = med a c b := MedianAlgebra.med_comm23 a b c
theorem med_comm13 (a b c : M) : med a b c = med c b a := by
  rw [med_comm12, med_comm23, med_comm12]
theorem med_rot (a b c : M) : med a b c = med b c a := by rw [med_comm12, med_comm23]
theorem med_rot' (a b c : M) : med a b c = med c a b := by rw [med_comm23, med_comm12]

@[simp] theorem med_self (a b : M) : med a a b = a := MedianAlgebra.med_self a b
@[simp] theorem med_self' (a b : M) : med a b a = a := by rw [med_comm23, med_self]
@[simp] theorem med_self'' (a b : M) : med b a a = a := by rw [med_comm12, med_self']

/-- (M3) with the projected pair written first. -/
theorem med_med (a b r s t : M) : med a b (med r s t) = med r (med a b s) (med a b t) := by
  rw [med_rot' a b (med r s t), MedianAlgebra.med_dist, med_rot s a b, med_rot t a b]

/-- The projection onto `a ∣ b` is idempotent. -/
@[simp] theorem med_idem (a b t : M) : med a b (med a b t) = med a b t := by
  rw [med_comm13 a b t, med_med, med_self'', med_self', med_comm13]

/-- (F2): the projection onto `a ∣ b` is a homomorphism. -/
theorem med_hom (a b r s t : M) :
    med a b (med r s t) = med (med a b r) (med a b s) (med a b t) := by
  have h1 : med a b (med r s t) = med r (med a b s) (med a b t) := med_med a b r s t
  have h2 : med a b (med (med a b s) r (med a b t))
      = med (med a b s) (med a b r) (med a b (med a b t)) := med_med a b _ r _
  rw [med_idem] at h2
  calc med a b (med r s t) = med a b (med a b (med r s t)) := (med_idem a b _).symm
    _ = med a b (med r (med a b s) (med a b t)) := by rw [h1]
    _ = med a b (med (med a b s) r (med a b t)) := by rw [med_comm12 r]
    _ = med (med a b s) (med a b r) (med a b t) := h2
    _ = med (med a b r) (med a b s) (med a b t) := med_comm12 _ _ _

/-- The interval `a ∣ b`: the points between `a` and `b`. -/
def seg (a b : M) : Set M := {c | med a c b = c}

theorem mem_seg {a b c : M} : c ∈ seg a b ↔ med a c b = c := Iff.rfl

theorem mem_seg' {a b c : M} : c ∈ seg a b ↔ med a b c = c := by
  rw [mem_seg, med_comm23]

theorem seg_comm (a b : M) : seg a b = seg b a := by
  ext c; rw [mem_seg, mem_seg, med_comm13]

@[simp] theorem left_mem_seg (a b : M) : a ∈ seg a b := by simp [mem_seg]
@[simp] theorem right_mem_seg (a b : M) : b ∈ seg a b := by simp [mem_seg]

@[simp] theorem seg_self (a : M) : seg a a = {a} := by
  ext c
  rw [mem_seg, med_self']
  exact eq_comm

theorem seg_nonempty (a b : M) : (seg a b).Nonempty := ⟨a, left_mem_seg a b⟩

/-- (F1): the projection maps into the interval. -/
@[simp] theorem med_mem_seg (a b t : M) : med a b t ∈ seg a b := by
  rw [mem_seg', med_idem]

/-- (F1): every point of `a ∣ b` has the form `med a b t`. -/
theorem seg_eq_range (a b : M) : seg a b = range (med a b) := by
  ext c
  constructor
  · intro h; exact ⟨c, mem_seg'.1 h⟩
  · rintro ⟨t, rfl⟩; exact med_mem_seg a b t

/-- (F3): intervals are convex. -/
theorem seg_convex {a b c d e : M} (hc : c ∈ seg a b) (hd : d ∈ seg a b) (he : e ∈ seg c d) :
    e ∈ seg a b := by
  rw [mem_seg'] at *
  have := med_med a b e c d
  rw [hc, hd, med_comm12 e c, med_comm23 c e, he] at this
  exact this

theorem seg_subset {a b c d : M} (hc : c ∈ seg a b) (hd : d ∈ seg a b) : seg c d ⊆ seg a b :=
  fun _ he => seg_convex hc hd he

/-- (F4): the gate of `t` in `a ∣ b` is between `t` and each point of `a ∣ b`. -/
theorem gate_between {a b i : M} (t : M) (hi : i ∈ seg a b) : med a b t ∈ seg t i := by
  rw [mem_seg'] at hi
  rw [mem_seg]
  have := med_med a b t t i
  rw [med_self, hi] at this
  rw [← this]

/-- (F4): the gate is the only point of the interval between `t` and every point of it. -/
theorem gate_unique {a b t g : M} (hg : g ∈ seg a b) (h : ∀ i ∈ seg a b, g ∈ seg t i) :
    g = med a b t := by
  have h1 : med t g (med a b t) = g := h _ (med_mem_seg a b t)
  have h2 : med t (med a b t) g = med a b t := gate_between t hg
  rw [← h1, med_comm23, h2]

/-- (F1): the projection does not depend on the choice of ends. -/
theorem gate_congr {a b c d : M} (h : seg a b = seg c d) (t : M) : med a b t = med c d t := by
  apply gate_unique
  · rw [← h]; exact med_mem_seg a b t
  · intro i hi
    rw [← h] at hi
    exact gate_between t hi

/-- (F5). -/
theorem between_trans {p c d j : M} (hc : c ∈ seg p d) (hd : d ∈ seg p j) : d ∈ seg c j := by
  rw [mem_seg] at *
  have := MedianAlgebra.med_dist c p d d j
  rw [med_comm12 c p d, hc, hd, med_self] at this
  simpa using this

/-- (F6), Helly for three convex sets: the median of three pairwise common points is in all
three. -/
theorem med_mem_of_convex {C₁ C₂ C₃ : Set M}
    (h₁ : ∀ a ∈ C₁, ∀ b ∈ C₁, seg a b ⊆ C₁) (h₂ : ∀ a ∈ C₂, ∀ b ∈ C₂, seg a b ⊆ C₂)
    (h₃ : ∀ a ∈ C₃, ∀ b ∈ C₃, seg a b ⊆ C₃) {a b c : M} (ha : a ∈ C₁ ∩ C₂) (hb : b ∈ C₂ ∩ C₃)
    (hc : c ∈ C₁ ∩ C₃) : med a b c ∈ C₁ ∩ C₂ ∩ C₃ := by
  refine ⟨⟨h₁ a ha.1 c hc.1 ?_, h₂ a ha.2 b hb.1 (med_mem_seg a b c)⟩, h₃ b hb.2 c hc.2 ?_⟩
  · rw [med_comm23]; exact med_mem_seg a c b
  · rw [med_rot]; exact med_mem_seg b c a

/-- A set is an interval. -/
def IsSeg (I : Set M) : Prop := ∃ a b, I = seg a b

theorem isSeg_seg (a b : M) : IsSeg (seg a b) := ⟨a, b, rfl⟩

theorem IsSeg.nonempty {I : Set M} (h : IsSeg I) : I.Nonempty := by
  obtain ⟨a, b, rfl⟩ := h; exact seg_nonempty a b

theorem IsSeg.convex {I : Set M} (h : IsSeg I) : ∀ a ∈ I, ∀ b ∈ I, seg a b ⊆ I := by
  obtain ⟨a, b, rfl⟩ := h
  exact fun c hc d hd => seg_subset hc hd

theorem isSeg_singleton (p : M) : IsSeg ({p} : Set M) := ⟨p, p, (seg_self p).symm⟩

/-- (F6) for three intervals. -/
theorem helly_three {I J K : Set M} (hI : IsSeg I) (hJ : IsSeg J) (hK : IsSeg K)
    (hIJ : (I ∩ J).Nonempty) (hJK : (J ∩ K).Nonempty) (hIK : (I ∩ K).Nonempty) :
    (I ∩ J ∩ K).Nonempty := by
  obtain ⟨a, ha⟩ := hIJ
  obtain ⟨b, hb⟩ := hJK
  obtain ⟨c, hc⟩ := hIK
  exact ⟨_, med_mem_of_convex hI.convex hJ.convex hK.convex ha hb hc⟩

/-- Lemma 2.1: the projection of an interval is the interval between the projected ends. -/
theorem image_seg (c d a b : M) : med c d '' seg a b = seg (med c d a) (med c d b) := by
  ext y
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [mem_seg'] at ht
    rw [← ht, med_hom, mem_seg', med_idem]
  · intro hy
    have hy' : med c d y = y :=
      mem_seg'.1 (seg_convex (med_mem_seg c d a) (med_mem_seg c d b) hy)
    refine ⟨med a b y, med_mem_seg a b y, ?_⟩
    rw [med_hom, hy']
    exact mem_seg'.1 hy

/-- Lemma 2.2: the intersection of two intersecting intervals is an interval. -/
theorem seg_inter_seg {a b c d : M} (h : (seg a b ∩ seg c d).Nonempty) :
    seg a b ∩ seg c d = seg (med a b c) (med a b d) := by
  obtain ⟨p, hpI, hpJ⟩ := h
  rw [← image_seg]
  ext y
  constructor
  · rintro ⟨hyI, hyJ⟩
    exact ⟨y, hyJ, mem_seg'.1 hyI⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨med_mem_seg a b t, ?_⟩
    exact seg_convex ht hpJ (gate_between t hpI)

theorem IsSeg.inter {I J : Set M} (hI : IsSeg I) (hJ : IsSeg J) (h : (I ∩ J).Nonempty) :
    IsSeg (I ∩ J) := by
  obtain ⟨a, b, rfl⟩ := hI
  obtain ⟨c, d, rfl⟩ := hJ
  exact ⟨_, _, seg_inter_seg h⟩

/-- Lemma 2.3: mutually nearest points of two intervals. -/
theorem exists_mutual_gates (a b a' b' : M) :
    ∃ c ∈ seg a b, ∃ d ∈ seg a' b', med a b d = c ∧ med a' b' c = d := by
  refine ⟨med a b (med a' b' a), med_mem_seg _ _ _, med a' b' a, med_mem_seg _ _ _, rfl, ?_⟩
  symm
  apply gate_unique (med_mem_seg _ _ _)
  intro j hj
  exact between_trans (by rw [seg_comm]; exact gate_between _ (left_mem_seg a b)) (gate_between a hj)

end MedianConvex
