import MedianConvex.Examples

/-!
# Trees (Section 2 of `median_convex.tex`)

The vertices of a tree form a median algebra of rank `1`, the median of `a, b, c` being the only
common vertex of the three paths that join them.
-/

namespace MedianConvex

open Set SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- The vertices of the path from `u` to `v` in a tree. -/
def onPath (hG : G.IsTree) (u v : V) : Set V :=
  {w | w ∈ (hG.existsUnique_path u v).choose.support}

variable (hG : G.IsTree)

include hG

theorem mem_onPath {u v w : V} {p : G.Walk u v} (hp : p.IsPath) : w ∈ onPath hG u v ↔ w ∈ p.support := by
  rw [(hG.existsUnique_path u v).choose_spec.2 p hp]; rfl

theorem exists_path (u v : V) : ∃ p : G.Walk u v, p.IsPath := (hG.existsUnique_path u v).exists

theorem onPath_comm (u v : V) : onPath hG u v = onPath hG v u := by
  obtain ⟨p, hp⟩ := exists_path hG u v
  ext w
  rw [mem_onPath hG hp, mem_onPath hG hp.reverse, Walk.support_reverse, List.mem_reverse]

theorem left_onPath (u v : V) : u ∈ onPath hG u v := by
  obtain ⟨p, hp⟩ := exists_path hG u v
  exact (mem_onPath hG hp).2 p.start_mem_support

theorem right_onPath (u v : V) : v ∈ onPath hG u v := by
  rw [onPath_comm]; exact left_onPath hG v u

theorem onPath_self (u : V) : onPath hG u u = {u} := by
  ext w; rw [mem_onPath hG (Walk.IsPath.nil (u := u))]; simp

/-- The path from `u` to `v` runs inside the paths over any third vertex. -/
theorem onPath_triangle (u v w : V) : onPath hG u v ⊆ onPath hG u w ∪ onPath hG w v := by
  classical
  obtain ⟨p, hp⟩ := exists_path hG u w
  obtain ⟨q, hq⟩ := exists_path hG w v
  intro z hz
  have h1 := (p.append q).support_bypass_subset_support
    ((mem_onPath hG (p.append q).bypass_isPath).1 hz)
  rw [Walk.mem_support_append_iff] at h1
  exact h1.imp (mem_onPath hG hp).2 (mem_onPath hG hq).2

/-- A vertex of a path splits it into two paths that share only that vertex. -/
theorem onPath_split {u v w : V} (hw : w ∈ onPath hG u v) :
    onPath hG u w ⊆ onPath hG u v ∧ onPath hG w v ⊆ onPath hG u v ∧
      ∀ z, z ∈ onPath hG u w → z ∈ onPath hG w v → z = w := by
  obtain ⟨p, hp⟩ := exists_path hG u v
  obtain ⟨q, r, hq, hr, rfl⟩ := hp.mem_support_iff_exists_append.1 ((mem_onPath hG hp).1 hw)
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z h1 h2 => ?_⟩
  · exact (mem_onPath hG hp).2 (Walk.mem_support_append_iff _ _ |>.2
      (.inl ((mem_onPath hG hq).1 hz)))
  · exact (mem_onPath hG hp).2 (Walk.mem_support_append_iff _ _ |>.2
      (.inr ((mem_onPath hG hr).1 hz)))
  · by_contra hne
    exact hp.ne_of_mem_support_of_append hne ((mem_onPath hG hq).1 h1)
      ((mem_onPath hG hr).1 h2) rfl

/-- Two paths that share only the vertex `w` join to a path. -/
theorem onPath_join {u v w : V} (h : ∀ z, z ∈ onPath hG u w → z ∈ onPath hG w v → z = w) :
    w ∈ onPath hG u v := by
  obtain ⟨p, hp⟩ := exists_path hG u w
  obtain ⟨q, hq⟩ := exists_path hG w v
  have hpq : (p.append q).IsPath := by
    rw [Walk.isPath_append]
    refine ⟨hp, hq.tail, fun z h1 h2 => ?_⟩
    have h3 := h z ((mem_onPath hG hp).2 h1) ((mem_onPath hG hq).2 (List.mem_of_mem_tail h2))
    subst h3
    have h4 := hq.support_nodup
    rw [← Walk.cons_tail_support, List.nodup_cons] at h4
    exact h4.1 h2
  exact (mem_onPath hG hpq).2 (Walk.mem_support_append_iff _ _ |>.2 (.inl p.end_mem_support))

/-- Vertices on each other's paths from a root coincide. -/
theorem onPath_antisymm {r u v : V} (h1 : u ∈ onPath hG r v) (h2 : v ∈ onPath hG r u) : u = v :=
  ((onPath_split hG h1).2.2 v h2 (right_onPath hG u v)).symm

/-- The three paths between `a`, `b` and `c` have a common vertex. -/
theorem exists_meet (a b c : V) :
    ∃ m, m ∈ onPath hG a b ∧ m ∈ onPath hG b c ∧ m ∈ onPath hG a c := by
  have hfin : ∀ u v, (onPath hG u v).Finite := fun u v => by
    obtain ⟨p, hp⟩ := exists_path hG u v
    refine (List.finite_toSet p.support).subset fun w hw => (mem_onPath hG hp).1 hw
  -- the last vertex on the path from `c` to `a` that is on the path from `c` to `b`
  obtain ⟨m, ⟨h1, h2⟩, hmax⟩ := ((hfin c a).inter_of_left (onPath hG c b)).exists_maximalFor
    (fun m => (onPath hG c m).ncard) _ ⟨c, left_onPath hG c a, left_onPath hG c b⟩
  refine ⟨m, onPath_join hG fun z h3 h4 => ?_, by rwa [onPath_comm], by rwa [onPath_comm]⟩
  rw [onPath_comm] at h3
  have hza : z ∈ onPath hG c a := (onPath_split hG h1).2.1 h3
  have hzb : z ∈ onPath hG c b := (onPath_split hG h2).2.1 h4
  -- `m` is on the path from `c` to `z`
  have hmz : m ∈ onPath hG c z := by
    rcases onPath_triangle hG c a z h1 with h | h
    · exact h
    · rw [(onPath_split hG h3).2.2 m (left_onPath hG m z) h]; exact right_onPath hG c z
  have hle := hmax ⟨hza, hzb⟩ (ncard_le_ncard (onPath_split hG hmz).1 (hfin c z))
  have heq := eq_of_subset_of_ncard_le (onPath_split hG hmz).1 hle (hfin c z)
  exact onPath_antisymm hG (heq ▸ right_onPath hG c z) hmz

/-- Seen from a root `r`, the common vertex is the majority of the three. -/
theorem onPath_meet {a b c m : V} (r : V) (h1 : m ∈ onPath hG a b) (h2 : m ∈ onPath hG b c)
    (h3 : m ∈ onPath hG a c) : onPath hG r m = (latticeMedianAlgebra (Set V)).med
      (onPath hG r a) (onPath hG r b) (onPath hG r c) := by
  -- a vertex on two of the paths is on the path to `m`
  have up : ∀ {a b : V}, m ∈ onPath hG a b → ∀ z, z ∈ onPath hG r a → z ∈ onPath hG r b →
      z ∈ onPath hG r m := by
    intro a b h z ha hb
    rcases onPath_triangle hG r a m ha with h4 | h4
    · exact h4
    rcases onPath_triangle hG r b m hb with h5 | h5
    · exact h5
    rw [onPath_comm] at h4
    rw [(onPath_split hG h).2.2 z h4 h5]; exact right_onPath hG r m
  -- a vertex on the path to `m` misses at most one of the paths
  have down : ∀ {a b : V}, m ∈ onPath hG a b → ∀ z ∈ onPath hG r m, z ∈ onPath hG r a ∨
      z ∈ onPath hG r b := by
    intro a b h z hz
    by_contra hc
    obtain ⟨h4, h5⟩ := not_or.1 hc
    have h6 := (onPath_triangle hG r m a hz).resolve_left h4
    have h7 := (onPath_triangle hG r m b hz).resolve_left h5
    rw [onPath_comm hG b] at h7
    have h8 := (onPath_split hG h).2.2 z h6 h7
    subst h8
    rcases onPath_triangle hG a b r h with h | h
    · rw [onPath_comm] at h; exact h4 h
    · exact h5 h
  ext z
  change _ ↔ (((_ ∧ _) ∨ _ ∧ _) ∨ _ ∧ _)
  constructor
  · intro hz
    have h4 := down h1 z hz
    have h5 := down h2 z hz
    have h6 := down h3 z hz
    tauto
  · rintro ((⟨h, h'⟩ | ⟨h, h'⟩) | ⟨h, h'⟩)
    · exact up h1 z h h'
    · exact up h2 z h h'
    · exact up h3 z h h'

theorem meet_unique {a b c m m' : V} (h1 : m ∈ onPath hG a b) (h2 : m ∈ onPath hG b c)
    (h3 : m ∈ onPath hG a c) (h1' : m' ∈ onPath hG a b) (h2' : m' ∈ onPath hG b c)
    (h3' : m' ∈ onPath hG a c) : m = m' := by
  have e := (onPath_meet hG a h1 h2 h3).trans (onPath_meet hG a h1' h2' h3').symm
  exact onPath_antisymm hG (e ▸ right_onPath hG a m) (e ▸ right_onPath hG a m')

/-- The vertices of a tree are a median algebra: `med a b c` is where the three paths meet. -/
@[reducible] noncomputable def treeMedianAlgebra : MedianAlgebra V where
  med a b c := (exists_meet hG a b c).choose
  med_self a b :=
    (Set.ext_iff.1 (onPath_self hG a) _).1 (exists_meet hG a a b).choose_spec.1
  med_comm12 a b c := by
    obtain ⟨h1, h2, h3⟩ := (exists_meet hG a b c).choose_spec
    obtain ⟨h1', h2', h3'⟩ := (exists_meet hG b a c).choose_spec
    exact meet_unique hG h1 h2 h3 (by rwa [onPath_comm]) h3' h2'
  med_comm23 a b c := by
    obtain ⟨h1, h2, h3⟩ := (exists_meet hG a b c).choose_spec
    obtain ⟨h1', h2', h3'⟩ := (exists_meet hG a c b).choose_spec
    exact meet_unique hG h1 h2 h3 h3' (by rwa [onPath_comm]) h1'
  med_dist a b c d e := by
    -- the paths from a root carry the median to that of a distributive lattice
    have key : ∀ a b c r : V, onPath hG r (exists_meet hG a b c).choose =
        (latticeMedianAlgebra (Set V)).med (onPath hG r a) (onPath hG r b) (onPath hG r c) :=
      fun a b c r => by
        obtain ⟨h1, h2, h3⟩ := (exists_meet hG a b c).choose_spec
        exact onPath_meet hG r h1 h2 h3
    have h : ∀ {u v : V}, onPath hG a u = onPath hG a v → u = v := fun {u v} e =>
      onPath_antisymm hG (e ▸ right_onPath hG a u) (e ▸ right_onPath hG a v)
    apply h
    rw [key, key, key, key, key]
    exact (latticeMedianAlgebra (Set V)).med_dist _ _ _ _ _

/-- The median is the only common vertex of the three paths. -/
theorem tree_med_iff {a b c m : V} : (treeMedianAlgebra hG).med a b c = m ↔
    m ∈ onPath hG a b ∧ m ∈ onPath hG b c ∧ m ∈ onPath hG a c := by
  have h := (exists_meet hG a b c).choose_spec
  constructor
  · rintro rfl; exact h
  · rintro ⟨h1, h2, h3⟩; exact meet_unique hG h.1 h.2.1 h.2.2 h1 h2 h3

/-- The intervals of this median algebra are the paths. -/
theorem tree_seg (a b : V) : @seg V (treeMedianAlgebra hG) a b = onPath hG a b := by
  ext c
  change (treeMedianAlgebra hG).med a c b = c ↔ _
  rw [tree_med_iff]
  exact ⟨fun h => h.2.2, fun h => ⟨right_onPath hG a c, left_onPath hG c b, h⟩⟩

/-- A tree with at least two vertices has rank `1`. -/
theorem hasRank_tree [Nontrivial V] : @HasRank V (treeMedianAlgebra hG) 1 := by
  let _ := treeMedianAlgebra hG
  refine ⟨hasCube_one, fun m ⟨h, hinj, hh⟩ => ?_⟩
  by_contra hm
  -- a square in the cube
  let j : Fin m := ⟨0, by omega⟩
  let k : Fin m := ⟨1, by omega⟩
  let f : Bool → Bool → Fin m → Bool := fun x y i => if i = j then x else if i = k then y else false
  have hf : ∀ x y x' y' x'' y'', lineMed x x'' x' = x'' → lineMed y y'' y' = y'' →
      h (f x'' y'') ∈ onPath hG (h (f x y)) (h (f x' y')) := by
    intro x y x' y' x'' y'' hx hy
    rw [← tree_seg hG]
    refine hh.seg (mem_seg.2 (funext fun i => ?_))
    change lineMed _ _ _ = _
    simp only [f]
    split_ifs
    · exact hx
    · exact hy
    · rfl
  have h1 := hf true false false true false false rfl rfl
  have h2 := hf true false false true true true rfl rfl
  have h3 := hf false false true true true false rfl rfl
  have h4 := hf false false true true false true rfl rfl
  have hjk : k ≠ j := by simp [j, k]
  -- the corner `(0, 1)` is on one side of `(1, 0)` on the path from `(0, 0)` to `(1, 1)`
  rcases onPath_triangle hG _ _ (h (f true false)) h4 with h5 | h5
  · have h6 := (onPath_split hG h5).2.2 _ (left_onPath hG _ _) (by rwa [onPath_comm])
    have := congrFun (hinj h6) k
    simp [f, hjk] at this
  · have h6 := (onPath_split hG h5).2.2 _ h2 (right_onPath hG _ _)
    have := congrFun (hinj h6) j
    simp [f] at this

end MedianConvex
