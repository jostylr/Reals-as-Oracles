import MetricBalls.PositiveFilters

/-! # Listed covers with the logical assumption made explicit

The recursion builds predicates. Excluded middle is used to prove that a
permissible entry was reached, never to extract a selector in Type. -/
namespace MetricBalls.Rulers.Positive
open Filter Set

variable {E : Type*}

private def adjoin (F : Filter E) (D : Set E) : Filter E where
  sets := {A | ∃ B ∈ F, ∀ p ∈ B, p ∈ D → p ∈ A}
  univ_sets := ⟨_,F.univ_sets,fun _ _ _ => trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨B,hB,h⟩ le
    exact ⟨B,hB,fun p hp hd => le (h p hp hd)⟩
  inter_sets := by
    rintro _ _ ⟨B,hB,h⟩ ⟨C,hC,k⟩
    exact ⟨_,F.inter_sets hB hC,fun p hp hd => ⟨h p hp.1 hd,k p hp.2 hd⟩⟩

private def branch (P : Prop) (F G : Filter E) : Filter E where
  sets := {A | (P → A ∈ F) ∧ (¬ P → A ∈ G)}
  univ_sets := ⟨fun _ => F.univ_sets,fun _ => G.univ_sets⟩
  sets_of_superset := fun h le => ⟨fun p => F.sets_of_superset (h.1 p) le,
    fun p => G.sets_of_superset (h.2 p) le⟩
  inter_sets := fun h k => ⟨fun p => F.inter_sets (h.1 p) (k.1 p),
    fun p => G.inter_sets (h.2 p) (k.2 p)⟩

private def first (F : Filter E) (D : E → Set E) : List E → Filter E
  | [] => F
  | p :: ps => branch (Proper (adjoin F (D p))) (adjoin F (D p)) (first F D ps)

private theorem first_ok (em : ∀ P : Prop, P ∨ ¬ P) (F : Filter E) (D : E → Set E)
    (ps : List E) (hit : ∀ A ∈ F, ∃ q ∈ A, ∃ p ∈ ps, q ∈ D p) :
    (∀ A ∈ F, A ∈ first F D ps) ∧ Proper (first F D ps) ∧ ∃ p, D p ∈ first F D ps := by
  induction ps with
  | nil =>
    obtain ⟨_,_,_,h,_⟩ := hit _ F.univ_sets
    exact (List.not_mem_nil h).elim
  | cons p ps ih =>
    rw [first]
    rcases em (Proper (adjoin F (D p))) with ok | bad
    · refine ⟨fun A h => ⟨fun _ => ⟨A,h,fun _ hq _ => hq⟩,fun no => (no ok).elim⟩,
        fun A h => ok A (h.1 ok),p,fun _ => ⟨_,F.univ_sets,fun _ _ hd => hd⟩,
        fun no => (no ok).elim⟩
    · have tail : ∀ A ∈ F, ∃ q ∈ A, ∃ a ∈ ps, q ∈ D a := by
        intro A ha
        rcases em (∃ q ∈ A, ∃ a ∈ ps, q ∈ D a) with yes | no
        · exact yes
        apply False.elim
        apply bad
        rintro C ⟨B,hB,h⟩
        obtain ⟨q,hq,a,ha',hd⟩ := hit _ (F.inter_sets ha hB)
        rcases List.mem_cons.mp ha' with rfl | mem
        · exact ⟨q,h q hq.2 hd⟩
        exact (no ⟨q,hq.1,a,mem,hd⟩).elim
      obtain ⟨inc,prop,q,hq⟩ := ih tail
      exact ⟨fun A h => ⟨fun yes => (bad yes).elim,fun _ => inc A h⟩,
        fun A h => prop A (h.2 bad),q,fun yes => (bad yes).elim,fun _ => hq⟩

variable {L : Type*} [AddCommMonoid L] [LinearOrder L] [IsOrderedCancelAddMonoid L]
  [Scale L] (S : Space E L)

/-- The lists are supplied, including their order. No sequence of chosen
centres or finite subcovers is among the hypotheses. -/
theorem compact_of_lists (em : ∀ P : Prop, P ∨ ¬ P)
    (r : ℕ → L) (ps : ℕ → List E) (pos : ∀ n, 0 < r n)
    (tiny : ∀ t : L, 0 < t → ∃ n, r n < t)
    (cover : ∀ n q, ∃ p ∈ ps n, S.sweep p (r n) q) : Compact S := by
  apply via_enlargement.mpr
  intro F hn
  let D := fun n p => {q | S.sweep p (r n) q}
  let seq : ℕ → Filter E := Nat.rec F (fun n G => first G (D n) (ps n))
  have step (n) (h : Proper (seq n)) :
      (∀ A ∈ seq n, A ∈ seq (n+1)) ∧ Proper (seq (n+1)) ∧
      ∃ p, D n p ∈ seq (n+1) := by
    apply first_ok em
    intro A ha
    obtain ⟨q,hq⟩ := h A ha
    exact ⟨q,hq,cover n q⟩
  have good (n) : Proper (seq n) := by
    induction n with
    | zero => exact hn
    | succ n ih => exact (step n ih).2.1
  have inc {i j : ℕ} (le : i ≤ j) {A : Set E} (h : A ∈ seq i) : A ∈ seq j := by
    induction le with
    | refl => exact h
    | step _ ih => exact (step _ (good _)).1 A ih
  let G : Filter E := {
    sets := {A | ∃ n, A ∈ seq n}
    univ_sets := ⟨0,F.univ_sets⟩
    sets_of_superset := by
      rintro _ _ ⟨n,h⟩ le
      exact ⟨n,(seq n).sets_of_superset h le⟩
    inter_sets := by
      rintro _ _ ⟨i,h⟩ ⟨j,k⟩
      exact ⟨max i j,(seq _).inter_sets (inc (le_max_left i j) h) (inc (le_max_right i j) k)⟩ }
  refine ⟨G,fun _ h => ⟨0,h⟩,?_,?_⟩
  · rintro A ⟨i,hi⟩
    exact good i A hi
  intro t ht
  obtain ⟨n,small⟩ := tiny t ht
  obtain ⟨p,hp⟩ := (step n (good n)).2.2
  exact ⟨p,r n,pos n,small,n+1,hp⟩

end MetricBalls.Rulers.Positive
