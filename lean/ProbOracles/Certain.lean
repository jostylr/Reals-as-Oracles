import Oracles.Proto

/-!
# The certain case (Proposition 3.4 of `probabilistic_oracles.tex`)

A `(0, 0)`-oracle for `x` that never declines, that is, an oracle-type all of whose runs are good
for `x` at every tolerance, is a complete oracle in the sense of the oracles paper, and its
relation is `x`.  This file uses the definitions of the library `Oracles`: `x` is a relation,
and an oracle-type gives a set of possible outputs for each input.
-/

namespace ProbOracles

open Classical DedekindRelations OrderedFieldBase Oracles

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- A possible output `o` of a run on `(I, δ)` is good for `x` (Definition 3.2), and is not a
decline. -/
structure GoodOut (x : Relation F) (I : Ivl F) (δ : F) (o : Out F) : Prop where
  yes_pro : ∀ J, o = Out.yes J → x.rel J.lo J.hi
  no_pro : ∀ J, o = Out.no J → x.rel J.lo J.hi
  yes : x.rel I.lo I.hi → o.IsYes
  no : (∃ K : Ivl F, x.rel K.lo K.hi ∧ δ < I.dist K) → o.IsNo
  certain : o ≠ Out.decline

variable {D : Set F} [IsBase D] {R : OracleType D} {x : Relation F}

/-- If every run is good, every prophecy is an `x`-interval. -/
theorem pro_rel (h : ∀ I δ, I.In D → 0 < δ → ∀ o ∈ R.out I δ, GoodOut x I δ o) {P : Ivl F}
    (hP : P ∈ R.Pro) : x.rel P.lo P.hi := by
  obtain ⟨I, δ, hI, hδ, ho | ho⟩ := hP
  · exact (h I δ hI hδ _ ho).yes_pro P rfl
  · exact (h I δ hI hδ _ ho).no_pro P rfl

/-- Proposition 3.4.  An oracle-type all of whose runs are good for `x` is a complete oracle. -/
theorem isComplete_of_good (h : ∀ I δ, I.In D → 0 < δ → ∀ o ∈ R.out I δ, GoodOut x I δ o) :
    R.IsComplete where
  existence := by
    obtain ⟨c, hc⟩ := exists_ofPoint_lt x
    obtain ⟨d, hd⟩ := exists_lt_ofPoint x
    obtain ⟨K, hKD, hK, -⟩ := exists_rel_between D hc hd
    obtain ⟨o, ho⟩ := R.nonempty K 1 hKD one_pos
    exact ⟨K, 1, hKD, one_pos, o, ho, (h K 1 hKD one_pos o ho).yes hK⟩
  separation δ hδ P hP m hm hmP := by
    have hPD := R.pro_in P hP
    have hI1 : (Ivl.of P.lo m).In D := by ivl
    have hI2 : (Ivl.of m P.hi).In D := by ivl
    rcases rel_split (pro_rel h hP) hmP with hr | hr
    · exact Or.inl fun o ho => (h _ δ hI1 hδ o ho).yes hr
    · exact Or.inr fun o ho => (h _ δ hI2 hδ o ho).yes hr
  disjointness δ hδ J hJ I hI hd := fun o ho =>
    (h I δ hI hδ o ho).no ⟨J, pro_rel h hJ, hd⟩
  certainty δ hδ I hI := fun hdec => (h I δ hI hδ _ hdec).certain rfl
  consistency δ hδ I hI := by
    rintro ⟨P, hP, hPI⟩ ⟨o, ho, hn⟩
    exact Out.not_yes_no ((h I δ hI hδ o ho).yes (rel_mono (pro_rel h hP) hPI)) hn
  closed q hq hroot b hb δ hδ := by
    have hr : x.IsRoot q := by
      by_contra hn
      obtain ⟨K, -, hK, hqK⟩ := exists_rel_not_mem (Set.univ) hn
      have hd : 0 < (Ivl.pt q).dist K := by have := K.le; ivl
      obtain ⟨P, hP, hh⟩ := hroot _ hd
      have := rel_meets (pro_rel h hP) hK
      have := P.le; have := K.le
      ivl
    rintro ⟨o, ho, hn⟩
    have hI : (Ivl.of q b).In D := by ivl
    have hrel : x.rel (Ivl.of q b).lo (Ivl.of q b).hi := rel_mono (I := Ivl.pt q) hr (by ivl)
    exact Out.not_yes_no ((h _ δ hI hδ o ho).yes hrel) hn

/-- Proposition 3.4.  The relation of such an oracle is `x`. -/
theorem rel_of_good [Archimedean F]
    (h : ∀ I δ, I.In D → 0 < δ → ∀ o ∈ R.out I δ, GoodOut x I δ o) :
    R.rel (isComplete_of_good h).toIsProto = x :=
  (OracleType.rel_unique _ fun P hP => pro_rel h hP).symm

end ProbOracles
