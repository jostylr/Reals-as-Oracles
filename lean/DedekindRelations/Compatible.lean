import DedekindRelations.TightBlock

/-!
# Compatible functions (Section 10 of the paper): the Extension theorem

Inputs are tuples indexed by `ι`, with a space `Q i` for each index, as in the paper.
-/

namespace DedekindRelations

open Classical

set_option linter.unusedSectionVars false

variable {ι : Type*} {Q : ι → Type*} [∀ i, LinearBetweenness (Q i)]
  {P : Type*} [LinearBetweenness P]

/-- `I` is an `x`-box: each `I i` is an `x i`-interval. Intervals are given by their ends. -/
def IsBox (x : ∀ i, Relation (Q i)) (I : ∀ i, Q i × Q i) : Prop :=
  ∀ i, (x i).rel (I i).1 (I i).2

/-- The set of tuples in a box. -/
def boxSet (I : ∀ i, Q i × Q i) : Set (∀ i, Q i) := {p | ∀ i, Bet (I i).1 (p i) (I i).2}

/-- The image family `E_f[x]`: the intervals of `P` that contain `f(I)` for some `x`-box. -/
def imageFamily (f : (∀ i, Q i) → P) (x : ∀ i, Relation (Q i)) : Set (P × P) :=
  {J | ∃ I, IsBox x I ∧ ∀ p ∈ boxSet I, Bet J.1 (f p) J.2}

/-- `f` is compatible at `x`. -/
def Compatible (f : (∀ i, Q i) → P) (x : ∀ i, Relation (Q i)) : Prop :=
  IsBracketing (imageFamily f x)

/-- The rooted tuple at `q`. -/
def rootedAt (q : ∀ i, Q i) : ∀ i, Relation (Q i) := fun i => Relation.ofPoint (q i)

/-- `q ∈ I` exactly when `I` is a box of the rooted tuple at `q`. -/
theorem isBox_rootedAt {q : ∀ i, Q i} {I : ∀ i, Q i × Q i} :
    IsBox (rootedAt q) I ↔ q ∈ boxSet I := Iff.rfl

theorem boxSet_nonempty (I : ∀ i, Q i × Q i) : (boxSet I).Nonempty :=
  ⟨fun i => (I i).1, fun _ => bet_left _ _⟩

variable [∀ i, DenseBetweenness (Q i)]

/-- The componentwise intersection of two `x`-boxes is an `x`-box. -/
theorem IsBox.inter {x : ∀ i, Relation (Q i)} {I I' : ∀ i, Q i × Q i} (h : IsBox x I)
    (h' : IsBox x I') : ∃ I'', IsBox x I'' ∧ boxSet I'' = boxSet I ∩ boxSet I' := by
  have key : ∀ i, ∃ r : Q i × Q i, (x i).rel r.1 r.2 ∧
      interval r.1 r.2 = interval (I i).1 (I i).2 ∩ interval (I' i).1 (I' i).2 := by
    intro i
    obtain ⟨e, f, hef, hint⟩ := (x i).intersection (h i) (h' i)
    exact ⟨(e, f), hef, hint⟩
  choose I'' h1 h2 using key
  refine ⟨I'', h1, ?_⟩
  ext p
  constructor
  · intro hp
    have : ∀ i, p i ∈ interval (I i).1 (I i).2 ∩ interval (I' i).1 (I' i).2 :=
      fun i => h2 i ▸ hp i
    exact ⟨fun i => (this i).1, fun i => (this i).2⟩
  · rintro ⟨hp, hp'⟩ i
    have : p i ∈ interval (I'' i).1 (I'' i).2 := by rw [h2 i]; exact ⟨hp i, hp' i⟩
    exact this

/-- Theorem 5(a) (Extension): any two members of `E_f[x]` intersect. -/
theorem pairwiseMeet_imageFamily (f : (∀ i, Q i) → P) (x : ∀ i, Relation (Q i)) :
    PairwiseMeet (imageFamily f x) := by
  rintro J ⟨I, hI, hJ⟩ J' ⟨I', hI', hJ'⟩
  obtain ⟨I'', -, hset⟩ := hI.inter hI'
  obtain ⟨p, hp⟩ := boxSet_nonempty I''
  rw [hset] at hp
  exact ⟨f p, hJ p hp.1, hJ' p hp.2⟩

/-- Theorem 5(a), second part. -/
theorem compatible_iff {f : (∀ i, Q i) → P} {x : ∀ i, Relation (Q i)} :
    Compatible f x ↔ (∃ (I : ∀ i, Q i × Q i) (J : P × P), IsBox x I ∧ ∀ p ∈ boxSet I, Bet J.1 (f p) J.2) ∧
      ∀ c d : P, c ≠ d → ∃ J ∈ imageFamily f x, ¬ (Bet J.1 c J.2 ∧ Bet J.1 d J.2) := by
  constructor
  · rintro ⟨⟨J, I, hI, hJ⟩, -, h3⟩
    exact ⟨⟨I, J, hI, hJ⟩, h3⟩
  · rintro ⟨⟨I, J, hI, hJ⟩, h3⟩
    exact ⟨⟨J, I, hI, hJ⟩, pairwiseMeet_imageFamily f x, h3⟩

variable [DenseBetweenness P]

/-- The extension of `f` at a tuple where it is compatible. -/
def ext (f : (∀ i, Q i) → P) (x : ∀ i, Relation (Q i)) (h : Compatible f x) : Relation P :=
  generate (imageFamily f x) h

theorem imageFamily_subset_ext {f : (∀ i, Q i) → P} {x : ∀ i, Relation (Q i)}
    (h : Compatible f x) : imageFamily f x ⊆ (ext f x h).family := subset_generate h

/-- Interval evaluation is sound: an interval containing `f(I)` for an `x`-box `I` is an
interval of the extension. -/
theorem ext_rel_of_box {f : (∀ i, Q i) → P} {x : ∀ i, Relation (Q i)} (h : Compatible f x)
    {I : ∀ i, Q i × Q i} (hI : IsBox x I) {a b : P} (hab : ∀ p ∈ boxSet I, Bet a (f p) b) :
    (ext f x h).rel a b :=
  imageFamily_subset_ext h (show (a, b) ∈ imageFamily f x from ⟨I, hI, hab⟩)

/-- Theorem 5(b): a bracketing family inside `E_f[x]` makes `f` compatible at `x`. -/
theorem compatible_of_subset {f : (∀ i, Q i) → P} {x : ∀ i, Relation (Q i)} {G : Set (P × P)}
    (hG : IsBracketing G) (h : G ⊆ imageFamily f x) : Compatible f x := by
  obtain ⟨J, hJ⟩ := hG.1
  refine ⟨⟨J, h hJ⟩, pairwiseMeet_imageFamily f x, fun c d hcd => ?_⟩
  obtain ⟨J, hJ, hn⟩ := hG.2.2 c d hcd
  exact ⟨J, h hJ, hn⟩

/-- Theorem 5(b): and that family generates the extension. -/
theorem ext_eq_generate {f : (∀ i, Q i) → P} {x : ∀ i, Relation (Q i)} {G : Set (P × P)}
    (hG : IsBracketing G) (h : G ⊆ imageFamily f x) (hc : Compatible f x) :
    ext f x hc = generate G hG :=
  (generate_eq_of_subset hc hG h).symm

/-- The extension is the only relation that contains a bracketing subfamily of `E_f[x]`. -/
theorem ext_eq_of_subset {f : (∀ i, Q i) → P} {x : ∀ i, Relation (Q i)} {G : Set (P × P)}
    (hG : IsBracketing G) (h : G ⊆ imageFamily f x) (hc : Compatible f x) {z : Relation P}
    (hz : G ⊆ z.family) : z = ext f x hc := by
  rw [ext_eq_generate hG h hc]
  exact generate_unique hG hz

/-- Theorem 5(c): `f` is compatible at rooted tuples. -/
theorem compatible_rootedAt (f : (∀ i, Q i) → P) (q : ∀ i, Q i) :
    Compatible f (rootedAt q) := by
  refine compatible_of_subset (isBracketing_singleton (f q)) ?_
  intro J hJ
  rw [Set.mem_singleton_iff] at hJ
  subst hJ
  refine ⟨fun i => (q i, q i), fun i => bet_left _ _, fun p hp => ?_⟩
  have : p = q := funext fun i => (bet_self_iff.1 (hp i))
  subst this
  exact bet_left _ _

/-- Theorem 5(c): the extension at the tuple rooted at `q` is rooted at `f q`. -/
theorem ext_rootedAt (f : (∀ i, Q i) → P) (q : ∀ i, Q i) (h : Compatible f (rootedAt q)) :
    ext f (rootedAt q) h = Relation.ofPoint (f q) := by
  have hsub : ({(f q, f q)} : Set (P × P)) ⊆ imageFamily f (rootedAt q) := by
    intro J hJ
    rw [Set.mem_singleton_iff] at hJ
    subst hJ
    refine ⟨fun i => (q i, q i), fun i => bet_left _ _, fun p hp => ?_⟩
    have : p = q := funext fun i => (bet_self_iff.1 (hp i))
    subst this
    exact bet_left _ _
  rw [ext_eq_generate (isBracketing_singleton (f q)) hsub h, generate_singleton]

/-- Theorem 5(d): an interval of the extension whose ends are not roots contains `f(I)` for
some `x`-box `I`. -/
theorem exists_box_of_ext_rel {f : (∀ i, Q i) → P} {x : ∀ i, Relation (Q i)}
    (h : Compatible f x) {a b : P} (hab : (ext f x h).rel a b) (ha : ¬ (ext f x h).IsRoot a)
    (hb : ¬ (ext f x h).IsRoot b) : ∃ I, IsBox x I ∧ ∀ p ∈ boxSet I, Bet a (f p) b := by
  have ha' : ¬ genRel (imageFamily f x) a a := ha
  have hb' : ¬ genRel (imageFamily f x) b b := hb
  rw [genRel_self_iff] at ha' hb'
  push Not at ha' hb'
  obtain ⟨G, hG, hGa⟩ := ha'
  obtain ⟨G', hG', hGb⟩ := hb'
  have hzG := imageFamily_subset_ext h hG
  have hzG' := imageFamily_subset_ext h hG'
  obtain ⟨I, hI, hIG⟩ := hG
  obtain ⟨I', hI', hIG'⟩ := hG'
  obtain ⟨I'', hI'', hset⟩ := hI.inter hI'
  obtain ⟨e, e', hee, hint⟩ := (ext f x h).intersection hzG hzG'
  obtain ⟨m, hm1, hm2⟩ := (ext f x h).inter_nonempty hab hee
  rw [hint] at hm2
  obtain ⟨hm2, hm3⟩ := hm2
  refine ⟨I'', hI'', fun p hp => ?_⟩
  rw [hset] at hp
  have h1 := hIG p hp.1
  have h2 := hIG' p hp.2
  rw [mem_interval] at hm1 hm2 hm3
  obtain ⟨_, _⟩ := exists_oriented P
  rw [bet_iff_le] at *
  grind

/-- Theorem 5(d), consequence: such an interval is an interval of the extension at every
tuple `y` that has `I` as a box. -/
theorem exists_box_forall_ext_rel {f : (∀ i, Q i) → P} {x : ∀ i, Relation (Q i)}
    (h : Compatible f x) {a b : P} (hab : (ext f x h).rel a b) (ha : ¬ (ext f x h).IsRoot a)
    (hb : ¬ (ext f x h).IsRoot b) :
    ∃ I, IsBox x I ∧ ∀ y, IsBox y I → ∀ hy : Compatible f y, (ext f y hy).rel a b := by
  obtain ⟨I, hI, hf⟩ := exists_box_of_ext_rel h hab ha hb
  exact ⟨I, hI, fun y hy hc => ext_rel_of_box hc hy hf⟩

/-! ## Uniqueness of the extension -/

/-- The intervals of `z` whose ends are not roots. -/
def nonRootEnds (z : Relation P) : Set (P × P) :=
  {J | z.rel J.1 J.2 ∧ ¬ z.IsRoot J.1 ∧ ¬ z.IsRoot J.2}

/-- In an unblocked space, the intervals of a relation with non-root ends form a bracketing
family. -/
theorem isBracketing_nonRootEnds [Unblocked P] (z : Relation P) :
    IsBracketing (nonRootEnds z) := by
  have hmeet : PairwiseMeet (nonRootEnds z) := fun p hp q hq =>
    z.isBracketing_family.2.1 p hp.1 q hq.1
  have key : ∀ (_ : LinearOrder P) (_ : Oriented P),
      (∃ u, z.Lower u ∧ ¬ z.IsRoot u) ∧ (∃ v, z.Upper v ∧ ¬ z.IsRoot v) := by
    intro _ _
    constructor
    · obtain ⟨a, ha⟩ := z.exists_lower
      obtain ⟨b, c, hs⟩ := Unblocked.unblocked a
      rw [sbet_iff_lt] at hs
      obtain ⟨a', ha'⟩ : ∃ a', a' < a := by
        rcases hs with hs | hs
        · exact ⟨b, hs.1⟩
        · exact ⟨c, hs.1⟩
      exact ⟨a', ha.anti ha'.le, fun hr =>
        absurd (ha.le_upper (Relation.isRoot_iff.1 hr).2) (not_le.2 ha')⟩
    · obtain ⟨a, ha⟩ := z.exists_upper
      obtain ⟨b, c, hs⟩ := Unblocked.unblocked a
      rw [sbet_iff_lt] at hs
      obtain ⟨a', ha'⟩ : ∃ a', a < a' := by
        rcases hs with hs | hs
        · exact ⟨c, hs.2⟩
        · exact ⟨b, hs.2⟩
      exact ⟨a', ha.mono ha'.le, fun hr =>
        absurd ((Relation.isRoot_iff.1 hr).1.le_upper ha) (not_le.2 ha')⟩
  refine ⟨?_, hmeet, ?_⟩
  · obtain ⟨_, _⟩ := exists_oriented P
    obtain ⟨⟨u, hu, hur⟩, ⟨v, hv, hvr⟩⟩ := key _ ‹_›
    exact ⟨(u, v), Relation.rel_of_lower_upper hu hv, hur, hvr⟩
  · intro c d hcd
    obtain ⟨_, _, hlt⟩ := exists_oriented_of_ne hcd
    obtain ⟨⟨u, hu, hur⟩, ⟨v, hv, hvr⟩⟩ := key _ ‹_›
    by_cases hd : z.Lower d
    · obtain ⟨w, hw⟩ := exists_sbet hcd
      rw [sbet_iff_lt] at hw
      have hw : c < w ∧ w < d := by grind
      have hwL : z.Lower w := hd.anti hw.2.le
      have hwr : ¬ z.IsRoot w := fun hr =>
        absurd (hd.le_upper (Relation.isRoot_iff.1 hr).2) (not_le.2 hw.2)
      refine ⟨(w, v), ⟨Relation.rel_of_lower_upper hwL hv, hwr, hvr⟩, ?_⟩
      rintro ⟨h1, -⟩
      have := hwL.le_upper hv
      rw [bet_iff_le] at h1
      grind
    · obtain ⟨v0, hv0, hv0U⟩ := Relation.exists_lt_upper_of_not_lower hd
      obtain ⟨w, hw⟩ := exists_sbet (ne_of_lt hv0)
      rw [sbet_iff_lt] at hw
      have hw : v0 < w ∧ w < d := by grind
      have hwU : z.Upper w := hv0U.mono hw.1.le
      have hwr : ¬ z.IsRoot w := fun hr =>
        absurd ((Relation.isRoot_iff.1 hr).1.le_upper hv0U) (not_le.2 hw.1)
      refine ⟨(u, w), ⟨Relation.rel_of_lower_upper hu hwU, hur, hwr⟩, ?_⟩
      rintro ⟨-, h2⟩
      have := hu.le_upper hwU
      rw [bet_iff_le] at h2
      grind

/-- Proposition 10.1: a rule `g` that agrees with `f` at rooted tuples and is determined
locally in the sense of Theorem 5(d) agrees with the extension. -/
theorem ext_unique [Unblocked P] {f : (∀ i, Q i) → P} {x : ∀ i, Relation (Q i)}
    (h : Compatible f x) (g : (∀ i, Relation (Q i)) → Relation P)
    (hroot : ∀ q, g (rootedAt q) = Relation.ofPoint (f q))
    (hloc : ∀ a b, (g x).rel a b → ¬ (g x).IsRoot a → ¬ (g x).IsRoot b →
      ∃ I, IsBox x I ∧ ∀ y, IsBox y I → (g y).rel a b) :
    g x = ext f x h := by
  have hN := isBracketing_nonRootEnds (g x)
  refine ext_eq_of_subset hN ?_ h (fun J hJ => hJ.1)
  rintro ⟨a, b⟩ ⟨hab, ha, hb⟩
  obtain ⟨I, hI, hy⟩ := hloc a b hab ha hb
  refine ⟨I, hI, fun p hp => ?_⟩
  have := hy (rootedAt p) (isBox_rootedAt.2 hp)
  rw [hroot p] at this
  exact this

end DedekindRelations
