import LinearStructures.Gluing

/-!
# Light cones as walls (Section 2 of `spacetime.tex`)

`Causal M` lists the facts (C1)-(C4) about the relations `≤` and `≪` of a globally hyperbolic
space-time that the paper uses.  The walls on a dense set `S` of events are the future and past
cones at events of `S`.  Theorem 1: the space of locating families is `M`.
-/

namespace LinearStructures.Guarded

open Set Topology Filter
open Walls (Cut Witness OnWall inter inter_nil inter_cons inter_append)

/-- The facts (C1) to (C4). -/
structure Causal (M : Type*) [TopologicalSpace M] where
  le : M → M → Prop
  ll : M → M → Prop
  refl : ∀ p, le p p
  antisymm : ∀ p q, le p q → le q p → p = q
  trans : ∀ p q r, le p q → le q r → le p r
  le_of_ll : ∀ p q, ll p q → le p q
  irrefl : ∀ p, ¬ ll p p
  le_ll : ∀ p q r, le p q → ll q r → ll p r
  ll_le : ∀ p q r, ll p q → le q r → ll p r
  open_future : ∀ p, IsOpen {z | ll p z}
  open_past : ∀ p, IsOpen {z | ll z p}
  near_future : ∀ p, p ∈ closure {z | ll p z}
  near_past : ∀ p, p ∈ closure {z | ll z p}
  closed : IsClosed {z : M × M | le z.1 z.2}
  compact : ∀ a b, ll a b → IsCompact {z | le a z ∧ le z b}
  small : ∀ u, ∀ N ∈ 𝓝 u, ∃ a b, ll a u ∧ ll u b ∧ {z | le a z ∧ le z b} ⊆ N

namespace Causal

variable {M : Type*} [TopologicalSpace M] (𝒞 : Causal M)

/-- The relation `≤` can be read off from `≪` on a dense set of events. -/
theorem le_iff_old {S : Set M} (hS : Dense S) {p q : M} :
    𝒞.le p q ↔ ∀ r ∈ S, 𝒞.ll q r → 𝒞.ll p r := by
  refine ⟨fun h r _ hr => 𝒞.le_ll p q r h hr, fun h => ?_⟩
  have h1 : q ∈ closure ({z | 𝒞.ll q z} ∩ S) := by
    refine closure_minimal ?_ isClosed_closure (𝒞.near_future q)
    exact hS.open_subset_closure_inter (𝒞.open_future q)
  have h2 : IsClosed {z | 𝒞.le p z} := 𝒞.closed.preimage (Continuous.prodMk_right p)
  have h3 : {z | 𝒞.ll q z} ∩ S ⊆ {z | 𝒞.le p z} := fun z hz => 𝒞.le_of_ll p z (h z hz.2 hz.1)
  exact closure_minimal h3 h2 h1

/-- The same space-time with time reversed. -/
def rev : Causal M where
  le p q := 𝒞.le q p
  ll p q := 𝒞.ll q p
  refl := 𝒞.refl
  antisymm p q h h' := 𝒞.antisymm p q h' h
  trans p q r h h' := 𝒞.trans r q p h' h
  le_of_ll p q := 𝒞.le_of_ll q p
  irrefl := 𝒞.irrefl
  le_ll p q r h h' := 𝒞.ll_le r q p h' h
  ll_le p q r h h' := 𝒞.le_ll r q p h' h
  open_future := 𝒞.open_past
  open_past := 𝒞.open_future
  near_future := 𝒞.near_past
  near_past := 𝒞.near_future
  closed := 𝒞.closed.preimage continuous_swap
  compact a b h := by
    have := 𝒞.compact b a h
    convert this using 1
    ext z; exact and_comm
  small u N hN := by
    obtain ⟨a, b, h1, h2, h3⟩ := 𝒞.small u N hN
    exact ⟨b, a, h2, h1, fun z hz => h3 ⟨hz.2, hz.1⟩⟩

theorem ll_trans {p q r : M} (h : 𝒞.ll p q) (h' : 𝒞.ll q r) : 𝒞.ll p r :=
  𝒞.ll_le _ _ _ h (𝒞.le_of_ll _ _ h')

theorem closed_future (p : M) : IsClosed {z | 𝒞.le p z} :=
  𝒞.closed.preimage (Continuous.prodMk_right p)

theorem closed_past (p : M) : IsClosed {z | 𝒞.le z p} := 𝒞.rev.closed_future p

include 𝒞 in
/-- A closed order relation makes the space Hausdorff. -/
theorem t2 : T2Space M := by
  refine t2_iff_isClosed_diagonal.2 ?_
  convert 𝒞.closed.inter (𝒞.closed.preimage continuous_swap) using 1
  ext ⟨a, b⟩
  exact ⟨fun h => by obtain rfl : a = b := h; exact ⟨𝒞.refl a, 𝒞.refl a⟩,
    fun h => 𝒞.antisymm a b h.1 h.2⟩

/-- The future cone is the closure of the strict future. -/
theorem closure_future (p : M) : closure {z | 𝒞.ll p z} = {z | 𝒞.le p z} := by
  refine Subset.antisymm (closure_minimal (fun z => 𝒞.le_of_ll p z) (𝒞.closed_future p)) ?_
  intro z hz
  exact closure_mono (fun w hw => 𝒞.le_ll _ _ _ hz hw) (𝒞.near_future z)

/-- An event outside the strict future is a limit of events outside the future cone. -/
theorem closure_not_future (p : M) : closure {z | ¬ 𝒞.le p z} = {z | ¬ 𝒞.ll p z} := by
  refine Subset.antisymm (closure_minimal (fun z h h' => h (𝒞.le_of_ll p z h'))
    (𝒞.open_future p).isClosed_compl) ?_
  intro z hz
  have : {w | 𝒞.ll w z} ⊆ {w | ¬ 𝒞.le p w} := fun w hw h => hz (𝒞.le_ll _ _ _ h hw)
  exact closure_mono this (𝒞.near_past z)

/-! ### The walls -/

/-- The four kinds of closed side. -/
inductive Lab (M : Type*)
  | fut (p : M) | past (p : M) | futc (p : M) | pastc (p : M)

namespace Lab

/-- The event at which a cone is based. -/
def pt : Lab M → M
  | fut p | past p | futc p | pastc p => p

/-- The other closed side of the same cone. -/
def flip : Lab M → Lab M
  | fut p => futc p | past p => pastc p | futc p => fut p | pastc p => past p

omit [TopologicalSpace M] in
@[simp] theorem flip_flip (l : Lab M) : l.flip.flip = l := by cases l <;> rfl
omit [TopologicalSpace M] in
@[simp] theorem flip_pt (l : Lab M) : l.flip.pt = l.pt := by cases l <;> rfl

end Lab

open Lab

/-- The closed side in `M`. -/
def cl : Lab M → Set M
  | fut p => {z | 𝒞.le p z} | past p => {z | 𝒞.le z p}
  | futc p => {z | ¬ 𝒞.ll p z} | pastc p => {z | ¬ 𝒞.ll z p}

/-- The strict side in `M`. -/
def op (l : Lab M) : Set M := (𝒞.cl l.flip)ᶜ

theorem isClosed_cl (l : Lab M) : IsClosed (𝒞.cl l) := by
  cases l with
  | fut p => exact 𝒞.closed_future p
  | past p => exact 𝒞.closed_past p
  | futc p => exact (𝒞.open_future p).isClosed_compl
  | pastc p => exact (𝒞.open_past p).isClosed_compl

theorem isOpen_op (l : Lab M) : IsOpen (𝒞.op l) := (𝒞.isClosed_cl _).isOpen_compl

theorem op_fut (p : M) : 𝒞.op (fut p) = {z | 𝒞.ll p z} := by
  ext z; simp [op, cl, Lab.flip]

theorem op_past (p : M) : 𝒞.op (past p) = {z | 𝒞.ll z p} := by
  ext z; simp [op, cl, Lab.flip]

theorem op_subset (l : Lab M) : 𝒞.op l ⊆ 𝒞.cl l := by
  cases l <;> intro z hz <;> simp only [op, cl, Lab.flip, mem_compl_iff, mem_ofPred_eq, not_not] at *
  · exact 𝒞.le_of_ll _ _ hz
  · exact 𝒞.le_of_ll _ _ hz
  · exact fun h => hz (𝒞.le_of_ll _ _ h)
  · exact fun h => hz (𝒞.le_of_ll _ _ h)

/-- Each closed side is the closure of its strict side. -/
theorem closure_op (l : Lab M) : closure (𝒞.op l) = 𝒞.cl l := by
  cases l with
  | fut p => rw [op_fut]; exact 𝒞.closure_future p
  | past p => rw [op_past]; exact 𝒞.rev.closure_future p
  | futc p => exact 𝒞.closure_not_future p
  | pastc p => exact 𝒞.rev.closure_not_future p

/-- The closed sides, the strict sides and the cones contain every event between two of their
events. -/
theorem convex (l : Lab M) {a b c : M} (hac : 𝒞.le a c) (hcb : 𝒞.le c b) :
    (a ∈ 𝒞.cl l → b ∈ 𝒞.cl l → c ∈ 𝒞.cl l) ∧ (a ∈ 𝒞.op l → b ∈ 𝒞.op l → c ∈ 𝒞.op l) ∧
      (a ∈ 𝒞.cl l ∩ 𝒞.cl l.flip → b ∈ 𝒞.cl l ∩ 𝒞.cl l.flip → c ∈ 𝒞.cl l ∩ 𝒞.cl l.flip) := by
  have key : ∀ l, a ∈ 𝒞.cl l → b ∈ 𝒞.cl l → c ∈ 𝒞.cl l := by
    intro l ha hb
    cases l with
    | fut p => exact 𝒞.trans _ _ _ ha hac
    | past p => exact 𝒞.trans _ _ _ hcb hb
    | futc p => exact fun h => hb (𝒞.ll_le _ _ _ h hcb)
    | pastc p => exact fun h => ha (𝒞.le_ll _ _ _ hac h)
  refine ⟨key l, ?_, fun ha hb => ⟨key _ ha.1 hb.1, key _ ha.2 hb.2⟩⟩
  intro ha hb
  cases l <;> simp only [op, cl, Lab.flip, mem_compl_iff, mem_ofPred_eq, not_not] at *
  · exact 𝒞.ll_le _ _ _ ha hac
  · exact 𝒞.le_ll _ _ _ hcb hb
  · exact fun h => hb (𝒞.trans _ _ _ h hcb)
  · exact fun h => ha (𝒞.trans _ _ _ hac h)

/-- The specified guards. -/
inductive G : Lab M → Lab M → Prop
  | ff {p q} : 𝒞.ll p q → G (fut q) (fut p)
  | ff' {p q} : 𝒞.ll p q → G (futc p) (futc q)
  | pp {p q} : 𝒞.ll p q → G (past p) (past q)
  | pp' {p q} : 𝒞.ll p q → G (pastc q) (pastc p)
  | fp {q r} : ¬ 𝒞.le q r → G (fut q) (pastc r)
  | fp' {q r} : ¬ 𝒞.le q r → G (past r) (futc q)

variable {𝒞}

theorem G.flip {l m : Lab M} (h : 𝒞.G l m) : 𝒞.G m.flip l.flip := by
  cases h with
  | ff h => exact .ff' h
  | ff' h => exact .ff h
  | pp h => exact .pp' h
  | pp' h => exact .pp h
  | fp h => exact .fp' h
  | fp' h => exact .fp h

/-- `D ≺ C` puts the closure of `D` inside the open strict side of `C`. -/
theorem G.sub {l m : Lab M} (h : 𝒞.G l m) : 𝒞.cl l ⊆ 𝒞.op m := by
  intro z hz
  cases h with
  | ff h => exact fun h' => h' (𝒞.ll_le _ _ _ h hz)
  | ff' h => exact fun h' => hz (𝒞.ll_le _ _ _ h h')
  | pp h => exact fun h' => h' (𝒞.le_ll _ _ _ hz h)
  | pp' h => exact fun h' => hz (𝒞.le_ll _ _ _ h' h)
  | fp h => exact fun h' => h (𝒞.trans _ _ _ hz h')
  | fp' h => exact fun h' => h (𝒞.trans _ _ _ h' hz)

variable (𝒞) (S : Set M)

/-- A cone as a cut of `S`. -/
def cut (l : Lab M) : Cut S where
  side := {z | z.1 ∈ 𝒞.cl l}
  opp := {z | z.1 ∈ 𝒞.cl l.flip}
  cover z := by
    by_cases h : z.1 ∈ 𝒞.cl l.flip
    · exact Or.inr h
    · exact Or.inl (𝒞.op_subset l h)

theorem cut_flip (l : Lab M) : 𝒞.cut S l.flip = (𝒞.cut S l).flip := by
  simp [cut, Cut.flip]

/-- `S` with the cones at its events, the specified guards, and sets inside diamonds as the
bounded sets. -/
def sp : Space S where
  W := {c | ∃ l, l.pt ∈ S ∧ c = 𝒞.cut S l}
  flip := by
    rintro _ ⟨l, hl, rfl⟩
    exact ⟨l.flip, by simpa using hl, (𝒞.cut_flip S l).symm⟩
  Bdd A := ∃ a ∈ S, ∃ b ∈ S, 𝒞.ll a b ∧ ∀ z ∈ A, 𝒞.le a z.1 ∧ 𝒞.le z.1 b
  mono := fun _ _ h ⟨a, ha, b, hb, hab, h'⟩ => ⟨a, ha, b, hb, hab, fun z hz => h' z (h hz)⟩
  guard D C := ∃ l m, l.pt ∈ S ∧ m.pt ∈ S ∧ 𝒞.G l m ∧ D = 𝒞.cut S l ∧ C = 𝒞.cut S m
  guard_flip := by
    rintro _ _ ⟨l, m, hl, hm, h, rfl, rfl⟩
    exact ⟨m.flip, l.flip, by simpa using hm, by simpa using hl, h.flip,
      (𝒞.cut_flip S m).symm, (𝒞.cut_flip S l).symm⟩

variable {𝒞 S}

theorem G.prec {l m : Lab M} (h : 𝒞.G l m) (hl : l.pt ∈ S) (hm : m.pt ∈ S) :
    Prec (𝒞.sp S) (𝒞.cut S l) (𝒞.cut S m) :=
  ⟨⟨l, hl, rfl⟩, ⟨m, hm, rfl⟩, ⟨l, m, hl, hm, h, rfl, rfl⟩, fun _ hp => h.sub hp⟩

section Dense

variable (hS : Dense S)
include hS

theorem exists_between {a u : M} (h : 𝒞.ll a u) : ∃ c ∈ S, 𝒞.ll a c ∧ 𝒞.ll c u := by
  obtain ⟨z, h1, h2⟩ := mem_closure_iff.1 (𝒞.near_past u) _ (𝒞.open_future a) h
  obtain ⟨c, ⟨h3, h4⟩, hc⟩ :=
    hS.inter_open_nonempty _ ((𝒞.open_future a).inter (𝒞.open_past u)) ⟨z, h1, h2⟩
  exact ⟨c, hc, h3, h4⟩

/-- Small diamonds with ends in `S`, one inside the other. -/
theorem small_S {u : M} {N : Set M} (hN : N ∈ 𝓝 u) : ∃ a ∈ S, ∃ a' ∈ S, ∃ b' ∈ S, ∃ b ∈ S,
    𝒞.ll a a' ∧ 𝒞.ll a' u ∧ 𝒞.ll u b' ∧ 𝒞.ll b' b ∧ ∀ z, 𝒞.le a z → 𝒞.le z b → z ∈ N := by
  obtain ⟨a₀, b₀, h1, h2, h3⟩ := 𝒞.small u N hN
  obtain ⟨a, ha, h4, h5⟩ := exists_between hS h1
  obtain ⟨a', ha', h6, h7⟩ := exists_between hS h5
  obtain ⟨b, hb, h8, h9⟩ := exists_between hS (𝒞 := 𝒞.rev) h2
  obtain ⟨b', hb', h10, h11⟩ := exists_between hS (𝒞 := 𝒞.rev) h9
  exact ⟨a, ha, a', ha', b', hb', b, hb, h6, h7, h11, h10, fun z hz hz' =>
    h3 ⟨𝒞.trans _ _ _ (𝒞.le_of_ll _ _ h4) hz, 𝒞.trans _ _ _ hz' (𝒞.le_of_ll _ _ h8)⟩⟩

/-- A closed side of `S` determines the closed side of `M`. -/
theorem closure_side (l : Lab M) : closure ((↑) '' (𝒞.cut S l).side) = 𝒞.cl l := by
  apply Subset.antisymm
  · refine closure_minimal ?_ (𝒞.isClosed_cl l)
    rintro _ ⟨z, hz, rfl⟩; exact hz
  · rw [← 𝒞.closure_op l]
    refine closure_minimal ?_ isClosed_closure
    refine (hS.open_subset_closure_inter (𝒞.isOpen_op l)).trans (closure_mono ?_)
    rintro z ⟨h1, h2⟩
    exact ⟨⟨z, h2⟩, 𝒞.op_subset l h1, rfl⟩

theorem op_eq_of_cut_eq {l m : Lab M} (h : 𝒞.cut S l = 𝒞.cut S m) : 𝒞.op l = 𝒞.op m := by
  have e : ∀ l, 𝒞.op l = (closure ((↑) '' (𝒞.cut S l).opp))ᶜ := fun l => by
    rw [op, ← closure_side hS l.flip, 𝒞.cut_flip]; rfl
  rw [e, e, h]

end Dense

/-- The diamond of two events. -/
def dia (𝒞 : Causal M) (S : Set M) (a b : M) : Set S := {z | 𝒞.le a z.1 ∧ 𝒞.le z.1 b}

theorem dia_eq (a b : M) : 𝒞.dia S a b = inter [𝒞.cut S (fut a), 𝒞.cut S (past b)] := by
  ext z; simp [dia, inter, cut, cl]

theorem dia_mem_box {a b : M} (ha : a ∈ S) (hb : b ∈ S) (hab : 𝒞.ll a b)
    {K : Set S} (hne : K.Nonempty) (h : K ⊆ 𝒞.dia S a b) : 𝒞.dia S a b ∈ (𝒞.sp S).Box :=
  ⟨hne.mono h, ⟨a, ha, b, hb, hab, fun _ hz => hz⟩, _, by
    rintro c hc
    rcases List.mem_pair.1 hc with rfl | rfl
    · exact ⟨fut _, ha, rfl⟩
    · exact ⟨past _, hb, rfl⟩, dia_eq a b⟩

/-- The boxes whose closure in `M` contains `u`. -/
def F (𝒞 : Causal M) (S : Set M) (u : M) : Set (Set S) :=
  {K | K ∈ (𝒞.sp S).Box ∧ u ∈ closure ((↑) '' K : Set M)}

theorem mem_cl_of_witness {u : M} {l : Lab M} (h : Witness (𝒞.F S u) (𝒞.cut S l).side) :
    u ∈ 𝒞.cl l := by
  obtain ⟨K, hK, h⟩ := h
  refine closure_minimal ?_ (𝒞.isClosed_cl l) hK.2
  rintro _ ⟨z, hz, rfl⟩; exact h hz

/-- An old event is in every box whose closure contains it. -/
theorem F_old (p : S) : 𝒞.F S p.1 = pointFam (𝒞.sp S) p := by
  ext K
  refine and_congr_right fun hK => ⟨fun h => ?_, fun h => subset_closure ⟨p, h, rfl⟩⟩
  obtain ⟨_, _, L, hL, rfl⟩ := hK
  intro c hc
  obtain ⟨l, _, rfl⟩ := hL c hc
  refine closure_minimal ?_ (𝒞.isClosed_cl l) h
  rintro _ ⟨z, hz, rfl⟩; exact hz _ hc

section Dense

variable (hS : Dense S)
include hS

omit hS in
/-- A piece of `S` near `u` and an open set about `u`. -/
theorem mem_closure_inter {u : M} {K A : Set S} (hK : u ∈ closure ((↑) '' K : Set M)) {O : Set M}
    (hO : IsOpen O) (hu : u ∈ O) (h : ∀ z : S, z.1 ∈ O → z ∈ A) :
    u ∈ closure ((↑) '' (K ∩ A) : Set M) := by
  refine closure_mono ?_ (hO.inter_closure ⟨hu, hK⟩)
  rintro _ ⟨h1, z, hz, rfl⟩
  exact ⟨z, ⟨hz, h z h1⟩, rfl⟩

theorem mem_closure_univ (u : M) : u ∈ closure ((↑) '' (univ : Set S) : Set M) := by
  simpa using hS u

/-- Refinement for `F u`, with two guards. -/
theorem F_rejects {u : M} {K H : Set S} (hK : K ∈ 𝒞.F S u)
    (hH : u ∉ closure ((↑) '' H : Set M)) :
    ∃ L : List (Cut S × Cut S), L.length = 2 ∧ (∀ g ∈ L, Prec (𝒞.sp S) g.1 g.2) ∧
      K ∩ inter (L.map Prod.fst) ∈ 𝒞.F S u ∧ H ∩ inter (L.map Prod.snd) = ∅ := by
  obtain ⟨a, ha, a', ha', b', hb', b, hb, h1, h2, h3, h4, h5⟩ :=
    small_S hS (𝒞 := 𝒞) (isClosed_closure.isOpen_compl.mem_nhds hH)
  refine ⟨[(𝒞.cut S (fut a'), 𝒞.cut S (fut a)), (𝒞.cut S (past b'), 𝒞.cut S (past b))], rfl,
    ?_, ?_, ?_⟩
  · intro g hg
    rcases List.mem_pair.1 hg with rfl | rfl
    · exact (G.ff h1).prec ha' ha
    · exact (G.pp h4).prec hb' hb
  · have h6 := mem_closure_inter hK.2 (A := inter [𝒞.cut S (fut a'), 𝒞.cut S (past b')])
      ((𝒞.open_future a').inter (𝒞.open_past b')) ⟨h2, h3⟩ (fun z hz => by
        rw [← dia_eq]; exact ⟨𝒞.le_of_ll _ _ hz.1, 𝒞.le_of_ll _ _ hz.2⟩)
    refine ⟨Space.box_inter hK.1 ?_ ?_, h6⟩
    · intro c hc
      rcases List.mem_pair.1 hc with rfl | rfl
      · exact ⟨fut _, ha', rfl⟩
      · exact ⟨past _, hb', rfl⟩
    · exact (closure_nonempty_iff.1 ⟨u, h6⟩).of_image
  · rw [eq_empty_iff_forall_notMem]
    rintro z ⟨hz, hz'⟩
    have hz' : z ∈ 𝒞.dia S a b := by rw [dia_eq]; exact hz'
    exact h5 z.1 hz'.1 hz'.2 (subset_closure ⟨z, hz, rfl⟩)

/-- Diamonds about `u` are in `F u`. -/
theorem dia_mem_F {u a b : M} (ha : a ∈ S) (hb : b ∈ S) (hau : 𝒞.ll a u) (hub : 𝒞.ll u b) :
    𝒞.dia S a b ∈ 𝒞.F S u := by
  have h1 := mem_closure_inter (mem_closure_univ hS u) (A := 𝒞.dia S a b)
    ((𝒞.open_future a).inter (𝒞.open_past b)) ⟨hau, hub⟩
    fun z hz => ⟨𝒞.le_of_ll _ _ hz.1, 𝒞.le_of_ll _ _ hz.2⟩
  rw [univ_inter] at h1
  exact ⟨dia_mem_box ha hb (𝒞.ll_trans hau hub) (closure_nonempty_iff.1 ⟨u, h1⟩).of_image le_rfl,
    h1⟩

/-- Theorem 1, first step: `F u` is a locating family. -/
theorem F_loc (u : M) : (𝒞.sp S).Loc (𝒞.F S u) where
  boxes := fun _ h => h.1
  existence := by
    obtain ⟨a, ha, _, _, _, _, b, hb, h1, h2, h3, h4, _⟩ := small_S hS (𝒞 := 𝒞) (u := u) univ_mem
    exact ⟨_, dia_mem_F hS ha hb (𝒞.ll_trans h1 h2) (𝒞.ll_trans h3 h4)⟩
  consistency := fun _ hJ _ hL h => ⟨hL, closure_mono (image_mono h) hJ.2⟩
  singular := by
    rintro _ _ ⟨_, _, ⟨l, m, _, _, h, rfl, rfl⟩, _⟩ ⟨h1, -⟩ ⟨-, h2⟩
    exact h.sub (mem_cl_of_witness h1) (mem_cl_of_witness (l := m.flip) h2)
  refinement := by
    intro K hK c hc hne
    by_cases h : u ∈ closure ((↑) '' (K ∩ c.side) : Set M)
    · exact Or.inl ⟨Space.box_side hK.1 hc hne, h⟩
    · obtain ⟨L, h1, h2⟩ := F_rejects hS hK h
      exact Or.inr ⟨L, by rintro rfl; simp at h1, h2⟩

variable {x : Set (Set S)} (hx : (𝒞.sp S).Loc x)
include hx

omit hS in
/-- The closure of a member contains an event accepted by all cones. -/
theorem exists_accepted : ∃ u, (∀ a ∈ S, 𝒞.ll a u → Witness x (𝒞.cut S (fut a)).side) ∧
    ∀ b ∈ S, 𝒞.ll u b → Witness x (𝒞.cut S (past b)).side := by
  by_contra hcon
  push Not at hcon
  obtain ⟨K, hK⟩ := hx.existence
  obtain ⟨_, ⟨a, _, b, _, hab, hKab⟩, _⟩ := hx.boxes hK
  have hc : IsCompact (closure ((↑) '' K : Set M)) := by
    refine (𝒞.compact a b hab).of_isClosed_subset isClosed_closure (closure_minimal ?_ ?_)
    · rintro _ ⟨z, hz, rfl⟩; exact hKab z hz
    · exact (𝒞.closed_future a).inter (𝒞.closed_past b)
  obtain ⟨L, h1, h2⟩ : ∃ L : List (Lab M), (∀ l ∈ L, l.pt ∈ S ∧ ¬ Witness x (𝒞.cut S l).side) ∧
      ∀ z ∈ closure ((↑) '' K : Set M), ∃ l ∈ L, z ∈ 𝒞.op l := by
    refine hc.induction_on (p := fun A => ∃ L : List (Lab M),
      (∀ l ∈ L, l.pt ∈ S ∧ ¬ Witness x (𝒞.cut S l).side) ∧ ∀ z ∈ A, ∃ l ∈ L, z ∈ 𝒞.op l)
      ⟨[], by simp, by simp⟩ ?_ ?_ ?_
    · rintro s t hst ⟨L, h1, h2⟩
      exact ⟨L, h1, fun z hz => h2 z (hst hz)⟩
    · rintro s t ⟨L, h1, h2⟩ ⟨L', h3, h4⟩
      refine ⟨L ++ L', fun l hl => (List.mem_append.1 hl).elim (h1 l) (h3 l), fun z hz => ?_⟩
      rcases hz with hz | hz
      · obtain ⟨l, hl, h⟩ := h2 z hz; exact ⟨l, List.mem_append.2 (.inl hl), h⟩
      · obtain ⟨l, hl, h⟩ := h4 z hz; exact ⟨l, List.mem_append.2 (.inr hl), h⟩
    · intro u _
      have : ∃ l : Lab M, l.pt ∈ S ∧ u ∈ 𝒞.op l ∧ ¬ Witness x (𝒞.cut S l).side := by
        by_cases h : ∀ a ∈ S, 𝒞.ll a u → Witness x (𝒞.cut S (fut a)).side
        · obtain ⟨b, hb, h3, h4⟩ := hcon u h
          exact ⟨past b, hb, by rw [op_past]; exact h3, h4⟩
        · push Not at h
          obtain ⟨a, ha, h3, h4⟩ := h
          exact ⟨fut a, ha, by rw [op_fut]; exact h3, h4⟩
      obtain ⟨l, hl, h3, h4⟩ := this
      exact ⟨_, mem_nhdsWithin_of_mem_nhds ((𝒞.isOpen_op l).mem_nhds h3), [l],
        by simpa using ⟨hl, h4⟩, fun z hz => ⟨l, by simp, hz⟩⟩
  have h3 : K ∩ inter (L.map fun l => 𝒞.cut S l.flip) ∈ x := by
    refine hx.cuts hK ?_ ?_
    · intro c hc
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hc
      exact ⟨_, by simpa using (h1 l hl).1, rfl⟩
    · intro c hc
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hc
      rw [𝒞.cut_flip]; exact (h1 l hl).2
  obtain ⟨z, hz, hz'⟩ := Space.inhabited (hx.boxes h3)
  obtain ⟨l, hl, h4⟩ := h2 z.1 (subset_closure ⟨z, hz, rfl⟩)
  exact h4 (hz' _ (List.mem_map_of_mem hl))

/-- Theorem 1, second step: every locating family is some `F u`. -/
theorem exists_eq_F : ∃ u, x = 𝒞.F S u := by
  obtain ⟨u, h1, h2⟩ := exists_accepted hx
  have hcut : ∀ K ∈ x, ∀ a ∈ S, ∀ a' ∈ S, ∀ b' ∈ S, ∀ b ∈ S, 𝒞.ll a a' → 𝒞.ll a' u → 𝒞.ll u b' →
      𝒞.ll b' b → K ∩ 𝒞.dia S a b ∈ x := by
    intro K hK a ha a' ha' b' hb' b hb h3 h4 h5 h6
    rw [dia_eq]
    refine hx.cuts hK ?_ ?_
    · intro c hc
      rcases List.mem_pair.1 hc with rfl | rfl
      · exact ⟨fut _, ha, rfl⟩
      · exact ⟨past _, hb, rfl⟩
    · intro c hc
      rcases List.mem_pair.1 hc with rfl | rfl
      · exact hx.not_both ((G.ff h3).prec ha' ha) (h1 a' ha' h4)
      · exact hx.not_both ((G.pp h6).prec hb' hb) (h2 b' hb' h5)
  have hsub : x ⊆ 𝒞.F S u := by
    intro K hK
    refine ⟨hx.boxes hK, mem_closure_iff_nhds.2 fun N hN => ?_⟩
    obtain ⟨a, ha, a', ha', b', hb', b, hb, h3, h4, h5, h6, h7⟩ := small_S hS (𝒞 := 𝒞) hN
    obtain ⟨z, hz, hz'⟩ := Space.inhabited (hx.boxes (hcut K hK a ha a' ha' b' hb' b hb h3 h4 h5 h6))
    exact ⟨z.1, h7 _ hz'.1 hz'.2, z, hz, rfl⟩
  refine ⟨u, hsub.antisymm fun L hL => ?_⟩
  obtain ⟨a, ha, a', ha', b', hb', b, hb, h3, h4, h5, h6, _⟩ :=
    small_S hS (𝒞 := 𝒞) (u := u) univ_mem
  obtain ⟨K, hK⟩ := hx.existence
  have hau := 𝒞.ll_trans h3 h4
  have hub := 𝒞.ll_trans h5 h6
  have hΔ : 𝒞.dia S a b ∈ x := hx.mono (hcut K hK a ha a' ha' b' hb' b hb h3 h4 h5 h6)
    (dia_mem_F hS ha hb hau hub).1 inter_subset_right
  have h7 := mem_closure_inter hL.2 (A := 𝒞.dia S a b)
    ((𝒞.open_future a).inter (𝒞.open_past b)) ⟨hau, hub⟩
    fun z hz => ⟨𝒞.le_of_ll _ _ hz.1, 𝒞.le_of_ll _ _ hz.2⟩
  have hbox : L ∩ 𝒞.dia S a b ∈ (𝒞.sp S).Box := by
    have hne := (closure_nonempty_iff.1 ⟨u, h7⟩).of_image
    rw [dia_eq] at hne ⊢
    refine Space.box_inter hL.1 ?_ hne
    intro c hc
    rcases List.mem_pair.1 hc with rfl | rfl
    · exact ⟨fut _, ha, rfl⟩
    · exact ⟨past _, hb, rfl⟩
  rcases hx.finite_decision hΔ hbox inter_subset_right with h | ⟨Gs, _, hG, h8, h9⟩
  · exact hx.mono h hL.1 inter_subset_left
  exfalso
  have h10 : ∀ g ∈ Gs, ∃ O, IsOpen O ∧ u ∈ O ∧ ∀ z : S, z.1 ∈ O → z ∈ g.2.side := by
    intro g hg
    obtain ⟨_, _, ⟨l, m, _, _, h, e, e'⟩, _⟩ := hG g hg
    refine ⟨𝒞.op m, 𝒞.isOpen_op m, h.sub (mem_cl_of_witness ⟨_, hsub h8, ?_⟩), ?_⟩
    · rw [← e]; exact fun z hz => hz.2 _ (List.mem_map_of_mem hg)
    · rw [e']; exact fun z hz => 𝒞.op_subset m hz
  choose! O hO using h10
  have h11 := mem_closure_inter h7 (A := inter (Gs.map Prod.snd))
    (O := ⋂ g ∈ {g | g ∈ Gs}, O g)
    (Gs.finite_toSet.isOpen_biInter fun g hg => (hO g hg).1)
    (mem_iInter₂.2 fun g hg => (hO g hg).2.1) (by
      intro z hz c hc
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hc
      exact (hO g hg).2.2 z (mem_iInter₂.1 hz g hg))
  rw [h9] at h11
  simp at h11

omit hx

theorem F_mem_U {u : M} {l : Lab M} (hl : l.pt ∈ S) :
    (⟨_, F_loc hS u⟩ : Fam (𝒞.sp S)) ∈ U (𝒞.sp S) (𝒞.cut S l) ↔ u ∈ 𝒞.op l := by
  constructor
  · rintro ⟨_, ⟨_, _, ⟨l', m, _, _, h, rfl, e⟩, _⟩, hw⟩
    rw [op_eq_of_cut_eq hS e]
    exact h.sub (mem_cl_of_witness hw)
  · intro hu
    suffices ∃ l' : Lab M, l'.pt ∈ S ∧ 𝒞.G l' l ∧ u ∈ 𝒞.op l' by
      obtain ⟨l', hl', h, hu'⟩ := this
      obtain ⟨a, ha, a', ha', b', hb', b, hb, h3, h4, h5, h6, h7⟩ :=
        small_S hS (𝒞 := 𝒞) ((𝒞.isOpen_op l').mem_nhds hu')
      exact ⟨_, h.prec hl' hl, _, dia_mem_F hS ha hb (𝒞.ll_trans h3 h4) (𝒞.ll_trans h5 h6),
        fun z hz => 𝒞.op_subset l' (h7 _ hz.1 hz.2)⟩
    have key : ∀ (𝒟 : Causal M) (p : M), ¬ 𝒟.le p u → ∃ r ∈ S, 𝒟.ll u r ∧ ¬ 𝒟.le p r := by
      intro 𝒟 p h
      obtain ⟨z, h1, h2⟩ := mem_closure_iff.1 (𝒟.near_future u) _
        (𝒟.closed_future p).isOpen_compl h
      obtain ⟨r, ⟨h3, h4⟩, hr⟩ := hS.inter_open_nonempty _
        ((𝒟.closed_future p).isOpen_compl.inter (𝒟.open_future u)) ⟨z, h1, h2⟩
      exact ⟨r, hr, h4, h3⟩
    cases l with
    | fut p =>
      rw [op_fut] at hu
      obtain ⟨c, hc, h1, h2⟩ := exists_between hS hu
      exact ⟨fut c, hc, .ff h1, by rw [op_fut]; exact h2⟩
    | past p =>
      rw [op_past] at hu
      obtain ⟨c, hc, h1, h2⟩ := exists_between hS (𝒞 := 𝒞.rev) hu
      exact ⟨past c, hc, .pp h1, by rw [op_past]; exact h2⟩
    | futc p =>
      obtain ⟨r, hr, h1, h2⟩ := key 𝒞 p hu
      exact ⟨past r, hr, .fp' h2, by rw [op_past]; exact h1⟩
    | pastc p =>
      obtain ⟨r, hr, h1, h2⟩ := key 𝒞.rev p hu
      exact ⟨fut r, hr, .fp h2, by rw [op_fut]; exact h1⟩

/-- Chronology on the completion has a single old event as witness. -/
theorem chronology_iff {u v : M} :
    𝒞.ll u v ↔ ∃ a ∈ S,
      (⟨_, F_loc hS u⟩ : Fam (𝒞.sp S)) ∈ U (𝒞.sp S) (𝒞.cut S (past a)) ∧
      (⟨_, F_loc hS v⟩ : Fam (𝒞.sp S)) ∈ U (𝒞.sp S) (𝒞.cut S (fut a)) := by
  constructor
  · intro h
    obtain ⟨a, ha, hu, hv⟩ := exists_between hS h
    refine ⟨a, ha, (F_mem_U hS (𝒞 := 𝒞) (l := past a) ha).2 ?_, (F_mem_U hS (𝒞 := 𝒞) (l := fut a) ha).2 ?_⟩
    · rw [op_past]; exact hu
    · rw [op_fut]; exact hv
  · rintro ⟨a, ha, hu, hv⟩
    have h₁ := (F_mem_U hS (𝒞 := 𝒞) (l := past a) ha).1 hu
    have h₂ := (F_mem_U hS (𝒞 := 𝒞) (l := fut a) ha).1 hv
    rw [op_past] at h₁
    rw [op_fut] at h₂
    exact 𝒞.ll_trans (q := a) h₁ h₂

variable (𝒞) in
/-- **Theorem 1** (completion by light cones). -/
theorem completion : ∃ Φ : M ≃ₜ Fam (𝒞.sp S), (∀ u, (Φ u).1 = 𝒞.F S u) ∧
    ∀ p : S, (Φ p.1).1 = pointFam (𝒞.sp S) p := by
  have := 𝒞.t2
  let f : M → Fam (𝒞.sp S) := fun u => ⟨_, F_loc hS u⟩
  have hinj : Function.Injective f := by
    intro u v h
    by_contra hne
    obtain ⟨U, V, hU, hV, h1, h2, h3⟩ := t2_separation hne
    obtain ⟨a, ha, a', _, b', _, b, hb, h4, h5, h6, h7, h8⟩ := small_S hS (𝒞 := 𝒞) (hU.mem_nhds h1)
    have h9 : 𝒞.dia S a b ∈ 𝒞.F S v := by
      rw [show 𝒞.F S v = 𝒞.F S u from (congrArg Subtype.val h).symm]
      exact dia_mem_F hS ha hb (𝒞.ll_trans h4 h5) (𝒞.ll_trans h6 h7)
    obtain ⟨_, h10, z, hz, rfl⟩ := mem_closure_iff.1 h9.2 V hV h2
    exact disjoint_left.1 h3 (h8 _ hz.1 hz.2) h10
  have hsurj : Function.Surjective f := by
    rintro ⟨x, hx⟩
    obtain ⟨u, rfl⟩ := exists_eq_F hS hx
    exact ⟨u, rfl⟩
  have hcont : Continuous f := by
    refine continuous_generateFrom_iff.2 ?_
    rintro _ ⟨_, ⟨l, hl, rfl⟩, rfl⟩
    convert 𝒞.isOpen_op l using 1
    ext u; exact F_mem_U hS hl
  have hopen : IsOpenMap f := by
    intro O hO
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨a, ha, a', _, b', _, b, hb, h4, h5, h6, h7, h8⟩ := small_S hS (𝒞 := 𝒞) (hO.mem_nhds hu)
    have h9 : IsOpen (U (𝒞.sp S) (𝒞.cut S (fut a)) ∩ U (𝒞.sp S) (𝒞.cut S (past b))) :=
      (isOpen_U (𝒮 := 𝒞.sp S) ⟨fut a, ha, rfl⟩).inter (isOpen_U ⟨past b, hb, rfl⟩)
    refine mem_of_superset (h9.mem_nhds ⟨(F_mem_U hS (l := fut a) ha).2 ?_,
      (F_mem_U hS (l := past b) hb).2 ?_⟩) ?_
    · rw [op_fut]; exact 𝒞.ll_trans h4 h5
    · rw [op_past]; exact 𝒞.ll_trans h6 h7
    · intro y hy
      obtain ⟨v, rfl⟩ := hsurj y
      have h10 := (F_mem_U hS (l := fut a) ha).1 hy.1
      have h11 := (F_mem_U hS (l := past b) hb).1 hy.2
      rw [op_fut] at h10; rw [op_past] at h11
      exact ⟨v, h8 v (𝒞.le_of_ll _ _ h10) (𝒞.le_of_ll _ _ h11), rfl⟩
  exact ⟨(Equiv.ofBijective f ⟨hinj, hsurj⟩).toHomeomorphOfContinuousOpen hcont hopen,
    fun _ => rfl, fun p => F_old p⟩

end Dense

end Causal

end LinearStructures.Guarded
