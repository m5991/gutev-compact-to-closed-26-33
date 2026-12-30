import Mathlib

/-!
# Extending continuous selections from compact to closed sets forces compactness

For a Hausdorff space `X` consider the families of its nonempty compact and nonempty closed subsets
with the Vietoris topology. A continuous selection for such a family `D` is a continuous map
`g : D → X` with `g S ∈ S` for every `S`. V. Gutev (*Extension of hyperspace selections*,
arXiv:2310.19085v2, Section 5) studies the following property of `X`.

* (5.2) The compact sets have a continuous selection, and each one extends to the closed sets.
  This is `SelectionsExtend (compactFamily X) (closedFamily X)`.

Every compact space whose compact sets have a continuous selection has this property, because its
closed sets are compact. Question 26 of the paper asks if there are other spaces with the property.

Main results, for Hausdorff `X`:

* `selectionsExtend_compact_closed_iff`: (5.2) holds if and only if the compact sets have a
  continuous selection and `X` is compact.
* `question_26`, ..., `question_33`: the answers to Questions 26-33 of the paper.

The tool is the set of the kings of a compact set `S` with respect to a continuous weak selection.
It is nonempty and compact, it depends continuously on `S`, and it is `{m}` if `m` is the last
point of `S`. The sections follow the written proof (`PROOF.md`). Everything is proved from
Mathlib. The last lines print the axioms used.
-/

/-! ## Definitions

The next three definitions are copied unchanged from google-deepmind/formal-conjectures (Apache
License 2.0), `FormalConjectures/Books/OpenProblemsInTopologyII/Chapter17.lean`. -/

open TopologicalSpace Set

def IsSelection {X : Type*} [TopologicalSpace X] (D : Set (Set X)) (f : Set X → X) : Prop :=
  letI := TopologicalSpace.vietoris X
  ContinuousOn f D ∧ ∀ s ∈ D, f s ∈ s

def HasSelection {X : Type*} [TopologicalSpace X] (D : Set (Set X)) : Prop :=
  ∃ f, IsSelection D f

def closedFamily (X : Type*) [TopologicalSpace X] : Set (Set X) :=
  {s | s.Nonempty ∧ IsClosed s}

/-- The nonempty compact subsets of `X`. -/
def compactFamily (X : Type*) [TopologicalSpace X] : Set (Set X) :=
  {s | s.Nonempty ∧ IsCompact s}

/-- `D` has a continuous selection, and every continuous selection for `D` extends to a continuous
selection for `E`. -/
def SelectionsExtend {X : Type*} [TopologicalSpace X] (D E : Set (Set X)) : Prop :=
  HasSelection D ∧ ∀ g, IsSelection D g → ∃ f, IsSelection E f ∧ EqOn f g D

/-! ## The kings of a compact set (Section 3 of the written proof) -/

namespace CompactToClosed

section
open Topology
attribute [local instance] TopologicalSpace.vietoris
variable {X : Type*} [TopologicalSpace X]

/-- An open relation which orders every pair of different points in exactly one way. -/
structure IsOpenTournament {X : Type*} [TopologicalSpace X] (r : X → X → Prop) : Prop where
  isOpen : IsOpen {p : X × X | r p.1 p.2}
  asymm : ∀ {x y}, r x y → ¬ r y x
  total : ∀ {x y}, x ≠ y → r x y ∨ r y x

/-- `y` covers `x` in `S`: every point of `S` lies after `x` or before `y`. The points `x` and `y`
need not lie in `S` here. -/
def Covers (r : X → X → Prop) (S : Set X) (y x : X) : Prop := ∀ z ∈ S, r x z ∨ r z y

/-- The kings of `S`: the points `x` of `S` which no point of `S` covers. This means that for every
`y ∈ S` there is `z ∈ S` with `y ≤ z ≤ x`, where `≤` is `r` or equality. -/
def kings (r : X → X → Prop) (S : Set X) : Set X := {x | x ∈ S ∧ ∀ y ∈ S, ¬ Covers r S y x}

namespace IsOpenTournament

variable {r : X → X → Prop}

theorem swap (hr : IsOpenTournament r) : IsOpenTournament (fun x y => r y x) where
  isOpen := hr.isOpen.preimage continuous_swap
  asymm := fun h h' => hr.asymm h h'
  total := fun h => (hr.total h).symm

theorem irrefl (hr : IsOpenTournament r) (x : X) : ¬ r x x := fun h => hr.asymm h h

theorem isOpen_lt (hr : IsOpenTournament r) (a : X) : IsOpen {t | r t a} :=
  hr.isOpen.preimage (by fun_prop : Continuous fun t : X => (t, a))

/-- **Lemma 2.** Covering is an open condition on the two points and on the compact set. -/
theorem eventually_covers (hr : IsOpenTournament r) {S : Set X} (hS : IsCompact S) {x y : X}
    (h : Covers r S y x) :
    ∃ A B : Set X, IsOpen A ∧ IsOpen B ∧ x ∈ A ∧ y ∈ B ∧
      ∀ᶠ T in 𝓝 S, ∀ a ∈ A, ∀ b ∈ B, Covers r T b a := by
  have h1 : IsOpen {p : (X × X) × X | r p.1.1 p.2} :=
    hr.isOpen.preimage (by fun_prop : Continuous fun p : (X × X) × X => (p.1.1, p.2))
  have h2 : IsOpen {p : (X × X) × X | r p.2 p.1.2} :=
    hr.isOpen.preimage (by fun_prop : Continuous fun p : (X × X) × X => (p.2, p.1.2))
  have hopen : IsOpen {p : (X × X) × X | r p.1.1 p.2 ∨ r p.2 p.1.2} := h1.union h2
  have hsub : ({(x, y)} : Set (X × X)) ×ˢ S ⊆ {p : (X × X) × X | r p.1.1 p.2 ∨ r p.2 p.1.2} := by
    rintro ⟨p, z⟩ ⟨hp, hz⟩
    obtain rfl : p = (x, y) := hp
    exact h z hz
  obtain ⟨u, v, hu, hv, hxu, hSv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton hS hopen hsub
  obtain ⟨A, B, hA, hB, hxA, hyB, hAB⟩ := isOpen_prod_iff.1 hu x y (hxu rfl)
  refine ⟨A, B, hA, hB, hxA, hyB, ?_⟩
  filter_upwards [hv.powerset_vietoris.mem_nhds hSv] with T hT a ha b hb z hz
  exact huv (mk_mem_prod (hAB (mk_mem_prod ha hb)) (hT hz))

/-- **Lemma 1.** Above every point `x` of a compact set there is a king `m`: every point of the set
which lies after `m` lies after `x`. -/
theorem exists_king (hr : IsOpenTournament r) {S : Set X} (hS : IsCompact S) {x : X}
    (hx : x ∈ S) : ∃ m ∈ kings r S, ∀ z ∈ S, r m z → r x z := by
  let P := {y : X // y ∈ S ∧ ∀ z ∈ S, r y z → r x z}
  let R : P → P → Prop := fun a b => ∀ z ∈ S, r b.1 z → r a.1 z
  have hne : Nonempty P := ⟨⟨x, hx, fun _ _ h => h⟩⟩
  have hrefl : Std.Refl R := ⟨fun a z _ h => h⟩
  have htrans : IsTrans P R := ⟨fun a b c h1 h2 z hz h => h1 z hz (h2 z hz h)⟩
  have hbound : ∀ c : Set P, IsChain R c → c.Nonempty → ∃ ub, ∀ a ∈ c, R a ub := by
    rintro c hc ⟨a, ha⟩
    have : Nonempty c := ⟨⟨a, ha⟩⟩
    have hdir : Directed R (Subtype.val : c → P) := directedOn_iff_directed.1 hc.directedOn
    obtain ⟨y, hyS, hy⟩ := hS.inter_iInter_nonempty
      (fun i : c => {y | ∀ z ∈ S, r y z → r i.1.1 z}) (by
        intro i
        have : {y | ∀ z ∈ S, r y z → r i.1.1 z} =
            ⋂ z ∈ {z | z ∈ S ∧ ¬ r i.1.1 z}, {y | r y z}ᶜ := by
          ext y
          simp only [mem_iInter₂]
          exact ⟨fun h z hz hyz => hz.2 (h z hz.1 hyz), fun h z hz hyz => by
            by_contra hcon
            exact h z ⟨hz, hcon⟩ hyz⟩
        rw [this]
        exact isClosed_biInter fun z _ => (hr.isOpen_lt z).isClosed_compl) (by
        intro u
        obtain ⟨w, hw⟩ := hdir.finset_le u
        exact ⟨w.1.1, w.1.2.1, mem_iInter₂.2 fun i hi => hw i hi⟩)
    exact ⟨⟨y, hyS, fun z hz h => a.2.2 z hz (mem_iInter.1 hy ⟨a, ha⟩ z hz h)⟩,
      fun b hb => mem_iInter.1 hy ⟨b, hb⟩⟩
  obtain ⟨⟨m, hmS, hxm⟩, hm⟩ := exists_maximal_of_nonempty_chains_bounded (r := R) hbound
    (fun h1 h2 z hz h => h1 z hz (h2 z hz h))
  refine ⟨m, ⟨hmS, fun y hy hcov => ?_⟩, hxm⟩
  have h1 : ∀ z ∈ S, r y z → r m z := fun z hz hyz => (hcov z hz).resolve_right (hr.asymm hyz)
  have h2 := hm ⟨y, hy, fun z hz h => hxm z hz (h1 z hz h)⟩ h1
  exact hr.irrefl y (h2 y hy ((hcov m hmS).resolve_left (hr.irrefl m)))

/-- Near a covered point of `S` there are no kings of sets near `S`. -/
theorem eventually_notMem (hr : IsOpenTournament r) {S : Set X} (hS : IsCompact S) {x : X}
    (hx : x ∈ S) (hxu : x ∉ kings r S) :
    ∃ A : Set X, IsOpen A ∧ x ∈ A ∧ ∀ᶠ T in 𝓝 S, ∀ a ∈ A, a ∉ kings r T := by
  obtain ⟨y, hy, hcov⟩ : ∃ y ∈ S, Covers r S y x := by
    by_contra hcon
    push Not at hcon
    exact hxu ⟨hx, hcon⟩
  obtain ⟨A, B, hA, hB, hxA, hyB, h⟩ := hr.eventually_covers hS hcov
  refine ⟨A, hA, hxA, ?_⟩
  filter_upwards [h, (TopologicalSpace.vietoris.isOpen_inter_nonempty_of_isOpen hB).mem_nhds
    (show (S ∩ B).Nonempty from ⟨y, hy, hyB⟩)] with T hT hTB a ha hau
  obtain ⟨b, hbT, hbB⟩ := hTB
  exact hau.2 b hbT (hT a ha b hbB)

/-- **Lemma 3**, first half: if the kings of `S` lie in the open set `N`, then so do the kings of
all
sets near `S`. -/
theorem eventually_subset (hr : IsOpenTournament r) {S N : Set X} (hS : IsCompact S)
    (hN : IsOpen N) (h : kings r S ⊆ N) : ∀ᶠ T in 𝓝 S, kings r T ⊆ N := by
  obtain ⟨O, hO, hSO, hOT⟩ : ∃ O : Set X, IsOpen O ∧ S \ N ⊆ O ∧
      ∀ᶠ T in 𝓝 S, ∀ a ∈ O, a ∉ kings r T := by
    refine (hS.diff hN).induction_on (p := fun A => ∃ O : Set X, IsOpen O ∧ A ⊆ O ∧
      ∀ᶠ T in 𝓝 S, ∀ a ∈ O, a ∉ kings r T) ?_ ?_ ?_ ?_
    · exact ⟨∅, isOpen_empty, subset_rfl, Filter.Eventually.of_forall fun T a ha => ha.elim⟩
    · rintro A B hAB ⟨O, hO, hBO, h⟩
      exact ⟨O, hO, hAB.trans hBO, h⟩
    · rintro A B ⟨O, hO, hAO, h⟩ ⟨O', hO', hBO, h'⟩
      refine ⟨O ∪ O', hO.union hO', union_subset_union hAO hBO, ?_⟩
      filter_upwards [h, h'] with T hT hT' a ha
      exact ha.elim (hT a) (hT' a)
    · intro x hx
      obtain ⟨A, hA, hxA, hT⟩ := hr.eventually_notMem hS hx.1 (fun hxu => hx.2 (h hxu))
      exact ⟨A, mem_nhdsWithin_of_mem_nhds (hA.mem_nhds hxA), A, hA, subset_rfl, hT⟩
  have hSNO : S ⊆ N ∪ O := fun x hx => by
    by_cases hxN : x ∈ N
    exacts [Or.inl hxN, Or.inr (hSO ⟨hx, hxN⟩)]
  filter_upwards [hOT, (hN.union hO).powerset_vietoris.mem_nhds hSNO] with T hT hTNO a ha
  exact (hTNO ha.1).resolve_right fun haO => hT a haO ha

/-- **Lemma 3**, second half: if a king of `S` lies in the open set `N`, then every compact set
near `S`
has a king in `N`. -/
theorem eventually_meets (hr : IsOpenTournament r) {S N : Set X} (hS : IsCompact S)
    (hN : IsOpen N) (h : (kings r S ∩ N).Nonempty) :
    ∀ᶠ T in 𝓝 S, IsCompact T → (kings r T ∩ N).Nonempty := by
  obtain ⟨x, hxu, hxN⟩ := h
  obtain ⟨O, G, hO, hSO, hG, hxG, hOT⟩ : ∃ O G : Set X, IsOpen O ∧ S \ N ⊆ O ∧ IsOpen G ∧ x ∈ G ∧
      ∀ᶠ T in 𝓝 S, ∀ y ∈ O, ∀ a ∈ G, a ∈ T → ∃ z ∈ T, r y z ∧ ¬ r a z := by
    refine (hS.diff hN).induction_on (p := fun A => ∃ O G : Set X, IsOpen O ∧ A ⊆ O ∧ IsOpen G ∧
      x ∈ G ∧ ∀ᶠ T in 𝓝 S, ∀ y ∈ O, ∀ a ∈ G, a ∈ T → ∃ z ∈ T, r y z ∧ ¬ r a z) ?_ ?_ ?_ ?_
    · exact ⟨∅, univ, isOpen_empty, subset_rfl, isOpen_univ, mem_univ x,
        Filter.Eventually.of_forall fun T y hy => hy.elim⟩
    · rintro A B hAB ⟨O, G, hO, hBO, h⟩
      exact ⟨O, G, hO, hAB.trans hBO, h⟩
    · rintro A B ⟨O, G, hO, hAO, hG, hxG, h⟩ ⟨O', G', hO', hBO, hG', hxG', h'⟩
      refine ⟨O ∪ O', G ∩ G', hO.union hO', union_subset_union hAO hBO, hG.inter hG',
        ⟨hxG, hxG'⟩, ?_⟩
      filter_upwards [h, h'] with T hT hT' y hy a ha
      exact hy.elim (fun hy => hT y hy a ha.1) (fun hy => hT' y hy a ha.2)
    · intro y hy
      have hxy : x ≠ y := fun h => hy.2 (h ▸ hxN)
      have simple : r y x → ∃ t ∈ 𝓝[S \ N] y, ∃ O G : Set X, IsOpen O ∧ t ⊆ O ∧ IsOpen G ∧ x ∈ G ∧
          ∀ᶠ T in 𝓝 S, ∀ y ∈ O, ∀ a ∈ G, a ∈ T → ∃ z ∈ T, r y z ∧ ¬ r a z := by
        intro hyx
        obtain ⟨O, G, hO, hG, hyO, hxG, hOG⟩ := isOpen_prod_iff.1 hr.isOpen y x hyx
        exact ⟨O, mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hyO), O, G, hO, subset_rfl, hG, hxG,
          Filter.Eventually.of_forall fun T y' hy' a ha haT =>
            ⟨a, haT, hOG (mk_mem_prod hy' ha), hr.irrefl a⟩⟩
      obtain ⟨z, hz, hz'⟩ : ∃ z ∈ S, ¬ (r x z ∨ r z y) := by
        by_contra hcon
        push Not at hcon
        exact hxu.2 y hy.1 hcon
      obtain ⟨hxz, hzy⟩ := not_or.1 hz'
      by_cases hzx : z = x
      · subst hzx
        exact simple ((hr.total hxy).resolve_left hzy)
      by_cases hzy' : z = y
      · subst hzy'
        exact simple ((hr.total hxy).resolve_left hxz)
      have h1 : r z x := (hr.total hzx).resolve_right hxz
      have h2 : r y z := (hr.total hzy').resolve_left hzy
      obtain ⟨P, G, hP, hG, hzP, hxG, hPG⟩ := isOpen_prod_iff.1 hr.isOpen z x h1
      obtain ⟨O, P', hO, hP', hyO, hzP', hOP⟩ := isOpen_prod_iff.1 hr.isOpen y z h2
      refine ⟨O, mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hyO), O, G, hO, subset_rfl, hG, hxG, ?_⟩
      filter_upwards [(TopologicalSpace.vietoris.isOpen_inter_nonempty_of_isOpen
        (hP.inter hP')).mem_nhds (show (S ∩ (P ∩ P')).Nonempty from ⟨z, hz, hzP, hzP'⟩)]
        with T hT y' hy' a ha _
      obtain ⟨w, hwT, hwP, hwP'⟩ := hT
      exact ⟨w, hwT, hOP (mk_mem_prod hy' hwP'), hr.asymm (hPG (mk_mem_prod hwP ha))⟩
  have hSNO : S ⊆ N ∪ O := fun x hx => by
    by_cases hxN : x ∈ N
    exacts [Or.inl hxN, Or.inr (hSO ⟨hx, hxN⟩)]
  filter_upwards [hOT, (hN.union hO).powerset_vietoris.mem_nhds hSNO,
    (TopologicalSpace.vietoris.isOpen_inter_nonempty_of_isOpen hG).mem_nhds
      (show (S ∩ G).Nonempty from ⟨x, hxu.1, hxG⟩)] with T hT hTNO hTG hTc
  obtain ⟨a, haT, haG⟩ := hTG
  obtain ⟨m, hm, ham⟩ := hr.exists_king hTc haT
  refine ⟨m, hm, (hTNO hm.1).resolve_right fun hmO => ?_⟩
  obtain ⟨z, hz, hmz, haz⟩ := hT m hmO a haG haT
  exact haz (ham z hz hmz)

/-- **Lemma 3.** The set of kings of a compact set depends continuously on the compact set. -/
theorem continuousOn_kings (hr : IsOpenTournament r) :
    ContinuousOn (kings r) (compactFamily X) := by
  intro S hS
  refine tendsto_nhds_generateFrom_iff.2 ?_
  rintro _ (⟨N, hN, rfl⟩ | ⟨N, hN, rfl⟩) h
  · exact mem_nhdsWithin_of_mem_nhds (hr.eventually_subset hS.2 hN h)
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (hr.eventually_meets hS.2 hN h),
      self_mem_nhdsWithin] with T hT hTc
    exact hT hTc.2

/-- The set of kings of a compact set is compact. -/
theorem isCompact_kings [T2Space X] (hr : IsOpenTournament r) {S : Set X} (hS : IsCompact S) :
    IsCompact (kings r S) := by
  refine hS.of_isClosed_subset ?_ (fun x hx => hx.1)
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  by_cases hxS : x ∈ S
  · obtain ⟨A, hA, hxA, h⟩ := hr.eventually_notMem hS hxS hx
    exact ⟨A, fun a ha => h.self_of_nhds a ha, hA, hxA⟩
  · exact ⟨Sᶜ, fun a ha hau => ha hau.1, hS.isClosed.isOpen_compl, hxS⟩

/-- **Lemma 4.** If `m` lies after all other points of `S`, then `m` is the only king. -/
theorem kings_eq_singleton (hr : IsOpenTournament r) {S : Set X} {m : X} (hm : m ∈ S)
    (h : ∀ s ∈ S, s = m ∨ r s m) : kings r S = {m} := by
  ext x
  constructor
  · rintro ⟨hx, hxu⟩
    by_contra hne
    have hxm : r x m := (h x hx).resolve_left hne
    refine hxu m hm fun z hz => ?_
    rcases h z hz with rfl | hzm
    exacts [Or.inl hxm, Or.inr hzm]
  · rintro rfl
    refine ⟨hm, fun y hy hcov => ?_⟩
    rcases hcov y hy with h1 | h1
    · rcases h y hy with rfl | h2
      exacts [hr.irrefl _ h1, hr.asymm h1 h2]
    · exact hr.irrefl y h1

/-- To choose from the kings is a continuous selection for the compact sets. -/
theorem isSelection_kings [T2Space X] (hr : IsOpenTournament r) {h : Set X → X}
    (hh : IsSelection (compactFamily X) h) :
    IsSelection (compactFamily X) (fun S => h (kings r S)) := by
  have hmaps : MapsTo (kings r) (compactFamily X) (compactFamily X) := by
    rintro S ⟨⟨x, hx⟩, hS⟩
    obtain ⟨m, hm, -⟩ := hr.exists_king hS hx
    exact ⟨⟨m, hm⟩, hr.isCompact_kings hS⟩
  exact ⟨hh.1.comp hr.continuousOn_kings hmaps, fun S hS => (hh.2 _ (hmaps hS)).1⟩

end IsOpenTournament

/-! ## Proof of the theorem (Section 4 of the written proof) -/

/-- An open set of the Vietoris topology that contains the closure of `L` contains all sets between
some finite subset of `L` and this closure. -/
theorem exists_finite_subset {N : Set (Set X)} (hN : IsOpen N) {L : Set X} (hL : closure L ∈ N) :
    ∃ F ⊆ L, F.Finite ∧ ∀ T, F ⊆ T → T ⊆ closure L → T ∈ N := by
  obtain ⟨_, ⟨u, ⟨hu, huo⟩, rfl⟩, ⟨hKu, hKm⟩, hsub⟩ :=
    TopologicalSpace.vietoris.isTopologicalBasis.exists_subset_of_mem_open hL hN
  have hK' : ∀ U ∈ u, ∃ y, y ∈ L ∧ y ∈ U := fun U hU => by
    obtain ⟨y, hy, hyU⟩ := hKm U hU
    obtain ⟨z, hzU, hzL⟩ := mem_closure_iff.1 hy U (huo U hU) hyU
    exact ⟨z, hzL, hzU⟩
  choose y hyK hyU using hK'
  have := hu.to_subtype
  refine ⟨range fun U : u => y U U.2, range_subset_iff.2 fun U => hyK U U.2, finite_range _, ?_⟩
  intro T hFT hTK
  exact hsub ⟨hTK.trans hKu, fun U hU => ⟨y U hU, hFT ⟨⟨U, hU⟩, rfl⟩, hyU U hU⟩⟩

/-- An ultrafilter converges if it contains the set `L` of all `x` such that almost all points lie
after `x`: its limit is the point which an extended selection chooses from the closure of `L`. -/
theorem exists_le_nhds [T2Space X] {r : X → X → Prop} (hr : IsOpenTournament r)
    (hext : SelectionsExtend (compactFamily X) (closedFamily X)) (U : Ultrafilter X)
    (hL : {x | {y | y = x ∨ r x y} ∈ U} ∈ U) : ∃ p, (U : Filter X) ≤ 𝓝 p := by
  obtain ⟨⟨h, hh⟩, hE⟩ := hext
  obtain ⟨f, hf, hfg⟩ := hE _ (hr.isSelection_kings hh)
  set L := {x | {y | y = x ∨ r x y} ∈ U} with hLdef
  have hT : closure L ∈ closedFamily X := ⟨(U.nonempty_of_mem hL).closure, isClosed_closure⟩
  refine ⟨f (closure L), fun O hO => ?_⟩
  obtain ⟨O', hO'O, hO', hpO'⟩ := mem_nhds_iff.1 hO
  have h1 : f ⁻¹' O' ∈ 𝓝[closedFamily X] (closure L) := hf.1 _ hT (hO'.mem_nhds hpO')
  obtain ⟨N, hN, hTN, hsub⟩ := mem_nhdsWithin.1 h1
  obtain ⟨F, hFL, hFfin, hF⟩ := exists_finite_subset hN hTN
  have hA : (⋂ x ∈ F, {y | y = x ∨ r x y}) ∈ (U : Filter X) :=
    (Filter.biInter_mem hFfin).2 fun x hx => hFL hx
  filter_upwards [(hL : L ∈ (U : Filter X)), hA] with y hyL hyA
  have hfin : (insert y F).Finite := hFfin.insert y
  have h2 : insert y F ∈ N :=
    hF _ (subset_insert _ _) ((insert_subset hyL hFL).trans subset_closure)
  have h3 : f (insert y F) ∈ O' := hsub ⟨h2, insert_nonempty _ _, hfin.isClosed⟩
  have h4 : f (insert y F) = h (kings r (insert y F)) :=
    hfg ⟨insert_nonempty _ _, hfin.isCompact⟩
  have h5 : kings r (insert y F) = {y} := by
    refine hr.kings_eq_singleton (mem_insert _ _) ?_
    rintro s (rfl | hs)
    · exact Or.inl rfl
    · exact (mem_iInter₂.1 hyA s hs).imp Eq.symm id
  have h6 : h {y} = y := hh.2 {y} ⟨singleton_nonempty y, isCompact_singleton⟩
  rw [h4, h5, h6] at h3
  exact hO'O h3

/-- The set `{x, y}` depends continuously on `x` and `y`. -/
theorem continuous_pair : Continuous fun p : X × X => ({p.1, p.2} : Set X) := by
  rw [TopologicalSpace.vietoris.continuous_iff]
  have key : ∀ U : Set X, (fun p : X × X => ({p.1, p.2} : Set X)) ⁻¹' U.powerset = U ×ˢ U := by
    intro U
    ext p
    simp only [mem_preimage, mem_powerset_iff, insert_subset_iff, singleton_subset_iff, mem_prod]
  exact ⟨fun U hU => key U ▸ hU.prod hU, fun U hU => key U ▸ hU.prod hU⟩

/-- The relation of a selection: `x` comes before `y` if `x` is chosen from `{x, y}`. -/
def rel (g : Set X → X) (x y : X) : Prop := x ≠ y ∧ g {x, y} = x

/-- The relation of a continuous selection is an open tournament. -/
theorem isOpenTournament_rel [T2Space X] {D : Set (Set X)} (hD : ∀ x y : X, ({x, y} : Set X) ∈ D)
    {g : Set X → X} (hg : IsSelection D g) : IsOpenTournament (rel g) where
  isOpen := by
    have hcont : Continuous fun p : X × X => g {p.1, p.2} :=
      hg.1.comp_continuous continuous_pair fun p => hD p.1 p.2
    have : {p : X × X | rel g p.1 p.2} =
        {p : X × X | p.1 ≠ p.2} ∩ {p : X × X | g {p.1, p.2} ≠ p.2} := by
      ext p
      refine and_congr_right fun hne => ⟨fun h h' => hne (h.symm.trans h'), fun h => ?_⟩
      rcases hg.2 _ (hD p.1 p.2) with h' | h'
      · exact h'
      · exact absurd h' h
    rw [this]
    exact (isOpen_ne_fun continuous_fst continuous_snd).inter (isOpen_ne_fun hcont continuous_snd)
  asymm := by
    rintro x y ⟨hne, h1⟩ ⟨-, h2⟩
    rw [pair_comm] at h2
    exact hne (h1.symm.trans h2)
  total := by
    intro x y hne
    rcases hg.2 _ (hD x y) with h | h
    · exact Or.inl ⟨hne, h⟩
    · refine Or.inr ⟨hne.symm, ?_⟩
      rw [pair_comm]
      exact h

/-- Property (5.2) implies compactness. -/
theorem compactSpace [T2Space X] (h : SelectionsExtend (compactFamily X) (closedFamily X)) :
    CompactSpace X := by
  obtain ⟨g, hg⟩ := h.1
  have hr : IsOpenTournament (rel g) := isOpenTournament_rel (D := compactFamily X)
    (fun x y => ⟨insert_nonempty _ _, ((finite_singleton y).insert x).isCompact⟩) hg
  rw [← isCompact_univ_iff, isCompact_iff_ultrafilter_le_nhds]
  intro U _
  obtain ⟨p, hp⟩ : ∃ p, (U : Filter X) ≤ 𝓝 p := by
    by_cases hL : {x | {y | y = x ∨ rel g x y} ∈ U} ∈ U
    · exact exists_le_nhds hr h U hL
    · refine exists_le_nhds hr.swap h U ?_
      filter_upwards [(Ultrafilter.compl_mem_iff_notMem.2 hL : _ ∈ (U : Filter X))] with x hx
      filter_upwards [(Ultrafilter.compl_mem_iff_notMem.2 hx : _ ∈ (U : Filter X))] with y hy
      have hy' : y ≠ x ∧ ¬ rel g x y := not_or.1 hy
      exact Or.inr ((hr.total hy'.1).resolve_right hy'.2)
  exact ⟨p, mem_univ p, hp⟩

end

end CompactToClosed

/-! ## The theorem and the questions -/

/-- **Theorem.** `X` has property (5.2) if and only if the compact sets have a continuous selection
and `X` is compact. -/
theorem selectionsExtend_compact_closed_iff {X : Type*} [TopologicalSpace X] [T2Space X] :
    SelectionsExtend (compactFamily X) (closedFamily X) ↔
      HasSelection (compactFamily X) ∧ CompactSpace X := by
  refine ⟨fun h => ⟨h.1, CompactToClosed.compactSpace h⟩, fun ⟨h, hX⟩ =>
    ⟨h, fun g hg => ⟨g, ?_, fun _ _ => rfl⟩⟩⟩
  have : closedFamily X = compactFamily X := by
    ext s
    exact and_congr_right fun _ => ⟨fun h => h.isCompact, fun h => h.isClosed⟩
  rwa [this]

/-- **Question 26.** Does there exist a space which satisfies (5.2), but is not compact?
Answer: no. -/
theorem question_26 : ¬ ∃ (X : Type*) (_ : TopologicalSpace X), T2Space X ∧
    SelectionsExtend (compactFamily X) (closedFamily X) ∧ ¬ CompactSpace X := by
  rintro ⟨X, _, _, h, hX⟩
  exact hX (CompactToClosed.compactSpace h)

section
variable {X : Type*} [TopologicalSpace X]

/-- **Question 27.** Let `X` be a space satisfying (5.2). Is each component of `X` compact? Yes. -/
theorem question_27 [T2Space X] (h : SelectionsExtend (compactFamily X) (closedFamily X)) (x : X) :
    IsCompact (connectedComponent x) :=
  have := CompactToClosed.compactSpace h
  isClosed_connectedComponent.isCompact

/-- **Question 28.** If `X` is locally compact and satisfies (5.2), is `X` compact? Yes. -/
theorem question_28 [T2Space X] [LocallyCompactSpace X]
    (h : SelectionsExtend (compactFamily X) (closedFamily X)) : CompactSpace X :=
  CompactToClosed.compactSpace h

/-- **Question 29.** If `X` is Lindelöf and satisfies (5.2), is `X` compact? Yes. -/
theorem question_29 [T2Space X] [LindelofSpace X]
    (h : SelectionsExtend (compactFamily X) (closedFamily X)) : CompactSpace X :=
  CompactToClosed.compactSpace h

/-- **Question 30.** If `X` is metrizable and satisfies (5.2), is `X` compact? Yes. -/
theorem question_30 [MetrizableSpace X]
    (h : SelectionsExtend (compactFamily X) (closedFamily X)) : CompactSpace X :=
  CompactToClosed.compactSpace h

/-- **Question 31.** Let `X` be a countably paracompact space with a clopen π-base. If `X` satisfies
(5.2), is `X` normal? Yes, and the two assumptions on `X` are not needed. -/
theorem question_31 [T2Space X] (h : SelectionsExtend (compactFamily X) (closedFamily X)) :
    NormalSpace X :=
  have := CompactToClosed.compactSpace h
  inferInstance

/-- **Question 32.** Let `X` be a weakly paracompact space with a clopen π-base. If `X` satisfies
(5.2), is `X` compact? Yes, and the two assumptions on `X` are not needed. -/
theorem question_32 [T2Space X] (h : SelectionsExtend (compactFamily X) (closedFamily X)) :
    CompactSpace X :=
  CompactToClosed.compactSpace h

/-- **Question 33.** Let `X` be a totally disconnected normal space. If `X` satisfies (5.2), is `X`
compact? Yes. (*Totally disconnected* means here that different points are separated by a clopen
set.) The question asks the same for metrizable `X`; this is a special case of Question 30. -/
theorem question_33 [T2Space X] [TotallySeparatedSpace X] [NormalSpace X]
    (h : SelectionsExtend (compactFamily X) (closedFamily X)) : CompactSpace X :=
  CompactToClosed.compactSpace h

end

#print axioms selectionsExtend_compact_closed_iff
#print axioms question_26
#print axioms question_27
#print axioms question_28
#print axioms question_29
#print axioms question_30
#print axioms question_31
#print axioms question_32
#print axioms question_33
