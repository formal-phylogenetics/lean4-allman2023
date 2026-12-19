module

public import Phylogenetics.Network.Cuts
public import Phylogenetics.Network.DeletedArcs
public import Phylogenetics.Tree.Metric
public import Phylogenetics.Network.CutHierarchy
public import PhyloNetwork.InducedSplits

/-!
# Cut edges of induced subgraphs, by the arcs that are their top

Working language for the source's Theorems 2 and 3, in a fixed network. An arc is a *cut on the taxa
`Y`* (`IsCutOn`) when it dominates every taxon of `Y` below it; the cut-edge splits of the subgraph
induced on `Y` are exactly the sets of taxa of `Y` below such arcs (`hasCutSplitOn_iff_separates`).
Two cuts on `Y` do not cross (`not_crossing`), since an arc above a taxon and an arc dominating it
lie on a common path (`RootedNetwork.IsBelow.reaches_or_reaches`). A set of four taxa has at most
one cut-edge split on its induced network (`PhyloNetwork.inducedCutSplit_unique`).
-/

@[expose] public noncomputable section

open Phylogenetics Phylogenetics.RootedNetwork Finset
open scoped Classical

open Phylogenetics.DirectedMultigraph

namespace Allman2023

variable {V E X : Type*} {N : RootedNetwork V E X}

theorem above_antisymm (hN : N.IsPhylogenetic) {e f : E}
    (h : N.graph.Reaches (N.graph.target e) (N.graph.source f))
    (h' : N.graph.Reaches (N.graph.target f) (N.graph.source e)) : False := by
  have h1 : N.graph.Reaches (N.graph.target e) (N.graph.source e) :=
    (h.tail ⟨f, rfl, rfl⟩).trans h'
  have h2 : Relation.TransGen N.graph.Adj (N.graph.target e) (N.graph.target e) :=
    Relation.TransGen.tail' h1 ⟨e, rfl, rfl⟩
  exact hN.acyclic _ h2

/-- The arc `e` is a cut on the taxa `Y`: it dominates every taxon of `Y` below it. -/
def IsCutOn (N : RootedNetwork V E X) (Y : Finset X) (e : E) : Prop :=
  ∀ x ∈ Y, N.IsBelow e x → N.Dominates e x

/-- Two cuts on `Y` are not crossing. -/
theorem not_crossing (hN : N.IsPhylogenetic) {Y : Finset X} {e f : E} (hf : IsCutOn N Y f) {x y z : X} (hx : x ∈ Y) (h1 : N.IsBelow e x) (h2 : N.IsBelow f x)
    (h3 : N.IsBelow e y) (h4 : ¬ N.IsBelow f y) (h5 : ¬ N.IsBelow e z) (h6 : N.IsBelow f z) :
    False := by
  have hne : e ≠ f := fun h => h4 (h ▸ h3)
  rcases IsBelow.reaches_or_reaches hN h1 (hf x hx h2) hne with h | h
  · exact h5 (IsBelow.of_above h h6)
  · exact h4 (IsBelow.of_above h h3)

variable [DecidableEq X]

omit [DecidableEq X] in
/-- A cut-edge split on `Y` is given by a cut on `Y`. -/
theorem exists_isCutOn_of_hasCutSplitOn (hN : N.IsPhylogenetic) {Y : Finset X} {A : Set X}
    (h : N.HasCutSplitOn (Y : Set X) A) :
    ∃ e, IsCutOn N Y e ∧ (∃ x ∈ Y, N.IsBelow e x) ∧
      ((∀ x ∈ Y, N.IsBelow e x ↔ x ∈ A) ∨ (∀ x ∈ Y, N.IsBelow e x ↔ x ∉ A)) := by
  obtain ⟨e, h⟩ := (hasCutSplitOn_iff_separates hN _ _).mp h
  refine ⟨e, ?_⟩
  rcases h with ⟨⟨x, hxY, hxA⟩, h1, h2⟩ | ⟨⟨x, hxY, hxA⟩, h1, h2⟩
  · have hiff : ∀ x ∈ Y, N.IsBelow e x ↔ x ∈ A := fun x hx =>
      ⟨fun hb => by
        by_contra hxA
        exact h2 x ⟨hx, hxA⟩ hb, fun hxA => Dominates.isBelow hN (h1 x ⟨hx, hxA⟩)⟩
    exact ⟨fun x hx hb => h1 x ⟨hx, (hiff x hx).mp hb⟩, ⟨x, hxY, (hiff x hxY).mpr hxA⟩, Or.inl hiff⟩
  · have hiff : ∀ x ∈ Y, N.IsBelow e x ↔ x ∉ A := fun x hx =>
      ⟨fun hb hxA => h2 x ⟨hx, hxA⟩ hb, fun hxA => Dominates.isBelow hN (h1 x ⟨hx, hxA⟩)⟩
    exact ⟨fun x hx hb => h1 x ⟨hx, (hiff x hx).mp hb⟩, ⟨x, hxY, (hiff x hxY).mpr hxA⟩, Or.inr hiff⟩

omit [DecidableEq X] in
/-- A cut on `Y` with a taxon of `Y` below it gives a cut-edge split on `Y`. -/
theorem hasCutSplitOn_of_isCutOn (hN : N.IsPhylogenetic) {Y : Finset X} {e : E}
    (he : IsCutOn N Y e) {A : Set X} (hA : ∀ x ∈ Y, N.IsBelow e x ↔ x ∈ A) {x : X} (hx : x ∈ Y)
    (hb : N.IsBelow e x) : N.HasCutSplitOn (Y : Set X) A := by
  refine (hasCutSplitOn_iff_separates hN _ _).mpr ⟨e, Or.inl ⟨⟨x, hx, (hA x hx).mp hb⟩, ?_, ?_⟩⟩
  · rintro y ⟨hy, hyA⟩
    exact he y hy ((hA y hy).mpr hyA)
  · rintro y ⟨hy, hyA⟩ hb'
    exact hyA ((hA y hy).mp hb')

variable [Fintype X]

/-- A 4-taxon set has at most one quartet tree that is a cut-edge split of its induced network. -/
@[deprecated (since := "2026-12-14")]
alias inducedCutSplit_unique := PhyloNetwork.inducedCutSplit_unique

omit [Fintype X] in
/-- A cut side of the network, restricted to four taxa with two on each side, is a cut-edge split of
the induced network. -/
theorem inducedCutSplit_of_hasCutSplit (hN : N.IsPhylogenetic) {A : Finset X}
    (hA : N.HasCutSplit (A : Set X)) {a b c d : X} (h : ({a, b, c, d} : Finset X).card = 4)
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∉ A) (hd : d ∉ A) :
    InducedCutSplit N (quartetTree a b c d h) := by
  refine ⟨{a, b}, by simp, ?_⟩
  rw [quartetTree_taxa]
  have h1 : N.HasCutSplitOn ((({a, b, c, d} : Finset X) : Set X)) (A : Set X) :=
    hA.hasCutSplitOn hN ⟨a, by simp, by simpa using ha⟩ ⟨c, by simp, by simpa using hc⟩
  refine (hasCutSplitOn_congr ?_).mp h1
  ext x
  simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hx, hxA⟩
    refine ⟨hx, ?_⟩
    rcases hx with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd hxA hc
    · exact absurd hxA hd
  · rintro ⟨hx, rfl | rfl⟩
    · exact ⟨hx, ha⟩
    · exact ⟨hx, hb⟩

omit [Fintype X] [DecidableEq X] in
/-- Off the empty deletion, an arc separates taxa as it does in the network. -/
theorem separatesOff_empty_iff {e : E} {P Q : Set X} : N.SeparatesOff ∅ e P Q ↔ N.Separates e P Q := by
  simp only [SeparatesOff, Separates, dominatesOff_empty_iff, isBelowOff_empty_iff]

omit [Fintype X] in
/-- A cut-edge split of the induced network is a split off the empty deletion, by `hasCutSplitOn_iff_separates`. -/
theorem inducedCutSplit_iff_exists_splitOffAt (hN : N.IsPhylogenetic) (s : QuartetTree X) :
    InducedCutSplit N s ↔ ∃ e, N.SplitOffAt ∅ e s := by
  have hinter : ∀ P : Finset X, P ∈ s.val → (s.taxa : Set X) ∩ P = P := fun P hP =>
    Set.inter_eq_right.mpr (Finset.coe_subset.mpr (s.subset_taxa hP))
  have hdiff : ∀ P : Finset X, (s.taxa : Set X) \ P = ((s.taxa \ P : Finset X) : Set X) := fun P => by
    simp
  constructor
  · rintro ⟨P, hP, hcut⟩
    obtain ⟨e, ⟨-, hsp⟩ | ⟨-, hsp⟩⟩ := (hasCutSplitOn_iff_separates hN _ _).mp hcut
    · rw [hinter P hP, hdiff] at hsp
      exact ⟨e, P, hP, separatesOff_empty_iff.mpr hsp⟩
    · rw [hinter P hP, hdiff] at hsp
      refine ⟨e, s.taxa \ P, s.sdiff_mem hP, ?_⟩
      rw [Finset.sdiff_sdiff_eq_self (s.subset_taxa hP)]
      exact separatesOff_empty_iff.mpr hsp
  · rintro ⟨e, P, hP, hsp⟩
    refine ⟨P, hP, (hasCutSplitOn_iff_separates hN _ _).mpr ⟨e, Or.inl ?_⟩⟩
    rw [hinter P hP, hdiff]
    exact ⟨Finset.card_pos.mp (by rw [s.card_of_mem hP]; norm_num), separatesOff_empty_iff.mp hsp⟩

end Allman2023

/-! ### Former names

The names under which the repositories that require this one, lean4-tinnik, lean4-tob-qmc,
lean4-nanuq and lean4-ectoblob, use these declarations: deprecated aliases of the theorems, and the
definitions exported under their former namespace, so that dot notation on their values finds the
lemmas of the new namespace. -/

@[deprecated (since := "2026-11-24")]
alias AllmanEtAl2023.inducedCutSplit_iff_exists_splitOffAt := Allman2023.inducedCutSplit_iff_exists_splitOffAt

@[deprecated (since := "2026-11-24")]
alias AllmanEtAl2023.inducedCutSplit_unique := PhyloNetwork.inducedCutSplit_unique
