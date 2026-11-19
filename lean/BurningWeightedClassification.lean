import BurningSkewInduction

open Finset SimpleGraph
open GraphBurning.MetricRealization GraphBurning.OptimalSplit GraphBurningProbe
open scoped Classical

namespace GraphBurning.BandTests

universe u

/-- The finite-demand classification of weighted trees with at least
three leaves. All have positive skew. The ordinary test has a strict
saving unless the extremal packing exists. -/
theorem weighted_classification {V : Type u} [Fintype V] {G : SimpleGraph V}
    (tree : G.IsTree) (base : V) (w : Sym2 V → ℝ) (pos : ∀ e ∈ G.edgeSet, 0 < w e)
    (nt : G.edgeSet.Nonempty) (three : 3 ≤ leafCount G) {r : ℝ}
    (rp : 0 < r) (scale : 2*r ≤ ∑ e ∈ G.edgeFinset,w e) :
    let Y := Tree.ambientSpace tree w pos base
    let L := ∑ e ∈ G.edgeFinset,w e
    PositiveSkew Y r L ∧
      (Improved Y r L ∨
        (L = (⌈L/r⌉₊ : ℕ)*r ∧ ∃ p : Fin ⌈L/r⌉₊ → Y,
          (∀ i j, i ≠ j → 2*r ≤ dist (p i) (p j)) ∧
          ∃ z : Y, ∀ x : Y, dist z x ≤ r)) := by
  let Y := Tree.ambientSpace tree w pos base
  let L := ∑ e ∈ G.edgeFinset,w e
  letI : Nonempty Y := ⟨vertex _ base⟩
  have positive_skew : PositiveSkew Y r L :=
    weighted_positive_skew (rootPiece tree base w pos nt).val rp three scale
  refine ⟨positive_skew,?_⟩
  obtain ⟨d,dp,_,test⟩ := positive_skew
  rcases improved_or_packing (space_geometry _) (vertex _ base) rp scale dp test with saving|⟨p,far⟩
  · exact Or.inl saving
  have two : 2 ≤ L/r := (le_div_iff₀ rp).2 scale
  have enough : 2 ≤ ⌈L/r⌉₊ := by exact_mod_cast two.trans (Nat.le_ceil _)
  obtain ⟨eq,_,center⟩ := ContinuumPackingRigidity.ceil_rigidity tree base w
    (fun e he => (pos e he).le) rp enough rfl p far
  exact Or.inr ⟨eq,p,far,center⟩

end GraphBurning.BandTests

#print axioms GraphBurning.BandTests.weighted_classification
