import BurningSkewPacking
import BurningCompactRadiusGain
import BurningContinuumPackingRigidity

open Finset SimpleGraph
open GraphBurning.MetricRealization GraphBurning.OptimalSplit
open scoped Classical

namespace GraphBurning.BandTests

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

/-- In the small-split range, one fixed smaller scale has enough skew
to yield a strict saving at the original cutoff. If the smaller scale
has an extremal packing, the tree itself fits in a ball of that radius. -/
theorem improved_of_small_cut_skew (tree : G.IsTree) (base : V) (w : Sym2 V → ℝ)
    (pos : ∀ e ∈ G.edgeSet, 0 < w e) (nt : G.edgeSet.Nonempty) {r : ℝ}
    (lower : (rootPiece tree base w pos nt).splitLength/2 < r)
    (strict : 2*r < ∑ e ∈ G.edgeFinset, w e)
    (local_skew : ∀ s, 0 < s → s ≤ (rootPiece tree base w pos nt).splitLength/2 →
      ∃ d, 0 < d ∧ Skew (Tree.ambientSpace tree w pos base) s (∑ e ∈ G.edgeFinset, w e) d) :
    Improved (Tree.ambientSpace tree w pos base) r (∑ e ∈ G.edgeFinset, w e) := by
  let Y := Tree.ambientSpace tree w pos base
  let L := ∑ e ∈ G.edgeFinset, w e
  let C := rootPiece tree base w pos nt
  letI : Nonempty Y := ⟨vertex _ base⟩
  obtain ⟨s,sp,sc,transfer⟩ := improved_of_small_cut tree base w pos nt lower strict
  have sr : s < r := sc.trans_lt lower
  have sl : 2*s ≤ L := by dsimp [L]; linarith only [strict,sr]
  obtain ⟨d,dp,sk⟩ := local_skew s sp sc
  rcases improved_or_packing (space_geometry _) (vertex _ base) sp sl dp sk with imp|⟨p,far⟩
  · exact transfer imp
  have enough : 2 ≤ ⌈L/s⌉₊ := by
    have two : 2 ≤ L/s := (le_div_iff₀ sp).2 sl
    exact_mod_cast two.trans (Nat.le_ceil _)
  obtain ⟨_,_,z,cover⟩ := ContinuumPackingRigidity.ceil_rigidity tree base w
    (fun e he => (pos e he).le) sp enough rfl p far
  exact improved_of_covering_radius tree base w pos nt sp.le sr strict.le z cover

end GraphBurning.BandTests

#print axioms GraphBurning.BandTests.improved_of_small_cut_skew
