import BurningContinuumPackingRigidity
import BurningOptimalChildren

open SimpleGraph Finset GraphBurningProbe GraphBurning.TreeFourPoint GraphBurning.MetricRealization
open GraphBurning.TerminalSubgraphs
open scoped Classical

namespace GraphBurning.OptimalSplit
namespace WeightedChild

variable {Y : Type*} [MetricSpace Y]

/-- A tree with at least three leaves has a positive edge off every simple path. -/
theorem vertex_dist_lt_length (C : WeightedChild Y) (many : 3 ≤ C.leaves) (a b : C.V) :
    weightedPathDist C.G C.weight a b < C.length := by
  classical
  obtain ⟨p,simple⟩ := C.tree.connected.exists_isPath a b
  obtain ⟨f,hf⟩ := off_path_terminal_edges C.tree p simple
  have leaves := leafCount_eq_away_add_root C.G a
  have two : 2 ≤ (leavesAwayFromRoot C.G a).card := by
    change 3 ≤ leafCount C.G at many
    split at leaves <;> omega
  have non : ((leavesAwayFromRoot C.G a).erase b).Nonempty := by
    apply card_pos.mp
    by_cases mem : b∈leavesAwayFromRoot C.G a
    · have eq := card_erase_add_one mem
      omega
    · rw [erase_eq_of_notMem mem]; omega
  obtain ⟨z,hz⟩ := non
  let e := f ⟨z,hz⟩
  rw [weightedPathDist_eq_sum C.tree _ p simple]
  apply sum_lt_sum_of_subset (t := C.G.edgeFinset) (i := e.val)
  · exact fun d hd => C.G.mem_edgeFinset.mpr (p.edges_subset_edgeSet (List.mem_toFinset.mp hd))
  · exact C.G.mem_edgeFinset.mpr e.prop
  · exact fun h => (hf ⟨z,hz⟩).2 (List.mem_toFinset.mp h)
  · exact C.positive _ e.prop
  · exact fun d hd _ => (C.positive _ (C.G.mem_edgeFinset.mp hd)).le

/-- At length 2r every nonpath positive-weight tree admits a common ball
of radius strictly below r for its whole continuum realization. -/
theorem strict_half_radius (C : WeightedChild Y) (many : 3 ≤ C.leaves) :
    let T := weightedSegments C.tree C.root C.weight (fun e he => (C.positive e he).le)
    ∃ (c : Space T) (ρ : ℝ), 0 ≤ ρ ∧ ρ < C.length/2 ∧ ∀ x,dist c x ≤ ρ := by
  intro T
  let v := vertex T
  letI : Nonempty C.V := ⟨C.root⟩
  obtain ⟨ab,_,maximal⟩ := Finset.exists_max_image (Finset.univ : Finset (C.V×C.V))
    (fun p => dist (v p.1) (v p.2)) Finset.univ_nonempty
  let D := dist (v ab.1) (v ab.2)
  have small : D<C.length := by simpa only [D,v,T,weighted_vertex_dist] using C.vertex_dist_lt_length many ab.1 ab.2
  have dn : 0 ≤ D := dist_nonneg
  have diam (x y : Space T) : dist x y ≤ D := by
    apply ContinuumPackingRigidity.extend_diameter C.tree C.root C.weight _ _ x y
    intro a b
    simpa only [v,T,weighted_vertex_dist,D] using maximal (a,b) (mem_univ _)
  obtain ⟨c,left,right⟩ := (space_geometry T).split (v ab.1) (v ab.2) (D/2) (by linarith) (by change D/2 ≤ D; linarith)
  change dist c (v ab.2)=D-D/2 at right
  have between : dist (v ab.1) (v ab.2)=dist (v ab.1) c+dist c (v ab.2) := by change D=_; linarith
  refine ⟨c,D/2,by linarith,by linarith,fun x => ?_⟩
  rw [segment_distance (space_geometry T) _ _ _ x between,left,_root_.dist_comm (v ab.2) c,right]
  exact max_le (by linarith [diam (v ab.1) x]) (by linarith [diam (v ab.2) x])

#print axioms vertex_dist_lt_length
#print axioms strict_half_radius
end WeightedChild
end GraphBurning.OptimalSplit
