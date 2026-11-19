import BurningWeightedSharp

open SimpleGraph
open GraphBurning.OptimalSplit GraphBurning.BudgetDiscretization
open GraphBurning.ConcentrationReplacement
open scoped Classical

namespace GraphBurning.SharpConcentration

/-- If one ball of radius s covers the tree, then every scale r>s has
an explicit concentration gain over the sharp uniform bound, provided
the total length is at least 2r. -/
theorem gain_of_covering_radius {V X : Type u} [Fintype V] [Fintype X] {G : SimpleGraph V}
    (tree : G.IsTree) (base : V) (w : Sym2 V → ℝ)
    (positive : ∀ e ∈ G.edgeSet, 0 < w e) (nt : G.edgeSet.Nonempty)
    {s r : ℝ} (hs : 0 < s) (sr : s < r) (scale : 2*r ≤ ∑ e ∈ G.edgeFinset, w e)
    (c : Tree.ambientSpace tree w positive base) (cover : ∀ x, dist c x ≤ s)
    (site : X → Tree.ambientSpace tree w positive base)
    (weight : X → ℝ) (nonneg : ∀ x, 0 ≤ weight x) :
    let L := ∑ e ∈ G.edgeFinset, w e
    demandMass weight*(r^2+(r-s)*(L-r-s)) ≤ L*primitive (metricConcentration site weight) r := by
  let L := ∑ e ∈ G.edgeFinset, w e
  let Q := primitive (metricConcentration site weight)
  letI : Nonempty (Tree.ambientSpace tree w positive base) := ⟨c⟩
  have ls : 0 ≤ L := by linarith
  have child := sharp_weighted_tree tree base w positive nt hs (by linarith) site weight nonneg
  have band := single_interval_average
    (fun _ _ => (metricConcentration_mono site weight nonneg).intervalIntegrable) sr.le
    (fun t ht => cover_mass_one site weight nonneg t c fun x _ => (cover (site x)).trans ht)
  change demandMass weight*(r^2+(r-s)*(L-r-s)) ≤ L*Q r
  calc
    _ = demandMass weight*s^2 + L*(demandMass weight*(r-s)) := by ring
    _ ≤ L*Q s + L*(Q r-Q s) := add_le_add child (mul_le_mul_of_nonneg_left band ls)
    _ = _ := by ring

end GraphBurning.SharpConcentration

#print axioms GraphBurning.SharpConcentration.gain_of_covering_radius
