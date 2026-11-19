import BurningWeightedBandTests
import BurningConcentrationGain

open Finset SimpleGraph
open GraphBurning.MetricRealization GraphBurning.OptimalSplit GraphBurning.SharpConcentration
open GraphBurning.BudgetDiscretization GraphBurning.StarStability
open scoped Classical

namespace GraphBurning.BandTests

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

/-- If one ball covers the realization with radius strictly below the
cutoff, the concentration surplus is uniform over all finite demands. -/
theorem improved_of_covering_radius (tree : G.IsTree) (base : V) (w : Sym2 V → ℝ)
    (pos : ∀ e ∈ G.edgeSet, 0 < w e) (nt : G.edgeSet.Nonempty)
    {s r : ℝ} (sn : 0 ≤ s) (sr : s < r) (scale : 2*r ≤ ∑ e ∈ G.edgeFinset, w e)
    (c : Tree.ambientSpace tree w pos base) (cover : ∀ x, dist c x ≤ s) :
    Improved (Tree.ambientSpace tree w pos base) r (∑ e ∈ G.edgeFinset, w e) := by
  let Y := Tree.ambientSpace tree w pos base
  letI : Nonempty Y := ⟨c⟩
  let L := ∑ e ∈ G.edgeFinset, w e
  let t := (s+r)/2
  have st : s ≤ t := by dsimp [t]; linarith only [sr]
  have tp : 0 < t := by dsimp [t]; linarith only [sn,sr]
  have tr : t < r := by dsimp [t]; linarith only [sr]
  have Lp : 0 < L := by dsimp [L]; linarith only [scale,tp,tr]
  let gap := (r-t)*(L-r-t)
  have gp : 0 < gap := mul_pos (sub_pos.mpr tr) (by dsimp [L]; linarith only [scale,tr])
  have den : 0 < r^2+gap := add_pos_of_nonneg_of_pos (sq_nonneg _) gp
  let b := L*r^2/(r^2+gap)
  have bn : 0 ≤ b := div_nonneg (mul_nonneg Lp.le (sq_nonneg _)) den.le
  have bl : b < L := (div_lt_iff₀ den).2 (by nlinarith only [mul_pos Lp gp])
  refine ⟨b,bn,bl,?_⟩
  apply ordinary_iff.mpr
  intro X _ point weight wn
  have h := gain_of_covering_radius tree base w pos nt tp tr scale c
    (fun x => (cover x).trans st) point weight wn
  let f := metricConcentration point weight
  change demandMass weight*(r^2+gap) ≤ L*J f 0 r at h
  have z := mul_le_mul_of_nonneg_right ((le_div_iff₀ den).2 h) (sq_nonneg r)
  change demandMass weight*r^2 ≤ b*J f 0 r
  apply z.trans_eq
  dsimp [b]
  ring

end GraphBurning.BandTests

#print axioms GraphBurning.BandTests.improved_of_covering_radius
