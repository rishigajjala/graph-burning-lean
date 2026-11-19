import BurningWeightedSharp
import BurningSkewIntegerCover

open SimpleGraph Finset MeasureTheory Set
open GraphBurning.BudgetDiscretization GraphBurning.MetricRealization GraphBurning.FiniteTreeDemand
open GraphBurning.ConcentrationReplacement GraphBurning.SharpConcentration
open GraphBurning.OptimalSplit GraphBurning.StarOverlap GraphBurning.StarStability
open scoped Classical

namespace GraphBurning

/-- A uniform bound for every finite-demand profile, including a tree
shorter than twice the cutoff. The denominator is the larger of
the tree length and twice the cutoff. -/
theorem profile_floor {V X : Type u} [Fintype V] [Fintype X] {G : SimpleGraph V}
    (tree : G.IsTree) (base : V) (weight : Sym2 V → ℝ)
    (positive : ∀ e ∈ G.edgeSet, 0 < weight e) {r : ℝ} (rpos : 0 < r)
    (point : X → Tree.ambientSpace tree weight positive base) (demand : X → ℝ)
    (nonneg : ∀ x, 0 ≤ demand x) (unit : demandMass demand = 1) :
    let L := ∑ e ∈ G.edgeFinset, weight e
    r^2/(max L (2*r)) ≤ J (metricConcentration point demand) 0 r := by
  let W := weightedSegments tree base weight (fun e he => (positive e he).le)
  letI : Nonempty (Space W) := ⟨vertex W base⟩
  let L := ∑ e ∈ G.edgeFinset, weight e
  let m := metricConcentration point demand
  let C : WeightedChild (Space W) :=
    { V := V, G := G, tree := tree, root := base, weight := weight, positive := positive
      toParent := id, iso := isometry_id }
  have Ln : 0 ≤ L := sum_nonneg fun e he => (positive e (G.mem_edgeFinset.mp he)).le
  change r^2/max L (2*r) ≤ primitive m r
  by_cases enough : 2*r ≤ L
  · have Lpos : 0 < L := by linarith
    have nt := C.has_edge Lpos
    have q := sharp_weighted_tree tree base weight positive nt rpos enough point demand nonneg
    rw [unit,one_mul] at q
    rw [max_eq_left enough]
    exact (div_le_iff₀ Lpos).2 (by simpa only [mul_comm] using q)
  · have cap : L ≤ 2*r := le_of_not_ge enough
    have fit : Fits point (L/2) (univ : Finset X) := by
      intro x _ y _
      have z : dist (point x) (point y) ≤ L := C.dist_le_length _ _
      linarith
    obtain ⟨c,cc⟩ := (fits_iff_exists_ball (space_geometry W) point (by positivity) univ).mp fit
    have interval : 1*(r-L/2) ≤ primitive m r - primitive m (L/2) := by
      apply single_interval_average (fun _ _ =>
        (metricConcentration_mono point demand nonneg).intervalIntegrable) (by linarith)
      intro t ht
      rw [← unit]
      exact cover_mass_one point demand nonneg t c fun x _ => (cc x (mem_univ x)).trans ht
    have init : L/4 ≤ primitive m (L/2) := by
      rcases eq_or_lt_of_le Ln with zero | lp
      · simp [← zero,primitive]
      have nt := C.has_edge lp
      have q := sharp_weighted_tree tree base weight positive nt (show 0 < L/2 by positivity)
        (show 2*(L/2) ≤ L by linarith) point demand nonneg
      rw [unit,one_mul] at q
      apply le_of_mul_le_mul_left _ lp
      nlinarith only [q]
    rw [max_eq_right cap]
    calc
      r^2/(2*r) = r/2 := by field_simp
      _ ≤ _ := by linarith

/-- Move the demand to a core. If each distance can decrease by at
most twice the stated error, shifting the radius compensates for it. -/
theorem profile_after_shift {X Y Z : Type*} [Fintype X] [PseudoMetricSpace Y]
    [Nonempty Y] [PseudoMetricSpace Z] [Nonempty Z] (tree : TreeGeometry Y)
    (point : X → Y) (moved : X → Z) (w : X → ℝ) (wn : ∀ x, 0 ≤ w x)
    {err r : ℝ} (en : 0 ≤ err) (er : err ≤ r)
    (distortion : ∀ x y, dist (point x) (point y) ≤ dist (moved x) (moved y)+2*err) :
    J (metricConcentration moved w) 0 (r-err) ≤ J (metricConcentration point w) 0 r := by
  let f := metricConcentration point w
  let g := metricConcentration moved w
  have mono : Monotone f := metricConcentration_mono point w wn
  have mono' : Monotone (fun t => f (t+err)) :=
    fun _ _ h => mono (add_le_add h le_rfl)
  have transfer : J g 0 (r-err) ≤ ∫ t in (0:ℝ)..(r-err), f (t+err) := by
    apply intervalIntegral.integral_mono_on (sub_nonneg.mpr er)
      (metricConcentration_mono moved w wn).intervalIntegrable mono'.intervalIntegrable
    intro t ht
    apply concentration_le_of_pairwise tree moved point w wn (add_nonneg ht.1 en)
    intro x y h
    linarith only [h,distortion x y]
  rw [intervalIntegral.integral_comp_add_right,zero_add,sub_add_cancel] at transfer
  have nonneg : 0 ≤ J f 0 err := by
    apply intervalIntegral.integral_nonneg en
    intro t _
    obtain ⟨c,hc⟩ := metricConcentration_attained point w t
    change 0 ≤ metricConcentration point w t
    rw [← hc]
    exact sum_nonneg fun x _ => wn x
  have eq : J f 0 err + J f err r = J f 0 r :=
    intervalIntegral.integral_add_adjacent_intervals mono.intervalIntegrable mono.intervalIntegrable
  linarith only [transfer,eq,nonneg]

end GraphBurning

#print axioms GraphBurning.profile_floor
#print axioms GraphBurning.profile_after_shift
