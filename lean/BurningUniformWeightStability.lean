import BurningEdgeWeightTransport

open SimpleGraph Finset Set MeasureTheory
open GraphBurning.BudgetDiscretization GraphBurning.MetricRealization GraphBurning.StarOverlap
open GraphBurning.SharpConcentration GraphBurning.StarStability
open scoped Classical

namespace GraphBurning

/-- Transporting a finite demand across a distance perturbation loses
at most the mass times the radius shift from its concentration integral. -/
theorem concentration_loses_at_most {X Y Z : Type*} [Fintype X] [PseudoMetricSpace Y] [Nonempty Y]
    [PseudoMetricSpace Z] [Nonempty Z] (tree : TreeGeometry Y) (point : X → Y) (moved : X → Z)
    (w : X → ℝ) (wn : ∀ x, 0 ≤ w x) {err : ℝ} (err₀ : 0 ≤ err) (err₁ : err ≤ 1)
    (compare : ∀ x y, dist (point x) (point y) ≤ dist (moved x) (moved y)+2*err) :
    J (metricConcentration moved w) 0 1 ≤ J (metricConcentration point w) 0 1+err*demandMass w := by
  let g := metricConcentration moved w
  let f := metricConcentration point w
  have mono : Monotone g := metricConcentration_mono moved w wn
  have s1 : 1-err ≤ 1 := by linarith
  have transfer : J g 0 (1-err) ≤ J f 0 1 :=
    profile_after_shift tree point moved w wn err₀ err₁ compare
  have sup (t : ℝ) : g t ≤ demandMass w := by
    obtain ⟨c,hc⟩ := metricConcentration_attained moved w t
    change metricConcentration moved w t ≤ _
    rw [← hc]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun x _ _ => wn x
  have rest : J g (1-err) 1 ≤ err*demandMass w := by
    have bound := intervalIntegral.integral_mono_on s1 mono.intervalIntegrable
      (intervalIntegrable_const (μ := volume) (c := demandMass w)) (fun t _ => sup t)
    rw [intervalIntegral.integral_const,smul_eq_mul] at bound
    simpa only [sub_sub_cancel] using bound
  have add : J g 0 (1-err) + J g (1-err) 1 = J g 0 1 :=
    intervalIntegral.integral_add_adjacent_intervals mono.intervalIntegrable mono.intervalIntegrable
  linarith only [transfer,rest,add]

/-- A uniform concentration lower bound for one weight vector transfers
to another on the same tree, with explicit loss. The comparison applies
to all finite sites, including sites in the interiors of edges. -/
theorem uniform_lower_of_weight_change {V X : Type*} [Fintype V] [Fintype X] {G : SimpleGraph V}
    (tree : G.IsTree) (root : V) (w w' : Sym2 V → ℝ)
    (wn : ∀ e ∈ G.edgeSet, 0 ≤ w e) (wn' : ∀ e ∈ G.edgeSet, 0 ≤ w' e) {κ : ℝ}
    (close : 5*(∑ e ∈ G.edgeFinset, |w e-w' e|)/2 ≤ 1)
    (test : ∀ (site : X → Space (weightedSegments tree root w' wn')) (m : X → ℝ),
      (∀ x, 0 ≤ m x) → demandMass m = 1 → κ ≤ J (metricConcentration site m) 0 1)
    (site : X → Space (weightedSegments tree root w wn)) (m : X → ℝ)
    (mn : ∀ x, 0 ≤ m x) (unit : demandMass m = 1) :
    κ - 5*(∑ e ∈ G.edgeFinset, |w e-w' e|)/2 ≤ J (metricConcentration site m) 0 1 := by
  let T := weightedSegments tree root w wn
  let U := weightedSegments tree root w' wn'
  let ε := 5*(∑ e ∈ G.edgeFinset, |w e-w' e|)/2
  have ε0 : 0 ≤ ε := by positivity
  letI : Nonempty (Space T) := ⟨vertex T root⟩
  letI : Nonempty (Space U) := ⟨vertex U root⟩
  choose coords place using fun x : X => EdgeWeightTransport.point_surjective T (site x)
  let moved (x : X) := EdgeWeightTransport.point U (coords x)
  have compare (x y : X) : dist (site x) (site y) ≤ dist (moved x) (moved y)+2*ε := by
    have h := (abs_le.mp (EdgeWeightTransport.dist_change tree root w w' wn wn' (coords x) (coords y))).2
    change dist (EdgeWeightTransport.point T (coords x)) (EdgeWeightTransport.point T (coords y)) -
      dist (moved x) (moved y) ≤ _ at h
    rw [place,place] at h
    dsimp [ε]
    linarith only [h]
  have loss := concentration_loses_at_most (space_geometry T) site moved m mn ε0 close compare
  rw [unit,mul_one] at loss
  have lower := test moved m mn unit
  change κ - ε ≤ J (metricConcentration site m) 0 1
  linarith only [loss,lower]

end GraphBurning

#print axioms GraphBurning.concentration_loses_at_most
#print axioms GraphBurning.uniform_lower_of_weight_change
