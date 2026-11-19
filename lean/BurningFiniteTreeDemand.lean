import BurningStarOverlap

open scoped BigOperators
open GraphBurning.BudgetDiscretization
open GraphBurning.StarOverlap

namespace GraphBurning.FiniteTreeDemand

variable {X Y Z : Type*} [Fintype X] [PseudoMetricSpace Y] [Nonempty Y]

/-- The finite pairwise test for containment in one tree ball. -/
def Fits (point : X → Y) (r : ℝ) (S : Finset X) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, dist (point x) (point y) ≤ 2*r

omit [Fintype X] [Nonempty Y] in
theorem fits_of_ball (point : X → Y) {r : ℝ} {S : Finset X} (c : Y)
    (h : ∀ x ∈ S, dist c (point x) ≤ r) : Fits point r S := by
  intro x hx y hy
  rw [two_mul]
  exact (dist_triangle _ c _).trans (add_le_add ((dist_comm _ _).trans_le (h x hx)) (h y hy))

omit [Fintype X] in
theorem fits_iff_exists_ball (tree : TreeGeometry Y) (point : X → Y) {r : ℝ}
    (hr : 0 ≤ r) (S : Finset X) :
    Fits point r S ↔ ∃ c : Y, ∀ x ∈ S, dist c (point x) ≤ r := by
  constructor
  · intro fit
    by_cases hS : S.Nonempty
    · let base : Y := Classical.choice inferInstance
      obtain ⟨x, hx, far⟩ := Finset.exists_max_image S (fun x => dist base (point x)) hS
      obtain ⟨c, _, gate⟩ := ball_gate tree base (point x) hr
      refine ⟨c, fun y hy => gate (point y) r (sub_le_sub_right (far y hy) _) ?_⟩
      rw [← two_mul]
      exact fit x hx y hy
    · exact ⟨Classical.choice inferInstance, fun x hx => (hS ⟨x,hx⟩).elim⟩
  · rintro ⟨c, hc⟩
    exact fits_of_ball point c hc

omit [Nonempty Y] in
private theorem ball_mass_upper (point : X → Y) (w : X → ℝ)
    (nonneg : ∀ x, 0 ≤ w x) (r : ℝ) (c : Y) :
    metricBallMass point w r c ≤ metricConcentration point w r := by
  apply le_csSup _ (Set.mem_range_self c)
  use ∑ x, w x
  rintro _ ⟨z,rfl⟩
  classical
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) fun x _ _ => nonneg x

/-- Concentration is the largest weight of a subset passing the pairwise test. -/
theorem concentration_is_max (tree : TreeGeometry Y) (point : X → Y) (w : X → ℝ)
    (nonneg : ∀ x, 0 ≤ w x) {r : ℝ} (hr : 0 ≤ r) :
    IsGreatest {a : ℝ | ∃ S : Finset X, Fits point r S ∧ a = ∑ x ∈ S, w x}
      (metricConcentration point w r) := by
  classical
  constructor
  · obtain ⟨c,hc⟩ := metricConcentration_attained point w r
    refine ⟨Finset.univ.filter fun x => dist c (point x) ≤ r, ?_, hc.symm⟩
    exact fits_of_ball point c fun x hx => (Finset.mem_filter.mp hx).2
  · rintro _ ⟨S,fit,rfl⟩
    obtain ⟨c,hc⟩ := (fits_iff_exists_ball tree point hr S).mp fit
    refine le_trans ?_ (ball_mass_upper point w nonneg r c)
    unfold metricBallMass
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ x,hc x hx⟩) fun x _ _ => nonneg x

/-- The concentration is constant whenever the same pairwise thresholds have been crossed. -/
theorem concentration_eq_of_same_pairs (tree : TreeGeometry Y) (point : X → Y)
    (w : X → ℝ) (nonneg : ∀ x, 0 ≤ w x) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (pair : ∀ x y, dist (point x) (point y) ≤ 2*r ↔ dist (point x) (point y) ≤ 2*s) :
    metricConcentration point w r = metricConcentration point w s := by
  have eq : ∀ S, Fits point r S ↔ Fits point s S := fun S =>
    ⟨fun h x hx y hy => (pair x y).mp (h x hx y hy),
     fun h x hx y hy => (pair x y).mpr (h x hx y hy)⟩
  have A := concentration_is_max tree point w nonneg hr
  have B := concentration_is_max tree point w nonneg hs
  simp only [eq] at A
  exact A.unique B

/-- A perturbation of pairwise distances by at most twice the radius increment
transfers every concentration lower bound between the two finite demands. -/
theorem concentration_le_of_pairwise [PseudoMetricSpace Z] [Nonempty Z]
    (tree : TreeGeometry Z) (point : X → Y) (site : X → Z) (w : X → ℝ)
    (nonneg : ∀ x, 0 ≤ w x) {r s : ℝ} (hs : 0 ≤ s)
    (perturb : ∀ x y, dist (point x) (point y) ≤ 2*r →
      dist (site x) (site y) ≤ 2*s) :
    metricConcentration point w r ≤ metricConcentration site w s := by
  classical
  obtain ⟨c,hc⟩ := metricConcentration_attained point w r
  let S := Finset.univ.filter fun x => dist c (point x) ≤ r
  have fit : Fits point r S := fits_of_ball point c fun x hx => (Finset.mem_filter.mp hx).2
  apply (concentration_is_max tree site w nonneg hs).2
  refine ⟨S, fun x hx y hy => perturb x y (fit x hx y hy), ?_⟩
  exact hc.symm

end GraphBurning.FiniteTreeDemand

#print axioms GraphBurning.FiniteTreeDemand.fits_iff_exists_ball
#print axioms GraphBurning.FiniteTreeDemand.concentration_is_max
#print axioms GraphBurning.FiniteTreeDemand.concentration_eq_of_same_pairs
#print axioms GraphBurning.FiniteTreeDemand.concentration_le_of_pairwise
