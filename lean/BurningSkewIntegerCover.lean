import BurningTwoBandBudget
import BurningFiniteTreeDemand
import BurningMetricRealization

open SimpleGraph Set MeasureTheory
open GraphBurning.MetricRealization GraphBurning.BudgetDiscretization GraphBurning.FiniteTreeDemand
open GraphBurning.TreeFourPoint GraphBurning.StarStability
open GraphBurningProbe.FiniteCoverExchange
open scoped Classical

namespace GraphBurning

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- Realize a unit-edge tree in units of the full local radius P. -/
noncomputable abbrev scaledSegments (tree : G.IsTree) (root : V) (P : ℕ) : RootedSegments V :=
  weightedSegments tree root (fun _ => 1/(P : ℝ)) (fun _ _ => by positivity)

theorem scaled_vertex_dist (tree : G.IsTree) (root : V) (P : ℕ) (a b : V) :
    dist (vertex (scaledSegments tree root P) a) (vertex (scaledSegments tree root P) b) =
      (G.dist a b : ℝ)/(P : ℝ) := by
  obtain ⟨p,hp,len⟩ := tree.connected.exists_path_of_dist a b
  rw [weighted_vertex_dist,weightedPathDist_eq_sum tree _ p hp]
  simp [List.toFinset_card_of_nodup hp.isTrail.edges_nodup,p.length_edges,len,div_eq_mul_inv]

/-- Scaling all distances and radii by the same factor leaves the finite
concentration profile unchanged. -/
theorem scaled_concentration (tree : G.IsTree) (root : V) {P : ℕ} (pp : 0 < P)
    (w : V → ℝ) (wn : ∀ x, 0 ≤ w x) {r : ℝ} (rn : 0 ≤ r) :
    metricConcentration (vertex (unitSegments tree root)) w ((P : ℝ)*r) =
    metricConcentration (vertex (scaledSegments tree root P)) w r := by
  let U := unitSegments tree root
  let W := scaledSegments tree root P
  letI : Nonempty (Space U) := ⟨vertex U root⟩
  letI : Nonempty (Space W) := ⟨vertex W root⟩
  have hP : 0 < (P : ℝ) := Nat.cast_pos.mpr pp
  apply le_antisymm
  · apply concentration_le_of_pairwise (space_geometry W) (vertex U) (vertex W) w wn rn
    intro a b hab
    rw [unit_vertex_dist] at hab
    rw [scaled_vertex_dist]
    apply (div_le_iff₀ hP).2
    linarith only [hab]
  · apply concentration_le_of_pairwise (space_geometry U) (vertex W) (vertex U) w wn (by positivity)
    intro a b hab
    rw [scaled_vertex_dist] at hab
    rw [unit_vertex_dist]
    have h := (div_le_iff₀ hP).1 hab
    linarith only [h]

/-- A uniform gain and a skew gain can be combined with equal weights
at the level of the concentration test. -/
theorem mixed_test {a u d F G : ℝ}
    (ordinary : 1 ≤ (a-u)*F) (tail : 1 ≤ a*(F-d*G)) :
    1 ≤ (a-u/2)*F - (a*d/2)*G := by
  nlinarith only [ordinary,tail]

/-- The skew concentration test on a normalized tree produces an integer
cover law with exactly the matching tail allowance at every threshold. -/
theorem skew_integer_cover (tree : G.IsTree) (root : V) (P : ℕ) (pp : 0 < P)
    {b g : ℝ} (gn : 0 ≤ g) (gb : g ≤ b)
    (test : ∀ w ∈ stdSimplex ℝ V,
      let m := metricConcentration (vertex (scaledSegments tree root P)) w
      1 ≤ b*J m 0 1-g*skew m) :
    ∃ ν : Weights (Σ _ : Fin (P+1), V), IsLaw ν ∧
      (∀ S, 0 < ν S → ∀ x, ∃ v ∈ S, G.dist v.2 x ≤ v.1.val) ∧
      expectation ν (fun S => (S.card : ℝ)) ≤ b ∧
      ∀ j : ℕ, j ≤ P →
        let t := (j : ℝ)/P
        expectation ν (fun S => ((S.filter (fun v => j < v.1.val)).card : ℝ)) ≤
          b*(1-t)-g*min t (1-t) := by
  let U := unitSegments tree root
  let W := scaledSegments tree root P
  letI : Nonempty V := ⟨root⟩
  letI : Nonempty (Space W) := ⟨vertex W root⟩
  let μ := TwoBandBudget.measure b g
  have hP : 0 < (P : ℝ) := Nat.cast_pos.mpr pp
  let radius (z : ℝ) := (P : ℝ)*min z 1
  have cap (z : ℝ) : radius z ≤ P := by
    have h := mul_le_mul_of_nonneg_left (min_le_right z (1:ℝ)) hP.le
    simpa [radius] using h
  have meas : Measurable radius := measurable_const.mul (measurable_id.min measurable_const)
  have probabilityTest : ∀ w ∈ stdSimplex ℝ V,
      1 ≤ ∫ z, metricConcentration (vertex U) w (radius z) ∂μ := by
    intro w hw
    let m := metricConcentration (vertex W) w
    have equal : (fun z => metricConcentration (vertex U) w (radius z)) =ᵐ[μ] m := by
      filter_upwards [TwoBandBudget.radius_ae b g] with z hz
      change metricConcentration (vertex U) w (P * min z 1) = m z
      rw [min_eq_left hz.2]
      exact scaled_concentration tree root pp w hw.1 hz.1
    rw [integral_congr_ae equal, TwoBandBudget.integrate (metricConcentration_mono (vertex W) w hw.1) gn gb]
    exact test w hw
  obtain ⟨ν,law,cover,count,tail⟩ :=
    tree_cover_of_unit_probability_test tree root id μ P radius cap meas probabilityTest
  refine ⟨ν,law,cover,count.trans_eq (TwoBandBudget.total_mass gn gb),?_⟩
  intro j hj
  let t := (j : ℝ)/P
  have tn : 0 ≤ t := div_nonneg (Nat.cast_nonneg j) hP.le
  have ht : t ≤ 1 := (div_le_iff₀ hP).2 (by simpa using (Nat.cast_le.mpr hj : (j : ℝ) ≤ P))
  have predEq : {z | (j : ℝ) < radius z} = {z | t < min z 1} := by
    ext z
    change (j : ℝ) < P*min z 1 ↔ (j : ℝ)/P < min z 1
    rw [div_lt_iff₀ hP,mul_comm]
  exact (tail j).trans_eq (by rw [predEq]; exact TwoBandBudget.tail_mass gn gb tn ht)

end GraphBurning

#print axioms GraphBurning.scaled_vertex_dist
#print axioms GraphBurning.scaled_concentration
#print axioms GraphBurning.skew_integer_cover
