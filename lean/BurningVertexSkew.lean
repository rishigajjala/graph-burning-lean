import BurningNearSharpCompactness
import BurningSeparatedMetricTips

open SimpleGraph MeasureTheory
open GraphBurning.MetricRealization GraphBurning.BudgetDiscretization
open GraphBurning.StarStability GraphBurning.LinearStarBudget GraphBurning.GraphStarStability
open scoped Classical

namespace GraphBurning.NormalizedTree

/-- The scale-one skew inequality needed by the marked partition. -/
def VertexSkew (Q : NormalizedTree) (d : ℝ) : Prop :=
  ∀ w ∈ stdSimplex ℝ Q.V,
    let m := metricConcentration (vertex Q.segments) w
    1 ≤ Q.length*(J m 0 1-d*skew m)

/-- Once a skew holds, it holds for every smaller parameter. -/
theorem VertexSkew.mono {Q : NormalizedTree} {d e : ℝ} (h : Q.VertexSkew d)
    (ed : e ≤ d) : Q.VertexSkew e := by
  intro w hw
  let m := metricConcentration (vertex Q.segments) w
  letI : Nonempty (Space Q.segments) := ⟨vertex Q.segments Q.root⟩
  have mm := metricConcentration_mono (vertex Q.segments) w hw.1
  have sk : 0 ≤ skew m := by
    simpa only [sub_self,zero_mul] using
      oscillation_le_skew mm (b := 1/2) (ε := 1/2) (by norm_num) (le_refl _) (le_refl _)
  have h' := h w hw
  exact h'.trans (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (mul_le_mul_of_nonneg_right ed sk) _) (by positivity))

/-- A relative deficit in the uniform coefficient implies the stated
skew on vertex demands. -/
theorem vertex_skew_of_deficit (Q : NormalizedTree) {d : ℝ} (long : 2 ≤ Q.length)
    (dn : 0 ≤ d) (gain : Q.length*d ≤ Q.deficit) : Q.VertexSkew d := by
  intro w hw
  let f := metricConcentration (vertex Q.segments) w
  letI : Nonempty (Space Q.segments) := ⟨vertex Q.segments Q.root⟩
  have mono := metricConcentration_mono (vertex Q.segments) w hw.1
  have nonneg (t : ℝ) : 0 ≤ f t := by
    obtain ⟨c,hc⟩ := metricConcentration_attained (vertex Q.segments) w t
    change 0 ≤ metricConcentration (vertex Q.segments) w t
    rw [← hc]
    exact Finset.sum_nonneg fun x _ => hw.1 x
  have first : 0 ≤ J f 0 (1/2) := intervalIntegral.integral_nonneg (by norm_num) fun t _ => nonneg t
  have total : J f 0 (1/2)+J f (1/2) 1 = J f 0 1 :=
    intervalIntegral.integral_add_adjacent_intervals mono.intervalIntegrable mono.intervalIntegrable
  have bound : skew f ≤ J f 0 1 := by unfold skew; linarith only [total,first]
  have F0 : 0 ≤ J f 0 1 := intervalIntegral.integral_nonneg (by norm_num) fun t _ => nonneg t
  have valid := (coefficient_of_normalized_tree Q.tree Q.root Q.positive (Q.enough_edges long)).2.2 w hw
  have better := mul_le_mul_of_nonneg_right gain F0
  have sk := mul_le_mul_of_nonneg_left bound (mul_nonneg (by positivity : 0 ≤ Q.length) dn)
  change Q.length*d ≤ Q.length-coefficient (vertex Q.segments) at gain
  change Q.length*d*J f 0 1 ≤
    (Q.length-coefficient (vertex Q.segments))*J f 0 1 at better
  change 1 ≤ coefficient (vertex Q.segments)*J f 0 1 at valid
  change 1 ≤ Q.length*(J f 0 1-d*skew f)
  nlinarith only [valid,better,sk]

/-- A uniformly separated near-sharp packing on the entire realization
gives the required fixed skew for the original vertex demands. -/
theorem vertex_skew_of_near_packing (Q : NormalizedTree) {p : ℕ} (many : 3 ≤ p)
    (S : Scales (Fintype.card (Fin p):ℝ)) {e : ℝ} (en : 0 ≤ e)
    (tiny : 50*((p:ℝ)+1)^2*e ≤ S.error) (mesh : Q.mesh ≤ e)
    (long : 2 ≤ Q.length) (length : |Q.length-(p:ℝ)| ≤ e) (mark : Fin p → Space Q.segments)
    (apart : ∀ i j, i ≠ j → 2*(1-e) ≤ dist (mark i) (mark j)) :
    Q.VertexSkew (1/(1000*(p:ℝ))) := by
  intro w hw
  letI : Nonempty Q.V := ⟨Q.root⟩
  letI : Nonempty (Fin p) := Fin.pos_iff_nonempty.mp (by omega)
  letI : Nontrivial (Fin p) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have len : (∑ _ ∈ Q.G.edgeFinset, Q.mesh) = Q.length := by simp [div_eq_mul_inv]
  have test := SeparatedMetricTips.skew_of_metric_tips
    (show 3 ≤ Fintype.card (Fin p) by simpa only [Fintype.card_fin] using many)
    S
    Q.tree Q.root (fun _ => Q.mesh) (fun _ _ => by positivity)
    en (by simpa only [Fintype.card_fin] using tiny) (fun _ _ => mesh)
    (by simpa only [len,Fintype.card_fin] using length) mark apart id w hw.1 hw.2
  let f := metricConcentration (vertex Q.segments) w
  have h : (1/(1000*(p:ℝ)))*skew f ≤ J f 0 1-1/Q.length := by
    simpa only [Fintype.card_fin,len,id] using test
  have ap : 0 < Q.length := by linarith only [long]
  change 1 ≤ Q.length*(J f 0 1-(1/(1000*(p:ℝ)))*skew f)
  have lower : 1/Q.length ≤ J f 0 1-(1/(1000*(p:ℝ)))*skew f := by linarith only [h]
  simpa only [mul_comm] using (div_le_iff₀ ap).1 lower

end GraphBurning.NormalizedTree

#print axioms GraphBurning.NormalizedTree.vertex_skew_of_deficit
#print axioms GraphBurning.NormalizedTree.vertex_skew_of_near_packing
