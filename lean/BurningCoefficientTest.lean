import BurningLinearStarBudget
import BurningProfileTransport

open Finset SimpleGraph
open GraphBurning.BudgetDiscretization GraphBurning.MetricRealization
open GraphBurning.SharpConcentration GraphBurning.StarStability
open GraphBurning.LinearStarBudget
open scoped Classical

namespace GraphBurning.LinearStarBudget

/-- The infimum defining the uniform coefficient still passes every
probability test, as soon as the admissible set is nonempty. -/
theorem coefficient_valid {X Y : Type*} [Fintype X] [PseudoMetricSpace Y]
    (site : X → Y) {a : ℝ} (an : 0 ≤ a)
    (valid : ∀ w : X → ℝ, (∀ x, 0 ≤ w x) → (∑ x, w x)=1 →
      1 ≤ a*J (metricConcentration site w) 0 1) :
    0 ≤ coefficient site ∧ ∀ w : X → ℝ, (∀ x, 0 ≤ w x) → (∑ x, w x)=1 →
      1 ≤ coefficient site * J (metricConcentration site w) 0 1 := by
  let packet := {b : ℝ | 0 ≤ b ∧ ∀ w : X → ℝ, (∀ x, 0 ≤ w x) → (∑ x, w x)=1 →
    1 ≤ b*J (metricConcentration site w) 0 1}
  have inhabited : packet.Nonempty := ⟨a,an,valid⟩
  have nonnegative : 0 ≤ coefficient site := le_csInf inhabited fun _ h => h.1
  refine ⟨nonnegative,?_⟩
  intro w wn w1
  let f := J (metricConcentration site w) 0 1
  have af : 1 ≤ a*f := valid w wn w1
  have fp : 0 < f := by
    by_contra! no
    have product := mul_nonpos_of_nonneg_of_nonpos an no
    linarith
  have lb : 1/f ≤ coefficient site := le_csInf inhabited (fun b h =>
    (div_le_iff₀ fp).2 (h.2 w wn w1))
  exact (div_le_iff₀ fp).1 lb

/-- A proposed coefficient strictly below the infimum fails on an
actual finite probability demand. -/
theorem witness_below_coefficient {X Y : Type*} [Fintype X] [PseudoMetricSpace Y]
    (site : X → Y) {b : ℝ} (bn : 0 ≤ b) (below : b < coefficient site) :
    ∃ w : X → ℝ, (∀ x, 0 ≤ w x) ∧ (∑ x, w x)=1 ∧
      b*J (metricConcentration site w) 0 1 < 1 := by
  by_contra! none
  exact below.not_ge (coefficient_le site bn none)

/-- Every normalized unit-edge piece of length at least two has its
ordinary probability bound at the actual infimum. -/
theorem coefficient_of_normalized_tree {V : Type*} [Fintype V] {G : SimpleGraph V}
    (tree : G.IsTree) (root : V) {P : ℕ} (Ppos : 0 < P) (length : 2*P ≤ G.edgeFinset.card) :
    let point := vertex (scaledSegments tree root P)
    let a := (G.edgeFinset.card:ℝ)/P
    0 ≤ coefficient point ∧ coefficient point ≤ a ∧
      ∀ w ∈ stdSimplex ℝ V, 1 ≤ coefficient point*J (metricConcentration point w) 0 1 := by
  let point := vertex (scaledSegments tree root P)
  let a := (G.edgeFinset.card:ℝ)/P
  have Pp : 0 < (P:ℝ) := Nat.cast_pos.mpr Ppos
  have large : 2 ≤ a := by
    apply (le_div_iff₀ Pp).2
    exact_mod_cast length
  have ap : 0 < a := by linarith
  have valid (w : V → ℝ) (wn : ∀ x, 0 ≤ w x) (unit : (∑ x,w x)=1) :
      1 ≤ a*J (metricConcentration point w) 0 1 := by
    have test := profile_floor tree root (fun _ => (1:ℝ)/P) (fun _ _ => by positivity)
      zero_lt_one point w wn unit
    have length_eq : (∑ e ∈ G.edgeFinset, (1:ℝ)/P) = a := by simp [a,div_eq_mul_inv]
    dsimp only at test
    rw [length_eq,max_eq_left (by linarith : 2*(1:ℝ) ≤ a),one_pow] at test
    simpa only [mul_comm] using (div_le_iff₀ ap).1 test
  have spec := coefficient_valid point ap.le valid
  exact ⟨spec.1,coefficient_le point ap.le valid,fun w hw => spec.2 w hw.1 hw.2⟩

end GraphBurning.LinearStarBudget

#print axioms GraphBurning.LinearStarBudget.coefficient_valid
#print axioms GraphBurning.LinearStarBudget.witness_below_coefficient
#print axioms GraphBurning.LinearStarBudget.coefficient_of_normalized_tree
