import BurningMarkedSavings
import BurningCoefficientTest

open SimpleGraph Finset GraphBurning.TripodPartition GraphBurningProbe
open GraphBurning.MetricRealization GraphBurning.BudgetDiscretization
open GraphBurning.StarStability GraphBurning.LinearStarBudget
open scoped Classical

namespace GraphBurning.DenseMatch

/-- In an actual marked partition of a counterexample the sum of the
deficits of the least uniform coefficients is bounded. The uniform
tests are supplied by sharp concentration, including at the infimum. -/
theorem total_coefficient_deficit_bounded {V I : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} (tree : G.IsTree) {L : ℕ} {allow : I → Set (Sym2 V)}
    {h P B K k : ℕ} {ps : List (Piece G I L allow)}
    (part : Partition (h*P) G.edgeFinset.card k G.edgeFinset ps)
    (Ppos : 0 < P) (hmin : 2 ≤ h) (Bpos : 0 < B) (Kmin : 2 ≤ K)
    {c δ d₀ η : ℝ} (many : c*(P:ℝ) ≤ k) (arms : δ*(P:ℝ) ≤ L) (δn : 0 ≤ δ)
    (large_h : 2 ≤ c*(h:ℝ)) (d₀n : 0 ≤ d₀)
    (ηpos : 0 < η) (ηcap : η ≤ 1)
    (ηle : η ≤ (h:ℝ)*d₀*((c-2/(h:ℝ))*δ/(2*(h:ℝ))))
    (AB : 5*(h:ℝ) < B) (correction : 2*(5*(h:ℝ))/(B-5*(h:ℝ)) ≤ η/4)
    (cutoff : 2*((12*(B : ℝ)^2+2*(B : ℝ)^3)/(η/4)^4)/((K : ℝ)-1) < 1/32)
    (edge_budget : G.edgeFinset.card ≤ 2*P*P)
    (edge_order : G.edgeFinset.card ≤ (P+reserve B K)^2)
    (room : ((reserve B K:ℕ):ℝ)^2 ≤ (P:ℝ))
    (d : Fin ps.length → ℝ) (dn : ∀ i, 0 ≤ d i) (d1 : ∀ i, d i ≤ 1)
    (marked : ∀ i, 0 < (ps.get i).marks → d₀ ≤ d i)
    (skews : ∀ i, ∀ w ∈ stdSimplex ℝ (ps.get i).V,
      let Q := ps.get i
      let m := metricConcentration (vertex (scaledSegments Q.tree Q.root P)) w
      1 ≤ ((Q.size:ℝ)/P)*(J m 0 1 - d i*skew m))
    (bad : ¬ BurnsWithin G (P+reserve B K)) :
    (∑ i : Fin ps.length,
      let Q := ps.get i
      (Q.size:ℝ)/P - coefficient (vertex (scaledSegments Q.tree Q.root P))) ≤
      4*(reserve B K:ℝ)+2 := by
  let Vtx (i : Fin ps.length) := vertex (scaledSegments (ps.get i).tree (ps.get i).root P)
  let a (i : Fin ps.length) := ((ps.get i).size:ℝ)/P
  let u (i : Fin ps.length) := a i - coefficient (Vtx i)
  have facts (i : Fin ps.length) := coefficient_of_normalized_tree (ps.get i).tree (ps.get i).root Ppos
    ((Nat.mul_le_mul_right P hmin).trans (part.bounds _ (List.get_mem ps i)).1)
  apply marked_partition_savings_bounded tree part Ppos (by omega) Bpos Kmin many arms δn large_h d₀n
    ηpos ηcap ηle AB correction cutoff edge_budget edge_order room u d
  · intro i
    exact sub_nonneg.mpr (facts i).2.1
  · intro i
    exact sub_le_self _ (facts i).1
  · exact dn
  · exact d1
  · exact marked
  · intro i w hw
    have eq : a i-u i = coefficient (Vtx i) := by dsimp [u]; ring
    change 1 ≤ (a i-u i)*J (metricConcentration (Vtx i) w) 0 1
    rw [eq]
    exact (facts i).2.2 w hw
  · exact skews
  · exact bad

end GraphBurning.DenseMatch

#print axioms GraphBurning.DenseMatch.total_coefficient_deficit_bounded
