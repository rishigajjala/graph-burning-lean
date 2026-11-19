import BurningUniformMarkedSkew
import BurningDenseSquarePartition

open SimpleGraph GraphBurning.TripodPartition GraphBurning.NormalizedTree
open GraphBurning.MetricRealization
open scoped Classical

namespace GraphBurning.DenseSquare

/-- Supply the uniform marked skew on the actual dense square-order
tripods, with the fixed block constants used by the partition. -/
theorem marked_skew_exists : ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ ∃ P₀ : ℕ, MarkedSkew.{0} d P₀ := by
  obtain ⟨d,dp,d1,P₀,skew⟩ := uniform_marked_vertex_skew
    (H := (blockSize:ℝ)) (A := 5*blockSize) (δ := armRate) (by norm_num [blockSize]) (by norm_num [armRate])
  refine ⟨d,dp,d1,P₀,?_⟩
  intro V _ G tree root P k Pwide Ppos lo hi arms ⟨T⟩
  let Q : NormalizedTree := ⟨V,G,tree,root,P,Ppos⟩
  have p : 0 < (P:ℝ) := by exact_mod_cast Ppos
  have qlo : (blockSize:ℝ) ≤ Q.length := (le_div_iff₀ p).2 (by exact_mod_cast lo)
  have qhi : Q.length ≤ 5*(blockSize:ℝ) :=
    (div_le_iff₀ p).2 (by
      have hi' : G.edgeFinset.card ≤ (5*blockSize)*P := by simpa only [Nat.mul_assoc] using hi
      exact_mod_cast hi')
  have marked : MarkedLimit.Marked (Space Q.segments) armRate :=
    ⟨_,_,_,(MarkedLimit.scaled_tripod tree root P k T).mono ((le_div_iff₀ p).2 arms)⟩
  exact skew Q Pwide qlo qhi marked

end GraphBurning.DenseSquare

#print axioms GraphBurning.DenseSquare.marked_skew_exists
