import BurningDenseUniformSkew

open SimpleGraph Filter GraphBurningProbe
open scoped Topology Classical

namespace GraphBurning.DenseSquare

/-- A square-order tree together with the dense tripod packing and a
failure of the exact radius bound. -/
structure Counterexample where
  M : ℕ
  G : SimpleGraph (Fin (M*M))
  tree : G.IsTree
  leaf_bound : M < 4*leafCount G
  k : ℕ
  mark : Fin k → Tripod G (M/1000000000000000+1)
  many : M/1000000000 < k
  disjoint : Pairwise (fun i j => Disjoint (mark i).edgeSet (mark j).edgeSet)
  bad : ¬ BurnsWithin G M

/-- An unbounded family of dense counterexamples produces one sequence
of actual partitions at a fixed reserve, with the exact deficit bound
on every row. -/
theorem partitions_of_unbounded (bad : ∀ N : ℕ, ∃ C : Counterexample, N ≤ C.M) :
    ∃ (s : ℕ) (X : ℕ → Counterexample),
      Tendsto (fun i => (X i).M) atTop atTop ∧
      Nonempty (∀ i, DeficitPartition (X i).M s (X i).mark) := by
  obtain ⟨d,dp,d1,P₀,test⟩ := marked_skew_exists
  obtain ⟨B,K,N,_,_,part⟩ := partition_of_counterexample dp d1 test
  choose X large using fun i : ℕ => bad (max N i)
  refine ⟨DenseMatch.reserve B K,X,?_,?_⟩
  · apply tendsto_atTop.2
    intro n
    exact eventually_atTop.2 ⟨n,fun i hi => hi.trans ((le_max_right N i).trans (large i))⟩
  · refine ⟨fun i => ?_⟩
    let C := X i
    exact Classical.choice (part C.M ((le_max_left N i).trans (large i))
      _ C.G C.tree (by simp) C.k C.mark C.many C.disjoint C.bad)

end GraphBurning.DenseSquare

#print axioms GraphBurning.DenseSquare.partitions_of_unbounded
