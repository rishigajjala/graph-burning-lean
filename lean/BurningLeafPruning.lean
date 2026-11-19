import BurningChainSkeleton
import BurningTwoBalls
import Mathlib.Tactic

namespace GraphBurningProbe

open SimpleGraph Finset
open scoped Classical
variable {V : Type*} {G : SimpleGraph V}

/-- The vertices left after deleting all leaves in one operation. -/
def nonLeafVertices (G : SimpleGraph V) : Set V := {x | (G.neighborSet x).ncard ≠ 1}
abbrev prunedTree (G : SimpleGraph V) := G.induce (nonLeafVertices G)

private theorem vertex_degree [Fintype V] (x : V) : (G.neighborSet x).ncard = G.degree x := by
  change Nat.card (G.neighborSet x) = G.degree x
  rw [Nat.card_eq_fintype_card,SimpleGraph.card_neighborSet_eq_degree]

private theorem path_interior_nonleaf [Finite V] {x y : V} (p : G.Walk x y) (hp : p.IsPath)
    {i : ℕ} (first : i ≠ 0) (last : i < p.length) :
    p.getVert i ∈ nonLeafVertices G := by
  have two := hp.ncard_neighborSet_toSubgraph_internal_eq_two first last
  have sub : p.toSubgraph.neighborSet (p.getVert i) ⊆ G.neighborSet (p.getVert i) :=
    fun _ h => p.toSubgraph.adj_sub h
  have bound := Set.ncard_le_ncard sub
  change (G.neighborSet (p.getVert i)).ncard ≠ 1
  omega

private theorem exists_nonleaf [Fintype V] (ht : G.IsTree) (big : 2 ≤ G.edgeSet.ncard) :
    (nonLeafVertices G).Nonempty := by
  classical
  letI := Fintype.ofFinite G.edgeSet
  by_contra no
  have all_one (x : V) : G.degree x = 1 := by
    by_contra h
    exact no ⟨x,by simpa only [nonLeafVertices,Set.mem_setOf_eq,vertex_degree] using h⟩
  have hand := G.sum_degrees_eq_twice_card_edges
  have order := ht.card_edgeFinset
  have edges : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
  simp only [all_one,sum_const,card_univ,nsmul_eq_mul,mul_one] at hand
  rw [← Nat.card_eq_fintype_card (α := V)] at hand order
  simp only [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card] at hand order edges
  change 2 ≤ Nat.card G.edgeSet at big
  norm_cast at hand
  omega

/-- Pruning every leaf of a tree with at least two edges leaves a nonempty tree. -/
theorem prunedTree_isTree [Fintype V] (ht : G.IsTree) (big : 2 ≤ G.edgeSet.ncard) :
    (prunedTree G).IsTree := by
  obtain ⟨r,hr⟩ := exists_nonleaf ht big
  refine ⟨(connected_iff_exists_forall_reachable _).mpr ⟨⟨r,hr⟩,?_⟩, ht.isAcyclic.induce _⟩
  intro w
  obtain ⟨p,hp⟩ := ht.connected.exists_isPath r w.val
  refine ⟨p.induce _ ?_⟩
  intro z hz
  obtain ⟨i,rfl,hi⟩ := Walk.mem_support_iff_exists_getVert.mp hz
  by_cases start : i=0
  · rwa [start,p.getVert_zero]
  by_cases finish : i=p.length
  · rw [finish,p.getVert_length]
    exact w.property
  exact path_interior_nonleaf p hp start (lt_of_le_of_ne hi finish)

private theorem tree_edge_order (W : Type*) [Fintype W] (H : SimpleGraph W) (tree : H.IsTree) :
    H.edgeSet.ncard+1 = Nat.card W := by
  letI := Fintype.ofFinite H.edgeSet
  rw [← H.coe_edgeFinset,Set.ncard_coe_finset,Nat.card_eq_fintype_card]
  exact tree.card_edgeFinset

/-- Pruning a tree with at least two edges removes exactly one edge for each original leaf. -/
theorem prunedTree_edge_count [Fintype V] (ht : G.IsTree) (big : 2 ≤ G.edgeSet.ncard) :
    (prunedTree G).edgeSet.ncard + leafCount G = G.edgeSet.ncard := by
  classical
  letI := Fintype.ofFinite G.edgeSet
  letI := Fintype.ofFinite (prunedTree G).edgeSet
  letI := Fintype.ofFinite (nonLeafVertices G)
  have split := Set.ncard_add_ncard_compl (nonLeafVertices G)
  have leaves : (nonLeafVertices G)ᶜ.ncard = leafCount G := by
    change Nat.card ↥((nonLeafVertices G)ᶜ) = _
    simp [Nat.card_eq_fintype_card,Fintype.card_subtype,leafCount,nonLeafVertices,vertex_degree]
  rw [leaves] at split
  have h₁ := tree_edge_order V G ht
  have h₂ := tree_edge_order (nonLeafVertices G) (prunedTree G) (prunedTree_isTree ht big)
  change Nat.card ↥(nonLeafVertices G) + leafCount G = Nat.card V at split
  omega

/-- Every original vertex is retained or adjacent to a retained vertex. -/
theorem prunedTree_dominates [Fintype V] (ht : G.IsTree) (big : 2 ≤ G.edgeSet.ncard) (x : V) :
    ∃ y : nonLeafVertices G, x = y.val ∨ G.Adj x y.val := by
  by_cases inCore : x ∈ nonLeafVertices G
  · exact ⟨⟨x,inCore⟩,Or.inl rfl⟩
  obtain ⟨r,hr⟩ := exists_nonleaf ht big
  obtain ⟨p,hp⟩ := ht.connected.exists_isPath x r
  have ne : x ≠ r := fun h => inCore (h ▸ hr)
  have pos : 0 < p.length := Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne ne)
  have retained : p.getVert 1 ∈ nonLeafVertices G := by
    by_cases one : p.length = 1
    · simpa only [← one,p.getVert_length] using hr
    · exact path_interior_nonleaf p hp (by decide) (by omega)
  refine ⟨⟨p.getVert 1,retained⟩, Or.inr ?_⟩
  simpa using p.adj_getVert_succ pos

/-- A cover of the pruned tree extends to the original tree by adding one to every radius. -/
theorem cover_of_prunedTree [Fintype V] (ht : G.IsTree) (big : 2 ≤ G.edgeSet.ncard)
    {I : Type*} (center : I → nonLeafVertices G) (rad : I → ℕ)
    (cover : ∀ y : nonLeafVertices G, ∃ i, (prunedTree G).dist (center i) y ≤ rad i) :
    ∀ x : V, ∃ i, G.dist (center i).val x ≤ rad i+1 := by
  intro x
  obtain ⟨y,hy⟩ := prunedTree_dominates ht big x
  obtain ⟨i,hi⟩ := cover y
  have hreach := (prunedTree_isTree ht big).connected (center i) y
  obtain ⟨p,dist⟩ := hreach.exists_walk_length_eq_dist
  let inclusion : prunedTree G →g G := {toFun := Subtype.val, map_rel' := fun h => h}
  have shorter := SimpleGraph.dist_le (p.map inclusion)
  rw [Walk.length_map,dist] at shorter
  change G.dist (center i).val y.val ≤ _ at shorter
  refine ⟨i,?_⟩
  rcases hy with eq | near
  · rw [eq]; omega
  · have tri := SimpleGraph.dist_le ((p.map inclusion).concat near.symm)
    rw [Walk.length_concat,Walk.length_map,dist] at tri
    exact tri.trans (Nat.add_le_add_right hi 1)

end GraphBurningProbe
