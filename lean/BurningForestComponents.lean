import BurningChainLayout

namespace GraphBurningProbe

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- Removing a finite set of edges from a connected graph leaves at most one more
connected component than the number of deleted edges. -/
theorem card_components_deleteEdges_le [Finite V] (hc : G.Connected) (F : Finset (Sym2 V)) :
    Nat.card (G.deleteEdges (F : Set (Sym2 V))).ConnectedComponent ≤ F.card + 1 := by
  classical
  let H := G.deleteEdges (F : Set (Sym2 V))
  let project := H.connectedComponentMk
  let edges := Sym2.map project '' (F : Set (Sym2 V))
  let Q := SimpleGraph.fromEdgeSet edges
  have connected : Q.Connected := by
    apply connected_of_surjective_edge_or_eq hc project
    · intro C
      exact ConnectedComponent.ind (fun x => ⟨x,rfl⟩) C
    · intro x y hxy
      by_cases same : project x = project y
      · exact Or.inl same
      · have removed : s(x,y) ∈ F := by
          by_contra keep
          exact same (ConnectedComponent.connectedComponentMk_eq_of_adj (G := H)
            (deleteEdges_adj.mpr ⟨hxy,keep⟩))
        exact Or.inr ((fromEdgeSet_adj edges).mpr ⟨⟨s(x,y),removed,rfl⟩,same⟩)
  have edgeBound : Q.edgeSet.ncard ≤ F.card := by
    have sub : Q.edgeSet ⊆ edges := by
      rw [SimpleGraph.edgeSet_fromEdgeSet]
      exact Set.sdiff_subset
    calc
      _ ≤ edges.ncard := Set.ncard_le_ncard sub
      _ ≤ (F : Set (Sym2 V)).ncard := Set.ncard_image_le (Set.toFinite _)
      _ = F.card := Set.ncard_coe_finset _
  exact connected.card_vert_le_card_edgeSet_add_one.trans (Nat.add_le_add_right edgeBound 1)

end GraphBurningProbe
