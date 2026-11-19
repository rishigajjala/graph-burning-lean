import BurningTwoBalls

namespace GraphBurning.Tripod

open SimpleGraph
variable {V : Type*} {G : SimpleGraph V} {L : ℕ}

/-- All edges on the three arms. -/
def edgeSet (T : Tripod G L) : Set (Sym2 V) :=
  T.first.edgeSet ∪ T.second.edgeSet ∪ T.third.edgeSet

/-- The tripod edges incident with a given vertex. -/
def incidentEdges (T : Tripod G L) (x : V) : Set (Sym2 V) :=
  {e | e ∈ T.edgeSet ∧ x ∈ e}

private def neighbors (T : Tripod G L) (x : V) : Set V :=
  T.first.toSubgraph.neighborSet x ∪ T.second.toSubgraph.neighborSet x ∪
    T.third.toSubgraph.neighborSet x

private theorem start_degree [Finite V] {u v : V} (p : G.Walk u v) (hp : p.IsPath) :
    (p.toSubgraph.neighborSet u).ncard ≤ 1 := by
  have sub : p.toSubgraph.neighborSet u ⊆ {p.snd} := fun _ h => (hp.snd_of_toSubgraph_adj h).symm
  simpa using Set.ncard_le_ncard sub

private theorem off_degree {u v x : V} (p : G.Walk u v) (h : x ∉ p.support) :
    p.toSubgraph.neighborSet x = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro y hy
  exact h (p.mem_verts_toSubgraph.mp (p.toSubgraph.edge_vert hy))

private theorem path_degree [Finite V] {u v : V} (p : G.Walk u v) (hp : p.IsPath) (x : V) :
    (p.toSubgraph.neighborSet x).ncard ≤ 2 := by
  by_cases hs : x ∈ p.support
  · obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hs
    by_cases hzero : i = 0
    · subst i
      simpa using (start_degree p hp).trans (by decide : 1 ≤ 2)
    by_cases hlast : i = p.length
    · subst i
      simpa using (start_degree p.reverse hp.reverse).trans (by decide : 1 ≤ 2)
    exact (hp.ncard_neighborSet_toSubgraph_internal_eq_two hzero (lt_of_le_of_ne hi hlast)).le
  · simp [off_degree p hs]

private theorem neighbors_center [Finite V] (T : Tripod G L) :
    (T.neighbors T.center).ncard ≤ 3 := by
  let A := T.first.toSubgraph.neighborSet T.center
  let B := T.second.toSubgraph.neighborSet T.center
  let C := T.third.toSubgraph.neighborSet T.center
  change (A ∪ B ∪ C).ncard ≤ 3
  have hA : A.ncard ≤ 1 := start_degree _ T.first_path
  have hB : B.ncard ≤ 1 := start_degree _ T.second_path
  have hC : C.ncard ≤ 1 := start_degree _ T.third_path
  have := Set.ncard_union_le A B
  have := Set.ncard_union_le (A ∪ B) C
  omega

private theorem neighbors_away [Finite V] (T : Tripod G L) (x : V) (hx : x ≠ T.center) :
    (T.neighbors x).ncard ≤ 2 := by
  by_cases h₁ : x ∈ T.first.support
  · have h₂ : x ∉ T.second.support := fun h => hx (T.first_second x h₁ h)
    have h₃ : x ∉ T.third.support := fun h => hx (T.first_third x h₁ h)
    simpa [neighbors, off_degree _ h₂, off_degree _ h₃] using path_degree _ T.first_path x
  by_cases h₂ : x ∈ T.second.support
  · have h₃ : x ∉ T.third.support := fun h => hx (T.second_third x h₂ h)
    simpa [neighbors, off_degree _ h₁, off_degree _ h₃] using path_degree _ T.second_path x
  simpa [neighbors, off_degree _ h₁, off_degree _ h₂] using path_degree _ T.third_path x

private theorem incidentEdges_eq_image (T : Tripod G L) (x : V) :
    T.incidentEdges x = (fun y => s(x,y)) '' T.neighbors x := by
  ext e
  constructor
  · rintro ⟨he,hx⟩
    obtain ⟨y,rfl⟩ := Sym2.mem_iff_exists.mp hx
    refine ⟨y,?_,rfl⟩
    change (_ ∨ _) ∨ _ at he ⊢
    simpa only [Subgraph.mem_neighborSet, Walk.adj_toSubgraph_iff_mem_edges,
      Walk.edgeSet, Set.mem_setOf_eq] using he
  · rintro ⟨y,hy,rfl⟩
    refine ⟨?_,Sym2.mem_mk_left x y⟩
    change (_ ∨ _) ∨ _ at hy ⊢
    simpa only [Subgraph.mem_neighborSet, Walk.adj_toSubgraph_iff_mem_edges,
      Walk.edgeSet, Set.mem_setOf_eq] using hy

/-- At most three tripod edges are incident with any vertex. -/
theorem incidentEdges_ncard_le_three [Finite V] (T : Tripod G L) (x : V) :
    (T.incidentEdges x).ncard ≤ 3 := by
  rw [incidentEdges_eq_image]
  apply (Set.ncard_image_le (s := T.neighbors x) (f := fun y => s(x,y)) (Set.toFinite _)).trans
  by_cases hx : x = T.center
  · exact hx ▸ neighbors_center T
  · exact (neighbors_away T x hx).trans (by decide)

/-- Away from the center, at most two tripod edges are incident with a vertex. -/
theorem incidentEdges_ncard_le_two [Finite V] (T : Tripod G L) (x : V) (hx : x ≠ T.center) :
    (T.incidentEdges x).ncard ≤ 2 := by
  rw [incidentEdges_eq_image]
  exact (Set.ncard_image_le (s := T.neighbors x) (f := fun y => s(x,y)) (Set.toFinite _)).trans (neighbors_away T x hx)

private theorem arm_edges_disjoint {u v w : V} (p : G.Walk u v) (q : G.Walk u w)
    (common : ∀ x ∈ p.support, x ∈ q.support → x = u) : Disjoint p.edgeSet q.edgeSet := by
  apply Set.disjoint_left.mpr
  intro e
  induction e using Sym2.inductionOn with
  | hf x y =>
    intro he hf
    have hx := common x (p.fst_mem_support_of_mem_edges he) (q.fst_mem_support_of_mem_edges hf)
    have hy := common y (p.snd_mem_support_of_mem_edges he) (q.snd_mem_support_of_mem_edges hf)
    exact (G.mem_edgeSet.mp (p.edges_subset_edgeSet he)).ne (hx.trans hy.symm)

private theorem path_edgeSet_ncard {u v : V} (p : G.Walk u v) (hp : p.IsPath) :
    p.edgeSet.ncard = p.length := by
  classical
  rw [← p.coe_edges_toFinset, Set.ncard_coe_finset,
    List.toFinset_card_of_nodup hp.isTrail.edges_nodup, Walk.length_edges]

/-- The three equal arms contribute exactly three times their common length in edges. -/
theorem edgeSet_ncard [Finite V] (T : Tripod G L) : T.edgeSet.ncard = 3*L := by
  have h₁₂ := arm_edges_disjoint T.first T.second T.first_second
  have h₁₃ := arm_edges_disjoint T.first T.third T.first_third
  have h₂₃ := arm_edges_disjoint T.second T.third T.second_third
  have h₃ : Disjoint (T.first.edgeSet ∪ T.second.edgeSet) T.third.edgeSet := disjoint_sup_left.mpr ⟨h₁₃,h₂₃⟩
  rw [edgeSet, Set.ncard_union_eq h₃, Set.ncard_union_eq h₁₂,
    path_edgeSet_ncard _ T.first_path, path_edgeSet_ncard _ T.second_path,
    path_edgeSet_ncard _ T.third_path, T.first_length, T.second_length, T.third_length]
  omega

end GraphBurning.Tripod
