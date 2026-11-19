import BurningSpineAccounting
import BurningRemainderForest
import BurningSparseCapacity

namespace GraphBurningProbe.SparseSpineLayout

open SimpleGraph Finset
open scoped BigOperators

variable {V : Type*} {G : SimpleGraph V} {cut : Finset (Sym2 V)} {M h : ℕ}

private theorem full_capacity (n : ℕ) : labelCapacity (range n) = n*n := by
  induction n with
  | zero => simp [labelCapacity]
  | succ n ih =>
    unfold labelCapacity at ih ⊢
    rw [sum_range_succ, ih]
    ring

theorem exists_kept_of_count_pos [Finite V] (L : SparseSpineLayout G cut M h)
    (pos : 0 < L.count) : ∃ C : CutComponent G cut, (L.kept C).Nonempty := by
  by_contra! h
  simp [SparseSpineLayout.count, h] at pos

/-- The cover of the actual induced remainder leaves a budget of
    unused labels with the surplus required by the attached-branch estimates. -/
theorem remainder_cover_and_surplus [Fintype V] (L : SparseSpineLayout G cut M h)
    (tree : G.IsTree) (large : 1024 ≤ M)
    (order : Fintype.card V = M*M) (spines : 0 < L.count)
    (length : 999998*(M*M) < 1000000*L.totalLength) :
    letI : Fintype L.remainderVertices := Fintype.ofFinite _
    ∃ (labels : Finset ℕ) (center : labels → V),
      Remainder.Valid M labels ∧
      (∀ x ∈ L.remainderVertices, ∃ r : labels, G.dist (center r) x ≤ r.val) ∧
      10000*(L.totalLength+L.count+L.attachedEdges.ncard+1)+7000*leafCount L.remainderGraph ≤
        10000*(labelCapacity (range M \ labels)+L.count)+M := by
  classical
  letI : Fintype L.remainderVertices := Fintype.ofFinite _
  letI : Fintype G.edgeSet := Fintype.ofFinite _
  have Mpos : 0 < M := by omega
  have cardE : G.edgeSet.ncard+1 = Fintype.card V := by
    change Nat.card G.edgeSet + 1 = Fintype.card V
    simpa only [Nat.card_eq_fintype_card, edgeFinset_card] using tree.card_edgeFinset
  have split := L.edge_count_spines_attachments_remainder tree Mpos
  have actualOrder : M*M = 1+L.totalLength+L.attachedEdges.ncard+L.remainderGraph.edgeSet.ncard := by omega
  have few : 1000000*L.remainderGraph.edgeSet.ncard ≤ 2*(M*M) := by omega
  have fewReal : (L.remainderGraph.edgeSet.ncard : ℝ) ≤ (1/500000 : ℝ)*(M : ℝ)^2 := by
    have r : (1000000 : ℝ)*L.remainderGraph.edgeSet.ncard ≤ 2*((M : ℝ)*M) := by exact_mod_cast few
    nlinarith
  have forest : L.remainderGraph.IsAcyclic := tree.isAcyclic.induce _
  obtain ⟨R,loc,valid,coverage,capacity⟩ := Remainder.sparse_remainder_forest
    L.remainderGraph forest M large (1/500000) (by norm_num) fewReal
    (L.remainder_component_edges_ge tree Mpos (L.exists_kept_of_count_pos spines))
  have sub : R ⊆ range M := by
    intro r hr
    have bounds := valid r hr
    exact mem_range.mpr (by omega)
  have capacityTotal : labelCapacity (range M \ R)+Remainder.capacity R = M*M := by
    change labelCapacity (range M \ R)+labelCapacity R = _
    unfold labelCapacity
    have sep : Disjoint (range M \ R) R := disjoint_left.mpr
      (fun _ h1 h2 => (mem_sdiff.mp h1).2 h2)
    rw [← sum_union sep, sdiff_union_of_subset sub]
    exact full_capacity M
  have budget : 10000*Remainder.capacity R + 7000*leafCount L.remainderGraph ≤
      10000*L.remainderGraph.edgeSet.ncard+M := by
    have r : (10000 : ℝ)*Remainder.capacity R + 7000*(leafCount L.remainderGraph : ℝ) ≤
        10000*(L.remainderGraph.edgeSet.ncard : ℝ)+(M : ℝ) := by
      linarith [Nat.cast_nonneg (α := ℝ) (leafCount L.remainderGraph)]
    exact_mod_cast r
  refine ⟨R,fun r => (loc r).val,valid,?_ ,?_⟩
  · intro x hx
    obtain ⟨r,d,reach⟩ := coverage ⟨x,hx⟩
    obtain ⟨p,hp⟩ := reach.exists_walk_length_eq_dist
    exact ⟨r,(G.dist_le (p.map (Embedding.induce L.remainderVertices).toHom)).trans
      ((Walk.length_map _ _).trans_le (hp.trans_le d))⟩
  · exact initial_spine_surplus actualOrder capacityTotal budget

#print axioms remainder_cover_and_surplus

end GraphBurningProbe.SparseSpineLayout
