import BurningTreeCut

namespace GraphBurningProbe

open SimpleGraph

/-- Let the initial edge of p point away from root. Every path from
    a vertex no deeper than p's initial vertex to p's final vertex
    must cross that edge. -/
theorem first_edge_of_path_is_crossed {V : Type*} {T : SimpleGraph V} (tree : T.IsTree)
    {root a z t : V} (p : T.Walk a z) (path : p.IsPath) (end_ne : a ≠ z)
    (q : T.Walk t z) (shallower : T.dist root t ≤ T.dist root a)
    (first_not_shallower : ∀ w, s(a,w) ∈ p.edges → T.dist root a ≤ T.dist root w) :
    ∃ e, e ∈ p.edges ∧ e ∈ q.edges ∧ a ∈ e := by
  classical
  cases p with
  | nil => exact (end_ne rfl).elim
  | @cons a b z adj tail =>
    have first : s(a,b) ∈ (Walk.cons adj tail).edges := by simp
    have not_shallower := first_not_shallower b first
    have deeper : T.dist root a < T.dist root b := by
      rcases tree.dist_eq_dist_add_one_of_adj root adj with h | h <;> omega
    have root_side : (cutForest T a b).Reachable a root := by
      rcases cut_reachable_endpoint tree adj root with ha | hb
      · exact ha
      · have same : cutForest T b a = cutForest T a b := by unfold cutForest; rw [Sym2.eq_swap (a := b) (b := a)]
        have opposite : (cutForest T b a).Reachable b root := by rwa [same]
        have h := cut_dist_across tree adj.symm opposite
          (cut_endpoints_disconnected tree adj.symm)
        simp at h
        omega
    have first_missing : s(a,b) ∉ tail.edges := by
      simpa using (show (s(a,b) :: tail.edges).Nodup from path.isTrail.edges_nodup).notMem
    have tail_side : (cutForest T a b).Reachable b z :=
      ⟨tail.toDeleteEdges {s(a,b)} (by grind)⟩
    have z_side : ¬ (cutForest T a b).Reachable a z :=
      fun az => cut_endpoints_disconnected tree adj (az.trans tail_side.symm)
    have t_side : (cutForest T a b).Reachable a t := by
      by_contra other
      have h := cut_dist_across tree adj root_side other
      omega
    obtain ⟨_l,_s,h⟩ := cut_walk_factor tree adj q t_side z_side
    refine ⟨s(a,b),first,?_,by simp⟩
    rw [h, Walk.edges_append]
    simp

/-- Connected edge sets that meet satisfy the local guard condition
    used by the ranked packing argument. The guards are the edges
    incident with the minimum-depth vertex of the first edge set. -/
theorem incident_guards_hit_overlapping_edge_sets {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    (tree : T.IsTree) (root a b : V) (E F : Finset (Sym2 V))
    (subsetT : (↑E : Set (Sym2 V)) ⊆ T.edgeSet)
    (minDepth : ∀ e ∈ E, ∀ v ∈ e, T.dist root a ≤ T.dist root v)
    (shallower : T.dist root b ≤ T.dist root a)
    (connE : ∀ e ∈ E, ∀ v ∈ e, ∃ p : T.Walk a v, p.IsPath ∧ ∀ f ∈ p.edges, f ∈ E)
    (connF : ∀ e ∈ F, ∀ v ∈ e, ∃ q : T.Walk b v, ∀ f ∈ q.edges, f ∈ F)
    (overlap : ¬ Disjoint E F) :
    ¬ Disjoint (E.filter fun e => a ∈ e) F := by
  classical
  obtain ⟨e,he,hf⟩ := Finset.not_disjoint_iff.mp overlap
  have nonDiag : e ∈ T.edgeSet := subsetT he
  induction e using Sym2.ind
  rename_i u v
  have adj : T.Adj u v := nonDiag
  have exists_far : ∃ z, z ∈ s(u,v) ∧ a ≠ z := by
    by_cases h : a = u
    · exact ⟨v, by simp, h ▸ adj.ne⟩
    · exact ⟨u, by simp, h⟩
  obtain ⟨z,hz,ne⟩ := exists_far
  obtain ⟨p,path,pE⟩ := connE _ he z hz
  obtain ⟨q,qF⟩ := connF _ hf z hz
  obtain ⟨f,hp,hq,incident⟩ := first_edge_of_path_is_crossed tree p path ne q shallower
    (fun w hw => minDepth _ (pE _ hw) _ (by simp))
  exact Finset.not_disjoint_iff.mpr ⟨f,Finset.mem_filter.mpr ⟨pE _ hp,incident⟩,qF _ hq⟩

#print axioms incident_guards_hit_overlapping_edge_sets

end GraphBurningProbe
