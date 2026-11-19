import BurningEdgeSplit

namespace GraphBurning.OptimalSplit.Tree.EdgeSplit
open SimpleGraph Finset GraphBurningProbe MetricRealization TerminalSubgraphs
open scoped Classical
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {a b : V}

private theorem rays_from_point (ht : G.IsTree) (w : Sym2 V → ℝ) (pos : ∀ e ∈ G.edgeSet, 0 < w e) (base : V)
    (q z : Space (weightedSegments ht base w (fun e he => (pos e he).le))) :
    ∃ x : V, dist q (vertex _ x)=dist q z+dist z (vertex _ x) := by
  let H := weightedSegments ht base w (fun e he => (pos e he).le)
  obtain ⟨u,v,bt⟩ := vertices_span ht base w (fun e he => (pos e he).le) z
  have h := segment_distance (space_geometry H) _ _ _ q bt
  rcases max_cases (dist (vertex H u) q-dist (vertex H u) z) (dist (vertex H v) q-dist (vertex H v) z) with l|r
  · rw [l.1] at h
    refine ⟨u,?_⟩
    rw [_root_.dist_comm q (vertex H u),_root_.dist_comm q z,_root_.dist_comm z (vertex H u)]
    linarith
  · rw [r.1] at h
    refine ⟨v,?_⟩
    rw [_root_.dist_comm q (vertex H v),_root_.dist_comm q z,_root_.dist_comm z (vertex H v)]
    linarith

/-- Cutting a weighted edge a positive distance from each end yields two
weighted trees whose isometric images cover the whole original realization. -/
theorem pair_embeddings (ht : G.IsTree) (ab : G.Adj a b) (w : Sym2 V → ℝ) (pos : ∀ e ∈ G.edgeSet, 0<w e)
    (k : ℝ) (hk : 0<k) (lt : k<w s(a,b)) (base : V) :
    ∃ (f : Space (child ht ab w pos k hk) → Space (weightedSegments ht base w (fun e he => (pos e he).le)))
      (g : Space (child ht ab.symm w pos (w s(a,b)-k) (sub_pos.mpr lt)) → Space (weightedSegments ht base w (fun e he => (pos e he).le))),
      Isometry f ∧ Isometry g ∧ ∀ z, z ∈ Set.range f ∨ z ∈ Set.range g := by
  let H := weightedSegments ht base w (fun e he => (pos e he).le)
  have ablen : dist (vertex H b) (vertex H a) = w s(a,b) := by
    rw [_root_.dist_comm,weighted_vertex_dist,adjacent_weighted ht w ab]
  obtain ⟨q,qb,qa⟩ := (space_geometry H).split (vertex H b) (vertex H a) k hk.le (by rw [ablen]; exact lt.le)
  rw [ablen] at qa
  obtain ⟨f,fi,fp,fix⟩ := embed ht ab w pos k hk base q qb qa
  have other : w s(b,a) - (w s(a,b)-k) = k := by rw [(show s(b,a)=s(a,b) from Sym2.eq_swap)]; ring
  obtain ⟨g,gi,gp,gix⟩ := embed ht ab.symm w pos (w s(a,b)-k) (sub_pos.mpr lt) base q
    ((_root_.dist_comm (vertex H a) q).trans qa) ((_root_.dist_comm q (vertex H b)).trans (qb.trans other.symm))
  refine ⟨f,g,fi,gi,?_⟩
  intro z
  obtain ⟨x,bt⟩ := rays_from_point ht w pos base q z
  have levels := adjacent_levels ht ab x
  rw [G.dist_comm (u:=x) (v:=a),G.dist_comm (u:=x) (v:=b)] at levels
  rcases levels with la|lb
  · have inB : x ∈ side G b a := Or.inr ⟨a,mem_singleton_self _,by omega⟩
    have ne : x≠b := by rintro rfl; simp at la
    apply Or.inr
    apply segment_in_range (space_geometry _) (space_geometry _) gi
      (a:=vertex _ (endpoint G b a)) (b:=vertex _ (⟨x,inB⟩ : side G b a))
    rw [gp,gix _ ne]
    exact bt
  · have inA : x ∈ side G a b := Or.inr ⟨b,mem_singleton_self _,by omega⟩
    have ne : x≠a := by rintro rfl; simp at lb
    apply Or.inl
    apply segment_in_range (space_geometry _) (space_geometry _) fi
      (a:=vertex _ (endpoint G a b)) (b:=vertex _ (⟨x,inA⟩ : side G a b))
    rw [fp,fix _ ne]
    exact bt

/-- At a balanced interior cut, explicit complementary lengths for the two copies
of the original edge give each child exactly half the total length. -/
theorem balanced_lengths (ht : G.IsTree) (ab : G.Adj a b) (w : Sym2 V → ℝ)
    (k : ℝ) (balance : branchWeight G w a b-w s(a,b)+k=(∑ e ∈ G.edgeFinset,w e)/2) :
    (∑ e ∈ (G.induce (side G a b)).edgeFinset, weight ab w k e)=(∑ e ∈ G.edgeFinset,w e)/2 ∧
    (∑ e ∈ (G.induce (side G b a)).edgeFinset, weight ab.symm w (w s(a,b)-k) e)=(∑ e ∈ G.edgeFinset,w e)/2 := by
  constructor
  · exact (length ht ab w k).trans balance
  · rw [length ht ab.symm w,(show s(b,a)=s(a,b) from Sym2.eq_swap)]
    linarith [opposite_weight ht w ab]

end GraphBurning.OptimalSplit.Tree.EdgeSplit
