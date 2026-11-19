import BurningZeroEdgeQuotient
import BurningBoundedTopologyCompactness

open SimpleGraph GraphBurning.MetricRealization GraphBurning.TerminalSubgraphs GraphBurning.TreeFourPoint
open scoped Classical

namespace GraphBurning.WeightedModelEquivalence

/-- A surjective distance-preserving map of the generating vertices
induces an isometry of the whole realized trees, even when vertices at
distance zero are identified by that map. -/
theorem of_vertices {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [Fintype G.edgeSet] [Fintype H.edgeSet] (T : G.IsTree) (U : H.IsTree) (r : V) (s : W)
    (w : Sym2 V → ℝ) (v : Sym2 W → ℝ) (wn : ∀ e∈G.edgeSet,0 ≤ w e) (vn : ∀ e∈H.edgeSet,0 ≤ v e)
    (p : V → W) (onto : Function.Surjective p)
    (metric : ∀ a b,weightedPathDist H v (p a) (p b)=weightedPathDist G w a b) :
    let A := weightedSegments T r w wn
    let B := weightedSegments U s v vn
    ∃ f : Space A ≃ᵢ Space B, ∀ a,f (vertex A a)=vertex B (p a) := by
  intro A B
  let a := vertex A
  let b := vertex B ∘ p
  have same (x y : V) : dist (b x) (b y)=dist (a x) (a y) := by
    dsimp only [b,a,Function.comp_apply,A,B]; rw [weighted_vertex_dist,weighted_vertex_dist,metric]
  have span : ∀ z,∃ i j,dist (a i) (a j)=dist (a i) z+dist z (a j) := vertices_span T r w wn
  obtain ⟨f,hf,fix⟩ := extend_landmarks (space_geometry A) (space_geometry B) a b same span
  have spanB (z : Space B) : ∃ i j,dist (b i) (b j)=dist (b i) z+dist z (b j) := by
    obtain ⟨x,y,h⟩ := vertices_span U s v vn z
    obtain ⟨i,rfl⟩ := onto x
    obtain ⟨j,rfl⟩ := onto y
    exact ⟨i,j,h⟩
  have surj := SuppressedTree.surjective_of_spans (space_geometry A) (space_geometry B) a b f hf fix spanB
  exact ⟨⟨Equiv.ofBijective f ⟨hf.injective,surj⟩,hf⟩,fix⟩

theorem distance_relabel {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [Fintype G.edgeSet] [Fintype H.edgeSet] (T : G.IsTree) (f : G ≃g H) (v : Sym2 W → ℝ) (x y : V) :
    weightedPathDist H v (f x) (f y)=weightedPathDist G (fun e => v (Sym2.map f e)) x y := by
  obtain ⟨q,simple⟩ := T.connected.exists_isPath x y
  change weightedPathDist H v (f.toEmbedding.toHom x) (f.toEmbedding.toHom y)=_
  rw [weightedPathDist_eq_sum (f.isTree_iff.mp T) v (q.map f.toEmbedding.toHom) (simple.map f.injective),
    weightedPathDist_eq_sum T _ q simple,Walk.edges_map]
  have im : (q.edges.map (Sym2.map f)).toFinset = q.edges.toFinset.image (Sym2.map f) := by
    ext; simp
  change (∑ e ∈ (q.edges.map (Sym2.map f)).toFinset,v e)=_
  rw [im,Finset.sum_image]
  exact fun _ _ _ _ eq => Sym2.map.injective f.injective eq

/-- Isomorphic choices of labels preserve the continuous realization. -/
theorem relabel {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [Fintype G.edgeSet] [Fintype H.edgeSet] (T : G.IsTree) (U : H.IsTree) (f : G ≃g H)
    (r : V) (s : W) (v : Sym2 W → ℝ) (vn : ∀ e∈H.edgeSet,0 ≤ v e)
    (wn : ∀ e∈G.edgeSet,0 ≤ v (Sym2.map f e)) :
    let A := weightedSegments T r (fun e => v (Sym2.map f e)) wn
    let B := weightedSegments U s v vn
    ∃ h : Space A ≃ᵢ Space B, ∀ x,h (vertex A x)=vertex B (f x) :=
  of_vertices T U r s _ _ wn vn f f.surjective (distance_relabel T f v)

/-- Contracting every zero edge realizes exactly the same metric tree
on a graph with strictly positive lengths on all remaining edges. -/
theorem contract {V : Type*} {G : SimpleGraph V} [Fintype G.edgeSet] (T : G.IsTree) (base : V)
    (w : Sym2 V → ℝ) (wn : ∀ e∈G.edgeSet,0 ≤ w e) [Fintype (ZeroEdgeQuotient.graph G w).edgeSet] :
    let p := ZeroEdgeQuotient.project G w
    let A := weightedSegments T base w wn
    let B := weightedSegments (ZeroEdgeQuotient.tree w T) (p base) (ZeroEdgeQuotient.weight G w)
      (fun e he => (ZeroEdgeQuotient.weight_positive w wn e he).le)
    ∃ f : Space A ≃ᵢ Space B, ∀ x, f (vertex A x)=vertex B (p x) :=
  of_vertices T (ZeroEdgeQuotient.tree w T) base _ w _ wn _ _
    (ZeroEdgeQuotient.project_surjective w) (ZeroEdgeQuotient.distance w T)

#print axioms relabel
#print axioms contract
end GraphBurning.WeightedModelEquivalence
