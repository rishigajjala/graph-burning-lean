import BurningBalancedEdgePair
import BurningThreeLeafCopies

namespace GraphBurning.OptimalSplit
open SimpleGraph Finset GraphBurningProbe MetricRealization
open scoped Classical
universe u

/-- A finite positively weighted tree, together with an isometric embedding of its
entire realization into the parent space. -/
structure WeightedChild (Y : Type u) [MetricSpace Y] where
  V : Type u
  [vertices : Fintype V]
  G : SimpleGraph V
  tree : G.IsTree
  root : V
  weight : Sym2 V → ℝ
  positive : ∀ e ∈ G.edgeSet, 0 < weight e
  toParent : Space (weightedSegments tree root weight (fun e he => (positive e he).le)) → Y
  iso : Isometry toParent

attribute [instance] WeightedChild.vertices

namespace WeightedChild
variable {Y : Type u} [MetricSpace Y]
noncomputable def length (C : WeightedChild Y) := ∑ e ∈ C.G.edgeFinset, C.weight e
noncomputable def leaves (C : WeightedChild Y) := leafCount C.G
def carrier (C : WeightedChild Y) := Set.range C.toParent
theorem has_edge (C : WeightedChild Y) (positiveLength : 0 < C.length) : C.G.edgeSet.Nonempty := by
  by_contra! none
  have empty : C.G.edgeFinset = ∅ := by ext e; simp [none]
  simp [length,empty] at positiveLength

/-- The metric diameter of a weighted child is at most its total edge length. -/
theorem dist_le_length (C : WeightedChild Y) (x y : Space (weightedSegments C.tree C.root C.weight
    (fun e he => (C.positive e he).le))) : dist x y ≤ C.length := by
  let W := weightedSegments C.tree C.root C.weight (fun e he => (C.positive e he).le)
  have vv (a b : C.V) : dist (vertex W a) (vertex W b) ≤ C.length := by
    obtain ⟨p,hp⟩ := C.tree.connected.exists_isPath a b
    rw [weighted_vertex_dist,TreeFourPoint.weightedPathDist_eq_sum C.tree _ p hp]
    apply sum_le_sum_of_subset_of_nonneg
    · intro e he
      exact C.G.mem_edgeFinset.mpr (p.edges_subset_edgeSet (List.mem_toFinset.mp he))
    · intro e he _
      exact (C.positive e (C.G.mem_edgeFinset.mp he)).le
  have toPoint (a : C.V) (z : Space W) : dist (vertex W a) z ≤ C.length := by
    obtain ⟨b,c,bt⟩ := TerminalSubgraphs.vertices_span C.tree C.root C.weight (fun e he => (C.positive e he).le) z
    rw [_root_.dist_comm,TerminalSubgraphs.segment_distance (space_geometry W) _ _ _ _ bt]
    exact max_le (sub_le_self _ dist_nonneg |>.trans (vv b a)) (sub_le_self _ dist_nonneg |>.trans (vv c a))
  obtain ⟨a,b,bt⟩ := TerminalSubgraphs.vertices_span C.tree C.root C.weight (fun e he => (C.positive e he).le) x
  rw [TerminalSubgraphs.segment_distance (space_geometry W) _ _ _ _ bt]
  exact max_le ((sub_le_self _ dist_nonneg).trans (toPoint a y)) ((sub_le_self _ dist_nonneg).trans (toPoint b y))

theorem carrier_dist_le (C : WeightedChild Y) {x y : Y} (hx : x∈C.carrier) (hy : y∈C.carrier) :
    dist x y ≤ C.length := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact (C.iso.dist_eq a b).le.trans (C.dist_le_length a b)

end WeightedChild

namespace Tree
variable {V : Type u} [Fintype V] {G : SimpleGraph V}
variable (ht : G.IsTree) (w : Sym2 V → ℝ) (pos : ∀ e ∈ G.edgeSet, 0<w e) (nt : G.edgeSet.Nonempty)

noncomputable abbrev ambientSpace (base : V) := Space (weightedSegments ht base w (fun e he => (pos e he).le))

/-- At vertex cuts this package applies also to unequal sides. -/
theorem vertex_pair {v : V} (U : Finset V) (sub : U ⊆ G.neighborFinset v) (base : V) :
    ∃ P Q : WeightedChild (ambientSpace ht w pos base),
      P.length = (model ht w pos nt).mass v U ∧
      Q.length = (model ht w pos nt).length-(model ht w pos nt).mass v U ∧
      P.leaves ≤ leafCount G ∧ Q.leaves ≤ leafCount G ∧ ∀ z, z∈P.carrier ∨ z∈Q.carrier := by
  let C (i : Bool) : WeightedChild (ambientSpace ht w pos base) :=
    { V := VertexSplit.vertices (G:=G) (v:=v) U i
      G := G.induce _
      tree := VertexSplit.tree ht U sub i
      root := ⟨v,anchor_mem _ _⟩
      weight := restrictedWeight _ w
      positive := EdgeSplit.restricted_positive pos _
      toParent := VertexSplit.sideMap ht w pos U sub base i
      iso := VertexSplit.map_iso ht w pos U sub base i }
  have len (i : Bool) : (C i).length = (model ht w pos nt).mass v (VertexSplit.side G v U i) :=
    VertexSplit.length_eq_mass ht w pos nt U sub i
  have complement : (C false).length = (model ht w pos nt).length-(model ht w pos nt).mass v U := by
    rw [len]
    let T := model ht w pos nt
    have h := sum_sdiff sub (f := T.weight v)
    change T.mass v (VertexSplit.side G v U false)+T.mass v U = ∑ e ∈ T.branches v,T.weight v e at h
    rw [T.total] at h
    change T.mass v (VertexSplit.side G v U false)=T.length-T.mass v U
    linarith
  have leaf (i : Bool) : (C i).leaves ≤ leafCount G := cone_leaf_le_all ht (VertexSplit.side_sub U sub i)
  refine ⟨C true,C false,len true,complement,leaf true,leaf false,?_⟩
  intro z
  obtain ⟨i,h⟩ := VertexSplit.covered ht w pos U sub base z
  cases i
  · exact Or.inr h
  · exact Or.inl h

theorem balanced_location (half : (model ht w pos nt).length/2 ∈ (model ht w pos nt).candidates) :
    (∃ v U, U ⊆ G.neighborFinset v ∧ (model ht w pos nt).mass v U = (model ht w pos nt).length/2) ∨
      ∃ a b, G.Adj a b ∧ ∃ k : ℝ, 0<k ∧ k<w s(a,b) ∧
        branchWeight G w a b-w s(a,b)+k=(model ht w pos nt).length/2 := by
  let T := model ht w pos nt
  rcases half with vert|ed
  · obtain ⟨v,U,hu,eq⟩ := Set.mem_iUnion.mp vert
    exact Or.inl ⟨v,U,mem_powerset.mp hu,eq⟩
  · obtain ⟨⟨a,b,hb⟩,lo,hi⟩ := Set.mem_iUnion.mp ed
    have ab := (G.mem_neighborFinset _ _).mp hb
    change branchWeight G w a b-w s(a,b) ≤ T.length/2 at lo
    change T.length/2 ≤ branchWeight G w a b at hi
    by_cases toA : branchWeight G w a b = T.length/2
    · exact Or.inl ⟨a,{b},singleton_subset_iff.mpr hb,by simp only [BranchModel.mass,sum_singleton]; exact toA⟩
    by_cases toB : branchWeight G w a b-w s(a,b) = T.length/2
    · have total := opposite_weight ht w ab
      change _+_=T.length+w s(a,b) at total
      have est : branchWeight G w b a=T.length/2 := by linarith
      exact Or.inl ⟨b,{a},singleton_subset_iff.mpr ((G.mem_neighborFinset _ _).mpr ab.symm),
        by simp only [BranchModel.mass,sum_singleton]; exact est⟩
    have lower := lt_of_le_of_ne lo toB
    have upper := lt_of_le_of_ne hi (Ne.symm toA)
    exact Or.inr ⟨a,b,ab,T.length/2-(branchWeight G w a b-w s(a,b)),by linarith,by linarith,by ring⟩

theorem balanced_edge_pair {a b : V} (ab : G.Adj a b) (k : ℝ) (hk : 0<k) (lt : k<w s(a,b))
    (half : branchWeight G w a b - w s(a,b)+k=(model ht w pos nt).length/2) (base : V) :
    ∃ P Q : WeightedChild (ambientSpace ht w pos base),
      P.length = (model ht w pos nt).length/2 ∧ Q.length = (model ht w pos nt).length/2 ∧
      P.leaves ≤ leafCount G ∧ Q.leaves ≤ leafCount G ∧ ∀ z, z∈P.carrier ∨ z∈Q.carrier := by
  obtain ⟨f,g,fi,gi,cover⟩ := EdgeSplit.pair_embeddings ht ab w pos k hk lt base
  let C {x y : V} (xy : G.Adj x y) (s : ℝ) (hs : 0<s) (φ : Space (EdgeSplit.child ht xy w pos s hs) → ambientSpace ht w pos base)
      (isom : Isometry φ) : WeightedChild (ambientSpace ht w pos base) :=
    { V := EdgeSplit.side G x y
      G := G.induce _
      tree := EdgeSplit.tree ht xy
      root := EdgeSplit.endpoint G x y
      weight := EdgeSplit.weight xy w s
      positive := EdgeSplit.weight_pos xy pos hs
      toParent := φ
      iso := isom }
  obtain ⟨hp,hq⟩ := EdgeSplit.balanced_lengths ht ab w k half
  exact ⟨C ab k hk f fi,C ab.symm _ (sub_pos.mpr lt) g gi,hp,hq,EdgeSplit.leaf_le ht ab,
    EdgeSplit.leaf_le ht ab.symm,cover⟩

/-- Every optimal split supplies two genuine, isometrically embedded finite
weighted trees, with the larger and the smaller optimal side lengths. -/
theorem optimal_pair {x : ℝ} (opt : (model ht w pos nt).Optimal x) (base : V) :
    ∃ P Q : WeightedChild (ambientSpace ht w pos base),
      P.length = (model ht w pos nt).score x ∧
      Q.length = (model ht w pos nt).length-(model ht w pos nt).score x ∧
      P.leaves ≤ leafCount G ∧ Q.leaves ≤ leafCount G ∧ ∀ z, z∈P.carrier ∨ z∈Q.carrier := by
  let T := model ht w pos nt
  by_cases half : x=T.length/2
  · have score : T.score x=T.length/2 := by rw [half]; unfold BranchModel.score; rw [max_eq_left (by linarith)]
    have other : T.length-T.score x=T.length/2 := by rw [score]; ring
    change ∃ P Q : WeightedChild _, P.length=T.score x ∧ Q.length=T.length-T.score x ∧ _
    rw [other,score]
    rcases balanced_location ht w pos nt (half ▸ opt.1) with ⟨v,U,sub,eq⟩|⟨a,b,ab,k,hk,kw,balance⟩
    · obtain ⟨P,Q,hp,hq,left,right,cover⟩ := vertex_pair ht w pos nt U sub base
      exact ⟨P,Q,hp.trans eq,hq.trans (by change T.length-T.mass v U=T.length/2; rw [eq];ring),left,right,cover⟩
    · exact balanced_edge_pair ht w pos nt ab k hk kw balance base
  · obtain ⟨v,U,sub,eq⟩ := T.optimal_vertex opt half
    obtain ⟨P,Q,hp,hq,left,right,cover⟩ := vertex_pair ht w pos nt U sub base
    exact ⟨P,Q,hp.trans eq,hq.trans (congrArg (T.length-·) eq),left,right,cover⟩

/-- The three children are the pairwise unions, so every demand lies in at least two.
Each length is at least the larger optimal side and their sum is exactly twice the parent length. -/
theorem optimal_triple_with_leaves {x : ℝ} (opt : (model ht w pos nt).Optimal x)
    (unbalanced : x≠(model ht w pos nt).length/2) (base : V) :
    ∃ C : Fin 3 → WeightedChild (ambientSpace ht w pos base),
      (∀ i, (model ht w pos nt).score x ≤ (C i).length ∧ (C i).leaves < leafCount G) ∧
      (∑ i, (C i).length) = 2*(model ht w pos nt).length ∧
      (4 ≤ leafCount G → ∃ i, 3 ≤ (C i).leaves) ∧
      ∀ z, ∃ i : Fin 3, ∀ j, i≠j → z∈(C j).carrier := by
  let T := model ht w pos nt
  obtain ⟨v,⟨g⟩⟩ := T.three_groups opt unbalanced
  let C (i : Fin 3) : WeightedChild (ambientSpace ht w pos base) :=
    { V := childVertices ht w pos nt g i
      G := G.induce _
      tree := child_tree ht w pos nt g i
      root := ⟨v,anchor_mem _ _⟩
      weight := restrictedWeight _ w
      positive := EdgeSplit.restricted_positive pos _
      toParent := childMap ht w pos nt g base i
      iso := child_isometry ht w pos nt g base i }
  have hlen (i : Fin 3) : (C i).length = T.mass v (g.kept i) :=
    (child_length ht w pos nt g i).trans (g.kept_mass i).symm
  refine ⟨C,?_,?_,some_child_three_leaves ht w pos nt g,covered_twice ht w pos nt g base⟩
  · intro i
    refine ⟨?_,child_fewer ht w pos nt g i⟩
    rw [hlen,g.kept_mass]
    have hi := g.part_mass i
    change T.mass v (g.part i) ≤ T.length-T.score x at hi
    linarith
  · simp_rw [hlen]
    exact g.kept_total

/-- The decomposition into overlapping children, with the weighted
lengths and the decrease in leaf count. -/
theorem optimal_triple {x : ℝ} (opt : (model ht w pos nt).Optimal x)
    (unbalanced : x≠(model ht w pos nt).length/2) (base : V) :
    ∃ C : Fin 3 → WeightedChild (ambientSpace ht w pos base),
      (∀ i, (model ht w pos nt).score x ≤ (C i).length ∧ (C i).leaves < leafCount G) ∧
      (∑ i, (C i).length) = 2*(model ht w pos nt).length ∧
      ∀ z, ∃ i : Fin 3, ∀ j, i≠j → z∈(C j).carrier := by
  obtain ⟨C,children,total,_,cover⟩ := optimal_triple_with_leaves ht w pos nt opt unbalanced base
  exact ⟨C,children,total,cover⟩

end Tree
end GraphBurning.OptimalSplit
