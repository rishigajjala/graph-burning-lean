import BurningEqualTerminal
import Mathlib.Tactic

open SimpleGraph Finset
open GraphBurning.TreeFourPoint GraphBurning.MetricRealization GraphBurning.StarOverlap

namespace GraphBurning.TerminalSubgraphs

variable {V : Type*} {G : SimpleGraph V}

/-- A walk leaving a terminal region passes through its unique attachment. -/
theorem attachment_mem {S : Set V} {root : V}
    (boundary : ∀ x ∈ S, ∀ y ∉ S, G.Adj x y → x = root)
    {a b : V} (p : G.Walk a b) (inside : a ∈ S) (outside : b ∉ S) : root ∈ p.support := by
  induction p with
  | nil => exact (outside inside).elim
  | @cons a b c adj p ih =>
    by_cases hb : b ∈ S
    · exact List.mem_cons_of_mem _ (ih hb outside)
    · rw [← boundary a inside b hb adj]
      exact Walk.start_mem_support _

/-- Weighted path distance adds at every vertex of the unique simple path. -/
theorem weighted_split [Fintype G.edgeSet] (tree : G.IsTree) (w : Sym2 V → ℝ)
    {a b x : V} (p : G.Walk a b) (simple : p.IsPath) (hx : x ∈ p.support) :
    weightedPathDist G w a b = weightedPathDist G w a x + weightedPathDist G w x b := by
  classical
  rw [weightedPathDist_eq_sum tree w _ simple, weightedPathDist_eq_sum tree w _ (simple.takeUntil hx),
    weightedPathDist_eq_sum tree w _ (simple.dropUntil hx)]
  have pieces := congrArg Walk.edges (p.take_spec hx)
  rw [Walk.edges_append] at pieces
  rw [← pieces,List.toFinset_append,Finset.sum_union]
  exact Finset.disjoint_left.mpr (fun _ h₁ h₂ => List.disjoint_iff_ne.mp
    (simple.isTrail.disjoint_edges_takeUntil_dropUntil hx) _ (List.mem_toFinset.mp h₁)
      _ (List.mem_toFinset.mp h₂) rfl)

private theorem weighted_reverse [Fintype G.edgeSet] (tree : G.IsTree) (w : Sym2 V → ℝ) (a b : V) :
    weightedPathDist G w a b = weightedPathDist G w b a := by
  classical
  obtain ⟨p,hp⟩ := tree.connected.exists_isPath a b
  rw [weightedPathDist_eq_sum tree w _ hp,weightedPathDist_eq_sum tree w p.reverse hp.reverse]
  simp [Walk.edges_reverse]

/-- The path between two distinct terminal regions travels from the first
tip through both attachments to the second tip. -/
theorem tip_route [Fintype G.edgeSet] (tree : G.IsTree) (w : Sym2 V → ℝ)
    {A B : G.Subgraph} (apart : Disjoint A.verts B.verts)
    {o u t v : V} (ho : o ∈ A.verts) (ht : t ∈ A.verts) (hv : v ∈ B.verts)
    (ba : ∀ x ∈ A.verts, ∀ y ∉ A.verts, G.Adj x y → x = o)
    (bb : ∀ x ∈ B.verts, ∀ y ∉ B.verts, G.Adj x y → x = u) :
    weightedPathDist G w t v =
      weightedPathDist G w t o + weightedPathDist G w o u + weightedPathDist G w v u := by
  classical
  obtain ⟨p,hp⟩ := tree.connected.exists_isPath t v
  have withO := attachment_mem ba p ht (fun ha => Set.disjoint_left.mp apart ha hv)
  let q := p.dropUntil o withO
  have withU := attachment_mem bb q.reverse hv (Set.disjoint_left.mp apart ho)
  rw [Walk.support_reverse,List.mem_reverse] at withU
  have h₁ := weighted_split tree w p hp withO
  have h₂ := weighted_split tree w q (hp.dropUntil withO) withU
  rw [weighted_reverse tree w u v] at h₂
  linarith

#print axioms tip_route

/-- The subgraph edge sets are represented in the ambient edge type. -/
noncomputable def ambientEdges [Fintype G.edgeSet] (C : G.Subgraph) : Finset (Sym2 V) :=
  (Set.Finite.subset (Set.toFinite G.edgeSet) C.edgeSet_subset).toFinset

@[simp] theorem mem_ambientEdges [Fintype G.edgeSet] {C : G.Subgraph} {e : Sym2 V} :
    e ∈ ambientEdges C ↔ e ∈ C.edgeSet := Set.Finite.mem_toFinset _

/-- For pairwise disjoint terminals, every terminal edge outside its
root-to-tip path can be charged to a distinct edge outside the hull. -/
theorem off_path_budget {I : Type*} [Fintype I] [Fintype G.edgeSet]
    (tree : G.IsTree) (w : Sym2 V → ℝ) (nonneg : ∀ e ∈ G.edgeSet, 0 ≤ w e)
    (C : I → G.Subgraph) (K : G.Subgraph) (o v : I → V)
    (p : ∀ i, G.Walk (v i) (o i)) (simple : ∀ i, (p i).IsPath)
    (inside : ∀ i, ∀ e ∈ (p i).edges, e ∈ (C i).edgeSet)
    (meet : ∀ i, ∀ e ∈ (C i).edgeSet, e ∈ K.edgeSet → e ∈ (p i).edges)
    (apart : Pairwise (fun i j => Disjoint (C i).edgeSet (C j).edgeSet)) :
    ∑ i, ((∑ e ∈ ambientEdges (C i), w e) - weightedPathDist G w (v i) (o i)) ≤
      (∑ e ∈ G.edgeFinset, w e) - ∑ e ∈ ambientEdges K, w e := by
  classical
  let off := fun i => ambientEdges (C i) \ (p i).edges.toFinset
  let U := Finset.univ.biUnion off
  have each (i : I) : (∑ e ∈ ambientEdges (C i), w e) - weightedPathDist G w (v i) (o i) =
      ∑ e ∈ off i, w e := by
    rw [weightedPathDist_eq_sum tree w _ (simple i)]
    have sub : (p i).edges.toFinset ⊆ ambientEdges (C i) := fun e he =>
      mem_ambientEdges.mpr (inside i e (List.mem_toFinset.mp he))
    exact sub_eq_iff_eq_add.mpr (Finset.sum_sdiff (f := w) sub).symm
  have disj : (↑(Finset.univ : Finset I) : Set I).PairwiseDisjoint off := by
    intro i _ j _ ne
    exact Finset.disjoint_left.mpr (fun e a b => Set.disjoint_left.mp (apart ne)
      (mem_ambientEdges.mp (Finset.mem_sdiff.mp a).1) (mem_ambientEdges.mp (Finset.mem_sdiff.mp b).1))
  have sub : U ⊆ G.edgeFinset \ ambientEdges K := by
    intro e he
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp he
    obtain ⟨hin,hout⟩ := Finset.mem_sdiff.mp hi
    have hC := mem_ambientEdges.mp hin
    exact Finset.mem_sdiff.mpr ⟨G.mem_edgeFinset.mpr ((C i).edgeSet_subset hC),
      fun h => hout (List.mem_toFinset.mpr (meet i e hC (mem_ambientEdges.mp h)))⟩
  have hK : ambientEdges K ⊆ G.edgeFinset := fun _ he =>
    G.mem_edgeFinset.mpr (K.edgeSet_subset (mem_ambientEdges.mp he))
  simp_rw [each]
  rw [← Finset.sum_biUnion disj,← Finset.sum_sdiff hK (f := w),add_sub_cancel_right]
  exact Finset.sum_le_sum_of_subset_of_nonneg sub (fun e he _ =>
    nonneg e (G.mem_edgeFinset.mp (Finset.mem_sdiff.mp he).1))

#print axioms off_path_budget
/-- The restriction of ambient weights to a subgraph preserves all vertex
distances. A simple path in the subgraph stays simple under its inclusion. -/
theorem subgraph_dist [Fintype G.edgeSet] (tree : G.IsTree) (C : G.Subgraph)
    [Fintype C.coe.edgeSet] (conn : C.Connected) (w : Sym2 V → ℝ) (a b : C.verts) :
    weightedPathDist C.coe (w ∘ Sym2.map C.hom) a b = weightedPathDist G w a.val b.val := by
  classical
  obtain ⟨p,hp⟩ := conn.coe.exists_isPath a b
  have tc : C.coe.IsTree := ⟨conn.coe,tree.isAcyclic.subgraph C⟩
  change _ = weightedPathDist G w (C.hom a) (C.hom b)
  rw [weightedPathDist_eq_sum tc _ _ hp,weightedPathDist_eq_sum tree w (p.map C.hom) (hp.map C.hom_injective),
    Walk.edges_map]
  have image : (p.edges.map (Sym2.map C.hom)).toFinset = p.edges.toFinset.image (Sym2.map C.hom) := by
    ext; simp
  rw [image,Finset.sum_image]
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    ext; simp
  exact fun _ _ _ _ h => Sym2.map.injective C.hom_injective h

/-- Total intrinsic length of a subgraph equals the weight of its ambient
edge set, including in the presence of zero edge weights. -/
theorem subgraph_length [Fintype G.edgeSet] (C : G.Subgraph) [Fintype C.coe.edgeSet]
    (w : Sym2 V → ℝ) :
    (∑ e ∈ C.coe.edgeFinset, w (Sym2.map C.hom e)) = ∑ e ∈ ambientEdges C, w e := by
  classical
  have image : C.coe.edgeFinset.image (Sym2.map C.hom) = ambientEdges C := by
    ext e
    simpa only [Finset.mem_image,SimpleGraph.mem_edgeFinset,mem_ambientEdges,Subgraph.coe_hom,Set.mem_image] using
      (Set.ext_iff.mp C.image_coe_edgeSet_coe e)
  rw [← image, Finset.sum_image]
  exact fun _ _ _ _ h => Sym2.map.injective C.hom_injective h

private theorem attachment_or_end {S : Set V} {root : V}
    (boundary : ∀ x ∈ S, ∀ y ∉ S, G.Adj x y → x = root)
    {a b : V} (p : G.Walk a b) (inside : a ∈ S) (outside : b ∈ S → b = root) :
    root ∈ p.support := by
  by_cases h : b ∈ S
  · rw [← outside h]; exact p.end_mem_support
  · exact attachment_mem boundary p inside h

/-- The part of a simple path whose endpoints are outside a terminal,
allowing either endpoint to equal its attachment, uses no terminal edge. -/
theorem avoids_terminal {C : G.Subgraph} {root a b : V}
    (boundary : ∀ x ∈ C.verts, ∀ y ∉ C.verts, G.Adj x y → x = root)
    (ha : a ∈ C.verts → a = root) (hb : b ∈ C.verts → b = root)
    (p : G.Walk a b) (hp : p.IsPath) {e : Sym2 V} (he : e ∈ C.edgeSet) : e ∉ p.edges := by
  intro inPath
  have vertexEq {z : V} (zc : z ∈ C.verts) (onPath : z ∈ p.support) : z = root := by
    obtain ⟨q,r,_,_,eq⟩ := hp.mem_support_iff_exists_append.mp onPath
    have left := attachment_or_end boundary q.reverse zc ha
    have right := attachment_or_end boundary r zc hb
    rw [Walk.support_reverse,List.mem_reverse] at left
    by_contra ne
    exact ((eq ▸ hp : (q.append r).IsPath).ne_of_mem_support_of_append (Ne.symm ne) left right) rfl
  induction e using Sym2.inductionOn with
  | _ x y =>
    have adj : C.Adj x y := he
    have h₁ := vertexEq (C.edge_vert adj) (p.fst_mem_support_of_mem_edges inPath)
    have h₂ := vertexEq (C.edge_vert adj.symm) (p.snd_mem_support_of_mem_edges inPath)
    exact (C.adj_sub adj).ne (h₁.trans h₂.symm)

private theorem terminal_edges_on_arm (tree : G.IsTree) {C : G.Subgraph} {o v y : V}
    (boundary : ∀ x ∈ C.verts, ∀ z ∉ C.verts, G.Adj x z → x = o)
    (hv : v ∈ C.verts) (hy : y ∉ C.verts) (arm : G.Walk v o) (simple : arm.IsPath)
    (p : G.Walk v y) (hp : p.IsPath) {e : Sym2 V} (he : e ∈ C.edgeSet) (inPath : e ∈ p.edges) :
    e ∈ arm.edges := by
  classical
  have touches := attachment_mem boundary p hv hy
  obtain ⟨a,b,ha,hb,decomp⟩ := hp.mem_support_iff_exists_append.mp touches
  have eq := (tree.existsUnique_path v o).unique ha simple
  rw [decomp,Walk.edges_append,List.mem_append] at inPath
  exact eq ▸ inPath.resolve_right (avoids_terminal boundary (fun _ => rfl) (fun h => (hy h).elim) b hb he)

/-- In any simple path joining two designated tips the only edges of terminal
i lie on its unique tip-to-attachment path. -/
theorem hull_path_meet {I : Type*} (tree : G.IsTree) (C : I → G.Subgraph) (o v : I → V)
    (vC : ∀ i, v i ∈ (C i).verts) (apart : Pairwise (fun i j => Disjoint (C i).verts (C j).verts))
    (boundary : ∀ i, ∀ x ∈ (C i).verts, ∀ y ∉ (C i).verts, G.Adj x y → x = o i)
    (i j k : I) (arm : G.Walk (v i) (o i)) (simple : arm.IsPath)
    (p : G.Walk (v j) (v k)) (hp : p.IsPath) {e : Sym2 V} (he : e ∈ (C i).edgeSet) :
    e ∈ p.edges → e ∈ arm.edges := by
  have out (l : I) (h : i ≠ l) : v l ∉ (C i).verts :=
    fun hin => Set.disjoint_left.mp (apart h) hin (vC l)
  by_cases eq : j = k
  · subst k
    have nil := (tree.existsUnique_path _ _).unique hp Walk.IsPath.nil
    simp [nil]
  by_cases first : i = j
  · subst j
    exact terminal_edges_on_arm tree (boundary i) (vC i) (out k eq) arm simple p hp he
  by_cases last : i = k
  · subst k
    intro h
    apply terminal_edges_on_arm tree (boundary i) (vC i) (out j first) arm simple p.reverse hp.reverse he
    simpa using h
  exact fun h => (avoids_terminal (boundary i) (fun h => (out j first h).elim)
    (fun h => (out k last h).elim) p hp he h).elim

#print axioms subgraph_dist
#print axioms subgraph_length
#print axioms hull_path_meet

private theorem union_paths_connected {I : Type*} (j : I) (v : I → V)
    (path : ∀ i, G.Walk (v j) (v i)) : (⨆ i, (path i).toSubgraph).Connected := by
  let K := ⨆ i, (path i).toSubgraph
  have sub (i : I) : (path i).toSubgraph ≤ K := le_iSup (fun l => (path l).toSubgraph) i
  have hj : v j ∈ K.verts := (sub j).1 (path j).start_mem_verts_toSubgraph
  rw [Subgraph.connected_iff',connected_iff_exists_forall_reachable]
  refine ⟨⟨v j,hj⟩,?_⟩
  rintro ⟨x,hx⟩
  rw [Subgraph.verts_iSup,Set.mem_iUnion] at hx
  obtain ⟨i,hi⟩ := hx
  exact Reachable.map (Subgraph.inclusion (sub i))
    ((path i).toSubgraph_connected ⟨v j,(path i).start_mem_verts_toSubgraph⟩ ⟨x,hi⟩)

/-- Construct a connected hull in the ambient graph that contains every
tip; its only possible terminal edges belong to the corresponding arm. -/
theorem exists_hull {I : Type*} [Fintype I] [Nonempty I] [Fintype G.edgeSet]
    (tree : G.IsTree) (w : Sym2 V → ℝ) (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e)
    (C : I → G.Subgraph) (conn : ∀ i, (C i).Connected) (o v : I → V)
    (oC : ∀ i, o i ∈ (C i).verts) (vC : ∀ i, v i ∈ (C i).verts)
    (apart : Pairwise (fun i j => Disjoint (C i).verts (C j).verts))
    (boundary : ∀ i, ∀ x ∈ (C i).verts, ∀ y ∉ (C i).verts, G.Adj x y → x = o i) :
    ∃ K : G.Subgraph, K.Connected ∧ (∀ i, v i ∈ K.verts) ∧
      (∑ i, ((∑ e ∈ ambientEdges (C i), w e) - weightedPathDist G w (v i) (o i))) ≤
        (∑ e ∈ G.edgeFinset, w e) - ∑ e ∈ ambientEdges K, w e := by
  classical
  let j : I := Classical.choice inferInstance
  choose path simple using fun i => tree.connected.exists_isPath (v j) (v i)
  let K := ⨆ i, (path i).toSubgraph
  refine ⟨K,union_paths_connected j v path,fun i => (le_iSup (fun l => (path l).toSubgraph) i).1
    (path i).end_mem_verts_toSubgraph,?_⟩
  choose q hq using fun i => (conn i).coe.exists_isPath (⟨v i,vC i⟩ : (C i).verts) ⟨o i,oC i⟩
  let arm := fun i => (q i).map (C i).hom
  have armSimple (i : I) : (arm i).IsPath := (hq i).map (C i).hom_injective
  apply off_path_budget tree w hw C K o v arm armSimple
  · intro i e he
    change e ∈ ((q i).map (C i).hom).edges at he
    rw [Walk.edges_map,List.mem_map] at he
    obtain ⟨d,hd,rfl⟩ := he
    have hd' := (q i).edges_subset_edgeSet hd
    rw [(C i).edgeSet_coe] at hd'
    exact hd'
  · intro i e he hK
    change e ∈ (⨆ l, (path l).toSubgraph).edgeSet at hK
    rw [Subgraph.edgeSet_iSup,Set.mem_iUnion] at hK
    obtain ⟨l,hl⟩ := hK
    exact hull_path_meet tree C o v vC apart boundary i j l (arm i) (armSimple i)
      (path l) (simple l) he ((path l).mem_edges_toSubgraph.mp hl)
  · intro i k ne
    apply Set.disjoint_left.mpr
    intro e hi hk
    induction e using Sym2.inductionOn with
    | _ x y =>
      exact Set.disjoint_left.mp (apart ne) ((C i).edge_vert hi) ((C k).edge_vert hk)

#print axioms exists_hull


/-- The distances from an interior segment point are determined by its
two endpoints, the position along the segment, and the four-point law. -/
theorem segment_distance {Y : Type*} [PseudoMetricSpace Y] (T : TreeGeometry Y)
    (a b x y : Y) (between : dist a b = dist a x + dist x b) :
    dist x y = max (dist a y - dist a x) (dist b y - dist b x) := by
  apply le_antisymm
  · have four := T.four_point x y a b
    rw [dist_comm x a,dist_comm y a,dist_comm y b,between] at four
    rcases max_cases (dist a x + dist b y) (dist x b + dist a y) with h|h
    · rw [h.1,dist_comm x b] at four
      exact le_max_of_le_right (by linarith)
    · rw [h.1] at four
      exact le_max_of_le_left (by linarith)
  · exact max_le (by linarith [dist_triangle a x y]) (by linarith [dist_triangle b x y])

/-- A distance-preserving correspondence of landmarks extends isometrically
over any tree which is a union of segments between those landmarks. -/
theorem extend_landmarks {I X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (T : TreeGeometry X) (U : TreeGeometry Y) (a : I → X) (b : I → Y)
    (preserve : ∀ i j, dist (b i) (b j) = dist (a i) (a j))
    (span : ∀ z, ∃ i j, dist (a i) (a j) = dist (a i) z + dist z (a j)) :
    ∃ f : X → Y, Isometry f ∧ ∀ i, f (a i) = b i := by
  classical
  choose i j between using span
  have placement (x : X) : ∃ y : Y, dist (b (i x)) y = dist (a (i x)) x ∧
      dist y (b (j x)) = dist x (a (j x)) := by
    have eq := (preserve (i x) (j x)).trans (between x)
    obtain ⟨y,left,right⟩ := U.split (b (i x)) (b (j x)) (dist (a (i x)) x)
      dist_nonneg (by linarith [dist_nonneg (x := x) (y := a (j x))])
    exact ⟨y,left,by linarith⟩
  choose f left right using placement
  have between' (x : X) : dist (b (i x)) (b (j x)) = dist (b (i x)) (f x) + dist (f x) (b (j x)) := by
    rw [preserve,left,right,between]
  have to_landmarks (x : X) (k : I) : dist (f x) (b k) = dist x (a k) := by
    rw [segment_distance U _ _ _ _ (between' x),segment_distance T _ _ _ _ (between x),
      preserve,preserve,left,dist_comm (b (j x)) (f x),right,dist_comm (a (j x)) x]
  refine ⟨f,Isometry.of_dist_eq ?_,fun k => dist_eq_zero.mp (by simpa using to_landmarks (a k) k)⟩
  intro x y
  rw [segment_distance U _ _ _ _ (between' x),segment_distance T _ _ _ _ (between x),left,
    dist_comm (b (j x)) (f x),right,dist_comm (a (j x)) x,dist_comm (b (i x)) (f y),
    dist_comm (b (j x)) (f y),to_landmarks,to_landmarks,dist_comm (a (i x)) y,dist_comm (a (j x)) y]

/-- Every realized point lies on a segment between two embedded vertices. -/
theorem vertices_span {V : Type*} {G : SimpleGraph V} [Fintype G.edgeSet] (tree : G.IsTree)
    (root : V) (w : Sym2 V → ℝ) (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e)
    (z : Space (weightedSegments tree root w hw)) :
    let T := weightedSegments tree root w hw
    ∃ a b, dist (vertex T a) (vertex T b) = dist (vertex T a) z + dist z (vertex T b) := by
  let T := weightedSegments tree root w hw
  have zero : T.height root = 0 := by
    change weightedPathDist G w root root = 0
    classical
    simpa using weightedPathDist_eq_sum tree w (Walk.nil : G.Walk root root) Walk.IsPath.nil
  obtain ⟨z,rfl⟩ := SeparationQuotient.surjective_mk z
  refine ⟨z.tip,root,?_⟩
  have heightRoot : T.overlap z.tip root = 0 := by
    linarith [T.symm z.tip root,T.le_height root z.tip,T.nonneg z.tip root]
  change dist (vertex T z.tip) (vertex T root) =
    (T.height z.tip+z.level-2*min (T.height z.tip) (min z.level (T.overlap z.tip z.tip)))+
      (z.level+T.height root-2*min z.level (min (T.height root) (T.overlap z.tip root)))
  rw [vertex_dist,T.self,zero,heightRoot,min_eq_left z.le_height,min_eq_right z.le_height,
    min_self,min_eq_right z.nonneg]
  ring

#print axioms extend_landmarks
#print axioms vertices_span
open GraphBurning.EqualTerminal

/-- A finite connected edge-subtree, with a designated attachment and tip. -/
structure Region (G : SimpleGraph V) where
  subgraph : G.Subgraph
  connected : subgraph.Connected
  [finiteEdges : Fintype subgraph.coe.edgeSet]
  root : subgraph.verts
  tip : subgraph.verts

attribute [instance] Region.finiteEdges

namespace Region

variable [Fintype G.edgeSet] (R : Region G) (tree : G.IsTree) (base : V)
    (w : Sym2 V → ℝ) (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e)

abbrev treeOf : R.subgraph.coe.IsTree := ⟨R.connected.coe,tree.isAcyclic.subgraph R.subgraph⟩
abbrev weight : Sym2 R.subgraph.verts → ℝ := w ∘ Sym2.map R.subgraph.hom

omit [Fintype G.edgeSet] in
include hw in
theorem weight_nonneg (e) (he : e ∈ R.subgraph.coe.edgeSet) : 0 ≤ R.weight w e := by
  rw [R.subgraph.edgeSet_coe] at he
  exact hw _ (R.subgraph.edgeSet_subset he)

noncomputable abbrev model := weightedSegments (R.treeOf tree) R.root (R.weight w) (R.weight_nonneg w hw)
noncomputable abbrev ambient := weightedSegments tree base w hw

/-- The whole metric realization of a connected graph subtree embeds
isometrically, with the prescribed images of its original vertices. -/
theorem exists_inclusion :
    ∃ f : Space (R.model tree w hw) → Space (ambient tree base w hw), Isometry f ∧
      ∀ x : R.subgraph.verts, f (vertex (R.model tree w hw) x) = vertex (ambient tree base w hw) x.val := by
  apply extend_landmarks (space_geometry _) (space_geometry _)
  · intro x y
    rw [weighted_vertex_dist,weighted_vertex_dist]
    exact (subgraph_dist tree R.subgraph R.connected w x y).symm
  · exact vertices_span (R.treeOf tree) R.root (R.weight w) (R.weight_nonneg w hw)

noncomputable def inclusion := Classical.choose (R.exists_inclusion tree base w hw)
theorem inclusion_isometry : Isometry (R.inclusion tree base w hw) :=
  (Classical.choose_spec (R.exists_inclusion tree base w hw)).1

@[simp] theorem inclusion_vertex (x : R.subgraph.verts) :
    R.inclusion tree base w hw (vertex (R.model tree w hw) x) =
      vertex (ambient tree base w hw) x.val :=
  (Classical.choose_spec (R.exists_inclusion tree base w hw)).2 x

noncomputable def piece : TerminalPiece (Space (ambient tree base w hw)) where
  V := R.subgraph.verts
  graph := R.subgraph.coe
  tree := R.treeOf tree
  root := R.root
  tip := R.tip
  len := R.weight w
  nonneg := R.weight_nonneg w hw
  embed := R.inclusion tree base w hw
  isometry := R.inclusion_isometry tree base w hw

@[simp] theorem piece_attachment : (R.piece tree base w hw).attachment = vertex (ambient tree base w hw) R.root.val :=
  R.inclusion_vertex tree base w hw R.root

@[simp] theorem piece_height : (R.piece tree base w hw).height = weightedPathDist G w R.tip.val R.root.val :=
  subgraph_dist tree R.subgraph R.connected w R.tip R.root

@[simp] theorem piece_offPath : (R.piece tree base w hw).offPath =
    (∑ e ∈ ambientEdges R.subgraph, w e)-weightedPathDist G w R.tip.val R.root.val := by
  unfold TerminalPiece.offPath
  rw [piece_height]
  change (∑ e ∈ R.subgraph.coe.edgeFinset, w (Sym2.map R.subgraph.hom e))-_ = _
  rw [subgraph_length]

/-- A graph vertex of greatest weighted depth controls every point on every
continuous edge of the terminal. -/
theorem height_bound (maximal : ∀ x : R.subgraph.verts,
    weightedPathDist G w x.val R.root.val ≤ weightedPathDist G w R.tip.val R.root.val)
    (z : Space (R.model tree w hw)) :
    dist (R.piece tree base w hw).attachment (R.inclusion tree base w hw z) ≤
      (R.piece tree base w hw).height := by
  change dist (R.inclusion tree base w hw (vertex (R.model tree w hw) R.root)) (R.inclusion tree base w hw z) ≤ _
  rw [(R.inclusion_isometry tree base w hw).dist_eq,piece_height,_root_.dist_comm _ z]
  obtain ⟨a,b,h⟩ := vertices_span (R.treeOf tree) R.root (R.weight w) (R.weight_nonneg w hw) z
  rw [segment_distance (space_geometry _) _ _ _ _ h]
  have one (i : R.subgraph.verts) : dist (vertex (R.model tree w hw) i) (vertex (R.model tree w hw) R.root) ≤
      weightedPathDist G w R.tip.val R.root.val := by
    rw [weighted_vertex_dist]
    exact (subgraph_dist tree R.subgraph R.connected w i R.root).le.trans (maximal i)
  exact max_le ((sub_le_self _ dist_nonneg).trans (one a)) ((sub_le_self _ dist_nonneg).trans (one b))

end Region

#print axioms Region.exists_inclusion
#print axioms Region.height_bound

open MeasureTheory

/-- The equal terminal-mass inequality on an actual finite weighted graph
tree. Its hypotheses now refer only to terminal vertex sets, edge boundaries,
heights and root distances. The tip hull, its budget, all metric inclusions,
and the cyclic order are constructed from those subgraphs. -/
theorem equal_terminal_subgraphs {I : Type*} [Fintype I] [Nonempty I] [Finite V] [Fintype G.edgeSet]
    (tree : G.IsTree) (base : V) (w : Sym2 V → ℝ) (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e)
    (R : I → Region G)
    (apart : Pairwise (fun i j => Disjoint (R i).subgraph.verts (R j).subgraph.verts))
    (boundary : ∀ i, ∀ x ∈ (R i).subgraph.verts, ∀ y ∉ (R i).subgraph.verts, G.Adj x y → x = (R i).root.val)
    (maximal : ∀ i (x : (R i).subgraph.verts), weightedPathDist G w x.val (R i).root.val ≤
      weightedPathDist G w (R i).tip.val (R i).root.val)
    (η : ℝ) (small : ∀ i, weightedPathDist G w (R i).tip.val (R i).root.val ≤ η)
    (scale : η ≤ 1/(16*(Fintype.card I : ℝ)))
    (separation : ∀ i j, i ≠ j → 2-2*η ≤ weightedPathDist G w (R i).root.val (R j).root.val)
    {X : I → Type*} [∀ i, Fintype (X i)] (demand : ∀ i, X i → Space ((R i).model tree w hw))
    (mass : ∀ i, X i → ℝ) (positive : ∀ i x, 0 ≤ mass i x) (unit : ∀ i, ∑ x, mass i x = 1)
    (pc : 3 ≤ Fintype.card I)
    (close : |(∑ e ∈ G.edgeFinset, w e)-(Fintype.card I : ℝ)| ≤ 1/1000) :
    let m := profile (fun t : Σ i, X i => (R t.1).inclusion tree base w hw (demand t.1 t.2)) mass
    ((∫ r in Set.Icc (1/2:ℝ) 1,m r)-(∫ r in Set.Icc (0:ℝ) (1/2),m r))/(30*(Fintype.card I : ℝ)) ≤
      (∫ r in Set.Icc (0:ℝ) 1, m r)-1/(∑ e ∈ G.edgeFinset, w e) := by
  classical
  letI : Nonempty (Space (Region.ambient tree base w hw)) := ⟨vertex _ base⟩
  let C := fun i => (R i).subgraph
  let o := fun i => (R i).root.val
  let v := fun i => (R i).tip.val
  let P := fun i => (R i).piece tree base w hw
  obtain ⟨K,connK,tips,budget⟩ := exists_hull tree w hw C (fun i => (R i).connected) o v
    (fun i => (R i).root.property) (fun i => (R i).tip.property) apart boundary
  letI : Fintype K.coe.edgeSet := Fintype.ofFinite _
  let j : I := Classical.choice inferInstance
  let kr : K.verts := ⟨v j,tips j⟩
  let hull : Region G := ⟨K,connK,kr,kr⟩
  let z (i : I) := vertex (hull.model tree w hw) (⟨v i,tips i⟩ : K.verts)
  obtain ⟨next,ne,distinct,cycle⟩ := GraphBurning.TourOrder.cycle_of_weighted_hull pc (hull.treeOf tree)
    kr (hull.weight w) (hull.weight_nonneg w hw) z
  have route (i k : I) (hne : i ≠ k) :
      pairLength (fun l => (P l).attachment) (fun l => (P l).height) i k = dist (z i) (z k) := by
    simp only [P,pairLength,Region.piece_attachment,Region.piece_height,weighted_vertex_dist]
    change _ = dist (vertex (hull.model tree w hw) _) (vertex (hull.model tree w hw) _)
    rw [weighted_vertex_dist]
    have E := subgraph_dist tree K connK w (⟨v i,tips i⟩ : K.verts) ⟨v k,tips k⟩
    exact (tip_route tree w (apart hne) (R i).root.property (R i).tip.property (R k).tip.property
      (boundary i) (boundary k)).symm.trans E.symm
  have lengths : (∑ e ∈ hull.subgraph.coe.edgeFinset, hull.weight w e) = ∑ e ∈ ambientEdges K,w e :=
    subgraph_length K w
  rw [lengths] at cycle
  have pr : (3 : ℝ) ≤ Fintype.card I := by exact_mod_cast pc
  have ηsmall : η < 1/4 := scale.trans_lt (by
    apply (div_lt_iff₀ (by linarith : (0:ℝ)<16*(Fintype.card I : ℝ))).2
    linarith)
  have gap (i k : I) (ne : i ≠ k) : 2-2*η ≤ dist (P i).attachment (P k).attachment := by
    simpa only [P,Region.piece_attachment,weighted_vertex_dist] using separation i k ne
  have shrunk (i : I) : (P i).height ≤ η := by simpa [P] using small i
  have hbound (i : I) (x : X i) : dist (P i).attachment ((P i).embed (demand i x)) ≤ (P i).height :=
    (R i).height_bound tree base w hw (maximal i) (demand i x)
  apply equal_terminal_skew (space_geometry _) (vertex (Region.ambient tree base w hw) base) P
    demand mass positive unit hbound (fun i => by linarith [shrunk i])
    (fun i k ne => by linarith [gap i k ne]) _ next ne distinct _ (∑ e ∈ ambientEdges K,w e) _ _ pr close
  · intro i k ne x y
    have h := dist_triangle (P i).attachment ((P i).embed (demand i x)) (P k).attachment
    have h' := dist_triangle ((P i).embed (demand i x)) ((P k).embed (demand k y)) (P k).attachment
    rw [dist_comm ((P k).embed (demand k y)) (P k).attachment] at h'
    linarith [hbound i x,hbound k y,gap i k ne,shrunk i,shrunk k]
  · simpa only [P,Region.piece_offPath,C,o,v] using budget
  · simpa only [route _ _ (Ne.symm (ne _))] using cycle

#print axioms equal_terminal_subgraphs

end GraphBurning.TerminalSubgraphs

