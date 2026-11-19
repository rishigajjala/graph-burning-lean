import BurningSeparatedTipStar

open SimpleGraph GraphBurning.MetricRealization GraphBurning.TreeFourPoint
open GraphBurning.SeparatedTipHub GraphBurning.TerminalSubgraphs

namespace GraphBurning.StarBranchCore

variable {V I : Type*} {G : SimpleGraph V}

theorem connected_subgraph_induced (tree : G.IsTree) (C : G.Subgraph) (conn : C.Connected) :
    C.IsInduced := by
  intro x xc y yc xy
  let a : C.verts := ⟨x,xc⟩
  let b : C.verts := ⟨y,yc⟩
  obtain ⟨p,hp⟩ := conn.coe.exists_isPath a b
  have same : p.map C.hom = xy.toWalk :=
    (tree.existsUnique_path x y).unique (hp.map C.hom_injective) (Walk.IsPath.of_adj xy)
  have edge : s(x,y) ∈ (p.map C.hom).edges := by simp [same,a,b]
  rw [Walk.edges_map,List.mem_map] at edge
  obtain ⟨e,he,eq⟩ := edge
  change s(x,y) ∈ C.edgeSet
  rw [← eq]
  have h := p.edges_subset_edgeSet he
  rw [C.edgeSet_coe] at h
  exact h

/-- Remove the interiors of the limbs, keeping every limb root. The
remaining induced subgraph is connected, meets each limb in precisely its
root, and partitions the ambient edges together with the limbs. -/
theorem exists_core [Nonempty I] (tree : G.IsTree) (A : I → Region G)
    (apart : Pairwise (fun i j => Disjoint (A i).subgraph.verts (A j).subgraph.verts))
    (boundary : ∀ i, ∀ x ∈ (A i).subgraph.verts,∀ y ∉ (A i).subgraph.verts,
      G.Adj x y → x=(A i).root.val) :
    ∃ K : G.Subgraph,K.Connected ∧
      (∀ i,K.verts ∩ (A i).subgraph.verts = {(A i).root.val}) ∧
      (∀ x,x ∈ K.verts ∨ ∃ i,x ∈ (A i).subgraph.verts) ∧
      (∀ e ∈ G.edgeSet,e ∈ K.edgeSet ∨ ∃ i,e ∈ (A i).subgraph.edgeSet) ∧
      ∀ i,Disjoint K.edgeSet (A i).subgraph.edgeSet := by
  classical
  let S := {x : V | ∀ i,x ∈ (A i).subgraph.verts → x=(A i).root.val}
  let K := (⊤ : G.Subgraph).induce S
  have rootIn (i : I) : (A i).root.val ∈ S := by
    intro j mem
    by_cases eq : i=j
    · rw [eq]
    · exact (Set.disjoint_left.mp (apart eq) (A i).root.property mem).elim
  have conn : K.Connected := by
    apply connected_induce_iff.mp
    let i : I := Classical.choice inferInstance
    letI : Nonempty S := ⟨⟨(A i).root.val,rootIn i⟩⟩
    constructor
    intro a b
    obtain ⟨p,hp⟩ := tree.connected.exists_isPath a.val b.val
    have inside (x : V) (inPath : x ∈ p.support) : x ∈ S := by
      intro j xj
      obtain ⟨q,t,_,_,eq⟩ := hp.mem_support_iff_exists_append.mp inPath
      have route {v : V} (w : G.Walk x v) (cv : v ∈ S) : (A j).root.val ∈ w.support := by
        by_cases yes : v ∈ (A j).subgraph.verts
        · rw [← cv j yes]; exact w.end_mem_support
        · exact attachment_mem (boundary j) w xj yes
      have left := route q.reverse a.property
      have right := route t b.property
      rw [Walk.support_reverse,List.mem_reverse] at left
      by_contra ne
      exact ((eq ▸ hp : (q.append t).IsPath).ne_of_mem_support_of_append (Ne.symm ne) left right) rfl
    exact ⟨p.induce S inside⟩
  refine ⟨K,conn,?_,?_,?_,?_⟩
  · intro i
    ext x
    constructor
    · rintro ⟨xs,xi⟩; exact xs i xi
    · rintro rfl; exact ⟨rootIn i,(A i).root.property⟩
  · intro x
    by_cases m : ∃ i,x ∈ (A i).subgraph.verts
    · exact Or.inr m
    · exact Or.inl (fun i xi => (m ⟨i,xi⟩).elim)
  · intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro xy
      change G.Adj x y at xy
      by_cases ej : ∃ i,s(x,y) ∈ (A i).subgraph.edgeSet
      · exact Or.inr ej
      · apply Or.inl
        have left {v u : V} (adj : G.Adj v u) (noEdge : ¬ ∃ i,s(v,u) ∈ (A i).subgraph.edgeSet) : v ∈ S := by
          intro i vi
          by_cases ui : u ∈ (A i).subgraph.verts
          · exact (noEdge ⟨i,connected_subgraph_induced tree _ (A i).connected vi ui adj⟩).elim
          · exact boundary i v vi u ui adj
        exact ⟨left xy ej,left xy.symm (by rw [show s(y,x)=s(x,y) from Sym2.eq_swap]; exact ej),xy⟩
  · intro i
    apply Set.disjoint_left.mpr
    intro e ek ei
    induction e using Sym2.inductionOn with
    | _ x y =>
      have k : K.Adj x y := ek
      have limb : (A i).subgraph.Adj x y := ei
      exact (K.adj_sub k).ne ((k.1 i ((A i).subgraph.edge_vert limb)).trans
        (k.2.1 i ((A i).subgraph.edge_vert limb.symm)).symm)

/-- The weight of the central subtree plus the sum of all off-path
terminal weights equals exactly the ambient length minus the arm lengths. -/
theorem weighted_budget [Fintype I] [Nonempty I] [Fintype G.edgeSet]
    (tree : G.IsTree) (base : V) (w : Sym2 V → ℝ) (hw : ∀ e ∈ G.edgeSet,0 ≤ w e) (A : I → Region G)
    (apart : Pairwise (fun i j => Disjoint (A i).subgraph.verts (A j).subgraph.verts))
    (boundary : ∀ i, ∀ x ∈ (A i).subgraph.verts,∀ y ∉ (A i).subgraph.verts,
      G.Adj x y → x=(A i).root.val) :
    ∃ K : G.Subgraph,K.Connected ∧
      (∀ i,K.verts ∩ (A i).subgraph.verts = {(A i).root.val}) ∧
      (∀ x,x ∈ K.verts ∨ ∃ i,x ∈ (A i).subgraph.verts) ∧
      (∀ e ∈ G.edgeSet,e ∈ K.edgeSet ∨ ∃ i,e ∈ (A i).subgraph.edgeSet) ∧
      (∀ i,Disjoint K.edgeSet (A i).subgraph.edgeSet) ∧
      (∑ e ∈ ambientEdges K,w e)+(∑ i, ((A i).piece tree base w hw).offPath)=
        (∑ e ∈ G.edgeFinset,w e)-∑ i,weightedPathDist G w (A i).root.val (A i).tip.val := by
  classical
  obtain ⟨K,kconn,attach,verts,edges,inter⟩ := exists_core tree A apart boundary
  refine ⟨K,kconn,attach,verts,edges,inter,?_⟩
  let F (i : I) := ambientEdges (A i).subgraph
  let U := Finset.univ.biUnion F
  have dj : (↑(Finset.univ : Finset I) : Set I).PairwiseDisjoint F := by
    intro i _ j _ ij
    apply Finset.disjoint_left.mpr
    intro e ei ej
    induction e using Sym2.inductionOn with
    | _ u v =>
      exact Set.disjoint_left.mp (apart ij) ((A i).subgraph.edge_vert (mem_ambientEdges.mp ei : (A i).subgraph.Adj u v))
        ((A j).subgraph.edge_vert (mem_ambientEdges.mp ej : (A j).subgraph.Adj u v))
  have cdis : Disjoint (ambientEdges K) U := by
    apply Finset.disjoint_left.mpr
    intro e ek eu
    obtain ⟨i,_,ei⟩ := Finset.mem_biUnion.mp eu
    exact Set.disjoint_left.mp (inter i) (mem_ambientEdges.mp ek) (mem_ambientEdges.mp ei)
  have cover : ambientEdges K ∪ U=G.edgeFinset := by
    ext e
    simp only [Finset.mem_union,U,Finset.mem_biUnion,Finset.mem_univ,true_and,F,mem_ambientEdges,G.mem_edgeFinset]
    exact ⟨fun m => m.elim (fun ek => K.edgeSet_subset ek) (fun ⟨i,hi⟩ => (A i).subgraph.edgeSet_subset hi),edges e⟩
  have total : (∑ e ∈ G.edgeFinset,w e)=(∑ e ∈ ambientEdges K,w e)+(∑ i,∑ e ∈ F i,w e) := by
    rw [← cover,Finset.sum_union cdis,Finset.sum_biUnion dj]
  have off (i : I) : ((A i).piece tree base w hw).offPath =
      (∑ e ∈ F i,w e)-weightedPathDist G w (A i).root.val (A i).tip.val := by
    rw [Region.piece_offPath,symm_dist tree w hw (A i).tip.val (A i).root.val]
  simp_rw [off]
  rw [Finset.sum_sub_distrib,total]; ring

/-- A separated vertex packing produces actual finite limb subgraphs and a
connected central subgraph partitioning the tree. The bound charges the
entire core and all off-arm edges simultaneously. -/
theorem recover [Finite V] [Fintype I] [Nonempty I] [Nontrivial I] [Fintype G.edgeSet]
    (tree : G.IsTree) (base : V) (w : Sym2 V → ℝ) (hw : ∀ e ∈ G.edgeSet,0 ≤ w e)
    (mark : I → V) {r μ : ℝ} (r0 : 0 < r) (μ0 : 0 ≤ μ)
    (mesh : ∀ e ∈ G.edgeSet,w e ≤ μ)
    (sep : ∀ i j, i ≠ j → 2*r ≤ weightedPathDist G w (mark i) (mark j)) :
    let p : ℝ := Fintype.card I
    let a := ∑ e ∈ G.edgeFinset,w e
    let E := a-p*r
    let H := 2*E+μ
    2*H < r → ∃ (A : I → Region G) (K : G.Subgraph),
      K.Connected ∧
      (∀ i,mark i ∈ (A i).subgraph.verts ∧ K.verts ∩ (A i).subgraph.verts = {(A i).root.val}) ∧
      Pairwise (fun i j => Disjoint (A i).subgraph.verts (A j).subgraph.verts) ∧
      (∀ x,x ∈ K.verts ∨ ∃ i,x ∈ (A i).subgraph.verts) ∧
      (∀ e ∈ G.edgeSet,e ∈ K.edgeSet ∨ ∃ i,e ∈ (A i).subgraph.edgeSet) ∧
      (∀ i,Disjoint K.edgeSet (A i).subgraph.edgeSet) ∧
      (∀ i,r-(2*H+μ) ≤ weightedPathDist G w (A i).root.val (A i).tip.val ∧
          weightedPathDist G w (A i).root.val (A i).tip.val ≤ r) ∧
      (∀ i (x : (A i).subgraph.verts),weightedPathDist G w x.val (A i).root.val ≤
        weightedPathDist G w (A i).tip.val (A i).root.val) ∧
      (∑ e ∈ ambientEdges K,w e)+(∑ i, ((A i).piece tree base w hw).offPath) ≤ E+p*(2*H+μ) := by
  intro p a E H gap
  obtain ⟨e0,h,upper,lower⟩ := exists_hub tree w hw mark r0 mesh sep
  change 0 ≤ E at e0
  have h0 : 0 ≤ H := by dsimp [H]; linarith
  obtain ⟨A,mem,apart,_,lo,hi,deep,boundary⟩ :=
    SeparatedTipStar.branches tree w hw mark h h0 gap mesh sep
      (fun x => by simpa only [H,E,a,p,add_assoc] using upper x) lower
  obtain ⟨K,conn,meet,cover,edges,disj,cost⟩ := weighted_budget tree base w hw A apart boundary
  refine ⟨A,K,conn,fun i => ⟨(mem i).1,meet i⟩,apart,cover,edges,disj,fun i => ⟨lo i,hi i⟩,deep,?_⟩
  have sumLo := Finset.sum_le_sum (s := Finset.univ) (fun i _ => lo i)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at sumLo
  rw [cost]
  dsimp only [E,a,p]
  linarith

#print axioms recover
#print axioms connected_subgraph_induced
#print axioms exists_core
#print axioms weighted_budget
end GraphBurning.StarBranchCore
