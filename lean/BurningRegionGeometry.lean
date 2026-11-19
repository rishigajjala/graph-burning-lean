import BurningReplacementPaths
import BurningReplacementSurplus
import BurningTerminalSubgraphs

namespace GraphBurning.StarExtraction

open SimpleGraph Finset GraphBurningProbe GraphBurning.IntegerStar GraphBurning.TerminalSubgraphs
open GraphBurning.TreeFourPoint GraphBurning.ReplacementPaths
open scoped Classical
universe u
variable {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W}

theorem embedding_distance (tree : G.IsTree) (conn : H.Connected) (f : H →g G)
    (inj : Function.Injective f) (x y : W) : G.dist (f x) (f y)=H.dist x y := by
  obtain ⟨p,hp,len⟩ := conn.exists_path_of_dist x y
  exact (simple_length tree (p.map f) (hp.map inj)).symm.trans ((p.length_map f).trans len)

/-- The underlying unweighted subgraphs returned by near-star recovery. -/
structure Regions (H : SimpleGraph W) (k : ℕ) where
  core : H.Subgraph
  connected : core.Connected
  arm : Fin (k+1) → Region H
  meet : ∀ i,core.verts ∩ (arm i).subgraph.verts = {(arm i).root.val}
  apart : Pairwise (fun i j => Disjoint (arm i).subgraph.verts (arm j).subgraph.verts)
  sites : ∀ x,x∈core.verts ∨ ∃ i,x∈(arm i).subgraph.verts
  edges : ∀ e∈H.edgeSet,e∈core.edgeSet ∨ ∃ i,e∈(arm i).subgraph.edgeSet
  disjoint : ∀ i, Disjoint core.edgeSet (arm i).subgraph.edgeSet

namespace Regions

variable {k : ℕ} (R : Regions H k)

theorem root_mem (i : Fin (k+1)) : (R.arm i).root.val∈R.core.verts := by
  have h : (R.arm i).root.val∈R.core.verts ∩ (R.arm i).subgraph.verts := by
    rw [R.meet]; exact Set.mem_singleton _
  exact h.1

abbrev root (i : Fin (k+1)) : R.core.verts := ⟨(R.arm i).root.val,R.root_mem i⟩

theorem boundary (i : Fin (k+1)) {x y : W} (inside : x∈(R.arm i).subgraph.verts)
    (out : y∉(R.arm i).subgraph.verts) (xy : H.Adj x y) : x=(R.arm i).root.val := by
  rcases R.edges s(x,y) xy with mid | ⟨j,hj⟩
  · have edge : R.core.Adj x y := mid
    have both : x∈R.core.verts ∩ (R.arm i).subgraph.verts := ⟨R.core.edge_vert edge,inside⟩
    rwa [R.meet,Set.mem_singleton_iff] at both
  · have edge : (R.arm j).subgraph.Adj x y := hj
    by_cases eq : i=j
    · subst j; exact (out ((R.arm i).subgraph.edge_vert edge.symm)).elim
    · exact (Set.disjoint_left.mp (R.apart eq) inside ((R.arm j).subgraph.edge_vert edge)).elim

private theorem unit_distance [Fintype H.edgeSet] (tree : H.IsTree) (x y : W) :
    weightedPathDist H (fun _ => 1) x y = (H.dist x y : ℝ) := by
  classical
  obtain ⟨p,hp,len⟩ := tree.connected.exists_path_of_dist x y
  rw [weightedPathDist_eq_sum tree _ p hp]
  simp [List.toFinset_card_of_nodup hp.isTrail.edges_nodup,p.length_edges,len]

/-- Distances between any points belonging to different limbs split
at their two roots. -/
theorem two_arm_distance [Finite W] (tree : H.IsTree) {i j : Fin (k+1)} (ne : i≠j)
    (x : (R.arm i).subgraph.verts) (y : (R.arm j).subgraph.verts) :
    H.dist x.val y.val=H.dist x.val (R.arm i).root.val+
      H.dist (R.arm i).root.val (R.arm j).root.val+H.dist y.val (R.arm j).root.val := by
  classical
  letI := Fintype.ofFinite H.edgeSet
  have h := tip_route tree (fun _ => 1) (R.apart ne) (R.arm i).root.property x.property y.property
    (fun _ hx _ hy xy => R.boundary i hx hy xy) (fun _ hx _ hy xy => R.boundary j hx hy xy)
  simp only [unit_distance tree] at h
  exact_mod_cast h

theorem edge_count [Finite W] :
    H.edgeSet.ncard=R.core.coe.edgeSet.ncard+∑ i,(R.arm i).subgraph.coe.edgeSet.ncard := by
  classical
  letI := Fintype.ofFinite H.edgeSet
  let F (i : Fin (k+1)) := ambientEdges (R.arm i).subgraph
  let U := univ.biUnion F
  have dj : (↑(univ : Finset (Fin (k+1))) : Set _).PairwiseDisjoint F := by
    intro i _ j _ ne
    apply Finset.disjoint_left.mpr
    intro e ei ej
    induction e using Sym2.inductionOn with
    | _ x y =>
      exact Set.disjoint_left.mp (R.apart ne)
        ((R.arm i).subgraph.edge_vert (mem_ambientEdges.mp ei : (R.arm i).subgraph.Adj x y))
        ((R.arm j).subgraph.edge_vert (mem_ambientEdges.mp ej : (R.arm j).subgraph.Adj x y))
  have cd : Disjoint (ambientEdges R.core) U := by
    apply Finset.disjoint_left.mpr
    intro e ec eu
    obtain ⟨j,_,ej⟩ := mem_biUnion.mp eu
    exact Set.disjoint_left.mp (R.disjoint j) (mem_ambientEdges.mp ec) (mem_ambientEdges.mp ej)
  have cover : ambientEdges R.core ∪ U=H.edgeFinset := by
    ext e
    simp only [mem_union,U,mem_biUnion,mem_univ,true_and,F,mem_ambientEdges,mem_edgeFinset]
    exact ⟨fun h => h.elim (fun h => R.core.edgeSet_subset h) (fun ⟨i,h⟩ => (R.arm i).subgraph.edgeSet_subset h),
      R.edges e⟩
  have count (S : H.Subgraph) : (ambientEdges S).card=S.coe.edgeSet.ncard := by
    letI := Fintype.ofFinite S.coe.edgeSet
    have eqn := subgraph_length S (fun _ => 1)
    simp only [sum_const,nsmul_eq_mul,mul_one] at eqn
    rw [←S.coe.coe_edgeFinset,Set.ncard_coe_finset]
    exact_mod_cast eqn.symm
  rw [←H.coe_edgeFinset,Set.ncard_coe_finset,←cover,card_union_of_disjoint cd,
    show U.card=∑ i,(F i).card from card_biUnion dj,count]
  exact congrArg _ (sum_congr rfl (fun j _ => count (R.arm j).subgraph))

end Regions
end GraphBurning.StarExtraction
