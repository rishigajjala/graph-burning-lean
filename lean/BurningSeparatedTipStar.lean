import BurningSeparatedTipHub

open SimpleGraph GraphBurning.MetricRealization GraphBurning.TreeFourPoint
open GraphBurning.TerminalSubgraphs GraphBurning.SeparatedTipHub
open GraphBurning.GraphStarStability GraphBurning.BudgetDiscretization GraphBurning.StarStability

namespace GraphBurning.SeparatedTipStar

variable {V I : Type*} {G : SimpleGraph V} [Fintype G.edgeSet] [Finite V]
  [Fintype I] [Nonempty I]

omit [Fintype I] [Nonempty I] in
/-- Cut every ray just beyond the common hub error. Four-point geometry
makes the resulting closed vertex regions pairwise disjoint. -/
theorem branches (tree : G.IsTree) (w : Sym2 V → ℝ) (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e)
    (mark : I → V) (h : V) {r H μ : ℝ} (H0 : 0 ≤ H) (gap : 2*H < r)
    (mesh : ∀ e ∈ G.edgeSet,w e ≤ μ)
    (sep : ∀ i j, i ≠ j → 2*r ≤ weightedPathDist G w (mark i) (mark j))
    (upper : ∀ x,weightedPathDist G w h x ≤ r+H)
    (lower : ∀ i,r-H ≤ weightedPathDist G w h (mark i)) :
    ∃ A : I → Region G,
      (∀ i,mark i ∈ (A i).subgraph.verts ∧ h ∉ (A i).subgraph.verts) ∧
      Pairwise (fun i j => Disjoint (A i).subgraph.verts (A j).subgraph.verts) ∧
      (∀ i,weightedPathDist G w h (A i).root.val ≤ H+μ) ∧
      (∀ i,r-(2*H+μ) ≤ weightedPathDist G w (A i).root.val (A i).tip.val) ∧
      (∀ i,weightedPathDist G w (A i).root.val (A i).tip.val ≤ r) ∧
      (∀ i (x : (A i).subgraph.verts), weightedPathDist G w x.val (A i).root.val ≤
        weightedPathDist G w (A i).tip.val (A i).root.val) ∧
      ∀ i, ∀ x ∈ (A i).subgraph.verts,∀ y ∉ (A i).subgraph.verts,G.Adj x y → x=(A i).root.val := by
  classical
  let D := weightedPathDist G w
  choose K u uin con hout minside ulo uhi exitRoot split using fun i =>
    level_cut tree w hw h (mark i) H0 mesh (by linarith [lower i])
  have far (i : I) : ∃ z : (K i).verts, ∀ x : (K i).verts, D (u i) x.val ≤ D (u i) z.val := by
    letI : Fintype (K i).verts := Fintype.ofFinite _
    exact (Finset.exists_max_image Finset.univ (fun x : (K i).verts => D (u i) x.val)
      ⟨⟨u i,uin i⟩,Finset.mem_univ _⟩).imp (fun z hz x => hz.2 x (Finset.mem_univ _))
  choose z zmax using far
  let A (i : I) : Region G := {subgraph := K i, connected := con i, finiteEdges := Fintype.ofFinite _, root := ⟨u i,uin i⟩, tip := z i}
  have ancestry (i : I) (x : V) (hx : x ∈ (K i).verts) :
      D x (mark i) ≤ D h x + D h (mark i) - 2*D h (u i) := by
    have t := triangle_dist tree w hw x (u i) (mark i)
    rw [symm_dist tree w hw x (u i)] at t
    change D x (mark i) ≤ D (u i) x + D (u i) (mark i) at t
    linarith [show D h x = D h (u i)+D (u i) x from split i x hx,
      show D h (mark i) = D h (u i)+D (u i) (mark i) from split i _ (minside i)]
  refine ⟨A,fun i => ⟨minside i,hout i⟩,?_,uhi,?_,?_,?_,exitRoot⟩
  · intro i j ij
    apply Set.disjoint_left.mpr
    intro x xi xj
    have f := weighted_path_four_point tree w hw (mark i) (mark j) h x
    rw [symm_dist tree w hw (mark i) h,symm_dist tree w hw (mark j) x,
      symm_dist tree w hw (mark j) h,symm_dist tree w hw (mark i) x] at f
    have fj := ancestry j x xj
    have fi := ancestry i x xi
    dsimp only [D] at fj fi
    rcases le_max_iff.mp f with f|f <;>
      linarith [sep i j ij,ulo i,ulo j,upper (mark i),upper (mark j)]
  · intro i
    have m := zmax i ⟨mark i,minside i⟩
    change D (u i) (mark i) ≤ D (u i) (z i).val at m
    change _ ≤ D (u i) (z i).val
    linarith [show D h (mark i)=D h (u i)+D (u i) (mark i) from split i _ (minside i),
      show r-H ≤ D h (mark i) from lower i,show D h (u i) ≤ H+μ from uhi i]
  · intro i
    change D (u i) (z i).val ≤ r
    linarith [show D h (z i).val=D h (u i)+D (u i) (z i).val from split i _ (z i).property,
      show D h (z i).val ≤ r+H from upper _,show H < D h (u i) from ulo i]
  · intro i x
    rw [symm_dist tree w hw x.val (A i).root.val,symm_dist tree w hw (A i).tip.val (A i).root.val]
    exact zmax i x

omit [Finite V] [Nonempty I] in
/-- The same global excess pays for all terminal off-path edges and
for the length of any path staying outside their interiors. -/
theorem remaining_budget (tree : G.IsTree) (w : Sym2 V → ℝ) (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e)
    (A : I → Region G) (base h : V) (hout : ∀ i,h ∉ (A i).subgraph.verts)
    (apart : Pairwise (fun i j => Disjoint (A i).subgraph.verts (A j).subgraph.verts))
    (boundary : ∀ i, ∀ x ∈ (A i).subgraph.verts,∀ y ∉ (A i).subgraph.verts,
      G.Adj x y → x=(A i).root.val) :
    let B := (∑ e ∈ G.edgeFinset,w e)-∑ i,weightedPathDist G w (A i).root.val (A i).tip.val
    (∑ i, ((A i).piece tree base w hw).offPath) ≤ B ∧
      ∀ x, (∀ i,x ∉ (A i).subgraph.verts) → weightedPathDist G w h x ≤ B := by
  classical
  let edges (i : I) := ambientEdges (A i).subgraph
  let U := Finset.univ.biUnion edges
  have disj : (↑(Finset.univ : Finset I) : Set I).PairwiseDisjoint edges := by
    intro i _ j _ ij
    apply Finset.disjoint_left.mpr
    intro e ei ej
    induction e using Sym2.inductionOn with
    | _ u v =>
      exact Set.disjoint_left.mp (apart ij) ((A i).subgraph.edge_vert (mem_ambientEdges.mp ei : (A i).subgraph.Adj u v))
        ((A j).subgraph.edge_vert (mem_ambientEdges.mp ej : (A j).subgraph.Adj u v))
  have sub : U ⊆ G.edgeFinset := by
    intro e he
    obtain ⟨i,_,ei⟩ := Finset.mem_biUnion.mp he
    exact G.mem_edgeFinset.mpr ((A i).subgraph.edgeSet_subset (mem_ambientEdges.mp ei))
  have Ueq : (∑ e ∈ U,w e)=∑ i,∑ e ∈ edges i,w e := Finset.sum_biUnion disj
  have offEq (i : I) : ((A i).piece tree base w hw).offPath =
      (∑ e ∈ edges i,w e)-weightedPathDist G w (A i).root.val (A i).tip.val := by
    rw [Region.piece_offPath,symm_dist tree w hw (A i).tip.val (A i).root.val]
  have sumLo : (∑ i,weightedPathDist G w (A i).root.val (A i).tip.val) ≤ ∑ e ∈ U,w e := by
    rw [Ueq]; apply Finset.sum_le_sum
    intro i _
    have t := ((A i).piece tree base w hw).offPath_nonneg
    rw [offEq] at t; linarith
  constructor
  · simp_rw [offEq]
    rw [Finset.sum_sub_distrib,← Ueq]
    exact sub_le_sub_right (Finset.sum_le_sum_of_subset_of_nonneg sub (fun e he _ => hw _ (G.mem_edgeFinset.mp he))) _
  · intro x xo
    obtain ⟨q,simple⟩ := tree.connected.exists_isPath h x
    have dj : Disjoint q.edges.toFinset U := by
      apply Finset.disjoint_left.mpr
      intro e eq eu
      obtain ⟨i,_,ei⟩ := Finset.mem_biUnion.mp eu
      exact avoids_terminal (boundary i) (fun v => (hout i v).elim) (fun v => (xo i v).elim)
        q simple (mem_ambientEdges.mp ei) (List.mem_toFinset.mp eq)
    have su : q.edges.toFinset ∪ U ⊆ G.edgeFinset := Finset.union_subset
      (fun e eq => G.mem_edgeFinset.mpr (q.edges_subset_edgeSet (List.mem_toFinset.mp eq))) sub
    have total := Finset.sum_le_sum_of_subset_of_nonneg (f := w) su (fun e he _ => hw _ (G.mem_edgeFinset.mp he))
    rw [Finset.sum_union dj] at total
    rw [weightedPathDist_eq_sum tree w q simple]
    linarith

#print axioms branches
#print axioms remaining_budget
end GraphBurning.SeparatedTipStar
