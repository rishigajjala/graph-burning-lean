import BurningModelsOfRegions
import BurningLinearStarRecovery

namespace GraphBurning.StarExtraction

open SimpleGraph Finset GraphBurningProbe GraphBurning.IntegerStar
open GraphBurning.TerminalSubgraphs GraphBurning.TreeFourPoint GraphBurning.MetricRealization
open GraphBurning.GraphStarStability GraphBurning.LinearStarBudget
open scoped Classical
universe u
variable {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}

theorem scaled_tree_distance [Fintype H.edgeSet] (tree : H.IsTree) (n : ℕ) (x y : W) :
    weightedPathDist H (fun _ => 1/(n:ℝ)) x y=(H.dist x y : ℝ)/n := by
  obtain ⟨p,hp,len⟩ := tree.connected.exists_path_of_dist x y
  rw [weightedPathDist_eq_sum tree _ p hp]
  simp [List.toFinset_card_of_nodup hp.isTrail.edges_nodup,p.length_edges,len,div_eq_mul_inv]

/-- The linear weighted error controls all three unweighted quantities
on the very same indexed subgraphs: the whole core diameter, the
individual limb lengths, and the distance to the designated limb tips. -/
theorem region_size_bounds [Fintype W] [Fintype H.edgeSet] (tree : H.IsTree) (base : W)
    (R : Regions H k) (n : ℕ) (positive : 0<n) {err : ℝ}
    (budget : ∀ i,(∑ e∈ambientEdges R.core,(fun _ : Sym2 W => 1/(n:ℝ)) e)+
      (∑ j,((R.arm j).piece tree base (fun _ => 1/(n:ℝ)) (fun _ _ => by positivity)).offPath)+
      |weightedPathDist H (fun _ => 1/(n:ℝ)) (R.arm i).root.val (R.arm i).tip.val-1| ≤ err) :
    (∀ x y : R.core.verts,(H.dist x.val y.val : ℝ)≤n*err) ∧
    (∀ i,(((R.arm i).subgraph.coe.edgeSet.ncard : ℕ) : ℝ)≤n+n*err) ∧
    ∀ i, (n : ℝ) - n*err≤ H.dist (R.arm i).root.val (R.arm i).tip.val := by
  let w := fun _ : Sym2 W => 1/(n:ℝ)
  have wn (e : Sym2 W) (_ : e∈H.edgeSet) : 0≤w e := by dsimp [w]; positivity
  let core := ∑ e∈ambientEdges R.core,w e
  let off (i : Fin (k+1)) := ((R.arm i).piece tree base w wn).offPath
  let len (i : Fin (k+1)) := weightedPathDist H w (R.arm i).root.val (R.arm i).tip.val
  change ∀ i,core+(∑ j,off j)+|len i-1|≤err at budget
  have core0 : 0≤core := sum_nonneg (fun e he => wn e (R.core.edgeSet_subset (mem_ambientEdges.mp he)))
  have off0 (i : Fin (k+1)) : 0≤off i := ((R.arm i).piece tree base w wn).offPath_nonneg
  have sum0 : 0≤∑ i,off i := sum_nonneg fun i _ => off0 i
  have cmax : core≤err := by linarith [budget 0,abs_nonneg (len 0-1)]
  have np : 0<(n:ℝ) := by exact_mod_cast positive
  have length (i : Fin (k+1)) : len i=(H.dist (R.arm i).root.val (R.arm i).tip.val : ℝ)/n :=
    scaled_tree_distance tree n _ _
  refine ⟨?_,?_,?_⟩
  · intro x y
    have close := subtree_distance tree w wn R.core R.connected x y
    change weightedPathDist H w x.val y.val≤core at close
    rw [scaled_tree_distance tree n] at close
    have h := (div_le_iff₀ np).mp (close.trans cmax)
    linarith
  · intro i
    have val := (R.arm i).piece_offPath tree base w wn
    rw [SeparatedTipHub.symm_dist tree w wn (R.arm i).tip.val (R.arm i).root.val,←subgraph_length] at val
    have size : (R.arm i).subgraph.coe.edgeFinset.card=(R.arm i).subgraph.coe.edgeSet.ncard := by
      rw [←(R.arm i).subgraph.coe.coe_edgeFinset,Set.ncard_coe_finset]
    change off i=(∑ e∈(R.arm i).subgraph.coe.edgeFinset,w (Sym2.map (R.arm i).subgraph.hom e))-len i at val
    simp only [w,sum_const,nsmul_eq_mul,mul_one_div,size] at val
    have upper : (((R.arm i).subgraph.coe.edgeSet.ncard : ℕ) : ℝ)/n≤1+err := by
      linarith [single_le_sum (fun j (_ : j∈univ) => off0 j) (mem_univ i),budget i,le_abs_self (len i-1)]
    nlinarith [(div_le_iff₀ np).mp upper]
  · intro i
    have h : 1-err≤len i := by linarith [budget i,neg_le_abs (len i-1)]
    rw [length] at h
    nlinarith [(le_div_iff₀ np).mp h]

/-- The same subgraphs satisfy the integer rank assumptions after
embedding the recovered piece as a subtree of the ambient tree. -/
theorem region_regular [Fintype W] (tree : H.IsTree) (ambient : G.IsTree) (f : H →g G)
    (inj : Function.Injective f) (R : Regions H k) {n M t : ℕ} {E : ℝ} (nM : n≤M)
    (core : ∀ x y : R.core.verts,(H.dist x.val y.val : ℝ)≤E)
    (limb : ∀ i,(((R.arm i).subgraph.coe.edgeSet.ncard : ℕ) : ℝ)≤n+E)
    (tips : ∀ i,(n:ℝ)-E≤H.dist (R.arm i).root.val (R.arm i).tip.val)
    (budget : E+((M:ℝ)-n)≤t) :
    (R.piece tree f).regular M t ∧ ∀ x y : R.core.verts,H.dist x.val y.val≤t := by
  have nm : (n:ℝ)≤M := by exact_mod_cast nM
  have bound (x y : R.core.verts) : H.dist x.val y.val≤t := by
    exact_mod_cast (show (H.dist x.val y.val : ℝ)≤t by linarith [core x y])
  refine ⟨⟨?_,?_,?_⟩,bound⟩
  · rintro _ ⟨x,hx,rfl⟩
    change G.dist (f (R.arm 0).root.val) (f x)≤t
    rw [embedding_distance ambient tree.connected f inj]
    exact bound (R.root 0) ⟨x,hx⟩
  · intro i
    change (R.arm i).subgraph.coe.edgeSet.ncard ≤ M+t
    exact_mod_cast (show (((R.arm i).subgraph.coe.edgeSet.ncard:ℕ):ℝ)≤(M:ℝ)+t by linarith [limb i])
  · intro i
    have height := dist_le_branchHeight (R.arm i).subgraph.coe (R.arm i).root (R.arm i).tip
    have metric := embedding_distance tree (R.arm i).connected.coe _ (R.arm i).subgraph.hom_injective (R.arm i).root (R.arm i).tip
    change H.dist (R.arm i).root.val (R.arm i).tip.val=_ at metric
    rw [←metric] at height
    have h : (H.dist (R.arm i).root.val (R.arm i).tip.val : ℝ)≤branchHeight (R.arm i).subgraph.coe (R.arm i).root := by exact_mod_cast height
    change M≤branchHeight (R.arm i).subgraph.coe (R.arm i).root+t
    exact_mod_cast (show (M:ℝ)≤(branchHeight (R.arm i).subgraph.coe (R.arm i).root:ℝ)+t by linarith [tips i])

end GraphBurning.StarExtraction
