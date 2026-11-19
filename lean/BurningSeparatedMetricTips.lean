import BurningSeparatedTipStability

open SimpleGraph GraphBurning.MetricRealization GraphBurning.TreeFourPoint
open GraphBurning.SeparatedTipHub GraphBurning.SeparatedTipStability
open GraphBurning.TerminalSubgraphs GraphBurning.GraphStarStability
open GraphBurning.BudgetDiscretization GraphBurning.StarStability

namespace GraphBurning.SeparatedMetricTips

variable {V : Type*} {G : SimpleGraph V} [Fintype G.edgeSet]

/-- Every point of the weighted realization is within one mesh of a vertex,
including in the presence of zero-weight edges. -/
theorem vertex_net (tree : G.IsTree) (base : V) (w : Sym2 V → ℝ) (hw : ∀ e ∈ G.edgeSet,0 ≤ w e)
    {μ : ℝ} (μ0 : 0 ≤ μ) (mesh : ∀ e ∈ G.edgeSet,w e ≤ μ) (x : Space (weightedSegments tree base w hw)) :
    ∃ v : V,dist x (vertex (weightedSegments tree base w hw) v) ≤ μ := by
  let T := weightedSegments tree base w hw
  obtain ⟨y,rfl⟩ := SeparationQuotient.surjective_mk x
  by_cases top : y.level=T.height y.tip
  · refine ⟨y.tip,?_⟩
    have eq : SeparationQuotient.mk y=vertex T y.tip := by
      apply congrArg SeparationQuotient.mk
      cases y with
      | mk tip level nonneg hi => simp_all
    change dist (SeparationQuotient.mk y) (vertex T y.tip) ≤ μ
    rwa [eq,_root_.dist_self]
  · have longer : y.level < weightedPathDist G w base y.tip := lt_of_le_of_ne y.le_height top
    obtain ⟨K,u,_,_,_,inside,left,right,_,split⟩ := level_cut tree w hw base y.tip y.nonneg mesh longer
    have decomposition := split y.tip inside
    have overlap : T.overlap y.tip u = T.height u := by
      change (weightedPathDist G w base y.tip+weightedPathDist G w base u-weightedPathDist G w y.tip u)/2=_
      rw [symm_dist tree w hw y.tip u]
      change _=weightedPathDist G w base u
      linarith
    refine ⟨u,?_⟩
    change y.level+T.height u-2*min y.level (min (T.height u) (T.overlap y.tip u)) ≤ μ
    rw [overlap,min_self,min_eq_left (show y.level ≤ T.height u from left.le)]
    change y.level+weightedPathDist G w base u-2*y.level ≤ μ
    linarith

/-- Move a packing from the continuum to vertices, with an additive
one-mesh loss in the packing radius. -/
theorem vertex_packing {I : Type*} (tree : G.IsTree) (base : V) (w : Sym2 V → ℝ)
    (hw : ∀ e ∈ G.edgeSet,0 ≤ w e) {r μ : ℝ} (μ0 : 0 ≤ μ) (mesh : ∀ e ∈ G.edgeSet,w e ≤ μ)
    (point : I → Space (weightedSegments tree base w hw))
    (apart : ∀ i j, i ≠ j → 2*r ≤ dist (point i) (point j)) :
    ∃ v : I → V,∀ i j, i ≠ j → 2*(r-μ) ≤ weightedPathDist G w (v i) (v j) := by
  let T := weightedSegments tree base w hw
  choose v close using fun i => vertex_net tree base w hw μ0 mesh (point i)
  refine ⟨v,fun i j ij => ?_⟩
  have tri := dist_triangle (point i) (vertex T (v i)) (point j)
  have tri' := dist_triangle (vertex T (v i)) (vertex T (v j)) (point j)
  rw [dist_comm (vertex T (v j)) (point j)] at tri'
  change ∀ i,dist (point i) (vertex T (v i)) ≤ μ at close
  rw [← weighted_vertex_dist tree base w hw]
  change 2*(r-μ) ≤ dist (vertex T (v i)) (vertex T (v j))
  linarith [apart i j ij,close i,close j]

/-- A single explicit tolerance controls marked metric separation, length
and mesh. As a consequence the arbitrary-demand star inequality holds
for every realization admitting such a near-isometric set of tips. -/
theorem skew_of_metric_tips {I X : Type*} [Finite V] [Fintype I] [Nonempty I] [Nontrivial I]
    [Fintype X] [Nonempty X] (pc : 3 ≤ Fintype.card I) (S : Scales (Fintype.card I : ℝ))
    (tree : G.IsTree) (base : V) (w : Sym2 V → ℝ) (hw : ∀ e ∈ G.edgeSet,0 ≤ w e)
    {ε : ℝ} (ε0 : 0 ≤ ε) (small : (50*((Fintype.card I : ℝ)+1)^2)*ε ≤ S.error)
    (mesh : ∀ e ∈ G.edgeSet,w e ≤ ε)
    (length : |(∑ e ∈ G.edgeFinset,w e)-(Fintype.card I : ℝ)| ≤ ε)
    (point : I → Space (weightedSegments tree base w hw))
    (apart : ∀ i j, i ≠ j → 2*(1-ε) ≤ dist (point i) (point j))
    (site : X → V) (ν : X → ℝ) (nonneg : ∀ x,0 ≤ ν x) (unit : ∑ x,ν x=1) :
    let p : ℝ := Fintype.card I
    let a := ∑ e ∈ G.edgeFinset,w e
    let m := metricConcentration (fun x => vertex (Region.ambient tree base w hw) (site x)) ν
    (1/(1000*p))*skew m ≤ J m 0 1-1/a := by
  let p : ℝ := Fintype.card I
  let a := ∑ e ∈ G.edgeFinset,w e
  let r := 1-ε-ε
  let E := a-p*r
  let H := 2*E+ε
  let B := E+p*(2*H+ε)
  change 50*(p+1)^2*ε ≤ S.error at small
  change |a-p| ≤ ε at length
  have p3 : (3:ℝ) ≤ p := by dsimp [p]; exact_mod_cast pc
  have p0 : 0 ≤ p := by linarith
  have pe : 0 ≤ p*ε := mul_nonneg p0 ε0
  have ppe : 0 ≤ p^2*ε := mul_nonneg (sq_nonneg _) ε0
  have cap := small.trans S.tiny
  have r0 : 0 < r := by dsimp [r]; nlinarith
  obtain ⟨mark,sep⟩ := vertex_packing tree base w hw ε0 mesh point apart
  apply skew_of_packing pc S tree base w hw mark r0 ε0 mesh sep site ν nonneg unit
  · change 2*H < r
    dsimp only [H,E,r]
    nlinarith [(le_abs_self (a-p)).trans length]
  · change |r-1|+|a-p|+B+2*(H+ε) ≤ S.error
    apply le_trans _ small
    have ar : |r-1| = 2*ε := by dsimp [r]; rw [abs_of_nonpos (by linarith)]; ring
    have EL : E ≤ ε+2*p*ε := by dsimp [E,r]; linarith [(le_abs_self (a-p)).trans length]
    have HL : H ≤ 3*ε+4*p*ε := by dsimp [H]; linarith
    have BL : B ≤ (ε+2*p*ε)+p*(7*ε+8*p*ε) := by
      apply add_le_add EL (mul_le_mul_of_nonneg_left (by linarith) p0)
    rw [ar]
    nlinarith

#print axioms vertex_net
#print axioms vertex_packing
#print axioms skew_of_metric_tips
end GraphBurning.SeparatedMetricTips
