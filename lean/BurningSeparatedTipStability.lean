import BurningSeparatedTipStar

open SimpleGraph GraphBurning.MetricRealization GraphBurning.TreeFourPoint
open GraphBurning.TerminalSubgraphs GraphBurning.SeparatedTipHub GraphBurning.SeparatedTipStar
open GraphBurning.GraphStarStability GraphBurning.BudgetDiscretization GraphBurning.StarStability

namespace GraphBurning.SeparatedTipStability

/-- A near-optimal packing on a fine weighted finite tree forces the star
skew bound for every finite vertex demand. The threshold depends only on
the number of marked vertices. -/
theorem skew_of_packing {V I X : Type*} {G : SimpleGraph V} [Fintype G.edgeSet]
    [Finite V] [Fintype I] [Nonempty I] [Nontrivial I] [Fintype X] [Nonempty X]
    (pc : 3 ≤ Fintype.card I) (S : Scales (Fintype.card I : ℝ))
    (tree : G.IsTree) (base : V) (w : Sym2 V → ℝ) (hw : ∀ e ∈ G.edgeSet,0 ≤ w e)
    (mark : I → V) {r μ : ℝ} (r0 : 0 < r) (μ0 : 0 ≤ μ)
    (mesh : ∀ e ∈ G.edgeSet,w e ≤ μ)
    (sep : ∀ i j, i ≠ j → 2*r ≤ weightedPathDist G w (mark i) (mark j))
    (site : X → V) (ν : X → ℝ) (nonneg : ∀ x,0 ≤ ν x) (unit : ∑ x,ν x=1) :
    let p : ℝ := Fintype.card I
    let a := ∑ e ∈ G.edgeFinset,w e
    let E := a-p*r
    let H := 2*E+μ
    let B := E+p*(2*H+μ)
    let Δ := |r-1|+|a-p|+B+2*(H+μ)
    2*H < r → Δ ≤ S.error →
    let m := metricConcentration (fun x => vertex (Region.ambient tree base w hw) (site x)) ν
    (1/(1000*p))*skew m ≤ J m 0 1-1/a := by
  classical
  intro p a E H B Δ gap error
  let D := weightedPathDist G w
  have p3 : (3 : ℝ) ≤ p := by dsimp [p]; exact_mod_cast pc
  obtain ⟨e0,h,depth,marks⟩ := exists_hub tree w hw mark r0 mesh sep
  change 0 ≤ E at e0
  have h0 : 0 ≤ H := by dsimp [H]; linarith
  obtain ⟨A,sites,apart,root,lo,hi,maxim,boundary⟩ :=
    branches tree w hw mark h h0 gap mesh sep (fun x => by simpa only [H,E,a,p,add_assoc] using depth x) marks
  obtain ⟨off,outside⟩ := remaining_budget tree w hw A base h (fun i => (sites i).2) apart boundary
  have armSum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => lo i)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at armSum
  change p*(r-(2*H+μ)) ≤ ∑ i,D (A i).root.val (A i).tip.val at armSum
  have remnant : a-(∑ i,D (A i).root.val (A i).tip.val) ≤ B := by
    dsimp only [B,E]; linarith
  have extra : 2*H+μ ≤ p*(2*H+μ) := by nlinarith [mul_nonneg (show 0 ≤ p-1 by linarith) (show 0 ≤ 2*H+μ by linarith)]
  have bLo : 2*H+μ ≤ B := by dsimp [B]; linarith
  have b0 : 0 ≤ B := by linarith
  have absr := abs_nonneg (r-1)
  have absa := abs_nonneg (a-p)
  have δ0 : 0 ≤ Δ := by dsimp only [Δ]; linarith
  have derr : |a-p| ≤ p*Δ := by
    have av : |a-p| ≤ Δ := by dsimp only [Δ]; linarith
    nlinarith [mul_nonneg (show 0 ≤ p-1 by linarith) δ0]
  have root_pair (i j : I) : D (A i).root.val (A j).root.val ≤ Δ := by
    have t := triangle_dist tree w hw (A i).root.val h (A j).root.val
    rw [symm_dist tree w hw (A i).root.val h] at t
    dsimp only [Δ,D]; linarith [root i,root j]
  have near (x : X) : ∃ i,site x ∈ (A i).subgraph.verts ∨ D (A i).root.val (site x) ≤ Δ := by
    by_cases yes : ∃ i,site x ∈ (A i).subgraph.verts
    · obtain ⟨i,hi⟩ := yes; exact ⟨i,Or.inl hi⟩
    · let i : I := Classical.choice inferInstance
      refine ⟨i,Or.inr ?_⟩
      have out := (outside (site x) (fun j hi => yes ⟨j,hi⟩)).trans remnant
      have t := triangle_dist tree w hw (A i).root.val h (site x)
      rw [symm_dist tree w hw (A i).root.val h] at t
      dsimp only [Δ,D]; linarith [root i]
  choose label labelprop using near
  have mBound : μ ≤ S.error := (show μ ≤ Δ by dsimp only [Δ]; linarith).trans error
  apply graph_star_stability pc S tree base w hw A δ0 error (fun e he => (mesh e he).trans mBound)
    derr root_pair ?_ ?_ maxim ?_ ?_ ?_ boundary label site ν nonneg unit labelprop
  · intro i
    dsimp only [Δ]
    linarith [lo i,neg_le_abs (r-1)]
  · intro i
    dsimp only [Δ]
    linarith [hi i,le_abs_self (r-1)]
  · intro i
    have le_sum := Finset.single_le_sum (f := fun j => ((A j).piece tree base w hw).offPath)
       (fun j _ => ((A j).piece tree base w hw).offPath_nonneg) (Finset.mem_univ i)
    have bnd := (le_sum.trans off).trans remnant
    dsimp only [Δ]; linarith
  · intro i j ij mem
    exact Set.disjoint_left.mp (apart ij) mem (A j).tip.property
  · intro i j ij mem
    exact (Set.disjoint_left.mp (apart ij) (A i).root.property mem).elim

#print axioms skew_of_packing
end GraphBurning.SeparatedTipStability
