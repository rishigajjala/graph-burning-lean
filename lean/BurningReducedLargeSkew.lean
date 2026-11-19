import BurningUnbalancedSkew
import BurningBalancedBranchTriple
import BurningBalancedInteriorGeometry
import BurningSkewPair
import BurningCompactRadiusGain

open SimpleGraph Finset GraphBurningProbe GraphBurning.MetricRealization GraphBurning.OptimalSplit
open scoped Classical

namespace GraphBurning.BandTests
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}
variable (tree : G.IsTree) (base : V) (w : Sym2 V → ℝ)
variable (positive : ∀ e∈G.edgeSet,0<w e) (nt : G.edgeSet.Nonempty)
local notation "Ambient" => Tree.ambientSpace tree w positive base
local notation "L" => (∑ e∈G.edgeFinset,w e)

private theorem balanced_vertex_skew {r : ℝ} (rp : 0<r) (many : 4≤leafCount G)
    (reduced : ∀ x,G.degree x ≠ 2) {v : V} (U : Finset V) (sub : U ⊆ G.neighborFinset v)
    (half : (Tree.model tree w positive nt).mass v U=L/2) (scale : 2*r≤L/2)
    (child_skew : ∀ P : WeightedChild Ambient,3≤P.leaves → P.leaves<leafCount G →
      2*r≤P.length → ∃ d,0<d ∧ d≤1 ∧ Skew P.Model r P.length d) :
    ∃ d,0<d ∧ d≤1 ∧ Skew Ambient r L d := by
  let T := Tree.model tree w positive nt
  have non (i : Bool) : (Tree.VertexSplit.side G v U i).Nonempty := by
    have eq := Tree.VertexSplit.side_half tree w positive nt U sub half i
    by_contra! empty
    rw [empty] at eq
    change (∑ e∈(∅ : Finset V),T.weight v e)=T.length/2 at eq
    rw [sum_empty] at eq
    linarith [T.length_pos]
  have a : 0<U.card := card_pos.mpr (non true)
  have b : 0<(G.neighborFinset v \ U).card := card_pos.mpr (non false)
  have nd : (G.neighborFinset v).card≠2 := reduced v
  have degree : 3≤G.degree v := by
    change 3≤(G.neighborFinset v).card
    rw [card_sdiff_of_subset sub] at b
    omega
  obtain ⟨P,profile,total,cover,j,three⟩ :=
    Tree.balanced_branch_children tree w positive nt U sub half degree many base
  have len (i : Fin 3) : 2*r≤(P i).length := scale.trans (profile i).1
  have pos (i : Fin 3) : 0<(P i).length := by linarith only [len i,rp]
  have ord (i : Fin 3) := ordinary_weighted (P i).tree (P i).root (P i).weight (P i).positive
    ((P i).has_edge (pos i)) rp (len i)
  obtain ⟨d,dp,d1,skew⟩ := child_skew (P j) three (profile j).2 (len j)
  letI : Nonempty Ambient := ⟨vertex _ base⟩
  letI : ∀ i,Nonempty (P i).Model := fun i => ⟨vertex _ (P i).root⟩
  have mult (z : Ambient) : (2:ℝ)≤∑ i,if z∈Set.range (P i).toParent then 1 else 0 := by
    obtain ⟨k,hit⟩ := cover z
    have lower (i : Fin 3) (hi : i∈(univ.erase k)) :
        (1:ℝ) ≤ if z∈Set.range (P i).toParent then 1 else 0 := by
      rw [if_pos (show z∈Set.range (P i).toParent from hit i (ne_of_mem_erase hi).symm)]
    calc
      (2:ℝ) = ∑ _∈univ.erase k,(1:ℝ) := by simp [card_erase_of_mem]
      _ ≤ ∑ i∈univ.erase k,if z∈Set.range (P i).toParent then (1:ℝ) else 0 := sum_le_sum lower
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intro i _ _; split <;> norm_num)
  exact combine_with_skew (Y:=Ambient) (Z:=fun i : Fin 3 => (P i).Model) (fun i => (P i).toParent)
    (fun i => (P i).iso) rp.le (by norm_num) T.length_pos (fun i => (P i).length)
    (fun i => (pos i).le) total mult ord j (pos j) dp d1 skew

/-- On a degree-two-suppressed tree, every large optimal split inherits
positive skew from smaller nonpath children. -/
theorem skew_of_reduced_large {r : ℝ} (rp : 0<r) (many : 4≤leafCount G)
    (reduced : ∀ x,G.degree x ≠ 2) (scale : 2*r≤(rootPiece tree base w positive nt).splitLength)
    (child_skew : ∀ P : WeightedChild Ambient,3≤P.leaves → P.leaves<leafCount G →
      2*r≤P.length → ∃ d,0<d ∧ d≤1 ∧ Skew P.Model r P.length d) :
    ∃ d,0<d ∧ d≤1 ∧ Skew Ambient r L d := by
  let C := rootPiece tree base w positive nt
  by_cases large : L/2<C.splitLength
  · exact skew_of_unbalanced tree base w positive nt rp many large scale child_skew
  have le := le_of_not_gt large
  change max C.cut (L-C.cut) ≤ L/2 at le
  have half : C.cut=L/2 := by rcases max_le_iff.mp le with ⟨l,u⟩; linarith
  have sc : 2*r≤L/2 := by
    change 2*r≤max C.cut (L-C.cut) at scale
    rw [half,max_eq_left (by linarith)] at scale
    exact scale
  have candidate : L/2∈(Tree.model tree w positive nt).candidates := half ▸ C.cut_spec.1
  rcases Tree.balanced_location tree w positive nt candidate with ⟨v,U,sub,h⟩ | ⟨a,b,ab,k,hk,kw,h⟩
  · exact balanced_vertex_skew tree base w positive nt rp many reduced U sub h sc child_skew
  obtain ⟨P,Q,total,lp,lq,cover,kind⟩ := Tree.EdgeSplit.classification_split tree reduced ab w positive
    hk kw h many base rp (by linarith)
  letI : Nonempty Ambient := ⟨vertex _ base⟩
  letI : Nonempty P.Model := ⟨vertex _ P.root⟩
  obtain ⟨d,dp,d1,skew⟩ : ∃ d,0<d ∧ d≤1 ∧ Skew P.Model r P.length d := by
    rcases kind with ⟨m,less⟩ | ⟨_,c,ρ,nn,sr,hit⟩
    · exact child_skew P m less lp
    · exact skew_of_improved rp (improved_of_covering_radius P.tree P.root P.weight P.positive
        (P.has_edge (by linarith)) nn sr lp c hit)
  exact skew_of_pair P Q rp lp lq total cover dp d1 skew

#print axioms skew_of_reduced_large
end GraphBurning.BandTests
