import BurningSparseSampleGeometry
import BurningSparseSmallBudget
import BurningSparseUniformCase
import BurningPlanTiles

namespace GraphBurningProbe
namespace SparseSpineLayout

open SimpleGraph Finset
open AssignedRows InitialBlocks
open scoped BigOperators Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {cut : Finset (Sym2 V)} {M h : ℕ}

/-- The reserved repair labels and one shuffled tiling cover the actual
    sparse layout in the small-attachment case. -/
theorem burnsWithin_of_small_attachments (L : SparseSpineLayout G cut M h)
    (tree : G.IsTree) (large : 2000000 ≤ M) (order : Fintype.card V = M*M)
    (qpos : 0 < L.count) (few : 100000000*L.count ≤ M)
    (long : 999998*(M*M) < 1000000*L.totalLength)
    (height : 1000000000000000*h ≤ M) (leaves : M < 4*leafCount G)
    (small : L.attachedEdges.ncard < 3*(h*M)) : BurnsWithin G M := by
  classical
  obtain ⟨budget⟩ := L.prepare_small_attachment_budget tree large order qpos few long height leaves small
  let spines : Fin L.count ≃ L.SpineIndex := (Fintype.equivFinOfCardEq L.spineIndex_card).symm
  let P := budget.plan
  let row := P.tileRadii
  let cap (s : L.SpineIndex) := P.rowSize (spines.symm s)
  letI : Nonempty P.Outcome := ⟨(fun _ => false,Equiv.refl _)⟩
  have fit (s : L.SpineIndex) : L.extendedSpineOrder tree s ≤ cap s := by
    let i := spines.symm s
    have a := budget.room i
    change L.extendedSpineOrder tree (spines i)+32 ≤ budget.target i.val at a
    rw [spines.apply_symm_apply] at a
    have b := (abs_le.mp (P.rowSize_accuracy i)).1
    change -16 ≤ (cap s : ℤ)-budget.target i.val at b
    omega
  have capRow (w : P.Outcome) (i : Fin L.count) : pathCapacity (row w i) = cap (spines i) := by
    dsimp only [row,cap]
    rw [spines.symm_apply_apply]
    exact P.tile_capacity large (by omega) w i
  have accounted (w : P.Outcome) (f : ℕ → ℕ) :
      (∑ i, ((row w i).map f).sum) = ∑ r ∈ budget.available, f r :=
    P.zero_tile_accounted budget.eligible w f
  have freq (i : Fin L.count) (x : ℕ) :
      M*((univ : Finset P.Outcome).filter fun w => IsRowCut (row w i) x).card ≤
      100000*Fintype.card P.Outcome := by
    have bound := P.positive_start_bound large (by omega)
      (fun _ hr => mem_range.mp (budget.available_subset hr)) i x
    refine (Nat.mul_le_mul_left _ (card_le_card ?_)).trans bound
    intro w hw
    simp only [mem_filter,mem_univ,true_and]
    exact (mem_filter.mp hw).2
  have endpoint (w : P.Outcome) (i : Fin L.count) : ∃ j k : Fin (row w i).length,
      pathBlockStart (row w i) j = 0 ∧
      180*M < 1000*(2*(row w i).get j+1) ∧
      pathBlockStart (row w i) k+2*(row w i).get k+1 = pathCapacity (row w i) ∧
      180*M < 1000*(2*(row w i).get k+1) := by
    obtain ⟨j,k,lj,wj,rk,wk⟩ := P.tile_ends large (by omega) w i
    exact ⟨j,k,lj,wj,rk.trans (P.tile_capacity large (by omega) w i).symm,wk⟩
  refine L.cover_from_shuffled_rows tree (by omega) (by omega) spines
    budget.available budget.remainder budget.remCenter budget.available_subset ?_ ?_ budget.remCovers
    budget.repair budget.repairInjective ?_ row cap fit capRow accounted freq endpoint
  · intro k hk
    have valid := (budget.remValid k hk).2.1
    exact mem_range.mpr (by omega)
  · exact disjoint_left.mpr (fun r hr ha => budget.available_unused r ha hr)
  · intro i
    have b := budget.repairSpec i
    exact ⟨b.1,by omega,fun ha => budget.available_unreserved _ ha i rfl,budget.repair_unused i⟩

#print axioms burnsWithin_of_small_attachments

end SparseSpineLayout

/-- The sparse case of the sufficiently-large theorem, with an explicit
    threshold. A bound ν on the number of edge-disjoint long tripods
    gives a full M-round cover at square order in the many-leaf range. -/
theorem burnsWithin_of_sparse_tripods {V : Type*} [Fintype V] {G : SimpleGraph V}
    (tree : G.IsTree) (M h ν : ℕ) (large : 1000000000 ≤ M)
    (order : Fintype.card V = M*M)
    (height : 1000000000000000*h ≤ M) (few : 1000000000*ν ≤ M)
    (leaves : M < 4*leafCount G)
    (packing : ∀ k (T : Fin k → GraphBurning.Tripod G (h+1)),
      Pairwise (fun i j => Disjoint (T i).edgeSet (T j).edgeSet) → k ≤ ν) :
    BurnsWithin G M := by
  by_contra bad
  obtain ⟨cut,_,_,L,qpos,_,spines,long⟩ :=
    sparse_spine_layout_of_counterexample tree M h ν large (by omega) few packing bad
  apply bad
  by_cases big : 3*(h*M) ≤ L.attachedEdges.ncard
  · exact L.burnsWithin_of_large_attachments tree (by omega) order qpos spines long (by omega) leaves big
  · exact L.burnsWithin_of_small_attachments tree (by omega) order qpos spines long height leaves
      (lt_of_not_ge big)

#print axioms burnsWithin_of_sparse_tripods

end GraphBurningProbe
