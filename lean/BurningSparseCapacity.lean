import BurningPathPacking
import Mathlib.Tactic

namespace GraphBurningProbe

open Finset
open scoped BigOperators

/-- The odd capacities supplied by a set of distinct radius labels. -/
def labelCapacity (S : Finset ℕ) : ℕ := ∑ r ∈ S, (2*r+1)

/-- Subtracting h from each eligible radius and discarding labels below h
    loses at most 2h units per original label. -/
theorem uniform_reduction_capacity_loss {S : Finset ℕ} (M h : ℕ)
    (labels : S ⊆ range M) :
    labelCapacity S ≤ (∑ r ∈ S.filter (fun r => h ≤ r), (2*(r-h)+1)) + 2*(h*M) := by
  have size : S.card ≤ M := (card_le_card labels).trans_eq (card_range _)
  have perLabel (r : ℕ) : 2*r+1 ≤ (if h ≤ r then 2*(r-h)+1 else 0)+2*h := by
    split <;> omega
  calc
    labelCapacity S ≤ ∑ r ∈ S, ((if h ≤ r then 2*(r-h)+1 else 0)+2*h) :=
      sum_le_sum (fun r _ => perLabel r)
    _ = (∑ r ∈ S.filter (fun r => h ≤ r), (2*(r-h)+1)) + (2*h)*S.card := by
      rw [sum_add_distrib, sum_filter, sum_const, smul_eq_mul, mul_comm S.card (2*h)]
    _ ≤ _ := Nat.add_le_add_left ((Nat.mul_le_mul_left (2*h) size).trans_eq (by ring)) _

/-- The initial capacity surplus accounts for the spine orders, attached
    edges and remainder leaves. With large total attached length it pays
    for a uniform reduction by h and leaves 32 spare units per spine. -/
theorem large_attached_branch_surplus
    {M q h X leaves branchLeaves remainderLeaves spineOrder initial reduced : ℕ}
    (fewSpines : 100000000*q ≤ M) (manyLeaves : M < 4*leaves)
    (leafCount : leaves ≤ branchLeaves+remainderLeaves+2*q)
    (branchEdges : branchLeaves ≤ X)
    (initialSurplus :
      10000*(spineOrder+X+1)+7000*remainderLeaves ≤ 10000*(initial+q)+M)
    (largeBranches : 3*(h*M) ≤ X)
    (reductionLoss : initial ≤ reduced+2*(h*M)) :
    spineOrder+32*q ≤ reduced := by omega

/-- With small total attached length, the endpoint extensions and reserved
    repair labels still leave 32 spare units per spine. -/
theorem small_attached_branch_surplus
    {M q Xend Xint leaves endLeaves intLeaves remainderLeaves spineOrder
      initial reduced extensions reservedCapacity : ℕ}
    (fewSpines : 100000000*q ≤ M) (manyLeaves : M < 4*leaves)
    (leafCount : leaves ≤ endLeaves+intLeaves+remainderLeaves+2*q)
    (branchEdges : intLeaves ≤ Xint)
    (initialSurplus :
      10000*(spineOrder+Xend+Xint+1)+7000*remainderLeaves ≤ 10000*(initial+q)+M)
    (ext : extensions+endLeaves ≤ Xend+2*q)
    (reserve : 100*reservedCapacity ≤ Xint)
    (reserveLoss : initial ≤ reduced+reservedCapacity) :
    spineOrder+extensions+32*q ≤ reduced := by omega

/-- The edge count and the strictly budgeted remainder cover give the
    initial capacity bound used in both attached-branch cases. -/
theorem initial_spine_surplus
    {M D X L q leavesR remainder available : ℕ}
    (order : M*M = 1+D+X+L)
    (availableEq : available+remainder = M*M)
    (saving : 10000*remainder+7000*leavesR ≤ 10000*L+M) :
    10000*(D+q+X+1)+7000*leavesR ≤ 10000*(available+q)+M := by omega

/-- Reserve enough distinct positive multiples of eight to repair the
    branches at internal cuts, at a cost of at most one percent of the
    interior-branch edge count. All these labels are below M/100. -/
theorem interior_branch_repair_labels {M h X : ℕ}
    (hpos : 0 < h) (height : 1000000000000000*h ≤ M) (fewEdges : X < 3*(h*M)) :
    ∃ r : Fin (300000*X/M) → ℕ, Function.Injective r ∧
      (∀ i, h ≤ r i ∧ 8 ∣ r i ∧ 100*r i < M) ∧
      100*(∑ i, (2*r i+1)) ≤ X := by
  let J := 300000*X/M
  have Mpos : 0 < M := by omega
  have reserveCount : J*M ≤ 300000*X := Nat.div_mul_le_self _ _
  have smallJ : J ≤ 900000*h := by
    apply Nat.le_of_mul_le_mul_right _ Mpos
    calc
      J*M ≤ 300000*X := reserveCount
      _ ≤ 300000*(3*(h*M)) := Nat.mul_le_mul_left _ fewEdges.le
      _ = (900000*h)*M := by ring
  let r (i : Fin J) := 8*((h+7)/8+i.val)
  have size (i : Fin J) : r i ≤ h+8*J+7 := by
    have := i.isLt
    dsimp [r]
    omega
  refine ⟨r, fun i j eq => Fin.ext (by dsimp [r] at eq; omega), ?_, ?_⟩
  · intro i
    have hi := size i
    exact ⟨by dsimp [r]; omega, dvd_mul_right _ _, by omega⟩
  · let C := 2*h+16*J+17
    have factor : 300000*100*C ≤ M := by dsimp [C]; omega
    have sumBound : (∑ i, (2*r i+1)) ≤ J*C := by
      calc
        _ ≤ ∑ _ : Fin J, C := sum_le_sum (fun i _ => by have := size i; dsimp [C]; omega)
        _ = _ := by simp
    have prod := Nat.mul_le_mul_left J factor
    have whole : (300000*100)*(J*C) ≤ 300000*X := by
      exact (show (300000*100)*(J*C) = J*(300000*100*C) by ring) ▸ prod.trans reserveCount
    exact Nat.le_of_mul_le_mul_left (by
      calc
        300000*(100*(∑ i, (2*r i+1))) ≤ 300000*(100*(J*C)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ sumBound)
        _ = (300000*100)*(J*C) := by ring
        _ ≤ 300000*X := whole) (by decide)

#print axioms uniform_reduction_capacity_loss
#print axioms large_attached_branch_surplus
#print axioms small_attached_branch_surplus
#print axioms interior_branch_repair_labels

end GraphBurningProbe
