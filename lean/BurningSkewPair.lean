import BurningWeightedBandTests

open Finset SimpleGraph
open GraphBurning.MetricRealization GraphBurning.OptimalSplit
open scoped Classical

namespace GraphBurning.BandTests

universe u
variable {Y : Type u} [MetricSpace Y] [Nonempty Y]

/-- A two-piece split inherits positive skew from one piece whenever the
other has enough length to use its ordinary sharp test. -/
theorem skew_of_pair (P Q : WeightedChild Y) {r L : ℝ} (rp : 0 < r)
    (pLength : 2*r ≤ P.length) (qLength : 2*r ≤ Q.length)
    (total : P.length+Q.length = L) (cover : ∀ x : Y, x ∈ P.carrier ∨ x ∈ Q.carrier)
    {d : ℝ} (dp : 0 < d) (d1 : d ≤ 1) (skew : Skew P.Model r P.length d) :
    ∃ e, 0 < e ∧ e ≤ 1 ∧ Skew Y r L e := by
  let C : Bool → WeightedChild Y := fun i => if i then P else Q
  letI : ∀ i : Bool, Nonempty (C i).Model := fun i => ⟨vertex _ (C i).root⟩
  have length (i : Bool) : 2*r ≤ (C i).length := by cases i <;> assumption
  have lp (i : Bool) : 0 < (C i).length := by linarith only [rp,length i]
  have ord (i : Bool) : Ordinary (C i).Model r (C i).length :=
    ordinary_weighted (C i).tree (C i).root (C i).weight (C i).positive
      ((C i).has_edge (lp i)) rp (length i)
  have add : (∑ i : Bool, (C i).length) = 1*L := by
    rw [Fintype.sum_bool]
    change P.length+Q.length = 1*L
    linarith only [total]
  have mult (y : Y) : (1:ℝ) ≤ ∑ i : Bool,
      if y ∈ Set.range (C i).toParent then (1:ℝ) else 0 := by
    rw [Fintype.sum_bool]
    change (1:ℝ) ≤ (if y ∈ P.carrier then 1 else 0)+(if y ∈ Q.carrier then 1 else 0)
    rcases cover y with hp|hq
    · rw [if_pos hp]
      split <;> norm_num
    · rw [if_pos hq]
      split <;> norm_num
  have Lp : 0 < L := by
    have a : 0 < P.length := lp true
    have b : 0 < Q.length := lp false
    linarith only [total,a,b]
  exact combine_with_skew (Y := Y) (Z := fun i : Bool => (C i).Model)
    (fun i => (C i).toParent) (fun i => (C i).iso) rp.le zero_lt_one Lp
    (fun i => (C i).length) (fun i => (lp i).le) add mult ord true (lp true) dp d1 skew

end GraphBurning.BandTests

#print axioms GraphBurning.BandTests.skew_of_pair
