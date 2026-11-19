import BurningPlanCutBound
import BurningCutRepair

namespace GraphBurningProbe.AssignedRows.Plan
open Finset SpinePairs InitialBlocks SpineCuts

variable {A : Finset ℕ} {M z q : ℕ} {target : ℕ → ℕ}

noncomputable def tileLabels (H : Plan A M z q target) (p : H.Outcome) (i : Fin q) :=
  (H.randomRow p i.val).reverse

noncomputable def tileRadii (H : Plan A M z q target) (p : H.Outcome) (i : Fin q) :=
  (H.tileLabels p i).map (fun r => r-z)

noncomputable def rowSize (H : Plan A M z q target) (i : Fin q) :=
  ((rowLabels M H.active H.member H.reassign H.ordinaryList H.cut i.val).map (capacity z)).sum

theorem tile_lengths (H : Plan A M z q target) (p : H.Outcome) (i : Fin q) :
    ((H.tileRadii p i).map (fun r => 2*r+1)).reverse = (H.randomRow p i.val).map (capacity z) := by
  simp [tileRadii,tileLabels,List.map_reverse,Function.comp_def,capacity]

theorem tile_capacity (H : Plan A M z q target) (large : 2000000 ≤ M) (shift : 1000000000*z ≤ M)
    (p : H.Outcome) (i : Fin q) : pathCapacity (H.tileRadii p i) = H.rowSize i := by
  have h := H.row_capacity large shift p i
  unfold weight at h
  have he := congrArg List.sum (H.tile_lengths p i)
  simp only [List.sum_reverse] at he
  change _ = ((rowLabels M H.active H.member H.reassign H.ordinaryList H.cut i.val).map (capacity z)).sum
  unfold pathCapacity
  rw [he]
  exact_mod_cast h

theorem rowSize_accuracy (H : Plan A M z q target) (i : Fin q) :
    |(H.rowSize i : ℤ) - target i.val| ≤ 16 := H.accuracy i.val i.isLt

private theorem left_tile (r : ℕ) (rs : List ℕ) :
    ∃ j : Fin (rs++[r]).length, pathBlockStart (rs++[r]) j = 0 ∧ (rs++[r]).get j = r := by
  induction rs with
  | nil => exact ⟨⟨0,by simp⟩,rfl,rfl⟩
  | cons a l ih =>
    obtain ⟨j,hw,hv⟩ := ih
    exact ⟨j.succ,hw,hv⟩

theorem tile_ends (H : Plan A M z q target) (large : 2000000 ≤ M) (shift : 1000000000*z ≤ M)
    (p : H.Outcome) (i : Fin q) :
    ∃ j k : Fin (H.tileRadii p i).length,
      pathBlockStart (H.tileRadii p i) j = 0 ∧
      180*M < 1000*(2*(H.tileRadii p i).get j+1) ∧
      pathBlockStart (H.tileRadii p i) k + 2*(H.tileRadii p i).get k + 1 = H.rowSize i ∧
      180*M < 1000*(2*(H.tileRadii p i).get k+1) := by
  obtain ⟨a,b,m,hr,ha,hb⟩ := H.randomRow_endpoints large shift p i
  rw [← H.tile_capacity large shift p i]
  let mid := m.reverse.map (fun r => r-z)
  have shape : H.tileRadii p i = (b-z)::(mid ++ [a-z]) := by
    simp [tileRadii,tileLabels,hr,mid,List.reverse_append,List.map_append]
  rw [shape]
  obtain ⟨j,hj,hv⟩ := left_tile (a-z) mid
  refine ⟨j.succ,0,hj,?_,?_,hb⟩
  · change 180*M < 1000*(2*(mid++[a-z]).get j + 1)
    rw [hv]
    exact ha
  · change pathCapacity (mid ++ [a-z]) + 2*(b-z) + 1 = 2*(b-z)+1+pathCapacity (mid ++ [a-z])
    omega

def InsideTileStart (rs : List ℕ) (x : ℕ) : Prop :=
  0<x ∧ x<pathCapacity rs ∧ ∃ j : Fin rs.length, pathBlockStart rs j=x

theorem tile_cut_bound (H : Plan A M z q target) (large : 2000000 ≤ M) (shift : 1000000000*z ≤ M)
    (bound : ∀ r ∈ A, r < M) (i : Fin q) (x : ℕ)
    [DecidablePred (fun p : H.Outcome => InsideTileStart (H.tileRadii p i) x)] :
    M*(univ.filter (fun p : H.Outcome => InsideTileStart (H.tileRadii p i) x)).card ≤
      100000*Fintype.card H.Outcome := by
  classical
  apply le_trans _ (H.row_cut_bound large shift bound i x)
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro p hp
  obtain ⟨lo,hi,j,eqn⟩ := (mem_filter.mp hp).2
  refine mem_filter.mpr ⟨mem_univ _,lo,?_,?_⟩
  · rw [← H.tile_lengths p i,List.sum_reverse]; exact hi
  · rw [← H.tile_lengths p i,← eqn]
    apply pathBlockStart_boundary

theorem tile_weights (H : Plan A M z q target) (eligible : pairLabels M ⊆ A) (p : H.Outcome)
    (w : ℕ → ℕ) : (∑ i : Fin q, ((H.tileLabels p i).map w).sum) = ∑ r ∈ A, w r := by
  have h := H.row_weights eligible p w
  simp only [weight, ← Nat.cast_sum] at h
  have hn : (∑ i ∈ range q, ((H.randomRow p i).map w).sum) = ∑ r ∈ A, w r := by exact_mod_cast h
  rw [← Fin.sum_univ_eq_sum_range] at hn
  simpa only [tileLabels,List.map_reverse,List.sum_reverse] using hn

theorem zero_tile_accounted (H : Plan A M 0 q target) (eligible : pairLabels M ⊆ A) (p : H.Outcome)
    (w : ℕ → ℕ) : (∑ i : Fin q, ((H.tileRadii p i).map w).sum) = ∑ r ∈ A, w r := by
  simpa [tileRadii] using H.tile_weights eligible p w

theorem positive_start_bound (H : Plan A M z q target) (large : 2000000 ≤ M) (shift : 1000000000*z ≤ M)
    (bound : ∀ r ∈ A, r < M) (i : Fin q) (x : ℕ)
    [DecidablePred (fun p : H.Outcome => 0 < x ∧ ∃ k : Fin (H.tileRadii p i).length,
      pathBlockStart (H.tileRadii p i) k = x)] :
    M*(univ.filter (fun p : H.Outcome => 0 < x ∧ ∃ k : Fin (H.tileRadii p i).length,
      pathBlockStart (H.tileRadii p i) k = x)).card ≤ 100000*Fintype.card H.Outcome := by
  classical
  apply le_trans _ (H.tile_cut_bound large shift bound i x)
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro p hp
  obtain ⟨lo,k,eqn⟩ := (mem_filter.mp hp).2
  have hi := pathBlock_end_le_capacity (H.tileRadii p i) k
  exact mem_filter.mpr ⟨mem_univ _,lo,by omega,k,eqn⟩

end GraphBurningProbe.AssignedRows.Plan
