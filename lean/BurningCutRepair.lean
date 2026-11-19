import BurningCutBlocks
import BurningBranchRepair

namespace GraphBurningProbe.SpineCuts
open Finset

/-- In the path-block formalization the labels are read in reverse order.
Each block start is a genuine prefix boundary in that order. -/
theorem pathBlockStart_boundary (radii : List ℕ) (i : Fin radii.length) :
    Arrangement.Boundary ((radii.map (fun r => 2*r+1)).reverse) (pathBlockStart radii i) := by
  induction radii with
  | nil => exact Fin.elim0 i
  | cons r rs ih =>
    let l := (rs.map fun r => 2*r+1).reverse
    have eqn : ((r::rs).map fun r => 2*r+1).reverse = l ++ [2*r+1] := by simp [l]
    rw [eqn]
    refine Fin.cases ?_ (fun j => ?_) i
    · change Arrangement.Boundary (l++[2*r+1]) (pathCapacity rs)
      refine ⟨l.length, by simp, ?_⟩
      rw [List.take_append_of_le_length (le_refl l.length),List.take_length]
      simp [l,pathCapacity]
    · obtain ⟨k,hk,hx⟩ := ih j
      change k ≤ l.length at hk
      exact ⟨k, by simp; omega,
        by rw [List.take_append_of_le_length hk]; exact hx⟩

theorem internal_pathBlockStart_actualCut {α : Type*} {M : ℕ} (A : Arrangement α M)
    (π : Equiv.Perm α) (radii : List ℕ) (i : Fin radii.length)
    (tiling : A.intervals π = (radii.map fun r => 2*r+1).reverse)
    (inside : 0 < pathBlockStart radii i) (hupper : pathBlockStart radii i < pathCapacity radii) :
    A.ActualCut π (pathBlockStart radii i) := by
  refine ⟨inside,?_,?_⟩
  · simpa [tiling,pathCapacity] using hupper
  · rw [tiling]
    exact pathBlockStart_boundary radii i

/-- For the concrete random arrangements on all spines simultaneously, one
choice of orientations and permutation meets the branch-repair budget. -/
theorem exists_arrangement_with_few_repairs {α O I J : Type*} [Fintype α] [DecidableEq α]
    [Fintype O] [Nonempty O] [Fintype I] {M X : ℕ} (hM : 0 < M)
    (enough : M ≤ 24*(Fintype.card α-1)) (A : O → J → Arrangement α M)
    (spine : I → J) (root height : I → ℕ)
    (lengthBound : (∑ i, height i) ≤ X)
    [∀ (p : O × Equiv.Perm α) j x, Decidable ((A p.1 j).ActualCut p.2 x)] :
    ∃ p : O × Equiv.Perm α, (univ.filter fun i => ∃ x ∈ branchRiskCuts (root i) (height i),
      (A p.1 (spine i)).ActualCut p.2 x).card ≤ 300000*X/M := by
  apply exists_outcome_with_few_branch_repairs
    (fun (p : O × Equiv.Perm α) j x => (A p.1 j).ActualCut p.2 x) spine root height M X hM lengthBound
  intro j x
  exact Arrangement.actualCut_bound (fun o => A o j) x hM enough

end GraphBurningProbe.SpineCuts
