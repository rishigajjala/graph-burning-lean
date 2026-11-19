import BurningMixedStarSchedule
import Mathlib.Data.Fin.Tuple.Sort

namespace GraphBurning.StarExtraction

open Finset SimpleGraph GraphBurningProbe GraphBurning.IntegerStar
variable {I : Type*}

/-- The first half of a monotone list with mean at most C has every
entry at most 2C. The estimate uses the actual cardinality of the tail. -/
theorem first_half_error {n C : ℕ} (t : Fin n → ℕ) (sorted : Monotone t)
    (total : ∑ i, t i ≤ C*n) (i : Fin n) (first : 2*i.val≤n) : t i ≤ 2*C := by
  have tail : (n-i.val)*t i ≤ ∑ j, t j := by
    calc
      (n-i.val)*t i = ∑ j ∈ Ici i, t i := by simp [Fin.card_Ici]
      _ ≤ ∑ j ∈ Ici i, t j := sum_le_sum (fun j hj => sorted (mem_Ici.mp hj))
      _ ≤ ∑ j, t j := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have mid : n ≤ 2*(n-i.val) := by omega
  have a := Nat.mul_le_mul_right (t i) mid
  have b := Nat.mul_le_mul_left 2 (tail.trans total)
  have same : (t i)*n ≤ (2*C)*n := by
    calc
      (t i)*n = n*t i := Nat.mul_comm ..
      _ ≤ 2*(n-i.val)*t i := a
      _ ≤ (2*C)*n := by simpa [Nat.mul_assoc] using b
  exact Nat.le_of_mul_le_mul_right same (by omega)

/-- Sorting gives all the rank-dependent margins, including the
transition between the bounded-error first half and the long second
half. -/
theorem order_errors {n C s L : ℕ} (t : Fin n → ℕ)
    (total : ∑ i, t i ≤ C*n) (small : ∀ i, 6*t i ≤ n) (prefixRoom : 6*C+s ≤ L) :
    ∃ π : Equiv.Perm (Fin n), ∀ i, 3*t (π i)+s ≤ L+i.val := by
  let π := Tuple.sort t
  have sorted : Monotone (fun i => t (π i)) := Tuple.monotone_sort t
  have bound : ∑ i, t (π i) ≤ C*n := (Equiv.sum_comp π t).trans_le total
  refine ⟨π,fun i => ?_⟩
  by_cases early : 2*i.val≤n
  · have h := first_half_error _ sorted bound i early
    omega
  · have h := small (π i)
    omega

/-- Choose N eligible initial pieces, then order every remaining
piece by its error. The fixed threshold 6C+s guarantees all margins
in the reordered tail. -/
theorem order_after_selection [Fintype I] (eligible : Finset I) (t : I → ℕ) {N n C s L : ℕ}
    (size : Fintype.card I=N+n) (enough : N≤eligible.card)
    (total : ∑ i, t i ≤ C*n) (small : ∀ i, 6*t i ≤ n) (space : 6*C+s ≤ L) :
    ∃ e : Fin (N+n) ≃ I,
      (∀ i : Fin N, e (Fin.castAdd n i) ∈ eligible) ∧
      ∀ j : Fin n, 3*t (e (Fin.natAdd N j))+s ≤ L+j.val := by
  classical
  obtain ⟨B,sub,bsize⟩ := Finset.exists_subset_card_eq enough
  let P : Set I := (B : Set I)
  let head : Fin N ≃ P := (Fintype.equivFinOfCardEq (by simpa [P] using bsize)).symm
  have cardP : Fintype.card P=N := by simpa [P] using bsize
  have cardC : Fintype.card (Pᶜ : Set I)=n := by
    have split := Fintype.card_congr (Equiv.sumCompl (fun i => i ∈ P))
    rw [Fintype.card_sum] at split
    change Fintype.card P+Fintype.card (Pᶜ : Set I)=Fintype.card I at split
    omega
  let back : Fin n ≃ (Pᶜ : Set I) := (Fintype.equivFinOfCardEq cardC).symm
  have tailTotal : ∑ i : Fin n, t (back i) ≤ C*n := by
    rw [back.sum_comp (fun x : (Pᶜ : Set I) => t x)]
    have bound : ∑ x : (Pᶜ : Set I), t x ≤ ∑ x : I, t x := by
      have split := (Equiv.sumCompl (fun i => i ∈ P)).sum_comp t
      rw [Fintype.sum_sum_type] at split
      exact (Nat.le_add_left _ _).trans_eq split
    exact bound.trans total
  obtain ⟨π,margin⟩ := order_errors (fun j => t (back j)) tailTotal (fun j => small _) space
  let e := (finSumFinEquiv (m := N) (n := n)).symm.trans
    ((Equiv.sumCongr head (π.trans back)).trans (Equiv.sumCompl (fun i => i ∈ P)))
  refine ⟨e,fun i => ?_,fun j => ?_⟩
  · simp [e]
    change (head i).val∈eligible
    exact sub (head i).property
  · simp [e]
    change 3*t (back (π j))+s ≤ L+j.val
    exact margin j

end GraphBurning.StarExtraction
