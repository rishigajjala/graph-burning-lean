import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

namespace GraphBurningProbe

open Finset
open scoped BigOperators

private theorem sum_adjacent_differences {n : ℕ} (cut : Fin (n+1) → ℕ) (mono : Monotone cut) :
    (∑ i : Fin n, (cut i.succ-cut i.castSucc)) = cut (Fin.last n)-cut 0 := by
  have steps (i : Fin n) : cut i.castSucc ≤ cut i.succ := mono (by simp [Fin.le_iff_val_le_val])
  have total : cut 0 ≤ cut (Fin.last n) := mono (by simp)
  apply Int.ofNat_injective
  change ((∑ i : Fin n, (cut i.succ-cut i.castSucc) : ℕ) : ℤ) =
    ((cut (Fin.last n)-cut 0 : ℕ) : ℤ)
  have stepsInt (i : Fin n) :
      ((cut i.succ-cut i.castSucc : ℕ) : ℤ) = (cut i.succ : ℤ)-cut i.castSucc :=
    Int.ofNat_sub (steps i)
  simp only [Nat.cast_sum, stepsInt, Int.ofNat_sub total, sum_sub_distrib]
  have h₁ := Fin.sum_univ_succ (fun i => (cut i : ℤ))
  have h₂ := Fin.sum_univ_castSucc (fun i => (cut i : ℤ))
  linarith

/-- Trim both ends of every marked segment of length at least 24M.
    The retained paths are disjoint, and at most 24M edges per segment
    are lost. Framing coordinates of the retained paths carry no marks
    strictly between them. -/
theorem trim_marked_path (D M : ℕ) (Mpos : 0 < M) (marks : Finset ℕ)
    (within : ∀ x ∈ marks, x ≤ D) :
    ∃ n ≤ marks.card+1, ∃ (keep : Finset (Fin n)) (left right : Fin n → ℕ),
      (∀ i ∈ keep, 2*M ≤ left i ∧ left i+20*M ≤ right i ∧ right i+2*M ≤ D) ∧
      (∀ i ∈ keep, ∀ j ∈ keep, i < j → right i+4*M ≤ left j) ∧
      (∀ i ∈ keep, ∀ x ∈ marks, x ≤ left i-2*M ∨ right i+2*M ≤ x) ∧
      D ≤ (∑ i ∈ keep, (right i-left i)) + 24*M*n := by
  classical
  let S := insert 0 (insert D marks)
  have nonempty : S.Nonempty := ⟨0, mem_insert_self _ _⟩
  let n := S.card-1
  have sized : S.card = n+1 := by have := card_pos.mpr nonempty; dsimp [n]; omega
  let coord : Fin (n+1) ↪o ℕ := S.orderEmbOfFin sized
  have coord_mem (i : Fin (n+1)) : coord i ∈ S := orderEmbOfFin_mem S sized i
  have coord_all {x : ℕ} (hx : x ∈ S) : ∃ i, coord i = x := by
    have eq : Set.range coord = (↑S : Set ℕ) := range_orderEmbOfFin S sized
    have hx' : x ∈ (↑S : Set ℕ) := hx
    rw [← eq] at hx'
    exact hx'
  have pointRange {x : ℕ} (hx : x ∈ S) : x ≤ D := by
    rcases mem_insert.mp hx with rfl | hx
    · exact Nat.zero_le _
    rcases mem_insert.mp hx with rfl | hx
    · rfl
    exact within x hx
  have begin : coord 0 = 0 := by
    obtain ⟨i, hi⟩ := coord_all (mem_insert_self 0 (insert D marks))
    exact Nat.eq_zero_of_le_zero ((coord.monotone (show 0 ≤ i by simp)).trans_eq hi)
  have finish : coord (Fin.last n) = D := by
    obtain ⟨i, hi⟩ := coord_all (x := D) (mem_insert.mpr (Or.inr (mem_insert_self D marks)))
    exact le_antisymm (pointRange (coord_mem _)) (hi ▸ coord.monotone (Fin.le_last _))
  let width (i : Fin n) := coord i.succ-coord i.castSucc
  let keep := univ.filter fun i => 24*M ≤ width i
  let left (i : Fin n) := coord i.castSucc+2*M
  let right (i : Fin n) := coord i.succ-2*M
  have good (i : Fin n) (hi : i ∈ keep) : 24*M ≤ coord i.succ-coord i.castSucc :=
    (mem_filter.mp hi).2
  have size : n ≤ marks.card+1 := by
    have h₁ := card_insert_le 0 (insert D marks)
    have h₂ := card_insert_le D marks
    dsimp only [S, n] at *
    omega
  refine ⟨n, size, keep, left, right, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have hn := good i hi
    have hd := pointRange (coord_mem i.succ)
    dsimp [left,right]
    omega
  · intro i hi j _ hij
    have long := good i hi
    have hc : coord i.succ ≤ coord j.castSucc := coord.monotone (by
      change i.val+1 ≤ j.val
      exact hij)
    dsimp [left,right]
    omega
  · intro i hi x hx
    have hn := good i hi
    obtain ⟨j, rfl⟩ := coord_all (x := x) (mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inr hx))))
    by_cases hj : j ≤ i.castSucc
    · exact Or.inl ((coord.monotone hj).trans_eq (by dsimp [left]; omega))
    · have hj' : i.succ ≤ j := by
        change i.val+1 ≤ j.val
        change ¬ j.val ≤ i.val at hj
        omega
      exact Or.inr ((show right i+2*M ≤ coord i.succ by dsimp [right]; omega).trans
        (coord.monotone hj'))
  · have sumWidth : (∑ i : Fin n, width i) = D := by
      dsimp [width]
      rw [sum_adjacent_differences coord coord.monotone, begin, finish, Nat.sub_zero]
    have per (i : Fin n) :
        width i ≤ (if i ∈ keep then right i-left i else 0)+24*M := by
      by_cases hi : i ∈ keep
      · have hn := good i hi
        rw [if_pos hi]
        dsimp [width,right,left]
        omega
      · have hn : ¬ 24*M ≤ width i := fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)
        rw [if_neg hi]
        omega
    rw [← sumWidth]
    calc
      _ ≤ ∑ i : Fin n, ((if i ∈ keep then right i-left i else 0)+24*M) := sum_le_sum fun i _ => per i
      _ = _ := by
        simp [sum_add_distrib, mul_comm]

#print axioms trim_marked_path

end GraphBurningProbe
