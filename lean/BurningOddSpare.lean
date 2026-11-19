import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Powerset

namespace GraphBurningProbe

open Finset

private def oddLabel (u : ℕ) : ℕ := 2*u-1

private theorem oddLabel_pos_and_bound {u m : ℕ} (hu : u ∈ Icc 1 m) :
    0 < oddLabel u ∧ oddLabel u ≤ 2*m ∧ oddLabel u % 2 = 1 := by
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hu
  unfold oddLabel
  omega

/-- A parity-matched subset of maximum capacity leaves a gap below the
    combined capacity of two labels. -/
theorem choose_odd_labels_near_capacity {m cap : ℕ} (hm : 0 < m)
    (U : Finset ℕ) (hU : U ⊆ Icc 1 m) (reserve : 2*m ≤ cap)
    (total : cap ≤ ∑ u ∈ U, oddLabel u) :
    ∃ S ⊆ U, (∑ u ∈ S, oddLabel u) ≤ cap ∧
      2 ∣ (cap - ∑ u ∈ S, oddLabel u) ∧ cap - (∑ u ∈ S, oddLabel u) < 4*m := by
  classical
  let weight (S : Finset ℕ) := ∑ u ∈ S, oddLabel u
  let candidates := (U.powerset).filter (fun S => weight S ≤ cap ∧ weight S % 2 = cap % 2)
  have candidates_nonempty : candidates.Nonempty := by
    by_cases even : cap % 2 = 0
    · exact ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp [weight,even]⟩⟩
    · have U_nonempty : U.Nonempty := by
        by_contra notNonempty
        have e : U = ∅ := not_nonempty_iff_eq_empty.mp notNonempty
        simp [e] at total
        omega
      obtain ⟨u,hu⟩ := U_nonempty
      obtain ⟨_,small,parity⟩ := oddLabel_pos_and_bound (hU hu)
      refine ⟨{u}, mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hu), ?_⟩⟩
      simp only [weight, sum_singleton]
      omega
  obtain ⟨S, hS, maximal⟩ := candidates.exists_max_image weight candidates_nonempty
  have hs : S ⊆ U := mem_powerset.mp (mem_filter.mp hS).1
  obtain ⟨hcap, hparity⟩ := (mem_filter.mp hS).2
  refine ⟨S,hs,hcap,?_,?_⟩
  · change 2 ∣ cap - weight S
    omega
  · change cap - weight S < 4*m
    by_contra! gap
    let R := U \ S
    have residual : weight R + weight S = weight U := sum_sdiff hs
    have Rlarge : 1 < R.card := by
      by_contra! card
      have hsum : weight R ≤ R.card * (2*m) := by
        simpa [weight] using
          (sum_le_sum (fun u hu => (oddLabel_pos_and_bound (hU (mem_sdiff.mp hu).1)).2.1) :
            (∑ u ∈ R, oddLabel u) ≤ ∑ _u ∈ R, 2*m)
      have hbound : weight R ≤ 2*m := hsum.trans (by
        simpa using Nat.mul_le_mul_right (2*m) card)
      change cap ≤ weight U at total
      omega
    obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp Rlarge
    obtain ⟨huU,huS⟩ := mem_sdiff.mp hu
    obtain ⟨hvU,hvS⟩ := mem_sdiff.mp hv
    obtain ⟨upos,usmall,uodd⟩ := oddLabel_pos_and_bound (hU huU)
    obtain ⟨vpos,vsmall,vodd⟩ := oddLabel_pos_and_bound (hU hvU)
    let bigger := insert u (insert v S)
    have ubig : u ∉ insert v S := by simp [huv,huS]
    have sum_bigger : weight bigger = oddLabel u + oddLabel v + weight S := by
      simp [bigger,weight,sum_insert,ubig,hvS, Nat.add_assoc]
    have bigger_mem : bigger ∈ candidates := by
      have bigger_sub : bigger ⊆ U := insert_subset_iff.mpr ⟨huU, insert_subset_iff.mpr ⟨hvU,hs⟩⟩
      refine mem_filter.mpr ⟨mem_powerset.mpr bigger_sub, ?_⟩
      rw [sum_bigger]
      omega
    have contradiction := maximal bigger bigger_mem
    omega

/-- Allocate labels to all bins except the last, leaving an even deficit
    below 4m in each. The final bin receives all unallocated labels. -/
theorem approximate_odd_assignment_of_cover (m p : ℕ) (hm : 0 < m)
    (U : Finset ℕ) (hU : U ⊆ Icc 1 m) (cap : Fin (p+1) → ℕ)
    (reserve : ∀ i, 2*m ≤ cap i)
    (total : ∑ i, cap i ≤ ∑ u ∈ U, oddLabel u) :
    ∃ (assign : ℕ → Fin (p+1)) (gap : Fin p → ℕ),
      ∀ i : Fin p, 2 ∣ gap i ∧ gap i < 4*m ∧
        (∑ u ∈ U, if assign u = i.castSucc then oddLabel u else 0) + gap i = cap i.castSucc := by
  classical
  induction p generalizing U with
  | zero => exact ⟨fun _ => 0, Fin.elim0, fun i => Fin.elim0 i⟩
  | succ p ih =>
    rw [Fin.sum_univ_succ] at total
    have room : cap 0 ≤ ∑ u ∈ U, oddLabel u := (Nat.le_add_right ..).trans total
    obtain ⟨S,hS,paid,even,close⟩ := choose_odd_labels_near_capacity hm U hU (reserve 0) room
    let R := U \ S
    have split : (∑ u ∈ R, oddLabel u) + (∑ u ∈ S, oddLabel u) = ∑ u ∈ U, oddLabel u :=
      sum_sdiff hS
    have sufficient : (∑ i : Fin (p+1), cap i.succ) ≤ ∑ u ∈ R, oddLabel u := by omega
    obtain ⟨old,oldGap,oldOK⟩ :=
      ih R (sdiff_subset.trans hU) (fun i => cap i.succ) (fun i => reserve i.succ) sufficient
    let assign (u : ℕ) : Fin (p+1+1) := if u ∈ S then 0 else (old u).succ
    let gap0 := cap 0 - ∑ u ∈ S, oddLabel u
    refine ⟨assign, Fin.cases gap0 oldGap, ?_⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · have matching : (U.filter fun u => assign u = (0 : Fin (p+1+1))) = S := by
        ext u
        by_cases h : u ∈ S
        · simp [assign,h,hS h]
        · simp [assign,h,Fin.succ_ne_zero]
      change 2 ∣ gap0 ∧ gap0 < 4*m ∧
        (∑ u ∈ U, if assign u = (0 : Fin (p+1+1)) then oddLabel u else 0) + gap0 = cap 0
      rw [← sum_filter, matching]
      exact ⟨even, close, by dsimp [gap0]; omega⟩
    · have matching :
          (U.filter fun u => assign u = j.castSucc.succ) =
            R.filter (fun u => old u = j.castSucc) := by
        ext u
        by_cases h : u ∈ S
        · simp [assign,h,R,ne_comm]
        · simp [assign,h,R]
      change 2 ∣ oldGap j ∧ oldGap j < 4*m ∧
        (∑ u ∈ U, if assign u = j.castSucc.succ then oddLabel u else 0) + oldGap j =
          cap j.castSucc.succ
      rw [← sum_filter, matching, sum_filter]
      exact oldOK j

theorem approximate_odd_assignment (m p : ℕ) (U : Finset ℕ) (hU : U ⊆ Icc 1 m)
    (enough : p+1 ≤ U.card) (cap : Fin (p+1) → ℕ) (reserve : ∀ i, 2*m*(p+1) ≤ cap i)
    (total : ∑ i, cap i = ∑ u ∈ U, (2*u-1)) :
    ∃ (assign : ℕ → Fin (p+1)) (gap : Fin p → ℕ),
      ∀ i : Fin p, 2 ∣ gap i ∧ gap i < 4*m ∧
        (∑ u ∈ U, if assign u = i.castSucc then 2*u-1 else 0) + gap i = cap i.castSucc := by
  have hn : U.Nonempty := card_pos.mp (by omega)
  obtain ⟨u,hu⟩ := hn
  have hm : 0 < m := by have := mem_Icc.mp (hU hu); omega
  exact approximate_odd_assignment_of_cover m p hm U hU cap (fun i =>
    (Nat.le_mul_of_pos_right _ (by omega)).trans (reserve i)) total.le

#print axioms approximate_odd_assignment

end GraphBurningProbe
