import Mathlib.Tactic

namespace GraphBurning.StarExtraction

open Finset
variable {I J : Type*} [Fintype I] [Fintype J]

/-- The exact surplus identity used before selecting pieces at or
below the average arm length. -/
theorem excess_budget (edges arms : I → ℕ) (exceptional : J → ℕ) {M e K : ℕ} {a : ℤ}
    (armTotal : (∑ i, (arms i : ℤ))+e=(M : ℤ)+a)
    (unit : (K : ℤ)=(M : ℤ)-a)
    (order : (∑ i, (edges i : ℤ))+(∑ j, (exceptional j : ℤ)) ≤ (M : ℤ)^2-1) :
    ∑ i, ((edges i : ℤ)-arms i*K) ≤ (e : ℤ)*M-∑ j, (exceptional j : ℤ)+a*(a-e)-1 := by
  rw [sum_sub_distrib,←sum_mul,unit]
  have p : ∑ i, (arms i : ℤ)=(M : ℤ)+a-e := by omega
  rw [p]
  nlinarith

/-- The integer gap of one for all positive surpluses forces many
nonpositive values whenever their total is small. -/
theorem count_nonpositive (z : I → ℤ) (B : ℕ) (floor : ∀ i, -(B : ℤ)≤z i) :
    (Fintype.card I : ℤ)-(B+1 : ℤ)*(univ.filter fun i => z i≤0).card ≤ ∑ i, z i := by
  classical
  have point (i : I) : 1-(if z i≤0 then (B+1 : ℤ) else 0) ≤ z i := by
    have h := floor i
    split <;> omega
  have total := sum_le_sum (s := univ) (fun i _ => point i)
  rw [sum_sub_distrib,←sum_filter] at total
  simpa [mul_comm] using total

theorem count_negative (z : I → ℤ) (B : ℕ) (floor : ∀ i, -(B : ℤ)≤z i) :
    -(B : ℤ)*(univ.filter fun i => z i<0).card ≤ ∑ i, z i := by
  classical
  have point (i : I) : (if z i<0 then -(B : ℤ) else 0) ≤ z i := by
    have h := floor i
    split <;> omega
  have total := sum_le_sum (s := univ) (fun i _ => point i)
  rw [←sum_filter] at total
  simpa [mul_comm] using total

/-- Intersecting with the bounded-error pieces loses at most the total
error divided by W+1, with integer rounding. -/
theorem loss_at_error_cutoff (P : Finset I) (error : I → ℕ) (W : ℕ) :
    P.card ≤ (P.filter fun i => error i≤W).card+(∑ i, error i)/(W+1) := by
  classical
  let bad := P.filter fun i => ¬error i≤W
  have paid : bad.card*(W+1) ≤ ∑ i, error i := by
    calc
      bad.card*(W+1) = ∑ _i ∈ bad, (W+1) := by simp
      _ ≤ ∑ i ∈ bad, error i := sum_le_sum (fun i hi => by have h : ¬error i≤W := (mem_filter.mp hi).2; omega)
      _ ≤ ∑ i, error i := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have divided := (Nat.le_div_iff_mul_le (show 0<W+1 by omega)).mpr paid
  have split := card_filter_add_card_filter_not (s := P) (fun i => error i≤W)
  change (P.filter fun i => error i≤W).card+bad.card=P.card at split
  omega

/-- Extract N bounded-error pieces with nonpositive surplus from the
aggregate error and the exceptional-free surplus inequality. -/
theorem select_nonpositive (z : I → ℤ) (error : I → ℕ) {N W B : ℕ} {C : ℤ}
    (floor : ∀ i, -(B : ℤ)≤z i) (surplus : ∑ i, z i≤C)
    (room : C+(B+1 : ℤ)*(N+(∑ i, error i)/(W+1) : ℕ) ≤ Fintype.card I) :
    N ≤ (univ.filter fun i => z i≤0 ∧ error i≤W).card := by
  classical
  let low := univ.filter fun i => z i≤0
  have lower := count_nonpositive z B floor
  change (Fintype.card I : ℤ)-(B+1 : ℤ)*low.card ≤ _ at lower
  have many : N+(∑ i, error i)/(W+1) ≤ low.card := by
    by_contra! few
    have h : (low.card : ℤ) < (N+(∑ i, error i)/(W+1) : ℕ) := by exact_mod_cast few
    have scaled := mul_lt_mul_of_pos_left h (show 0<(B+1 : ℤ) by positivity)
    linarith
  have loss := loss_at_error_cutoff low error W
  have eq : low.filter (fun i => error i≤W) = univ.filter (fun i => z i≤0 ∧ error i≤W) := by
    ext i; simp [low]
  rw [eq] at loss
  omega

/-- Strictly negative total surplus supplies bounded-error pieces with
strictly negative surplus, the case used in the presence of exceptions. -/
theorem select_negative (z : I → ℤ) (error : I → ℕ) {N W B : ℕ} (positive : 0<B)
    (floor : ∀ i, -(B : ℤ)≤z i)
    (surplus : ∑ i, z i ≤ -(B : ℤ)*(N+(∑ i, error i)/(W+1) : ℕ)) :
    N ≤ (univ.filter fun i => z i<0 ∧ error i≤W).card := by
  classical
  let low := univ.filter fun i => z i<0
  have lower := count_negative z B floor
  change -(B : ℤ)*low.card ≤ _ at lower
  have many : N+(∑ i, error i)/(W+1) ≤ low.card := by
    by_contra! few
    have h : (low.card : ℤ) < (N+(∑ i, error i)/(W+1) : ℕ) := by exact_mod_cast few
    have scaled := mul_lt_mul_of_pos_left h (show 0<(B : ℤ) by exact_mod_cast positive)
    linarith
  have loss := loss_at_error_cutoff low error W
  have eq : low.filter (fun i => error i≤W) = univ.filter (fun i => z i<0 ∧ error i≤W) := by
    ext i; simp [low]
  rw [eq] at loss
  omega

end GraphBurning.StarExtraction
