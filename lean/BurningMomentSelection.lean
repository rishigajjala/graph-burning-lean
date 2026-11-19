import BurningFourthMoment
import Mathlib.Algebra.Order.Archimedean.Real.Basic

namespace GraphBurning.FourthMoment

open MeasureTheory Finset
open scoped BigOperators

private theorem reciprocal_square_le_difference (j : ℕ) (hj : 2 ≤ j) :
  1 / (j : ℝ)^2 ≤ 1 / ((j : ℝ)-1) - 1 / (j : ℝ) := by
  have ht : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have pos : 0 < (j : ℝ) := by linarith
  have predPos : 0 < (j : ℝ)-1 := by linarith
  apply (div_le_iff₀ (sq_pos_of_pos pos)).mpr
  calc
    1 ≤ (j : ℝ) / ((j : ℝ)-1) := (le_div_iff₀ predPos).mpr (by linarith)
    _ = (1 / ((j : ℝ)-1) - 1 / (j : ℝ)) * (j : ℝ)^2 := by field_simp; ring

private theorem reciprocal_square_sum {K N : ℕ} (hK : 2 ≤ K) (hN : K - 1 ≤ N) :
  (∑ j ∈ Ico K (N+1), 1 / (j : ℝ)^2) ≤ 1 / ((K : ℝ)-1) - 1 / (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base =>
    rw [show K - 1 + 1 = K by omega, Ico_self, sum_empty,
      Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one, sub_self]
  | succ n h ih =>
    have lo : K ≤ n + 1 := by omega
    have hi : 2 ≤ n+1 := hK.trans lo
    rw [sum_Ico_succ_top lo]
    have one := reciprocal_square_le_difference (n+1) hi
    push_cast at one ⊢
    rw [add_sub_cancel_right] at one
    linarith

private theorem reciprocal_square_sum_le {K M : ℕ} (hK : 2 ≤ K) :
  (∑ j ∈ Ico K (M+1), 1 / (j : ℝ)^2) ≤ 1 / ((K : ℝ)-1) := by
  by_cases hM : K-1 ≤ M
  · exact (reciprocal_square_sum hK hM).trans (sub_le_self _ (by positivity))
  · rw [Ico_eq_empty_of_le (by omega), sum_empty]
    have h' : (2 : ℝ) ≤ K := by exact_mod_cast hK
    exact div_nonneg zero_le_one (by linarith)

/-- A cutoff depending only on the inverse-square coefficient and the good mass. -/
theorem exists_threshold_cutoff {C p : ℝ} (boundNonneg : 0 ≤ C) (hp : 0 < p) :
    ∃ K : ℕ, 2 ≤ K ∧ 2*C/((K : ℝ)-1) < p := by
  obtain ⟨k, hk⟩ := exists_nat_gt (2*C/p+2)
  have nonneg : 0 ≤ 2*C/p := by positivity
  have Kbig : (2 : ℝ) ≤ k := by linarith
  refine ⟨k, by exact_mod_cast Kbig, ?_⟩
  apply (div_lt_iff₀ (by linarith)).mpr
  simpa only [mul_comm] using (div_lt_iff₀ hp).mp (show 2*C/p < (k : ℝ)-1 by linarith)

/-- The two families of threshold violations cannot exhaust a larger event. -/
theorem exists_outcome_avoiding_thresholds {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (good : Set Ω) (high low : ℕ → Set Ω)
    {C : ℝ} (boundNonneg : 0 ≤ C) {k M : ℕ} (K2 : 2 ≤ k)
    (eps : 2*C/((k : ℝ)-1) < μ.real good)
    (hh : ∀ j ∈ Ico k (M+1), μ.real (high j) ≤ C/(j : ℝ)^2)
    (hl : ∀ j ∈ Ico k (M+1), μ.real (low j) ≤ C/(j : ℝ)^2) :
    ∃ w ∈ good, ∀ j ∈ Ico k (M+1), w ∉ high j ∧ w ∉ low j := by
  let s := Ico k (M+1)
  let bad := ⋃ j ∈ s, high j ∪ low j
  have mass : μ.real bad ≤ 2*C/((k : ℝ)-1) := by
    calc
      μ.real bad ≤ ∑ j ∈ s, μ.real (high j ∪ low j) := measureReal_biUnion_finset_le s _
      _ ≤ ∑ j ∈ s, (2*C) * (1/(j : ℝ)^2) := by
        apply sum_le_sum
        intro j hj
        exact (measureReal_union_le _ _).trans
          ((add_le_add (hh j hj) (hl j hj)).trans_eq (by ring))
      _ = 2*C * (∑ j ∈ s, 1/(j : ℝ)^2) := by rw [mul_sum]
      _ ≤ _ := (mul_le_mul_of_nonneg_left (reciprocal_square_sum_le K2)
        (by positivity)).trans_eq (by ring)
  have notSub : ¬ good ⊆ bad := fun sub => (mass.trans_lt eps).not_ge
    (measureReal_mono sub (measure_ne_top μ bad))
  obtain ⟨w,hw,hn⟩ := Set.not_subset.mp notSub
  refine ⟨w,hw,fun j hj => ?_⟩
  exact ⟨fun inh => hn (Set.mem_iUnion₂.mpr ⟨j,hj,Or.inl inh⟩),
    fun inl => hn (Set.mem_iUnion₂.mpr ⟨j,hj,Or.inr inl⟩)⟩

#print axioms exists_outcome_avoiding_thresholds

end GraphBurning.FourthMoment
