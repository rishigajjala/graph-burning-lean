import BurningMomentSelection
import BurningMatchingThresholds

namespace GraphBurning.FourthMoment

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators

variable {Ω I : Type*} [MeasurableSpace Ω] [Finite Ω] [MeasurableSingletonClass Ω]
  [Fintype I] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Once the group counts are bounded, the fourth-moment estimates and the
    union bound give an outcome satisfying all middle-threshold tests. -/
theorem satisfies_middle_thresholds (count : I → Ω → ℝ) (above : ℕ → I → Ω → ℝ)
    {B γ : ℝ} (Bpos : 0 < B) (γpos : 0 < γ) (γle : γ ≤ 1)
    (M K : ℕ) (Kmin : 2 ≤ K)
    (cutoff : 2*((12*B^2+2*B^3)/γ^4)/((K : ℝ)-1) < 1/32)
    (bounded : ∀ i w, count i w ∈ Set.Icc 0 B)
    (boundedAbove : ∀ j i w, above j i w ∈ Set.Icc 0 (count i w))
    (countIndep : iIndepFun count μ)
    (aboveIndep : ∀ j, iIndepFun (above j) μ)
    (belowIndep : ∀ j, iIndepFun (fun i w => count i w - above j i w) μ)
    (meanCount : (∑ i, ∫ w, count i w ∂μ) ≤ (M : ℝ))
    (meanTails : ∀ j ≤ M, (∑ i, ∫ w, above j i w ∂μ) ≤
      (M : ℝ) - j - γ * min (j : ℝ) ((M : ℝ)-j)) :
    let s := (M : ℝ) - ∑ i, ∫ w, count i w ∂μ
    ∃ w, (∑ i, count i w) ≤ (M : ℝ) - s + 4*B ∧
      (∀ j : ℕ, K ≤ j → j ≤ M-K → 2*j ≤ M →
        (j : ℝ)-s ≤ ∑ i, (count i w-above j i w)) ∧
      (∀ j : ℕ, K ≤ j → j ≤ M-K → M ≤ 2*j →
        (∑ i, above j i w) ≤ (M : ℝ)-j) := by
  classical
  let N (w : Ω) : ℝ := ∑ i, count i w
  let H (j : ℕ) (w : Ω) : ℝ := ∑ i, above j i w
  let D (j : ℕ) (w : Ω) : ℝ := ∑ i, (count i w-above j i w)
  let m : ℝ := ∑ i, ∫ w, count i w ∂μ
  let mH (j : ℕ) : ℝ := ∑ i, ∫ w, above j i w ∂μ
  let mD (j : ℕ) : ℝ := ∑ i, ∫ w, (count i w-above j i w) ∂μ
  let s := (M : ℝ) - m
  let C := (12*B^2+2*B^3)/γ^4
  let good := {w | N w ≤ m+4*B}
  let high (u : ℕ) := if u ≤ M ∧ M ≤ 2*(M-u) then {w | (u : ℝ) < H (M-u) w} else ∅
  let low (j : ℕ) := if 2*j ≤ M then {w | D j w < (j : ℝ)-s} else ∅
  have nonneg : 0 ≤ C := by dsimp [C]; positivity
  have goodMass : 1/32 ≤ μ.real good := bounded_total_count_lower_mass count countIndep Bpos bounded univ
  have aboveBound (j : ℕ) (i : I) (w : Ω) : above j i w ∈ Set.Icc 0 B :=
    ⟨(boundedAbove j i w).1, (boundedAbove j i w).2.trans (bounded i w).2⟩
  have belowBound (j : ℕ) (i : I) (w : Ω) : count i w-above j i w ∈ Set.Icc 0 B :=
    ⟨sub_nonneg.mpr (boundedAbove j i w).2, by
      linarith [(boundedAbove j i w).1, (bounded i w).2]⟩
  have hiMass (u : ℕ) (hu : u ∈ Ico K (M+1)) : μ.real (high u) ≤ C/(u : ℝ)^2 := by
    have u1 : (1 : ℝ) ≤ u := by exact_mod_cast (show 1 ≤ u by have := (mem_Ico.mp hu).1; omega)
    by_cases hu' : u ≤ M ∧ M ≤ 2*(M-u)
    · dsimp only [high]
      rw [if_pos hu']
      let j := M-u
      have diff : (M : ℝ)-(j : ℝ) = u := by
        dsimp [j]
        rw [Nat.cast_sub hu'.1]
        ring
      have half : (M : ℝ)-j ≤ (j : ℝ) := by
        have w : (M : ℝ) ≤ 2*(j : ℝ) := by exact_mod_cast hu'.2
        linarith
      have mh : mH j ≤ (u : ℝ)-γ*u := by
        have base := meanTails j (show j ≤ M by omega)
        rwa [min_eq_right half, diff] at base
      let d : ℝ := u - mH j
      have margin : γ*(u : ℝ) ≤ d := by dsimp [d]; linarith
      have d0 : 0 ≤ d := (mul_nonneg γpos.le (by positivity)).trans margin
      have m0 : 0 ≤ mH j := sum_nonneg (fun i _ => integral_nonneg fun w => (aboveBound j i w).1)
      have ratio : γ*mH j ≤ 2*d := by
        have hm : mH j ≤ (u : ℝ) := by dsimp [d] at d0; linarith
        linarith [mul_le_mul_of_nonneg_left hm γpos.le]
      have est := bounded_count_fourth (above j) (aboveIndep j) (aboveBound j) univ
      have result := threshold_mass (μ := μ) (X := fun w => H j w-mH j)
        (A := {w | (u : ℝ) < H j w}) Bpos.le m0 γpos u1 margin ratio
        (fun w hw => pow_le_pow_left₀ d0 (by
          change (u : ℝ) < H j w at hw
          dsimp [d]
          linarith) 4) est
      change μ.real {w | (u : ℝ) < H j w} ≤ C/(u : ℝ)^2
      exact result.trans_eq (by dsimp [C]; ring)
    · simp [high, hu', div_nonneg nonneg (sq_nonneg (u : ℝ))]
  have lowMass (j : ℕ) (hj : j ∈ Ico K (M+1)) : μ.real (low j) ≤ C/(j : ℝ)^2 := by
    have j1 : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by have := (mem_Ico.mp hj).1; omega)
    by_cases half : 2*j ≤ M
    · dsimp only [low]
      rw [if_pos half]
      have half' : (j : ℝ) ≤ (M : ℝ)-j := by
        have w : 2*(j : ℝ) ≤ (M : ℝ) := by exact_mod_cast half
        linarith
      have subMean : mD j = m - mH j := by
        simp only [mD, m, mH, integral_sub Integrable.of_finite Integrable.of_finite,
          sum_sub_distrib]
      have md : (j : ℝ)-s+γ*j ≤ mD j := by
        have base := meanTails j (by omega)
        rw [min_eq_left half'] at base
        rw [subMean]
        dsimp [s]
        linarith
      let d : ℝ := mD j-((j : ℝ)-s)
      have margin : γ*(j : ℝ) ≤ d := by dsimp [d]; linarith
      have d0 : 0 ≤ d := (mul_nonneg γpos.le (by positivity)).trans margin
      have m0 : 0 ≤ mD j := sum_nonneg (fun i _ => integral_nonneg fun w => (belowBound j i w).1)
      have s0 : 0 ≤ s := sub_nonneg.mpr meanCount
      have ratio : γ*mD j ≤ 2*d := by
        have mle : mD j ≤ d+(j : ℝ) := by dsimp [d]; linarith
        have one : γ*d ≤ d := by nlinarith [mul_nonneg (sub_nonneg.mpr γle) d0]
        linarith [mul_le_mul_of_nonneg_left mle γpos.le]
      have est := bounded_count_fourth (fun i w => count i w-above j i w) (belowIndep j) (belowBound j) univ
      have result := threshold_mass (μ := μ) (X := fun w => D j w-mD j)
        (A := {w | D j w < (j : ℝ)-s}) Bpos.le m0 γpos j1 margin ratio
        (fun w hw => by
          change D j w < (j : ℝ)-s at hw
          rw [show (D j w - mD j)^4 = (mD j-D j w)^4 by ring]
          apply pow_le_pow_left₀ d0
          dsimp [d]
          linarith) est
      exact result.trans_eq (by dsimp [C]; ring)
    · simp [low, half, div_nonneg nonneg (sq_nonneg (j : ℝ))]
  obtain ⟨w, wg, tails⟩ := exists_outcome_avoiding_thresholds μ good high low nonneg Kmin
    (cutoff.trans_le goodMass) hiMass lowMass
  refine ⟨w, ?_, ?_, ?_⟩
  · change N w ≤ (M : ℝ)-s+4*B
    change N w ≤ m+4*B at wg
    dsimp [s]
    linarith
  · intro j lo hi half
    have hl := (tails j (mem_Ico.mpr ⟨lo, by omega⟩)).2
    change (j : ℝ)-s ≤ D j w
    simpa [low, half] using hl
  · intro j lo hi half
    have hj : j ≤ M := by omega
    have eq : M-(M-j) = j := by omega
    have ht : M-j ≤ M ∧ M ≤ 2*(M-(M-j)) := ⟨by omega, eq.symm ▸ half⟩
    have hu := (tails (M-j) (mem_Ico.mpr ⟨by omega, by omega⟩)).1
    change H j w ≤ (M : ℝ)-j
    simpa only [high, if_pos ht, Set.mem_setOf_eq, eq, not_lt, Nat.cast_sub hj] using hu

#print axioms satisfies_middle_thresholds


/-- Independent finite groups whose total mean and strict upper tails meet
    the tests admit an outcome whose requests receive distinct integer radii. -/
theorem assign_group_requests {Req : I → Ω → Type*} [∀ i w, Fintype (Req i w)]
    (request : ∀ i w, Req i w → ℕ) {B M K : ℕ} (Bpos : 0 < B)
    {γ : ℝ} (γpos : 0 < γ) (γle : γ ≤ 1) (Kmin : 2 ≤ K)
    (cutoff : 2*((12*(B : ℝ)^2+2*(B : ℝ)^3)/γ^4)/((K : ℝ)-1) < 1/32)
    (cap : ∀ i w, Fintype.card (Req i w) ≤ B)
    (sizes : ∀ i w x, request i w x ≤ M)
    (countIndep : iIndepFun (fun i w => (Fintype.card (Req i w) : ℝ)) μ)
    (aboveIndep : ∀ j : ℕ, iIndepFun (fun i w =>
      ((univ.filter fun x => j < request i w x).card : ℝ)) μ)
    (belowIndep : ∀ j : ℕ, iIndepFun (fun i w =>
      ((univ.filter fun x => request i w x ≤ j).card : ℝ)) μ)
    (meanCount : (∑ i, ∫ w, (Fintype.card (Req i w) : ℝ) ∂μ) ≤ (M : ℝ))
    (meanTails : ∀ j ≤ M,
      (∑ i, ∫ w, ((univ.filter fun x => j < request i w x).card : ℝ) ∂μ) ≤
      (M : ℝ)-j-γ * min (j : ℝ) ((M : ℝ)-j)) :
    ∃ (w : Ω) (label : (Σ i, Req i w) → ℕ), Function.Injective label ∧
      ∀ x, 1 ≤ label x ∧ request x.1 w x.2 ≤ label x ∧ label x ≤ M+4*B+2*K := by
  classical
  let count (i : I) (w : Ω) : ℝ := Fintype.card (Req i w)
  let above (j : ℕ) (i : I) (w : Ω) : ℝ := (univ.filter fun x => j < request i w x).card
  let below (j : ℕ) (i : I) (w : Ω) : ℝ := (univ.filter fun x => request i w x ≤ j).card
  have parts (j : ℕ) (i : I) (w : Ω) : count i w - above j i w = below j i w := by
    have h : (univ.filter fun x => request i w x ≤ j).card +
        (univ.filter fun x => j < request i w x).card = Fintype.card (Req i w) := by
      simpa only [not_le, card_univ] using
        (card_filter_add_card_filter_not (s := (univ : Finset (Req i w)))
          (fun x => request i w x ≤ j))
    have sum : below j i w + above j i w = count i w := by
      dsimp only [below, above, count]
      exact_mod_cast h
    linarith
  have hBelow (j : ℕ) : iIndepFun (fun i w => count i w-above j i w) μ := by
    simp only [parts]
    exact belowIndep j
  have bounded (i : I) (w : Ω) : count i w ∈ Set.Icc 0 (B : ℝ) := by
    dsimp [count]
    exact ⟨Nat.cast_nonneg _, by exact_mod_cast cap i w⟩
  have boundedAbove (j : ℕ) (i : I) (w : Ω) : above j i w ∈ Set.Icc 0 (count i w) := by
    dsimp [count, above]
    exact ⟨Nat.cast_nonneg _, by exact_mod_cast card_le_univ (univ.filter fun x => j < request i w x)⟩
  obtain ⟨w, n, l, h⟩ := satisfies_middle_thresholds count above (by exact_mod_cast Bpos)
    γpos γle M K Kmin cutoff bounded boundedAbove countIndep aboveIndep hBelow meanCount meanTails
  let s : ℝ := (M : ℝ) - ∑ i, ∫ w, count i w ∂μ
  have cases : GraphBurning.MatchingThresholds
      (fun x : Σ i, Req i w => request x.1 w x.2) M B K s := by
    refine ⟨sub_nonneg.mpr meanCount, fun x => sizes x.1 w x.2, ?_, ?_, ?_⟩
    · simpa only [Fintype.card_sigma, Nat.cast_sum] using n
    · intro j lo hi half
      rw [← univ_sigma_univ, filter_sigma' _ _ (fun i x => request i w x ≤ j),
        card_sigma, Nat.cast_sum]
      simpa only [parts, below] using l j lo hi half
    · intro j lo hi half
      rw [← univ_sigma_univ, filter_sigma' _ _ (fun i x => j < request i w x), card_sigma]
      have upper := h j lo hi half
      have hj : j ≤ M := by omega
      dsimp only [above] at upper
      rw [← Nat.cast_sub hj, ← Nat.cast_sum] at upper
      exact_mod_cast upper
  obtain ⟨label, inj, labels⟩ := cases.assign
  exact ⟨w, label, inj, labels⟩

#print axioms assign_group_requests

end GraphBurning.FourthMoment
