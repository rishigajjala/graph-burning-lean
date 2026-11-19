import BurningRadiusMatching
import Mathlib.Tactic.Linarith

namespace GraphBurning

open Finset

variable {I : Type*} [Fintype I]

/-- The deterministic counts used to match an outcome to radii. Both threshold tests
are confined to the middle interval. Requests exactly equal to a threshold contribute
to the lower count. -/
structure MatchingThresholds (request : I → ℕ) (P B K : ℕ) (s : ℝ) : Prop where
  nonneg : 0 ≤ s
  size : ∀ i, request i ≤ P
  count : (Fintype.card I : ℝ) ≤ P - s + 4*B
  low : ∀ j : ℕ, K ≤ j → j ≤ P-K → 2*j ≤ P →
    (j : ℝ) - s ≤ ((univ.filter fun i => request i ≤ j).card : ℝ)
  high : ∀ j : ℕ, K ≤ j → j ≤ P-K → P ≤ 2*j →
    (univ.filter fun i => j < request i).card ≤ P-j

namespace MatchingThresholds

variable {request : I → ℕ} {P B K : ℕ} {s : ℝ}

/-- The total count is bounded by the unextended budget plus the count allowance. -/
theorem count_le (h : MatchingThresholds request P B K s) :
    Fintype.card I ≤ P + 4*B := by
  have a := h.nonneg
  have b := h.count
  exact_mod_cast (by linarith : (Fintype.card I : ℝ) ≤ (P : ℝ) + 4*(B : ℝ))

/-- The two middle-interval tests imply all strict upper-tail inequalities, also when
the interval is empty. -/
theorem strict_upper_tails (h : MatchingThresholds request P B K s) (j : ℕ)
    (hj : j ≤ P+4*B+2*K) :
    (univ.filter fun i => j < request i).card ≤ P+4*B+2*K-j := by
  let H (t : ℕ) := (univ.filter fun i => t < request i).card
  change H j ≤ P+4*B+2*K-j
  have count := h.count_le
  have bounded : H j ≤ Fintype.card I := Finset.card_le_univ _
  by_cases over : P ≤ j
  · have empty : (univ.filter fun i => j < request i) = ∅ :=
      filter_eq_empty_iff.mpr fun i _ => not_lt.mpr ((h.size i).trans over)
    simp [H,empty]
  by_cases narrow : P < 2*K
  · omega
  by_cases below : j < K
  · omega
  by_cases above : P-K < j
  · have atEnd : H (P-K) ≤ P-(P-K) := h.high _ (by omega) le_rfl (by omega)
    have mono : H j ≤ H (P-K) := by
      apply Finset.card_le_card
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _, above.trans (mem_filter.mp hi).2⟩
    omega
  by_cases lower : 2*j ≤ P
  · let D := (univ.filter fun i => request i ≤ j).card
    have part : D + H j = Fintype.card I := by
      simpa [D,H,not_le] using
        (Finset.card_filter_add_card_filter_not (s := univ) (fun i => request i ≤ j))
    have a : (j : ℝ)-s ≤ D := h.low j (by omega) (by omega) lower
    have b := h.count
    have c : (D : ℝ) + H j = Fintype.card I := by exact_mod_cast part
    have d : (H j : ℝ) + j ≤ (P : ℝ) + 4*(B : ℝ) := by linarith
    have : H j + j ≤ P+4*B := by exact_mod_cast d
    omega
  · have good : H j ≤ P-j := h.high _ (by omega) (by omega) (by omega)
    omega

/-- All requests receive distinct integer radii in the extended budget. -/
theorem assign (h : MatchingThresholds request P B K s) :
    ∃ label : I → ℕ, Function.Injective label ∧
      ∀ i, 1 ≤ label i ∧ request i ≤ label i ∧ label i ≤ P+4*B+2*K := by
  apply assign_integer_radii request (P+4*B+2*K)
  · have := h.count_le
    omega
  · intro i
    have := h.size i
    omega
  · exact h.strict_upper_tails

end MatchingThresholds

/-- Rounding real requests up preserves both middle-interval tests and their strict
upper tails. -/
theorem assign_real_radii_of_middle_thresholds (request : I → ℝ) (P B K : ℕ) (s : ℝ)
    (hs : 0 ≤ s) (size : ∀ i, request i ≤ P)
    (count : (Fintype.card I : ℝ) ≤ P-s+4*B)
    (low : ∀ j : ℕ, K ≤ j → j ≤ P-K → 2*j ≤ P →
      (j : ℝ)-s ≤ ((univ.filter fun i => request i ≤ j).card : ℝ))
    (high : ∀ j : ℕ, K ≤ j → j ≤ P-K → P ≤ 2*j →
      (univ.filter fun i => (j : ℝ) < request i).card ≤ P-j) :
    ∃ label : I → ℕ, Function.Injective label ∧
      ∀ i, 1 ≤ label i ∧ request i ≤ label i ∧ label i ≤ P+4*B+2*K := by
  have h : MatchingThresholds (fun i => ⌈request i⌉₊) P B K s := by
    refine ⟨hs, fun i => Nat.ceil_le.mpr (size i), count, ?_, ?_⟩
    · simpa only [Nat.ceil_le] using low
    · simpa only [Nat.lt_ceil] using high
  obtain ⟨f, hinj, bound⟩ := h.assign
  exact ⟨f, hinj, fun i => ⟨(bound i).1, Nat.ceil_le.mp (bound i).2.1, (bound i).2.2⟩⟩

end GraphBurning
