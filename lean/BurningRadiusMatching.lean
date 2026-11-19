import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.Archimedean.Real.Basic

namespace GraphBurning

/-- Upper tail counts suffice to assign all requests distinct labels in 1,…,M.
    A request of size zero can use any positive label. -/
theorem assign_integer_radii {I : Type*} [Fintype I]
    (request : I → ℕ) (M : ℕ)
    (count : Fintype.card I ≤ M)
    (maxSize : ∀ i, request i ≤ M)
    (tails : ∀ j ≤ M, (Finset.univ.filter fun i => j < request i).card ≤ M-j) :
    ∃ label : I → ℕ, Function.Injective label ∧
      ∀ i, 1 ≤ label i ∧ request i ≤ label i ∧ label i ≤ M := by
  classical
  let allowed (i : I) := Finset.Icc (max 1 (request i)) M
  have hall : ∀ s : Finset I, s.card ≤ (s.biUnion allowed).card := by
    intro s
    by_cases hs : s.Nonempty
    · obtain ⟨i, hi, minSize⟩ := s.exists_min_image request hs
      have hsub : allowed i ⊆ s.biUnion allowed := fun _ h => Finset.mem_biUnion.mpr ⟨i, hi, h⟩
      apply le_trans _ (Finset.card_le_card hsub)
      have hcard : (allowed i).card = M+1-max 1 (request i) := by
        simp [allowed, Nat.card_Icc]
      rw [hcard]
      by_cases hi' : request i ≤ 1
      · rw [max_eq_left hi']
        simpa using (Finset.card_le_univ s).trans count
      · rw [max_eq_right (by omega)]
        have sup : s ⊆ Finset.univ.filter (fun j => request i-1 < request j) := by
          intro j hj
          have h := minSize j hj
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        have bound := (Finset.card_le_card sup).trans (tails (request i-1) (by
          have := maxSize i
          omega))
        omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp hs]
  obtain ⟨f, hInj, hf⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective _).mp hall
  refine ⟨f, hInj, fun i => ?_⟩
  obtain ⟨small, large⟩ := Finset.mem_Icc.mp (hf i)
  exact ⟨(le_max_left _ _).trans small, (le_max_right _ _).trans small, large⟩

/-- Rounding a real request up to an integer preserves every strict
    tail at an integer threshold. -/
theorem assign_real_radii {I : Type*} [Fintype I]
    (request : I → ℝ) (M : ℕ)
    (count : Fintype.card I ≤ M)
    (maxSize : ∀ i, request i ≤ M)
    (tails : ∀ j : ℕ, j ≤ M →
      (Finset.univ.filter fun i => (j : ℝ) < request i).card ≤ M-j) :
    ∃ label : I → ℕ, Function.Injective label ∧
      ∀ i, 1 ≤ label i ∧ request i ≤ label i ∧ label i ≤ M := by
  obtain ⟨f, hinj, hf⟩ := assign_integer_radii (fun i => ⌈request i⌉₊) M count
    (fun i => Nat.ceil_le.mpr (maxSize i)) (by
      intro j hj
      simpa only [Nat.lt_ceil] using tails j hj)
  refine ⟨f, hinj, fun i => ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := hf i
  exact ⟨h₁, Nat.ceil_le.mp h₂, h₃⟩

#print axioms assign_integer_radii
#print axioms assign_real_radii

end GraphBurning
