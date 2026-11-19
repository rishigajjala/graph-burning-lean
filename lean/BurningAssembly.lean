import BurningStatement
import Mathlib.Tactic.Push

namespace GraphBurningProbe

open Finset

/-- The number of leaves of a finite simple graph. -/
noncomputable def leafCount {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical
  exact (univ.filter fun v => G.degree v = 1).card

theorem leafCount_le_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    leafCount G ≤ Fintype.card V := by
  classical
  unfold leafCount
  exact (card_le_card (filter_subset _ _)).trans_eq card_univ

/-- The square-order counterexamples in the proof of the main theorem,
indexed by their burning parameter and their exact leaf count. -/
def SquareTreeCounterexample (M ℓ : ℕ) : Prop :=
  ∃ T : SimpleGraph (Fin (M * M)), T.IsTree ∧ leafCount T = ℓ ∧ ¬ BurnsWithin T M

/-- Of the square-order counterexamples with a specified leaf count,
choose one of minimum order. If counterexamples occur arbitrarily far out
but bounded-leaf counterexamples do not, the minima are themselves
unbounded. A leaf-preserving shortening when `4 * ℓ ≤ M` then forces
every selected witness to meet the stronger leaf threshold `M < 4 * ℓ`. -/
theorem unbounded_leaf_minimal_counterexamples
    (hunbounded : ∀ K, ∃ M ℓ, K ≤ M ∧ SquareTreeCounterexample M ℓ)
    (hfew : ∀ L, ∃ N, ∀ M ℓ, N ≤ M → ℓ ≤ L → ¬ SquareTreeCounterexample M ℓ)
    (hshorten : ∀ M ℓ, SquareTreeCounterexample M ℓ → 4 * ℓ ≤ M →
      ∃ m < M, SquareTreeCounterexample m ℓ) :
    ∀ K, ∃ M ℓ, K ≤ M ∧ SquareTreeCounterexample M ℓ ∧
      (∀ m < M, ¬ SquareTreeCounterexample m ℓ) ∧ M < 4 * ℓ := by
  classical
  intro K
  obtain ⟨N, hN⟩ := hfew (K * K)
  obtain ⟨m₀, ℓ, hm₀, hbad₀⟩ := hunbounded N
  have hlarge : K * K < ℓ :=
    Nat.lt_of_not_ge fun hle => hN m₀ ℓ hm₀ hle hbad₀
  let ex : ∃ m, SquareTreeCounterexample m ℓ := ⟨m₀, hbad₀⟩
  let M := Nat.find ex
  have hbad : SquareTreeCounterexample M ℓ := Nat.find_spec ex
  have hmin : ∀ m < M, ¬ SquareTreeCounterexample m ℓ := fun _ hm => Nat.find_min ex hm
  have hsize : ℓ ≤ M * M := by
    obtain ⟨T, _, hℓ, _⟩ := hbad
    simpa [← hℓ] using leafCount_le_card T
  have hK : K ≤ M := by
    by_contra! hlt
    exact (hlarge.trans_le hsize).not_ge (Nat.mul_le_mul hlt.le hlt.le)
  refine ⟨M, ℓ, hK, hbad, hmin, ?_⟩
  by_contra! hfail
  obtain ⟨m, hm, hbad'⟩ := hshorten M ℓ hbad hfail
  exact hmin m hm hbad'

/-- The three paper inputs needed once the order has been padded to a square:
bounded leaves, leaf-preserving descent, and a cover above the leaf threshold. -/
theorem eventually_no_square_counterexamples
    (hfew : ∀ L, ∃ N, ∀ M ℓ, N ≤ M → ℓ ≤ L → ¬ SquareTreeCounterexample M ℓ)
    (hshorten : ∀ M ℓ, SquareTreeCounterexample M ℓ → 4 * ℓ ≤ M →
      ∃ m < M, SquareTreeCounterexample m ℓ)
    (hmany : ∃ K, ∀ M ℓ, K ≤ M → M < 4 * ℓ → ¬ SquareTreeCounterexample M ℓ) :
    ∃ K, ∀ M ℓ, K ≤ M → ¬ SquareTreeCounterexample M ℓ := by
  classical
  by_contra! hunbounded
  obtain ⟨K, hK⟩ := hmany
  obtain ⟨M, ℓ, hKM, hbad, _, hleaves⟩ :=
    unbounded_leaf_minimal_counterexamples hunbounded hfew hshorten K
  exact hK M ℓ hKM hleaves hbad

universe u

/-- Once leaf-extension padding is available, the preceding square-order
argument implies the actual graph theorem. The four hypotheses are
mathematical inputs and are not asserted here. -/
theorem sufficientlyLargeGraphBound_of_square_inputs
    (hpad : ∀ (V : Type u) [Fintype V] (T : SimpleGraph V), T.IsTree →
      ¬ BurnsWithin T (ceilSqrt (Fintype.card V)) →
      ∃ ℓ, SquareTreeCounterexample (ceilSqrt (Fintype.card V)) ℓ)
    (hfew : ∀ L, ∃ N, ∀ M ℓ, N ≤ M → ℓ ≤ L → ¬ SquareTreeCounterexample M ℓ)
    (hshorten : ∀ M ℓ, SquareTreeCounterexample M ℓ → 4 * ℓ ≤ M →
      ∃ m < M, SquareTreeCounterexample m ℓ)
    (hmany : ∃ K, ∀ M ℓ, K ≤ M → M < 4 * ℓ → ¬ SquareTreeCounterexample M ℓ) :
    SufficientlyLargeGraphBound.{u} := by
  classical
  apply sufficientlyLargeGraphBound_iff_tree.mpr
  obtain ⟨K, hK⟩ := eventually_no_square_counterexamples hfew hshorten hmany
  refine ⟨K ^ 2 + 1, ?_⟩
  intro V _ T hN ht
  by_contra hnot
  obtain ⟨ℓ, hbad⟩ := hpad V T ht hnot
  have horder : Fintype.card V ≤ ceilSqrt (Fintype.card V) ^ 2 :=
    ceilSqrt_le_iff.mp le_rfl
  have hlarge : K ≤ ceilSqrt (Fintype.card V) := by
    by_contra! hlt
    have hp : ceilSqrt (Fintype.card V) * ceilSqrt (Fintype.card V) ≤ K * K :=
      Nat.mul_le_mul hlt.le hlt.le
    simp only [pow_two] at horder hN
    omega
  exact hK _ ℓ hlarge hbad

end GraphBurningProbe
