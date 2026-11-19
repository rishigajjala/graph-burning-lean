import SpanningTreeReduction
import Mathlib.Data.Nat.Sqrt

namespace GraphBurningProbe

/-- The least natural number whose square is at least the given order. -/
def ceilSqrt : ℕ → ℕ
  | 0 => 0
  | n + 1 => n.sqrt + 1

@[simp] theorem ceilSqrt_le_iff {n k : ℕ} : ceilSqrt n ≤ k ↔ n ≤ k ^ 2 := by
  cases n with
  | zero => simp [ceilSqrt]
  | succ n =>
    change n.sqrt < k ↔ n < k ^ 2
    exact Nat.sqrt_lt'

universe u

/-- The manuscript's large-order graph bound. The threshold is chosen before the graph. -/
def SufficientlyLargeGraphBound : Prop :=
  ∃ N : ℕ, ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
    N ≤ Fintype.card V → G.Connected → BurnsWithin G (ceilSqrt (Fintype.card V))

/-- The corresponding bound when the graph is a tree. -/
def SufficientlyLargeTreeBound : Prop :=
  ∃ N : ℕ, ∀ (V : Type u) [Fintype V] (T : SimpleGraph V),
    N ≤ Fintype.card V → T.IsTree → BurnsWithin T (ceilSqrt (Fintype.card V))

/-- The graph and tree versions imply one another with the same threshold. -/
theorem sufficientlyLargeGraphBound_iff_tree :
    SufficientlyLargeGraphBound.{u} ↔ SufficientlyLargeTreeBound.{u} := by
  constructor
  · rintro ⟨N, h⟩
    refine ⟨N, ?_⟩
    intro V _ T hN hT
    exact h V T hN hT.connected
  · rintro ⟨N, h⟩
    refine ⟨N, ?_⟩
    intro V _ G hN hG
    exact connected_of_tree_bound hG fun T hT => h V T hN hT

end GraphBurningProbe
