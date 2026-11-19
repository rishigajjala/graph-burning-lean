import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Acyclic

universe u
namespace GraphBurningProbe
variable {V : Type u}

def BurnsWithin (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ center : Fin k → V, ∀ v : V, ∃ i : Fin k, G.dist (center i) v ≤ i.val

theorem burnsWithin_mono {T G : SimpleGraph V} {k : ℕ}
    (hTG : T ≤ G) (hT : T.Connected) (h : BurnsWithin T k) :
    BurnsWithin G k := by
  obtain ⟨c, cover⟩ := h
  refine ⟨c, fun v => ?_⟩
  obtain ⟨i, hi⟩ := cover v
  exact ⟨i, (SimpleGraph.Reachable.dist_anti hTG (hT (c i) v)).trans hi⟩

theorem connected_of_tree_bound {G : SimpleGraph V} {k : ℕ}
    (hG : G.Connected) (ht : ∀ T : SimpleGraph V, T.IsTree → BurnsWithin T k) :
    BurnsWithin G k := by
  obtain ⟨T, hle, hT⟩ := hG.exists_isTree_le
  exact burnsWithin_mono hle hT.connected (ht T hT)

#print axioms GraphBurningProbe.burnsWithin_mono
#print axioms GraphBurningProbe.connected_of_tree_bound
end GraphBurningProbe
