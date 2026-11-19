import BurningStatement
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

namespace GraphBurningProbe

open SimpleGraph
open scoped BigOperators

/-- A path walk changes the vertex coordinate by at most its length. -/
private theorem path_walk_bounds {n : ℕ} {u v : Fin n} (p : (pathGraph n).Walk u v) :
    u.val ≤ v.val + p.length ∧ v.val ≤ u.val + p.length := by
  induction p with
  | nil => simp
  | cons edge p ih =>
    have step := pathGraph_adj.mp edge
    simp only [Walk.length_cons]
    omega

private theorem path_dist_forward {n : ℕ} (u : Fin n) (d : ℕ) (hd : u.val + d < n) :
    (pathGraph n).dist u ⟨u.val + d, hd⟩ ≤ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    let w : Fin n := ⟨u.val + d, by omega⟩
    let v : Fin n := ⟨u.val + (d + 1), hd⟩
    have h₁ : (pathGraph n).dist u w ≤ d := ih (by omega)
    have h₂ : (pathGraph n).dist w v = 1 :=
      dist_eq_one_iff_adj.mpr (pathGraph_adj.mpr (Or.inl (by simp [w, v, Nat.add_assoc])))
    have h₃ := (pathGraph_preconnected n u w).dist_triangle_left v
    change (pathGraph n).dist u v ≤ d + 1
    omega

private theorem path_dist_of_le {n : ℕ} {u v : Fin n} (h : u.val ≤ v.val) :
    (pathGraph n).dist u v ≤ v.val - u.val := by
  have hd : u.val + (v.val - u.val) < n := by have := v.isLt; omega
  have he : (⟨u.val + (v.val - u.val), hd⟩ : Fin n) = v := by
    apply Fin.ext
    change u.val + (v.val - u.val) = v.val
    omega
  simpa only [he] using path_dist_forward u (v.val - u.val) hd

/-- The ball of radius r in a path consists of the coordinates within r of its center. -/
theorem path_dist_le_iff {n r : ℕ} (u v : Fin n) :
    (pathGraph n).dist u v ≤ r ↔ u.val ≤ v.val + r ∧ v.val ≤ u.val + r := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := (pathGraph_preconnected n u v).exists_walk_length_eq_dist
    have b := path_walk_bounds p
    omega
  · intro h
    rcases le_total u.val v.val with huv | hvu
    · exact (path_dist_of_le huv).trans (by omega)
    · rw [SimpleGraph.dist_comm]
      exact (path_dist_of_le hvu).trans (by omega)

private theorem sum_odd_capacities (k : ℕ) :
    (∑ i : Fin k, (2 * i.val + 1)) = k ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih]
    ring

/-- A path burned using the radius labels 0 through k-1 has order at most k². -/
theorem path_order_le_sq {n k : ℕ} (h : BurnsWithin (pathGraph n) k) : n ≤ k ^ 2 := by
  classical
  obtain ⟨c, cover⟩ := h
  let I (i : Fin k) := Finset.Icc ((c i).val - i.val) ((c i).val + i.val)
  have sub : Finset.range n ⊆ Finset.univ.biUnion I := by
    intro x hx
    let v : Fin n := ⟨x, Finset.mem_range.mp hx⟩
    obtain ⟨i, hi⟩ := cover v
    obtain ⟨h₁, h₂⟩ := (path_dist_le_iff (c i) v).mp hi
    change (c i).val ≤ x + i.val at h₁
    change x ≤ (c i).val + i.val at h₂
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_Icc.mpr ⟨by omega, h₂⟩⟩
  calc
    n = (Finset.range n).card := (Finset.card_range n).symm
    _ ≤ (Finset.univ.biUnion I).card := Finset.card_le_card sub
    _ ≤ ∑ i : Fin k, (I i).card := Finset.card_biUnion_le
    _ ≤ ∑ i : Fin k, (2 * i.val + 1) := by
      apply Finset.sum_le_sum
      intro i _
      simp only [I, Nat.card_Icc]
      omega
    _ = k ^ 2 := sum_odd_capacities k

/-- Put the center of the i-th ball at i²+i, projecting to the last vertex when necessary. -/
theorem path_burnsWithin_of_order_le_sq {n k : ℕ} (hn : 0 < n) (hk : n ≤ k ^ 2) :
    BurnsWithin (pathGraph n) k := by
  let c (i : Fin k) : Fin n := ⟨min (i.val ^ 2 + i.val) (n - 1), by omega⟩
  refine ⟨c, ?_⟩
  intro v
  let i : Fin k := ⟨v.val.sqrt, Nat.sqrt_lt'.mpr (v.isLt.trans_le hk)⟩
  refine ⟨i, (path_dist_le_iff (c i) v).mpr ?_⟩
  have lo : i.val ^ 2 ≤ v.val := Nat.sqrt_le' _
  have hi : v.val < (i.val + 1) ^ 2 := Nat.lt_succ_sqrt' _
  have step : (i.val + 1) ^ 2 = i.val ^ 2 + 2*i.val + 1 := by ring
  have hv := v.isLt
  change min (i.val ^ 2 + i.val) (n - 1) ≤ v.val + i.val ∧
    v.val ≤ min (i.val ^ 2 + i.val) (n - 1) + i.val
  omega

/-- For every nonempty path, the least feasible round count is the ceiling square root. -/
theorem path_burnsWithin_iff {n k : ℕ} (hn : 0 < n) :
    BurnsWithin (pathGraph n) k ↔ ceilSqrt n ≤ k := by
  rw [ceilSqrt_le_iff]
  exact ⟨path_order_le_sq, path_burnsWithin_of_order_le_sq hn⟩

end GraphBurningProbe
