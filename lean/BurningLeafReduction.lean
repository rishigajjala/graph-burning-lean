import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.Linarith

open scoped BigOperators

namespace GraphBurningProbe

open Finset

variable {V : Type*} [Fintype V] [Nontrivial V]
variable (T : SimpleGraph V) [DecidableRel T.Adj]

/-- In a tree without degree-two vertices, the number of edges is at most
twice the number of leaves minus three. These edges index the maximal
chains of a tree obtained by subdividing the given tree. -/
theorem reducedTree_edges_add_three_le_twice_leaves
    (ht : T.IsTree) (hred : ∀ v, T.degree v ≠ 2) :
    T.edgeFinset.card + 3 ≤ 2 * (univ.filter fun v => T.degree v = 1).card := by
  classical
  have hlocal (v : V) :
      3 ≤ T.degree v + (if T.degree v = 1 then 2 else 0) := by
    have hpos := ht.preconnected.degree_pos_of_nontrivial v
    have hne := hred v
    split <;> omega
  have hsum := sum_le_sum (s := (univ : Finset V)) fun v _ => hlocal v
  rw [sum_add_distrib, T.sum_degrees_eq_twice_card_edges, sum_const, card_univ,
    smul_eq_mul] at hsum
  have hcount : (∑ v : V, (if T.degree v = 1 then 2 else 0)) =
      (univ.filter fun v => T.degree v = 1).card * 2 := by
    rw [← sum_filter]
    simp
  rw [hcount] at hsum
  have he := ht.card_edgeFinset
  omega

/-- If the suppressed tree is given, an edge length records the number of
unit edges on its chain. On a square-order subdivision with chains shorter
than `2 * M`, the number of leaves obeys the stronger bound `M < 4 * ℓ`. -/
theorem leaf_bound_of_square_subdivision
    (ht : T.IsTree) (hred : ∀ v, T.degree v ≠ 2)
    (M : ℕ) (len : Sym2 V → ℕ)
    (hsize : (∑ e ∈ T.edgeFinset, len e) + 1 = M * M)
    (hshort : ∀ e ∈ T.edgeFinset, len e < 2 * M) :
    M < 4 * (univ.filter fun v => T.degree v = 1).card := by
  classical
  have he := reducedTree_edges_add_three_le_twice_leaves T ht hred
  have hs : (∑ e ∈ T.edgeFinset, len e) ≤ T.edgeFinset.card * (2 * M) := by
    calc
      _ ≤ ∑ _e ∈ T.edgeFinset, 2 * M := sum_le_sum fun e he => (hshort e he).le
      _ = _ := by simp
  by_contra! hfail
  have hgap : 2 * T.edgeFinset.card + 2 ≤ M := by omega
  have hmul := Nat.mul_le_mul_right M hgap
  nlinarith [show 2 ≤ M by omega]

end GraphBurningProbe
