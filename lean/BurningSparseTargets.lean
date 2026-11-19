import BurningSpineCoverTools
import BurningPathPacking

namespace GraphBurningProbe

open Finset
open scoped BigOperators
open AssignedRows InitialBlocks

namespace AssignedRows.Plan

/-- The literal, unpermuted list of labels placed on one spine. -/
noncomputable def deterministicLabels {A : Finset ℕ} {M z q : ℕ} {target : ℕ → ℕ}
    (P : Plan A M z q target) (i : Fin q) : List ℕ :=
  rowLabels M P.active P.member P.reassign (blockList A M z P.reserve P.attach) P.cut i.val

theorem deterministicLabels_accounted {A : Finset ℕ} {M z q : ℕ} {target : ℕ → ℕ}
    (P : Plan A M z q target) (w : ℕ → ℕ) :
    (∑ i, ((P.deterministicLabels i).map w).sum) = ∑ r ∈ A, w r := by
  have eq := P.exact_labels w
  rw [← Fin.sum_univ_eq_sum_range] at eq
  simp only [weight, ← Nat.cast_sum] at eq
  exact_mod_cast eq

theorem deterministicLabels_capacity {A : Finset ℕ} {M z q : ℕ} {target : ℕ → ℕ}
    (P : Plan A M z q target) (i : Fin q) :
    (target i.val : ℤ)-16 ≤ pathCapacity ((P.deterministicLabels i).map fun r => r-z) := by
  have h := (abs_le.mp (P.accuracy i.val i.isLt)).1
  change -16 ≤ weight (capacity z) (P.deterministicLabels i) - target i.val at h
  have eq : pathCapacity ((P.deterministicLabels i).map fun r => r-z) =
      ((P.deterministicLabels i).map (capacity z)).sum := by
    simp only [pathCapacity,List.map_map,Function.comp_def]
    rfl
  rw [eq]
  unfold weight at h
  omega

end AssignedRows.Plan

/-- A family of long spine orders with 32 extra units per spine fits the
    concrete complementary-pair plan. -/
theorem exists_spine_plan {M z q : ℕ} (A : Finset ℕ) (need : Fin q → ℕ)
    (large : 2000000 ≤ M) (shift : 1000000000*z ≤ M)
    (qpos : 0 < q) (few : 40000*q ≤ M)
    (eligible : pairLabels M ⊆ A) (available : ∀ r ∈ A, z ≤ r ∧ r < M)
    (long : ∀ i, 20*M ≤ need i)
    (surplus : (∑ i, need i)+32*q ≤ ∑ r ∈ A, capacity z r) :
    ∃ target : ℕ → ℕ, ∃ _P : Plan A M z q target, ∀ i : Fin q, need i+32 ≤ target i.val := by
  have budget : (∑ i, (need i+32)) ≤ ∑ r ∈ A, capacity z r := by
    simpa only [sum_add_distrib, sum_const, smul_eq_mul, card_univ, Fintype.card_fin,
      Nat.mul_comm q] using surplus
  obtain ⟨target,lo,tot⟩ := exists_spine_targets qpos (fun i => need i+32) _ budget
  have space (i : ℕ) (hi : i < q) : 3*pairCapacity M z+203*M/100 < target i := by
    have b := lo ⟨i,hi⟩
    have l := long ⟨i,hi⟩
    change need ⟨i,hi⟩+32 ≤ target i at b
    unfold pairCapacity SpinePairs.midpoint
    omega
  obtain ⟨P⟩ := plan_nonempty A target large shift few eligible available space tot
  exact ⟨target,P,lo⟩

#print axioms AssignedRows.Plan.deterministicLabels_accounted
#print axioms AssignedRows.Plan.deterministicLabels_capacity
#print axioms exists_spine_plan

end GraphBurningProbe
