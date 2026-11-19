import BurningCutWindow
import Mathlib.Data.Fintype.Perm

namespace GraphBurningProbe.SpineCuts
open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Permutations placing a given pair at a designated position. -/
def firstFiber (i a : α) : Finset (Equiv.Perm α) := univ.filter fun π => π i = a

/-- Joint exposure of a first value and the value at a second, different position. -/
def secondFiber (i a j b : α) := (firstFiber i a).filter fun π => π j = b

omit [Fintype α] in
private theorem swap_twice (p : Equiv.Perm α) (a b : α) :
    (p.trans (Equiv.swap a b)).trans (Equiv.swap a b) = p := by
  ext x
  simp

theorem firstFiber_card_eq (i a b : α) : (firstFiber i a).card = (firstFiber i b).card := by
  refine card_bij' (fun π _ => π.trans (Equiv.swap a b)) (fun π _ => π.trans (Equiv.swap a b)) ?_ ?_ (fun π _ => swap_twice π a b) (fun π _ => swap_twice π a b)
  · intro π hp
    simp [firstFiber, (mem_filter.mp hp).2]
  · intro π hp
    simp [firstFiber, (mem_filter.mp hp).2]

theorem secondFiber_card_eq (i a j b c : α) (hb : b ≠ a) (hc : c ≠ a) :
    (secondFiber i a j b).card = (secondFiber i a j c).card := by
  have hfix := Equiv.swap_apply_of_ne_of_ne hb.symm hc.symm
  refine card_bij' (fun π _ => π.trans (Equiv.swap b c)) (fun π _ => π.trans (Equiv.swap b c)) ?_ ?_ (fun π _ => swap_twice π b c) (fun π _ => swap_twice π b c)
  · intro π hp
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hp
    simp [secondFiber,firstFiber,(mem_filter.mp h₁).2,h₂,hfix]
  · intro π hp
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hp
    simp [secondFiber,firstFiber,(mem_filter.mp h₁).2,h₂,hfix]

theorem firstFiber_exact (i a : α) :
    Fintype.card α * (firstFiber i a).card = Fintype.card (Equiv.Perm α) := by
  have part := card_eq_sum_card_fiberwise (s := (univ : Finset (Equiv.Perm α))) (t := univ)
    (f := fun π => π i) (fun _ _ => mem_univ _)
  rw [card_univ] at part
  calc
    _ = ∑ _x : α, (firstFiber i a).card := by simp
    _ = ∑ x : α, (firstFiber i x).card := sum_congr rfl (fun x _ => firstFiber_card_eq ..)
    _ = _ := part.symm

theorem secondFiber_exact (i a j b : α) (hj : j ≠ i) (hb : b ≠ a) :
    (Fintype.card α-1) * (secondFiber i a j b).card = (firstFiber i a).card := by
  have part := card_eq_sum_card_fiberwise (s := firstFiber i a) (t := univ.erase a)
    (f := fun π => π j) (by
      intro π hp
      apply mem_erase.mpr
      refine ⟨?_,mem_univ _⟩
      intro eqn
      exact hj (π.injective (eqn.trans ((mem_filter.mp hp).2).symm)))
  calc
    _ = ∑ _x ∈ univ.erase a, (secondFiber i a j b).card := by simp
    _ = ∑ x ∈ univ.erase a, (secondFiber i a j x).card :=
      sum_congr rfl (fun x hx => secondFiber_card_eq i a j b x hb (mem_erase.mp hx).1)
    _ = _ := part.symm

/-- Conditional bound also permits an impossible request for the first value
at a different position. -/
theorem secondFiber_le (i a j b : α) (hj : j ≠ i) :
    (Fintype.card α-1) * (secondFiber i a j b).card ≤ (firstFiber i a).card := by
  by_cases hb : b = a
  · subst b
    have empty : secondFiber i a j a = ∅ := eq_empty_iff_forall_notMem.mpr (by
      intro π hp
      obtain ⟨h1,h2⟩ := mem_filter.mp hp
      exact hj (π.injective (h2.trans ((mem_filter.mp h1).2).symm)))
    simp [empty]
  · exact (secondFiber_exact i a j b hj hb).le

/-- Bound a union of two kinds of cuts. At most 4100 first pair values can
hit a fixed offset. For every other first value, any remaining successful
permutation must assign a single prescribed value at a single different position. -/
theorem permutation_cut_bound (first : α) (M : ℕ) (enough : M ≤ 24*(Fintype.card α-1))
    (bad : Finset α) (few : bad.card ≤ 4100) (cut : Equiv.Perm α → Prop) [DecidablePred cut]
    (cond : ∀ a ∉ bad,
      (∀ π : Equiv.Perm α, π first = a → ¬ cut π) ∨
      ∃ j b : α, j ≠ first ∧ ∀ π : Equiv.Perm α, π first = a → cut π → π j = b) :
    M*(univ.filter cut).card ≤ 100000*Fintype.card (Equiv.Perm α) := by
  classical
  let events := univ.filter cut
  let row (a : α) := events.filter fun π => π first = a
  let F := (firstFiber first first).card
  have fcard (a : α) : (firstFiber first a).card = F := firstFiber_card_eq first a first
  have total : (∑ a : α, (row a).card) = events.card :=
    (card_eq_sum_card_fiberwise (s := events) (t := univ) (f := fun π => π first)
      (fun _ _ => mem_univ _)).symm
  have rowBound (a : α) :
      M*(row a).card ≤ (if a ∈ bad then M*F else 0) + 24*F := by
    by_cases ha : a ∈ bad
    · rw [if_pos ha]
      have sub : row a ⊆ firstFiber first a := fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
      have hle := card_le_card sub
      rw [fcard] at hle
      exact (Nat.mul_le_mul_left M hle).trans (by omega)
    · rw [if_neg ha, zero_add]
      rcases cond a ha with h | ⟨j,b,hj,h⟩
      · have he : row a = ∅ := eq_empty_iff_forall_notMem.mpr (by
          intro π hp
          obtain ⟨he,hval⟩ := mem_filter.mp hp
          exact h π hval (mem_filter.mp he).2)
        simp [he]
      · have sub : row a ⊆ secondFiber first a j b := by
          intro π hp
          obtain ⟨he,hval⟩ := mem_filter.mp hp
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hval⟩, h π hval (mem_filter.mp he).2⟩
        have hle := secondFiber_le first a j b hj
        rw [fcard] at hle
        calc
          _ ≤ (24*(Fintype.card α-1))*(secondFiber first a j b).card :=
            Nat.mul_le_mul enough (card_le_card sub)
          _ = 24*((Fintype.card α-1)*(secondFiber first a j b).card) := Nat.mul_assoc .. 
          _ ≤ _ := Nat.mul_le_mul_left _ hle
  have sumRows := sum_le_sum (s := (univ : Finset α)) fun a _ => rowBound a
  rw [← mul_sum, total, sum_add_distrib] at sumRows
  have direct : (∑ a : α, if a∈bad then M*F else 0) = bad.card*(M*F) := by
    rw [← sum_filter]
    simp
  rw [direct, sum_const, card_univ, smul_eq_mul] at sumRows
  have prob := firstFiber_exact first first
  change Fintype.card α * F = Fintype.card (Equiv.Perm α) at prob
  have hM : M ≤ 24*Fintype.card α := by omega
  have sub := Nat.mul_le_mul few (Nat.mul_le_mul_right F hM)
  change M*events.card ≤ _
  calc
    _ ≤ bad.card*(M*F) + Fintype.card α*(24*F) := sumRows
    _ ≤ 4100*((24*Fintype.card α)*F) + Fintype.card α*(24*F) := Nat.add_le_add_right sub _
    _ = 98424*(Fintype.card α*F) := by ring
    _ ≤ _ := by rw [prob]; omega

end GraphBurningProbe.SpineCuts
