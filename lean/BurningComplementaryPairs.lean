import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card

namespace GraphBurningProbe.SpinePairs

open Finset

/-- Coordinates are measured in units of eight. Complementary labels
    sum to sixteen times the midpoint. -/
def midpoint (M : ℕ) : ℕ := (M-1)/16
def lower (M : ℕ) : ℕ := (midpoint M+4)/5
def upper (M : ℕ) : ℕ := 9*midpoint M/5
def labels (M : ℕ) : Finset ℕ := (Icc (lower M) (upper M)).erase (midpoint M)
def representatives (M : ℕ) : Finset ℕ := Ico (lower M) (midpoint M)
def partner (M r : ℕ) : ℕ := 2*midpoint M-r
def pair (M r : ℕ) : Finset ℕ := {r, partner M r}

theorem mem_labels {M r : ℕ} :
    r ∈ labels M ↔ midpoint M ≤ 5*r ∧ 5*r ≤ 9*midpoint M ∧ r ≠ midpoint M := by
  simp only [labels, mem_erase, mem_Icc, lower, upper]
  omega

theorem partner_mem {M r : ℕ} (hr : r ∈ labels M) : partner M r ∈ labels M := by
  rw [mem_labels] at hr ⊢
  unfold partner
  omega

theorem partner_partner {M r : ℕ} (hr : r ∈ labels M) : partner M (partner M r) = r := by
  have h := mem_labels.mp hr
  unfold partner
  omega

theorem partner_ne {M r : ℕ} (hr : r ∈ labels M) : partner M r ≠ r := by
  have h := mem_labels.mp hr
  unfold partner
  omega

theorem representative_mem_labels {M r : ℕ} (hr : r ∈ representatives M) : r ∈ labels M := by
  change r ∈ Ico (lower M) (midpoint M) at hr
  have bounds := mem_Ico.mp hr
  rw [mem_labels]
  unfold lower at bounds
  omega

/-- Distinct representatives enumerate disjoint pairs of eligible labels. -/
theorem representatives_disjoint {M : ℕ} :
    (↑(representatives M) : Set ℕ).PairwiseDisjoint (pair M) := by
  intro r hr s hs ne
  have hrt := (mem_Ico.mp hr).2
  have hst := (mem_Ico.mp hs).2
  apply disjoint_left.mpr
  intro x hx hy
  simp only [pair, mem_insert, mem_singleton] at hx hy
  unfold partner at hx hy
  rcases hx with rfl | rfl <;> omega

theorem labels_card_lower {M : ℕ} (large : 2000000 ≤ M) :
    98*M ≤ 1000*(labels M).card := by
  have center : midpoint M ∈ Icc (lower M) (upper M) := by
    rw [mem_Icc]
    unfold lower upper
    omega
  rw [labels, card_erase_of_mem center, Nat.card_Icc]
  unfold lower upper midpoint
  omega

theorem representatives_card_lower {M : ℕ} (large : 2000000 ≤ M) :
    49*M ≤ 1000*(representatives M).card := by
  rw [representatives, Nat.card_Ico]
  unfold lower midpoint
  omega

/-- Each eligible label stays large after the common reduction, and every
    complementary pair has the same total capacity. -/
theorem radius_bounds_and_capacity {M r z : ℕ} (large : 2000000 ≤ M)
    (shift : 1000000000*z ≤ M) (hr : r ∈ labels M) :
    8*r ≤ M-1 ∧ 90*M < 1000*(8*r-z) ∧
      (2*(8*r-z)+1)+(2*(8*partner M r-z)+1) = 32*midpoint M+2-4*z := by
  have a := mem_labels.mp hr
  have b := mem_labels.mp (partner_mem hr)
  unfold partner at b ⊢
  unfold midpoint at a b ⊢
  omega

/-- A prescribed nonzero correction can exchange labels from two disjoint
    unused pairs. The used coordinates need not be closed under complementation. -/
theorem exists_exchange {M d : ℕ} (large : 2000000 ≤ M) (nonzero : 0 < d)
    (difference : 8000*d ≤ 508*M) (used : Finset ℕ) (fewUsed : 10000*used.card ≤ M) :
    ∃ r s, r = s+d ∧ r ∈ labels M ∧ s ∈ labels M ∧
      Disjoint (pair M r) (pair M s) ∧
      Disjoint (pair M r) used ∧ Disjoint (pair M s) used := by
  let blocked := used ∪ used.image (partner M)
  let excluded := (blocked ∪ blocked.image (fun r => r-d)) ∪
    {midpoint M, midpoint M-d, (2*midpoint M-d)/2}
  let choices := Icc (lower M) (upper M-d)
  have blockCount : blocked.card ≤ 2*used.card := by
    exact (card_union_le _ _).trans (by have := card_image_le (f := partner M) (s := used); omega)
  have exCount : excluded.card ≤ 4*used.card+3 := by
    have hthree : ({midpoint M, midpoint M-d, (2*midpoint M-d)/2} : Finset ℕ).card ≤ 3 :=
      (card_insert_le _ _).trans (by
        have := card_insert_le (midpoint M-d) ({(2*midpoint M-d)/2} : Finset ℕ)
        simp only [card_singleton] at this
        omega)
    have hshift := card_image_le (f := fun r : ℕ => r-d) (s := blocked)
    exact (card_union_le _ _).trans (by
      have := card_union_le blocked (blocked.image fun r => r-d)
      omega)
  have count : excluded.card < choices.card := by
    apply lt_of_le_of_lt exCount
    rw [show choices = Icc (lower M) (upper M-d) from rfl, Nat.card_Icc]
    unfold lower upper midpoint
    omega
  obtain ⟨s, hs, allowed⟩ := exists_mem_notMem_of_card_lt_card count
  let r := s+d
  have range := mem_Icc.mp hs
  have sIn : lower M ≤ s ∧ s ≤ upper M := by omega
  have rIn : lower M ≤ r ∧ r ≤ upper M := by
    have enough : d ≤ upper M := by unfold upper midpoint; omega
    dsimp [r]
    omega
  have sNot : s ∉ blocked := fun h => allowed (mem_union_left _ (mem_union_left _ h))
  have rNot : r ∉ blocked := fun h => allowed (mem_union_left _ (mem_union_right _
    (mem_image.mpr ⟨r,h,by dsimp [r]; omega⟩)))
  have exclusions : s ≠ midpoint M ∧ s ≠ midpoint M-d ∧ s ≠ (2*midpoint M-d)/2 := by
    have out : s ∉ ({midpoint M, midpoint M-d, (2*midpoint M-d)/2} : Finset ℕ) :=
      fun h => allowed (mem_union_right _ h)
    simpa only [mem_insert, mem_singleton, not_or] using out
  have hs' : s ∈ labels M := mem_erase.mpr ⟨exclusions.1, mem_Icc.mpr sIn⟩
  have hr' : r ∈ labels M := mem_erase.mpr ⟨by
    intro he
    exact exclusions.2.1 (by dsimp [r] at he; omega), mem_Icc.mpr rIn⟩
  have used_disjoint {x : ℕ} (hx : x ∈ labels M) (avoid : x ∉ blocked) :
      Disjoint (pair M x) used := by
    apply disjoint_left.mpr
    intro a ha hu
    simp only [pair, mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact avoid (mem_union_left _ hu)
    · exact avoid (mem_union_right _ (mem_image.mpr ⟨_,hu,partner_partner hx⟩))
  refine ⟨r,s,rfl,hr',hs',disjoint_left.mpr ?_,used_disjoint hr' rNot,used_disjoint hs' sNot⟩
  intro a h₁ h₂
  simp only [pair, mem_insert, mem_singleton] at h₁ h₂
  have hrBound := mem_labels.mp hr'
  have hsBound := mem_labels.mp hs'
  have crossed : r+s ≠ 2*midpoint M := fun h => exclusions.2.2 (by dsimp [r] at h; omega)
  unfold partner at h₁ h₂
  dsimp [r] at h₁ h₂ crossed
  rcases h₁ with rfl | rfl <;> omega

/-- Exchanging the two coordinates changes the capacities by opposite
    multiples of sixteen, with their original partners held fixed. -/
theorem exchange_correction {M r s d z : ℕ} (large : 2000000 ≤ M)
    (shift : 1000000000*z ≤ M) (hr : r ∈ labels M) (hs : s ∈ labels M) (diff : r=s+d) :
    (2*(8*r-z)+1) = (2*(8*s-z)+1)+16*d ∧
      (2*(8*r-z)+1)+(2*(8*partner M s-z)+1) = (32*midpoint M+2-4*z)+16*d ∧
      (2*(8*s-z)+1)+(2*(8*partner M r-z)+1)+16*d = 32*midpoint M+2-4*z := by
  have rdata := radius_bounds_and_capacity large shift hr
  have sdata := radius_bounds_and_capacity large shift hs
  omega

#print axioms labels_card_lower
#print axioms exists_exchange
#print axioms exchange_correction

end GraphBurningProbe.SpinePairs
