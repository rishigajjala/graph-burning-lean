import BurningTerminalPaths
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

namespace GraphBurningProbe

open Finset

private def thresholdStages (next : ℕ → ℕ) (base : ℕ) : ℕ → ℕ
  | 0 => base
  | k+1 => next (thresholdStages next base k)

/-- One of n+1 successive gaps contains none of the n chain lengths.
    The thresholds can grow as fast as needed to absorb each short part. -/
theorem gap_in_finite_lengths {I : Type*} [Fintype I] (len : I → ℕ) (next : ℕ → ℕ)
    (progress : ∀ s, s ≤ next s) (base : ℕ) :
    ∃ s ≤ thresholdStages next base (Fintype.card I), base ≤ s ∧
      ∀ i, len i ≤ s ∨ next s ≤ len i := by
  classical
  let stage := thresholdStages next base
  have mono : Monotone stage := monotone_nat_of_le_succ (fun j => progress (stage j))
  have gap : ∃ j : Fin (Fintype.card I+1), ∀ i, len i ≤ stage j.val ∨
      stage (j.val+1) ≤ len i := by
    by_contra missing
    push Not at missing
    choose w hit using missing
    have inj : Function.Injective w := by
      intro j k eq
      apply Fin.ext
      by_contra ne
      rcases lt_or_gt_of_ne ne with less | greater
      · have ordered := mono (show j.val+1 ≤ k.val by omega)
        have h1 := (hit j).2
        have h2 := (hit k).1
        rw [eq] at h1
        omega
      · have ordered := mono (show k.val+1 ≤ j.val by omega)
        have h1 := (hit k).2
        have h2 := (hit j).1
        rw [← eq] at h1
        omega
    have card := Fintype.card_le_of_injective _ inj
    rw [Fintype.card_fin] at card
    omega
  obtain ⟨j, sep⟩ := gap
  exact ⟨stage j.val, mono (Nat.le_of_lt_succ j.isLt), mono (Nat.zero_le _), sep⟩

/-- A component with more than h² vertices requires a label at least h,
    since the total capacity of smaller, distinct labels is h². -/
theorem exists_large_radius_for_capacity (S : Finset ℕ) (h : ℕ)
    (large : h^2 < ∑ r ∈ S, (2*r+1)) : ∃ r ∈ S, h ≤ r := by
  classical
  have sum_odd (k : ℕ) : ∑ r ∈ range k, (2*r+1) = k^2 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, ih]
      nlinarith
  by_contra missed
  push Not at missed
  have included : S ⊆ range h := fun r hr => mem_range.mpr (missed r hr)
  have small := sum_le_sum_of_subset included (f := fun r : ℕ => 2*r+1)
  rw [sum_odd] at small
  omega

#print axioms gap_in_finite_lengths
#print axioms exists_large_radius_for_capacity


/-- For at most q chain lengths, sufficiently large total length guarantees
    a gap between short and long chains and a long chain to split.
    Each half of every long interior meets the specified reserve. -/
theorem long_chain_threshold (q : ℕ) (need : ℕ → ℕ) :
    ∃ N, ∀ {I : Type*} [Fintype I] (len : I → ℕ), Fintype.card I ≤ q →
      N ≤ ∑ i, len i →
      ∃ s, (∀ i, len i ≤ s ∨
        (s < len i ∧ need (1+q*s) ≤ (len i-1)/2 ∧
          need (1+q*s) ≤ (len i-1)-(len i-1)/2)) ∧ ∃ i, s < len i := by
  classical
  let next (s : ℕ) := s + 2*(need (1+q*s)+1)
  let stage := thresholdStages next 0
  have mono : Monotone stage :=
    monotone_nat_of_le_succ (fun n => Nat.le_add_right ..)
  refine ⟨q * stage q + 1, ?_⟩
  intro I _ len card total
  obtain ⟨s, bound, _, sep⟩ :=
    gap_in_finite_lengths len next (fun _ => Nat.le_add_right ..) 0
  refine ⟨s, fun i => (sep i).imp id (fun big => ?_), ?_⟩
  · dsimp [next] at big
    omega
  · by_contra missing
    push Not at missing
    have limit : (∑ i, len i) ≤ q * stage q := by
      calc
        (∑ i, len i) ≤ ∑ _i : I, stage q := sum_le_sum fun i _ =>
          (missing i).trans (bound.trans (mono card))
        _ = Fintype.card I * stage q := by simp
        _ ≤ q * stage q := Nat.mul_le_mul_right _ card
    omega

#print axioms long_chain_threshold


/-- For bounded-leaf trees, sufficiently large order forces a common gap
    in the lengths of their maximal chains. Each long chain leaves two
    tails of the required length when its interior is split in half. -/
theorem separate_chains_of_few_leaves (L : ℕ) (need : ℕ → ℕ) :
    ∃ N, ∀ {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V},
      G.IsTree → leafCount G ≤ L → N ≤ Fintype.card V →
      ∃ s, (∀ e : ↥(TerminalPath.edgeClasses G),
        (TerminalPath.representative e).walk.length ≤ s ∨
          (s < (TerminalPath.representative e).walk.length ∧
            need (1+(2*L)^2*s) ≤ ((TerminalPath.representative e).walk.length-1)/2 ∧
            need (1+(2*L)^2*s) ≤ ((TerminalPath.representative e).walk.length-1) -
              ((TerminalPath.representative e).walk.length-1)/2)) ∧
        ∃ e : ↥(TerminalPath.edgeClasses G), s < (TerminalPath.representative e).walk.length := by
  classical
  obtain ⟨N, enough⟩ := long_chain_threshold ((2*L)^2) need
  refine ⟨N+1, ?_⟩
  intro V _ _ G tree leaves large
  letI : Fintype ↥(TerminalPath.edgeClasses G) := Fintype.ofFinite _
  letI : Fintype G.edgeSet := Fintype.ofFinite _
  have bounds : Fintype.card ↥(TerminalPath.edgeClasses G) ≤ (2*L)^2 := by
    rw [← Nat.card_eq_fintype_card]
    exact (TerminalPath.edgeClasses_card_le tree).trans
      (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 leaves) 2)
  have order : Nat.card G.edgeSet + 1 = Fintype.card V := by
    rw [Nat.card_eq_fintype_card]
    simpa only [SimpleGraph.edgeFinset_card] using tree.card_edgeFinset
  exact enough (fun e : ↥(TerminalPath.edgeClasses G) =>
    (TerminalPath.representative e).walk.length) bounds (by
    rw [TerminalPath.sum_class_lengths tree]
    omega)

#print axioms separate_chains_of_few_leaves

end GraphBurningProbe
