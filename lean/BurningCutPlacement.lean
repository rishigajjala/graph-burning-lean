import BurningCutPermutation
import BurningInitialBlocks

namespace GraphBurningProbe.SpineCuts
open Finset

/-- Data of the fixed order on one spine, after all orientations are exposed.
The two outer intervals come from the pair at `first`. Each interior block
has at most four fixed offsets and at most one cut depending on its own pair. -/
structure Placement (α : Type*) (M : ℕ) where
  first : α
  initial : α → ℕ
  initial_inj : Function.Injective initial
  initial_le : ∀ a, initial a ≤ 2*M
  n : ℕ
  start : ℕ → ℕ
  monotone : Monotone start
  spacing : ∀ i < n, M+500*start i ≤ 500*start (i+1)
  marks : ℕ → Finset ℕ
  inside : ∀ i < n, ∀ y ∈ marks i, start i ≤ y ∧ y ≤ start (i+1)
  few : ∀ i < n, (marks i).card ≤ 4
  slot : ℕ → Option α
  distinct : ∀ i < n, ∀ j, slot i = some j → j ≠ first
  innerLength : ℕ → α → ℕ
  inner_inj : ∀ i < n, ∀ j, slot i = some j → Function.Injective (innerLength i)

namespace Placement
variable {α : Type*} [Fintype α] [DecidableEq α] {M : ℕ}

def offsets (L : Placement α M) := (insert 0 {L.start L.n} : Finset ℕ) ∪ (range L.n).biUnion L.marks

/-- A relative cut strictly inside a block whose first interval is random. -/
def RandomCut (L : Placement α M) (π : Equiv.Perm α) (x : ℕ) : Prop :=
  ∃ i < L.n, ∃ j, L.slot i = some j ∧
    L.initial (π L.first) + L.start i < x ∧ x < L.initial (π L.first) + L.start (i+1) ∧
    x = L.initial (π L.first) + L.start i + L.innerLength i (π j)

/-- Either a fixed offset after the first interval, or the single random internal cut of a block. -/
def Cut (L : Placement α M) (π : Equiv.Perm α) (x : ℕ) : Prop :=
  (L.initial (π L.first) ≤ x ∧ x-L.initial (π L.first) ∈ L.offsets) ∨ L.RandomCut π x

def badFirst (L : Placement α M) (x : ℕ) :=
  (univ : Finset α).filter fun a => L.initial a ≤ x ∧ x-L.initial a ∈ L.offsets

omit [DecidableEq α] in
theorem badFirst_card_le (L : Placement α M) (hM : 0 < M) (x : ℕ) : (L.badFirst x).card ≤ 4100 := by
  let W := L.offsets.filter fun y => x-2*M ≤ y ∧ y ≤ x
  have hc : W.card ≤ 4100 := fixed_offsets_card hM L.start (by omega : x ≤ x-2*M+2*M)
    L.spacing L.marks L.inside L.few
  apply le_trans (card_le_card_of_injOn (t := W) (fun a => x-L.initial a) ?_ ?_) hc
  · intro a ha
    obtain ⟨ha₁,ha₂⟩ := (mem_filter.mp ha).2
    exact mem_filter.mpr ⟨ha₂, by change x-2*M ≤ x-L.initial a ∧ x-L.initial a ≤ x; have := L.initial_le a; omega⟩
  · intro a ha b hb he
    have ha' := (mem_filter.mp ha).2.1
    have hb' := (mem_filter.mp hb).2.1
    exact L.initial_inj (by change x-L.initial a = x-L.initial b at he; omega)

omit [Fintype α] [DecidableEq α] in
private theorem unique_open_block (L : Placement α M) {a x i k : ℕ}
    (hi : a+L.start i < x) (hi' : x < a+L.start (i+1))
    (hk : a+L.start k < x) (hk' : x < a+L.start (k+1)) : i = k := by
  by_contra hn
  rcases lt_or_gt_of_ne hn with hij | hji
  · have := L.monotone (show i+1 ≤ k by omega)
    omega
  · have := L.monotone (show k+1 ≤ i by omega)
    omega

/-- The internal-cut bound for a uniform permutation, conditional on any
fixed orientations at the positions. -/
theorem cut_bound (L : Placement α M) (x : ℕ) (hM : 0 < M)
    (enough : M ≤ 24*(Fintype.card α-1)) [DecidablePred (fun π => L.Cut π x)] :
    M*(univ.filter (fun π => L.Cut π x)).card ≤ 100000*Fintype.card (Equiv.Perm α) := by
  classical
  apply permutation_cut_bound L.first M enough (L.badFirst x) (L.badFirst_card_le hM x)
  intro a ha
  have more (π : Equiv.Perm α) (hπ : π L.first = a) (h : L.Cut π x) : L.RandomCut π x := by
    rcases h with hf | h
    · exact (ha (mem_filter.mpr ⟨mem_univ _,hπ ▸ hf⟩)).elim
    · exact h
  by_cases hsuccess : ∃ π : Equiv.Perm α, π L.first = a ∧ L.Cut π x
  · obtain ⟨σ,hσ,hcut⟩ := hsuccess
    obtain ⟨i,hi,j,hslot,hl,hr,hval⟩ := more σ hσ hcut
    rw [hσ] at hl hr hval
    right
    refine ⟨j,σ j,L.distinct i hi j hslot,?_⟩
    intro π hπ hcut'
    obtain ⟨k,_,j',hslot',hl',hr',hval'⟩ := more π hπ hcut'
    rw [hπ] at hl' hr' hval'
    have eqn := L.unique_open_block hl hr hl' hr'
    subst k
    have eqj := Option.some.inj (hslot'.symm.trans hslot)
    subst j'
    apply L.inner_inj i hi j hslot
    omega
  · exact Or.inl (fun π hπ hcut => hsuccess ⟨π,hπ,hcut⟩)

end Placement

/-- The concrete pool of eligible pair representatives has the required
conditional size even after all earlier swaps have been fixed. -/
theorem remaining_pairs_enough {M q : ℕ} (large : 2000000 ≤ M) (hq : 40000*q ≤ M)
    (fixed : Finset ℕ) (hf : fixed.card ≤ 4*q) :
    M ≤ 24*((SpinePairs.representatives M \ fixed).card-1) := by
  have h := SpinePairs.representatives_card_lower large
  have hsplit := card_le_card (show SpinePairs.representatives M ⊆
      (SpinePairs.representatives M \ fixed) ∪ fixed from by
    intro r hr
    by_cases hrf : r ∈ fixed
    · exact mem_union_right _ hrf
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hr,hrf⟩))
  have hu := card_union_le (SpinePairs.representatives M \ fixed) fixed
  omega

/-- Averaging the already verified conditional count over all orientations preserves
the same bound. In particular take O to be the type of independent Boolean choices,
one for each pair position. -/
theorem cut_bound_with_orientations {α O : Type*} [Fintype α] [DecidableEq α] [Fintype O]
    {M : ℕ} (L : O → Placement α M) (x : ℕ) (hM : 0 < M) (enough : M ≤ 24*(Fintype.card α-1))
    [DecidablePred (fun p : O × Equiv.Perm α => (L p.1).Cut p.2 x)] :
    M*(univ.filter (fun p : O × Equiv.Perm α => (L p.1).Cut p.2 x)).card ≤
      100000*Fintype.card (O × Equiv.Perm α) := by
  classical
  have eqn : (univ.filter (fun p : O × Equiv.Perm α => (L p.1).Cut p.2 x)).card =
      ∑ o : O, (univ.filter (fun π => (L o).Cut π x)).card := by
    simp only [card_eq_sum_ones, sum_filter, Fintype.sum_prod_type]
    apply sum_congr rfl
    intro o _
    apply sum_congr rfl
    intro π _
    by_cases h : (L o).Cut π x <;> simp [h]
  rw [eqn, mul_sum, Fintype.card_prod]
  calc
    _ ≤ ∑ _o : O, 100000*Fintype.card (Equiv.Perm α) :=
      sum_le_sum fun o _ => (L o).cut_bound x hM enough
    _ = _ := by simp; ring

/-- Length of the first interval of an eligible complementary pair with fixed orientation. -/
def orientedLength (M z : ℕ) (reverse : Bool) (r : ℕ) :=
  InitialBlocks.capacity z (8*(if reverse then SpinePairs.partner M r else r))

theorem orientedLength_bounds {M z : ℕ} (large : 2000000 ≤ M) (shift : 1000000000*z ≤ M)
    (reverse : Bool) {r : ℕ} (hr : r ∈ SpinePairs.representatives M) :
    180*M < 1000*orientedLength M z reverse r ∧ orientedLength M z reverse r ≤ 2*M := by
  have h : (if reverse then SpinePairs.partner M r else r) ∈ SpinePairs.labels M := by
    cases reverse with
    | false => exact SpinePairs.representative_mem_labels hr
    | true => exact SpinePairs.partner_mem (SpinePairs.representative_mem_labels hr)
  obtain ⟨lo, hi, _⟩ := SpinePairs.radius_bounds_and_capacity large shift h
  unfold orientedLength InitialBlocks.capacity
  omega

theorem orientedLength_injective {M z : ℕ} (large : 2000000 ≤ M) (shift : 1000000000*z ≤ M)
    (reverse : Bool) : Set.InjOn (orientedLength M z reverse) ↑(SpinePairs.representatives M) := by
  intro a ha b hb heq
  have inj {r s : ℕ} (hr : r ∈ SpinePairs.labels M) (hs : s ∈ SpinePairs.labels M)
      (h : InitialBlocks.capacity z (8*r) = InitialBlocks.capacity z (8*s)) : r = s := by
    have h₁ := (SpinePairs.radius_bounds_and_capacity large shift hr).2.1
    have h₂ := (SpinePairs.radius_bounds_and_capacity large shift hs).2.1
    unfold InitialBlocks.capacity at h
    omega
  have hA := SpinePairs.representative_mem_labels ha
  have hB := SpinePairs.representative_mem_labels hb
  cases reverse with
  | false => exact inj hA hB heq
  | true =>
    have he := inj (SpinePairs.partner_mem hA) (SpinePairs.partner_mem hB) heq
    exact (SpinePairs.partner_partner hA).symm.trans
      ((congrArg (SpinePairs.partner M) he).trans (SpinePairs.partner_partner hB))

end GraphBurningProbe.SpineCuts
