import BurningOddPartition
import Mathlib.Tactic.Linarith

namespace GraphBurningProbe.SpineAllocation
open Finset

/-- The capacity on the left of a boundary after the first i whole blocks. -/
def prefixCapacity (blocks : List ℕ) (i : ℕ) : ℕ := (blocks.take i).sum

/-- Choose a closest boundary in a fixed list of blocks. A tie inside a
block goes to the left endpoint. -/
def nearestCut : List ℕ → ℕ → ℕ
  | [], _ => 0
  | w::ws, t => if w ≤ t then 1 + nearestCut ws (t-w)
      else if 2*t ≤ w then 0 else 1

theorem nearestCut_le_length (blocks : List ℕ) (t : ℕ) : nearestCut blocks t ≤ blocks.length := by
  induction blocks generalizing t with
  | nil => simp [nearestCut]
  | cons w ws ih =>
    simp only [nearestCut, List.length_cons]
    have := ih (t-w)
    split_ifs <;> omega

theorem nearestCut_monotone (blocks : List ℕ) : Monotone (nearestCut blocks) := by
  induction blocks with
  | nil => exact fun x y _ => le_refl _
  | cons w ws ih =>
    intro a b hab
    simp only [nearestCut]
    have := ih (show a-w ≤ b-w by omega)
    split_ifs <;> omega

theorem nearestCut_zero (blocks : List ℕ) (pos : ∀ w ∈ blocks, 0 < w) : nearestCut blocks 0 = 0 := by
  cases blocks with
  | nil => rfl
  | cons w ws =>
    have hw := pos w (by simp)
    simp [nearestCut, show ¬ w ≤ 0 by omega]

theorem nearestCut_total (blocks : List ℕ) : nearestCut blocks blocks.sum = blocks.length := by
  induction blocks with
  | nil => rfl
  | cons w ws ih => simp [nearestCut, ih, Nat.add_comm]

private theorem prefix_succ (w : ℕ) (ws : List ℕ) (j : ℕ) :
    prefixCapacity (w::ws) (1+j) = w + prefixCapacity ws j := by simp [prefixCapacity, Nat.add_comm]

/-- The cumulative capacity at the chosen cut is within half the maximum
block size of the requested capacity. The inequalities are doubled to avoid fractions. -/
theorem nearestCut_error (blocks : List ℕ) {B t : ℕ} (hb : ∀ w ∈ blocks, w ≤ B)
    (ht : t ≤ blocks.sum) :
    2 * prefixCapacity blocks (nearestCut blocks t) ≤ 2*t+B ∧
    2*t ≤ 2 * prefixCapacity blocks (nearestCut blocks t)+B := by
  induction blocks generalizing t with
  | nil => simp_all [nearestCut, prefixCapacity]
  | cons w ws ih =>
    have hw := hb w (by simp)
    have hb' : ∀ v ∈ ws, v ≤ B := fun v hv => hb v (List.mem_cons_of_mem _ hv)
    simp only [List.sum_cons] at ht
    by_cases h : w ≤ t
    · simp only [nearestCut, if_pos h, prefix_succ]
      obtain ⟨lo,hi⟩ := ih hb' (show t-w ≤ ws.sum by omega)
      omega
    · simp only [nearestCut, if_neg h]
      split
      · simp [prefixCapacity]
        omega
      · simp [prefixCapacity]
        omega

/-- Strictly separated cumulative targets produce distinct cuts in the prescribed order. -/
theorem nearestCut_lt (blocks : List ℕ) {B t u : ℕ} (hb : ∀ w ∈ blocks, w ≤ B)
    (hgap : t+B < u) (hu : u ≤ blocks.sum) : nearestCut blocks t < nearestCut blocks u := by
  have horder := nearestCut_monotone blocks (show t ≤ u by omega)
  apply lt_of_le_of_ne horder
  intro eqn
  obtain ⟨ht,_⟩ := nearestCut_error blocks hb (show t ≤ blocks.sum by omega)
  obtain ⟨_,hu'⟩ := nearestCut_error blocks hb hu
  rw [eqn] at ht
  omega

/-- A signed label difference of 8d changes the capacity on the left by 16d. -/
def correctionUnits (blocks : List ℕ) (t : ℕ) : ℤ :=
  ((t : ℤ) - prefixCapacity blocks (nearestCut blocks t) + 8) / 16

def correctedPrefix (blocks : List ℕ) (t : ℕ) : ℤ :=
  (prefixCapacity blocks (nearestCut blocks t) : ℤ) + 16 * correctionUnits blocks t

theorem correctedPrefix_error (blocks : List ℕ) (t : ℕ) :
    |correctedPrefix blocks t - (t : ℤ)| ≤ 8 := by
  rw [abs_le]
  dsimp [correctedPrefix, correctionUnits]
  omega

theorem correctionUnits_bound (blocks : List ℕ) {B t : ℕ} (hb : ∀ w ∈ blocks, w ≤ B)
    (ht : t ≤ blocks.sum) : 32 * |correctionUnits blocks t| ≤ (B : ℤ) + 16 := by
  obtain ⟨lo,hi⟩ := nearestCut_error blocks hb ht
  have err := abs_le.mp (correctedPrefix_error blocks t)
  unfold correctedPrefix at err
  rcases le_total 0 (correctionUnits blocks t) with h | h
  · rw [abs_of_nonneg h]
    omega
  · rw [abs_of_nonpos h]
    omega

theorem correctionUnits_zero (blocks : List ℕ) (pos : ∀ w ∈ blocks, 0 < w) :
    correctionUnits blocks 0 = 0 := by simp [correctionUnits, nearestCut_zero blocks pos, prefixCapacity]

theorem correctionUnits_total (blocks : List ℕ) : correctionUnits blocks blocks.sum = 0 := by
  simp [correctionUnits, nearestCut_total, prefixCapacity]

/-- The corrected capacity of a row: it receives its ordinary blocks and
three reserved pairs, gains the transfer at its right boundary and pays
the transfer at its left boundary. -/
def rowCapacity (blocks : List ℕ) (P t u : ℕ) : ℤ :=
  correctedPrefix blocks u - correctedPrefix blocks t + 3*P

theorem rowCapacity_error (blocks : List ℕ) (P t u : ℕ) :
    |rowCapacity blocks P t u - ((u : ℤ)-t+3*P)| ≤ 16 := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp (correctedPrefix_error blocks t)
  obtain ⟨h₃,h₄⟩ := abs_le.mp (correctedPrefix_error blocks u)
  rw [abs_le]
  unfold rowCapacity
  omega

theorem rowCapacity_covers_required (blocks : List ℕ) (P t u required : ℕ)
    (h : (required : ℤ) + 32 ≤ (u : ℤ)-t+3*P) : (required : ℤ) ≤ rowCapacity blocks P t u := by
  obtain ⟨lo,_⟩ := abs_le.mp (rowCapacity_error blocks P t u)
  omega

/-- Positions in the lattice of multiples of eight. Both labels in each
complementary pair are counted as used as soon as that pair is fixed. -/
def exchangeLabels (K x y : ℕ) : Finset ℕ := {x,y,K-x,K-y}

private theorem exchangeLabels_card (K x y : ℕ) : (exchangeLabels K x y).card ≤ 4 := by
  unfold exchangeLabels
  have h₁ := card_insert_le x ({y,K-x,K-y} : Finset ℕ)
  have h₂ := card_insert_le y ({K-x,K-y} : Finset ℕ)
  have h₃ := card_insert_le (K-x) ({K-y} : Finset ℕ)
  simp only [card_singleton] at h₃
  omega

private theorem exchangeLabels_compl {K x y z : ℕ} (hx : x ≤ K) (hy : y ≤ K)
    (hz : z ∈ exchangeLabels K x y) : K-z ∈ exchangeLabels K x y := by
  simp only [exchangeLabels, mem_insert, mem_singleton] at *
  omega

/-- Given more than eight candidate starts per previously requested boundary,
select the swaps so that all four labels of any swap avoid every other swap.
Candidate sets may already exclude reserved labels, midpoints and coincident pairs. -/
theorem disjoint_boundary_swaps {ι : Type*} (s : Finset ι) (K : ℕ)
    (gap : ι → ℕ) (candidates : ι → Finset ℕ)
    (room : ∀ i ∈ s, 8*s.card < (candidates i).card)
    (bounds : ∀ i ∈ s, ∀ u ∈ candidates i, u + gap i ≤ K) :
    ∃ low : ι → ℕ, (∀ i ∈ s, low i ∈ candidates i) ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
        Disjoint (exchangeLabels K (low i) (low i+gap i))
          (exchangeLabels K (low j) (low j+gap j)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp, by simp⟩
  | @insert a s ha ih =>
    have hcard : (insert a s).card = s.card+1 := card_insert_of_notMem ha
    have room' : ∀ i ∈ s, 8*s.card < (candidates i).card := by
      intro i hi
      have := room i (mem_insert_of_mem hi)
      omega
    obtain ⟨f,hf,hd⟩ := ih room' (fun i hi => bounds i (mem_insert_of_mem hi))
    let used := s.biUnion (fun i => exchangeLabels K (f i) (f i+gap i))
    have hu : used.card ≤ 4*s.card := by
      calc
        _ ≤ ∑ i ∈ s, (exchangeLabels K (f i) (f i+gap i)).card := card_biUnion_le
        _ ≤ ∑ _i ∈ s, 4 := sum_le_sum (fun i _ => exchangeLabels_card ..)
        _ = _ := by simp [Nat.mul_comm]
    have closed (z : ℕ) (hz : z ∈ used) : K-z ∈ used := by
      obtain ⟨i,hi,hm⟩ := mem_biUnion.mp hz
      have hb := bounds i (mem_insert_of_mem hi) (f i) (hf i hi)
      exact mem_biUnion.mpr ⟨i,hi,exchangeLabels_compl (by omega) hb hm⟩
    let blocked := used ∪ used.image (fun z => z-gap a)
    have hb : blocked.card ≤ 2*used.card := by
      have h₁ := card_union_le (s := used) (t := used.image fun z => z-gap a)
      have h₂ := card_image_le (s := used) (f := fun z => z-gap a)
      dsimp [blocked]
      omega
    have hn : ¬candidates a ⊆ blocked := by
      intro hs
      have hle := card_le_card hs
      have := room a (mem_insert_self _ _)
      omega
    obtain ⟨u,hu',hfree⟩ := not_subset.mp hn
    have hlo : u ∉ used := fun h => hfree (mem_union_left _ h)
    have hhi : u+gap a ∉ used := fun h => hfree
      (mem_union_right _ (mem_image.mpr ⟨u+gap a,h,by omega⟩))
    have hbound := bounds a (mem_insert_self _ _) u hu'
    have clean (z : ℕ) (hz : z ∈ exchangeLabels K u (u+gap a)) : z ∉ used := by
      simp only [exchangeLabels, mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact hlo
      · exact hhi
      · intro h
        have := closed _ h
        have he : K-(K-u) = u := by omega
        exact hlo (he ▸ this)
      · intro h
        have := closed _ h
        have he : K-(K-(u+gap a)) = u+gap a := by omega
        exact hhi (he ▸ this)
    have disj (i : ι) (hi : i ∈ s) : Disjoint (exchangeLabels K u (u+gap a))
        (exchangeLabels K (f i) (f i+gap i)) := by
      exact disjoint_left.mpr fun z hz hz' => clean z hz (mem_biUnion.mpr ⟨i,hi,hz'⟩)
    let w (i : ι) := if i = a then u else f i
    refine ⟨w, ?_, ?_⟩
    · intro i hi
      by_cases he : i = a
      · subst i; simpa [w] using hu'
      · simpa [w,he] using hf i ((mem_insert.mp hi).resolve_left he)
    · intro i hi j hj hij
      by_cases he : i = a
      · subst i; simpa [w, Ne.symm hij] using disj j ((mem_insert.mp hj).resolve_left (Ne.symm hij))
      · have his := (mem_insert.mp hi).resolve_left he
        by_cases he' : j = a
        · subst j; simpa [w,he] using (disj i his).symm
        · simpa [w,he,he'] using hd i his j ((mem_insert.mp hj).resolve_left he') hij

/-- A pair supplier may choose any valid labels outside the previously used
labels. At most four individual labels have been consumed per earlier boundary. -/
theorem select_swaps_of_supply {ι : Type*} (s : Finset ι) (gap : ι → ℕ)
    (labels : Finset ℕ) (pair : ℕ → Finset ℕ) (pairSize : ∀ r, (pair r).card ≤ 2)
    (supply : ∀ i ∈ s, ∀ used : Finset ℕ, used.card ≤ 4*s.card →
      ∃ r u, r = u+gap i ∧ r∈labels ∧ u∈labels ∧ Disjoint (pair r) (pair u) ∧
        Disjoint (pair r) used ∧ Disjoint (pair u) used) :
    ∃ high low : ι → ℕ,
      (∀ i ∈ s, high i = low i+gap i ∧ high i∈labels ∧ low i∈labels ∧
        Disjoint (pair (high i)) (pair (low i))) ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
        Disjoint (pair (high i) ∪ pair (low i)) (pair (high j) ∪ pair (low j)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, fun _ => 0, by simp, by simp⟩
  | @insert a s ha ih =>
    have hcard : (insert a s).card = s.card+1 := card_insert_of_notMem ha
    obtain ⟨r,u,valid,separate⟩ := ih (fun i hi used hu =>
      supply i (mem_insert_of_mem hi) used (by omega))
    let used := s.biUnion fun i => pair (r i) ∪ pair (u i)
    have hus : used.card ≤ 4*s.card := by
      calc
        _ ≤ ∑ i ∈ s, (pair (r i) ∪ pair (u i)).card := card_biUnion_le
        _ ≤ ∑ _i ∈ s, 4 := sum_le_sum (fun i _ =>
          (card_union_le ..).trans (by have := pairSize (r i); have := pairSize (u i); omega))
        _ = _ := by simp [Nat.mul_comm]
    obtain ⟨v,w,he,hv,hw,hvw,hvU,hwU⟩ := supply a (mem_insert_self _ _) used (by omega)
    have clean (i : ι) (hi : i ∈ s) : Disjoint (pair v ∪ pair w) (pair (r i) ∪ pair (u i)) :=
      (disjoint_union_left.mpr ⟨hvU,hwU⟩).mono_right (fun _ h => mem_biUnion.mpr ⟨i,hi,h⟩)
    let f (i : ι) := if i = a then v else r i
    let g (i : ι) := if i = a then w else u i
    refine ⟨f,g, ?_, ?_⟩
    · intro i hi
      by_cases h : i = a
      · subst i; simpa [f,g] using And.intro he ⟨hv,hw,hvw⟩
      · simpa [f,g,h] using valid i ((mem_insert.mp hi).resolve_left h)
    · intro i hi j hj hij
      by_cases h : i = a
      · subst i; simpa [f,g, Ne.symm hij] using clean j ((mem_insert.mp hj).resolve_left (Ne.symm hij))
      · have his := (mem_insert.mp hi).resolve_left h
        by_cases h' : j = a
        · subst j; simpa [f,g,h] using (clean i his).symm
        · simpa [f,g,h,h'] using separate i his j ((mem_insert.mp hj).resolve_left h') hij

/-- Interchanging labels from the eight-lattice, in the direction dictated
by the sign of d, changes a capacity by exactly 16d. A common offset z in
the two reduced radii cancels. -/
theorem signed_swap_capacity (d : ℤ) (hi lo z : ℕ) (he : hi = lo + d.natAbs) :
    let gain : ℤ := if 0 ≤ d then hi else lo
    let lose : ℤ := if 0 ≤ d then lo else hi
    (2*(8*gain-z)+1) - (2*(8*lose-z)+1) = 16*d := by
  cases d with
  | ofNat n => simp_all; omega
  | negSucc n => simp_all; omega

/-- The ordinary blocks of a row are precisely the contiguous sublist
between its two rounded boundaries. -/
def rowBlocks (blocks : List ℕ) (t u : ℕ) : List ℕ :=
  (blocks.take (nearestCut blocks u)).drop (nearestCut blocks t)

theorem rowCapacity_from_blocks (blocks : List ℕ) {t u : ℕ} (htu : t ≤ u) (P : ℕ) :
    rowCapacity blocks P t u = ((rowBlocks blocks t u).sum : ℤ) + 3*P +
      16*correctionUnits blocks u - 16*correctionUnits blocks t := by
  let a := nearestCut blocks t
  let b := nearestCut blocks u
  have hab : a ≤ b := nearestCut_monotone blocks htu
  have hl := congrArg List.sum (List.take_append_drop a (blocks.take b))
  simp only [List.sum_append, List.take_take, Nat.min_eq_left hab] at hl
  change prefixCapacity blocks a + (rowBlocks blocks t u).sum = prefixCapacity blocks b at hl
  dsimp [a,b] at hl
  unfold rowCapacity correctedPrefix
  omega

/-- The transfers at internal boundaries cancel, and the endpoint
transfers vanish: the rows allocate exactly all ordinary and reserved capacity. -/
theorem sum_rowCapacity (blocks : List ℕ) (q P : ℕ) (target : ℕ → ℕ)
    (pos : ∀ w ∈ blocks, 0 < w) (h₀ : target 0 = 0) (h₁ : target q = blocks.sum) :
    ∑ i ∈ range q, rowCapacity blocks P (target i) (target (i+1)) =
      (blocks.sum : ℤ) + (q : ℤ)*(3*P) := by
  simp only [rowCapacity, sum_add_distrib]
  rw [sum_range_sub (fun i => correctedPrefix blocks (target i)), h₀, h₁]
  simp [correctedPrefix, nearestCut_zero blocks pos, nearestCut_total, correctionUnits_zero blocks pos,
    correctionUnits_total, prefixCapacity]

/-- The numerical guard in the complementary-pair supply holds for
nearest cuts when blocks have capacity at most 2.03M. -/
theorem correctionUnits_gap_bound (blocks : List ℕ) {B t M : ℕ} (hM : 8000 ≤ M)
    (hB : 100*B ≤ 203*M) (hb : ∀ w ∈ blocks, w ≤ B) (ht : t ≤ blocks.sum) :
    8000 * (correctionUnits blocks t).natAbs ≤ 508*M := by
  have h := correctionUnits_bound blocks hb ht
  rw [← Int.natCast_natAbs] at h
  omega

/-- Internal boundaries where a nonzero transfer is actually required. -/
def exchangeBoundaries (blocks : List ℕ) (q : ℕ) (target : ℕ → ℕ) : Finset ℕ :=
  (range q).filter fun i => 0 < i ∧ correctionUnits blocks (target i) ≠ 0

/-- Specialized to the numerical pair-supply statement: select two complementary
pairs at every nonzero internal boundary, without ever reusing an original label. -/
theorem select_cumulative_swaps (blocks : List ℕ) (q M B : ℕ) (target : ℕ → ℕ)
    (labels : Finset ℕ) (pair : ℕ → Finset ℕ) (pairSize : ∀ r, (pair r).card ≤ 2)
    (hM : 8000 ≤ M) (hB : 100*B ≤ 203*M) (hb : ∀ w ∈ blocks, w ≤ B)
    (ht : ∀ i < q, target i ≤ blocks.sum) (hq : 40000*q ≤ M)
    (supply : ∀ d : ℕ, 0 < d → 8000*d ≤ 508*M → ∀ used : Finset ℕ, 10000*used.card ≤ M →
      ∃ r u, r = u+d ∧ r∈labels ∧ u∈labels ∧ Disjoint (pair r) (pair u) ∧
        Disjoint (pair r) used ∧ Disjoint (pair u) used) :
    ∃ high low : ℕ → ℕ,
      (∀ i ∈ exchangeBoundaries blocks q target,
        high i = low i+(correctionUnits blocks (target i)).natAbs ∧ high i∈labels ∧ low i∈labels ∧
        Disjoint (pair (high i)) (pair (low i))) ∧
      ∀ i ∈ exchangeBoundaries blocks q target, ∀ j ∈ exchangeBoundaries blocks q target, i ≠ j →
        Disjoint (pair (high i) ∪ pair (low i)) (pair (high j) ∪ pair (low j)) := by
  apply select_swaps_of_supply _ _ labels pair pairSize
  intro i hi used hu
  have hcard : (exchangeBoundaries blocks q target).card ≤ q :=
    (card_le_card (filter_subset _ _)).trans_eq (card_range q)
  obtain ⟨hi',_,hd⟩ := mem_filter.mp hi
  have hpos : 0 < (correctionUnits blocks (target i)).natAbs := by omega
  exact supply _ hpos (correctionUnits_gap_bound blocks hM hB hb (ht i (mem_range.mp hi')))
    used (by omega)

/-- Cumulative demand for ordinary blocks after each spine reserves three pairs. -/
def residualTarget (P : ℕ) (target : ℕ → ℕ) (i : ℕ) : ℕ :=
  ∑ j ∈ range i, (target j - 3*P)

@[simp] theorem residualTarget_zero (P : ℕ) (target : ℕ → ℕ) : residualTarget P target 0 = 0 := by
  simp [residualTarget]

theorem residualTarget_succ (P : ℕ) (target : ℕ → ℕ) (i : ℕ) :
    residualTarget P target (i+1) = residualTarget P target i + (target i-3*P) :=
  sum_range_succ _ _

theorem residualTarget_monotone (P : ℕ) (target : ℕ → ℕ) : Monotone (residualTarget P target) :=
  monotone_nat_of_le_succ (fun i => by rw [residualTarget_succ]; omega)

theorem residualTarget_total (P q : ℕ) (target : ℕ → ℕ) (h : ∀ i < q, 3*P ≤ target i) :
    residualTarget P target q + q*(3*P) = ∑ i ∈ range q, target i := by
  calc
    _ = (∑ i ∈ range q, (target i-3*P)) + ∑ _i ∈ range q, 3*P := by simp [residualTarget]
    _ = _ := by
      rw [← sum_add_distrib]
      exact sum_congr rfl (fun i hi => Nat.sub_add_cancel (h i (mem_range.mp hi)))

/-- Fixed-order allocation for the given individual spine targets. The rounded
cuts exhaust the block list, advance at every spine, and after boundary
transfers each allocated capacity differs from its target by at most sixteen. -/
theorem allocate_fixed_blocks (blocks : List ℕ) (q P B : ℕ) (target : ℕ → ℕ)
    (pos : ∀ w ∈ blocks, 0 < w) (hb : ∀ w ∈ blocks, w ≤ B)
    (space : ∀ i < q, 3*P+B < target i)
    (total : (∑ i ∈ range q, target i) = blocks.sum+q*(3*P)) :
    let pre := residualTarget P target
    let cut := fun i => nearestCut blocks (pre i)
    cut 0 = 0 ∧ cut q = blocks.length ∧
    (∀ i < q, cut i < cut (i+1)) ∧
    (∀ i < q, |rowCapacity blocks P (pre i) (pre (i+1)) - (target i : ℤ)| ≤ 16) ∧
    (∑ i ∈ range q, rowCapacity blocks P (pre i) (pre (i+1))) = ∑ i ∈ range q, (target i : ℤ) := by
  dsimp only
  have hs := residualTarget_total P q target (fun i hi => by have := space i hi; omega)
  have he : residualTarget P target q = blocks.sum := by omega
  refine ⟨by simp [nearestCut_zero blocks pos], by rw [he, nearestCut_total], ?_, ?_, ?_⟩
  · intro i hi
    apply nearestCut_lt blocks hb
    · rw [residualTarget_succ]
      have := space i hi
      omega
    · rw [← he]
      exact residualTarget_monotone P target (by omega)
  · intro i hi
    have h := rowCapacity_error blocks P (residualTarget P target i) (residualTarget P target (i+1))
    have ht := space i hi
    have eqn : ((residualTarget P target (i+1) : ℕ) : ℤ) - residualTarget P target i + 3*P = target i := by
      rw [residualTarget_succ]
      omega
    rwa [eqn] at h
  · rw [sum_rowCapacity blocks q P (residualTarget P target) pos (residualTarget_zero P target) he,
      ← Nat.cast_sum, total]
    push_cast
    ring

/-- One reserved pair supplies the endpoints. The incoming and outgoing
boundary positions receive opposite signed transfers from their two neighbors. -/
theorem rowCapacity_reserved_positions (blocks : List ℕ) {t u : ℕ} (htu : t ≤ u) (P : ℕ) :
    rowCapacity blocks P t u = ((rowBlocks blocks t u).sum : ℤ) + P +
      ((P : ℤ)-16*correctionUnits blocks t) + ((P : ℤ)+16*correctionUnits blocks u) := by
  rw [rowCapacity_from_blocks blocks htu]
  ring

/-- Under the stated lower bound on the original pair capacity, both
reserved pair blocks at a switched boundary still exceed 0.9M. -/
theorem exchanged_blocks_large (blocks : List ℕ) {B M P t : ℕ} (hM : 8000 ≤ M)
    (hB : 100*B ≤ 203*M) (hP : 193*M ≤ 100*P) (hb : ∀ w ∈ blocks, w ≤ B) (ht : t ≤ blocks.sum) :
    (9 : ℤ)*M < 10*((P : ℤ)-16*correctionUnits blocks t) ∧
    (9 : ℤ)*M < 10*((P : ℤ)+16*correctionUnits blocks t) := by
  have h := correctionUnits_bound blocks hb ht
  cases le_total 0 (correctionUnits blocks t) with
  | inl hn => rw [abs_of_nonneg hn] at h; omega
  | inr hn => rw [abs_of_nonpos hn] at h; omega

end GraphBurningProbe.SpineAllocation
