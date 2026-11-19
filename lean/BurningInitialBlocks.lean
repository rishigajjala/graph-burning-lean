import BurningComplementaryPairs
import BurningSpineAllocation

namespace GraphBurningProbe.InitialBlocks
open Finset
open GraphBurningProbe.SpinePairs

/-- Reduced odd capacity of an available original label. -/
def capacity (z r : ℕ) := 2*(r-z)+1
def pairCapacity (M z : ℕ) := 32*midpoint M+2-4*z
def pairLabels (M : ℕ) : Finset ℕ := (labels M).image (fun r => 8*r)
def ordinary (A : Finset ℕ) (M : ℕ) := A \ pairLabels M
def tiny (A : Finset ℕ) (M z : ℕ) := (ordinary A M).filter fun r => 1000*(r-z) < M

theorem labels_by_representative (M : ℕ) :
    labels M = representatives M ∪ (representatives M).image (partner M) := by
  ext r
  constructor
  · intro hr
    have hm := mem_labels.mp hr
    by_cases h : r < midpoint M
    · apply mem_union_left
      apply mem_Ico.mpr
      unfold lower
      omega
    · apply mem_union_right
      have hb := mem_labels.mp (partner_mem hr)
      refine mem_image.mpr ⟨partner M r, mem_Ico.mpr ?_, partner_partner hr⟩
      unfold lower
      unfold partner at *
      omega
  · intro h
    rcases mem_union.mp h with h | h
    · exact representative_mem_labels h
    · obtain ⟨s,hs,rfl⟩ := mem_image.mp h
      exact partner_mem (representative_mem_labels hs)

private theorem reps_disjoint_partners (M : ℕ) :
    Disjoint (representatives M) ((representatives M).image (partner M)) := by
  apply disjoint_left.mpr
  intro r hr hp
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hp
  have h1 := (mem_Ico.mp hr).2
  have h2 := (mem_Ico.mp hs).2
  unfold partner at h1
  omega

/-- The eligible original labels have exactly one common pair capacity per representative. -/
theorem sum_pairLabels {M z : ℕ} (large : 2000000 ≤ M) (shift : 1000000000*z ≤ M) :
    ∑ r ∈ pairLabels M, capacity z r = (representatives M).card*pairCapacity M z := by
  unfold pairLabels
  rw [sum_image (fun a _ b _ h => by omega), labels_by_representative,
    sum_union (reps_disjoint_partners M), sum_image, ← sum_add_distrib]
  · calc
      _ = ∑ _r ∈ representatives M, pairCapacity M z := by
        apply sum_congr rfl
        intro i hi
        exact (radius_bounds_and_capacity large shift (representative_mem_labels hi)).2.2
      _ = _ := by simp
  · intro a ha b hb he
    have h₁ := partner_partner (representative_mem_labels ha)
    have h₂ := partner_partner (representative_mem_labels hb)
    exact h₁.symm.trans ((congrArg (partner M) he).trans h₂)

theorem pairCapacity_bounds {M z : ℕ} (large : 2000000 ≤ M) (shift : 1000000000*z ≤ M) :
    193*M ≤ 100*pairCapacity M z ∧ pairCapacity M z ≤ 2*M := by
  unfold pairCapacity midpoint
  omega

/-- Distinct available labels at least z give at most ceil(M/1000)
ordinary radii below the small-radius cutoff. -/
theorem tiny_card {A : Finset ℕ} {M z : ℕ} (hA : ∀ r ∈ A, z ≤ r) :
    1000*(tiny A M z).card ≤ M+999 := by
  let L := (M+999)/1000
  have hs : tiny A M z ⊆ Ico z (z+L) := by
    intro r hr
    obtain ⟨hor,small⟩ := mem_filter.mp hr
    have ha := hA r (mem_sdiff.mp hor).1
    apply mem_Ico.mpr
    dsimp [L]
    omega
  have hc := card_le_card hs
  rw [Nat.card_Ico] at hc
  dsimp [L] at hc
  omega

/-- Reserve three pairs per spine and attach every tiny label to its own
additional pair position. Neither the number nor order of the other labels matters. -/
theorem reserve_and_attach {A : Finset ℕ} {M z q : ℕ} (large : 2000000 ≤ M)
    (hq : 40000*q ≤ M) (hA : ∀ r ∈ A, z ≤ r) :
    ∃ reserved ⊆ representatives M, reserved.card = 3*q ∧
      ∃ attach : ℕ → ℕ, Set.InjOn attach ↑(tiny A M z) ∧
        ∀ t ∈ tiny A M z, attach t ∈ representatives M \ reserved := by
  classical
  have ht := tiny_card (A := A) (M := M) hA
  have hr := representatives_card_lower large
  obtain ⟨reserved, sub, hcard⟩ := exists_subset_card_eq
    (show 3*q ≤ (representatives M).card by omega)
  let R := representatives M \ reserved
  have hn : (tiny A M z).card ≤ R.card := by
    dsimp [R]
    rw [card_sdiff_of_subset sub]
    omega
  have hh : Fintype.card ↥(tiny A M z) ≤ Fintype.card ↥R := by simpa using hn
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hh
  let F (t : ℕ) := if ht : t ∈ tiny A M z then (f ⟨t,ht⟩).val else 0
  refine ⟨reserved,sub,hcard,F,?_,?_⟩
  · intro x hx y hy heq
    change x ∈ tiny A M z at hx
    change y ∈ tiny A M z at hy
    simp only [F,dif_pos hx,dif_pos hy] at heq
    exact congrArg Subtype.val (f.injective (Subtype.ext heq))
  · intro t ht
    simpa only [F,dif_pos ht] using (f ⟨t,ht⟩).property

inductive Block where
  | single (label : ℕ)
  | plain (rep : ℕ)
  | triple (rep tinyLabel : ℕ)
  deriving DecidableEq

/-- The ordinary label of a triple is placed after the two complementary labels. -/
def Block.entries (M : ℕ) : Block → List ℕ
  | .single r => [r]
  | .plain s => [8*s,8*partner M s]
  | .triple s r => [8*s,8*partner M s,r]

def Block.weight (M : ℕ) (w : ℕ → ℕ) (b : Block) := ((b.entries M).map w).sum

def pairWeight (M : ℕ) (w : ℕ → ℕ) (r : ℕ) := w (8*r) + w (8*partner M r)
def big (A : Finset ℕ) (M z : ℕ) := ordinary A M \ tiny A M z
def plainReps (A : Finset ℕ) (M z : ℕ) (reserved : Finset ℕ) (attach : ℕ → ℕ) :=
  (representatives M \ reserved) \ (tiny A M z).image attach

/-- The ordered blocks outside the reserved positions. -/
noncomputable def blockList (A : Finset ℕ) (M z : ℕ) (reserved : Finset ℕ) (attach : ℕ → ℕ) :
    List Block :=
  ((big A M z).toList.map Block.single ++
  (tiny A M z).toList.map (fun t => Block.triple (attach t) t)) ++
  (plainReps A M z reserved attach).toList.map Block.plain

private theorem sum_pairLabels_weight (M : ℕ) (w : ℕ → ℕ) :
    ∑ r ∈ pairLabels M, w r = ∑ s ∈ representatives M, pairWeight M w s := by
  unfold pairLabels
  rw [sum_image (fun a _ b _ h => by omega), labels_by_representative,
    sum_union (reps_disjoint_partners M), sum_image, ← sum_add_distrib]
  · rfl
  · intro a ha b hb he
    have h₁ := partner_partner (representative_mem_labels ha)
    have h₂ := partner_partner (representative_mem_labels hb)
    exact h₁.symm.trans ((congrArg (partner M) he).trans h₂)

private theorem blockList_weight (A : Finset ℕ) (M z : ℕ) (reserved : Finset ℕ)
    (attach w : ℕ → ℕ) :
    ((blockList A M z reserved attach).map (Block.weight M w)).sum =
      (∑ r ∈ big A M z, w r) + (∑ r ∈ tiny A M z, (pairWeight M w (attach r) + w r)) +
      ∑ r ∈ plainReps A M z reserved attach, pairWeight M w r := by
  simp only [blockList, List.map_append, List.map_map, List.sum_append, sum_map_toList]
  congr 2
  apply sum_congr rfl
  intro r _
  simp [Block.weight, Block.entries, pairWeight, Nat.add_assoc]

/-- For every choice of label weights, the block list together with the reserved
pairs counts each available label exactly once. Weights detecting a single label
give its individual multiplicity, and odd capacities give the total allocation. -/
theorem all_label_weights_accounted (A : Finset ℕ) (M z : ℕ) (reserved : Finset ℕ)
    (attach w : ℕ → ℕ) (eligible : pairLabels M ⊆ A) (hres : reserved ⊆ representatives M)
    (hinj : Set.InjOn attach ↑(tiny A M z))
    (hpos : ∀ t ∈ tiny A M z, attach t ∈ representatives M \ reserved) :
    ((blockList A M z reserved attach).map (Block.weight M w)).sum +
      (∑ r ∈ reserved, pairWeight M w r) = ∑ r ∈ A, w r := by
  have hsmall : tiny A M z ⊆ ordinary A M := filter_subset _ _
  have hattach : (tiny A M z).image attach ⊆ representatives M \ reserved := by
    rintro r hr
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hr
    exact hpos t ht
  have h₁ := sum_sdiff eligible (f := w)
  have h₂ := sum_sdiff hsmall (f := w)
  have h₃ := sum_sdiff hres (f := pairWeight M w)
  have h₄ := sum_sdiff hattach (f := pairWeight M w)
  rw [sum_image (fun _ ha _ hb e => hinj ha hb e)] at h₄
  rw [← sum_pairLabels_weight M w] at h₃
  change (∑ x ∈ ordinary A M, w x) + _ = _ at h₁
  change (∑ x ∈ big A M z, w x) + _ = _ at h₂
  change (∑ x ∈ plainReps A M z reserved attach, pairWeight M w x) + _ = _ at h₄
  rw [blockList_weight, sum_add_distrib]
  omega

theorem pairWeight_capacity {M z r : ℕ} (large : 2000000 ≤ M) (shift : 1000000000*z ≤ M)
    (hr : r ∈ representatives M) : pairWeight M (capacity z) r = pairCapacity M z :=
  (radius_bounds_and_capacity large shift (representative_mem_labels hr)).2.2

/-- Every remaining block, including a triple with a possible zero-radius
ordinary label at its end, lies between 0.002M and 2.03M in capacity. -/
theorem block_capacity_bounds {A : Finset ℕ} {M z : ℕ} (reserved : Finset ℕ) (attach : ℕ → ℕ)
    (large : 2000000 ≤ M) (shift : 1000000000*z ≤ M) (available : ∀ r ∈ A, r < M)
    (hpos : ∀ t ∈ tiny A M z, attach t ∈ representatives M \ reserved)
    {b : Block} (hb : b ∈ blockList A M z reserved attach) :
    2*M ≤ 1000*b.weight M (capacity z) ∧ 100*b.weight M (capacity z) ≤ 203*M := by
  have ⟨hpl,hpu⟩ := pairCapacity_bounds large shift
  simp only [blockList, List.mem_append, List.mem_map, Finset.mem_toList] at hb
  rcases hb with (⟨r,hr,rfl⟩ | ⟨t,ht,rfl⟩) | ⟨s,hs,rfl⟩
  · obtain ⟨hor,hn⟩ := mem_sdiff.mp hr
    have hge : M ≤ 1000*(r-z) := by
      by_contra! h
      exact hn (mem_filter.mpr ⟨hor,h⟩)
    have hx := available r (mem_sdiff.mp hor).1
    simp [Block.weight, Block.entries, capacity]
    omega
  · have hsmall := (mem_filter.mp ht).2
    have he := pairWeight_capacity large shift (mem_sdiff.mp (hpos t ht)).1
    have hw : (Block.triple (attach t) t).weight M (capacity z) = pairCapacity M z + capacity z t := by
      rw [← he]
      simp [Block.weight,Block.entries,pairWeight,Nat.add_assoc]
    rw [hw]
    unfold capacity
    omega
  · have hrep := (mem_sdiff.mp (mem_sdiff.mp hs).1).1
    have he := pairWeight_capacity large shift hrep
    have hw : (Block.plain s).weight M (capacity z) = pairCapacity M z := by
      rw [← he]
      simp [Block.weight,Block.entries,pairWeight]
    rw [hw]
    omega

/-- Complete initial allocation for any available set containing the eligible
complementary labels. All total capacities are computed from the original labels. -/
theorem exists_initial_blocks (A : Finset ℕ) {M z q : ℕ} (large : 2000000 ≤ M)
    (shift : 1000000000*z ≤ M) (hq : 40000*q ≤ M) (eligible : pairLabels M ⊆ A)
    (available : ∀ r ∈ A, z ≤ r ∧ r < M) :
    ∃ reserved ⊆ representatives M, reserved.card = 3*q ∧ ∃ attach : ℕ → ℕ,
      Set.InjOn attach ↑(tiny A M z) ∧
      (∀ t ∈ tiny A M z, attach t ∈ representatives M \ reserved) ∧
      (∀ b ∈ blockList A M z reserved attach,
        2*M ≤ 1000*b.weight M (capacity z) ∧ 100*b.weight M (capacity z) ≤ 203*M) ∧
      ((blockList A M z reserved attach).map (Block.weight M (capacity z))).sum +
        q*(3*pairCapacity M z) = ∑ r ∈ A, capacity z r := by
  obtain ⟨R,hR,hcard,f,hf,ha⟩ :=
    reserve_and_attach (A := A) (z := z) large hq (fun r hr => (available r hr).1)
  refine ⟨R,hR,hcard,f,hf,ha,fun b hb =>
    block_capacity_bounds R f large shift (fun r hr => (available r hr).2) ha hb, ?_⟩
  have hs := all_label_weights_accounted A M z R f (capacity z) eligible hR hf ha
  have he : (∑ r ∈ R, pairWeight M (capacity z) r) = q*(3*pairCapacity M z) := by
    calc
      _ = ∑ _r ∈ R, pairCapacity M z := sum_congr rfl fun r hr => pairWeight_capacity large shift (hR hr)
      _ = _ := by simp [hcard]; ring
  rwa [he] at hs

/-- Replace the pair in a position, retaining the tiny ordinary label at the end of a triple. -/
def Block.reassign (f : ℕ → ℕ) : Block → Block
  | .single r => .single r
  | .plain s => .plain (f s)
  | .triple s r => .triple (f s) r

/-- Changing the pair in any position leaves its block capacity unchanged. -/
theorem reassign_block_capacity {A : Finset ℕ} {M z : ℕ} (reserved : Finset ℕ) (attach f : ℕ → ℕ)
    (large : 2000000 ≤ M) (shift : 1000000000*z ≤ M)
    (maps : ∀ r ∈ representatives M, f r ∈ representatives M)
    (hpos : ∀ t ∈ tiny A M z, attach t ∈ representatives M \ reserved)
    {b : Block} (hb : b ∈ blockList A M z reserved attach) :
    (b.reassign f).weight M (capacity z) = b.weight M (capacity z) := by
  have pair_eq (r : ℕ) (hr : r ∈ representatives M) :
      pairWeight M (capacity z) (f r) = pairWeight M (capacity z) r :=
    (pairWeight_capacity large shift (maps r hr)).trans (pairWeight_capacity large shift hr).symm
  simp only [blockList, List.mem_append, List.mem_map, Finset.mem_toList] at hb
  rcases hb with (⟨r,_,rfl⟩ | ⟨t,ht,rfl⟩) | ⟨s,hs,rfl⟩
  · rfl
  · have heq := congrArg (·+capacity z t) (pair_eq _ (mem_sdiff.mp (hpos t ht)).1)
    simpa [Block.reassign,Block.weight,Block.entries,pairWeight,Nat.add_assoc] using heq
  · simpa [Block.reassign,Block.weight,Block.entries,pairWeight] using
      pair_eq s (mem_sdiff.mp (mem_sdiff.mp hs).1).1

/-- Any permutation of all pair representatives between positions preserves exact label multiplicity.
This permits the rounding stage to fix actual pair labels only after cutting the block list. -/
theorem reassign_all_label_weights (A : Finset ℕ) (M z : ℕ) (reserved : Finset ℕ)
    (attach f w : ℕ → ℕ) (eligible : pairLabels M ⊆ A) (hres : reserved ⊆ representatives M)
    (hinj : Set.InjOn attach ↑(tiny A M z))
    (hpos : ∀ t ∈ tiny A M z, attach t ∈ representatives M \ reserved)
    (perm : Set.BijOn f ↑(representatives M) ↑(representatives M)) :
    ((blockList A M z reserved attach).map (fun b => (b.reassign f).weight M w)).sum +
      (∑ r ∈ reserved, pairWeight M w (f r)) = ∑ r ∈ A, w r := by
  let pw (r : ℕ) := pairWeight M w (f r)
  have hsmall : tiny A M z ⊆ ordinary A M := filter_subset _ _
  have hattach : (tiny A M z).image attach ⊆ representatives M \ reserved := by
    rintro r hr
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hr
    exact hpos t ht
  have h₁ := sum_sdiff eligible (f := w)
  have h₂ := sum_sdiff hsmall (f := w)
  have h₃ := sum_sdiff hres (f := pw)
  have h₄ := sum_sdiff hattach (f := pw)
  have heq : (∑ r ∈ representatives M, pw r) = ∑ r ∈ representatives M, pairWeight M w r := by
    apply sum_bij (fun r _ => f r) (fun _ hr => perm.mapsTo hr) (fun _ hr _ hs eq => perm.injOn hr hs eq)
    · intro r hr
      obtain ⟨s,hs,hs'⟩ := perm.surjOn hr
      exact ⟨s,hs,hs'⟩
    · exact fun _ _ => rfl
  rw [sum_image (fun _ ha _ hb e => hinj ha hb e)] at h₄
  rw [heq, ← sum_pairLabels_weight] at h₃
  change (∑ x ∈ ordinary A M, w x) + _ = _ at h₁
  change (∑ x ∈ big A M z, w x) + _ = _ at h₂
  change (∑ x ∈ plainReps A M z reserved attach, pw x) + _ = _ at h₄
  have hweight : ((blockList A M z reserved attach).map (fun b => (b.reassign f).weight M w)).sum =
      (∑ r ∈ big A M z, w r) + (∑ r ∈ tiny A M z, (pw (attach r) + w r)) +
      ∑ r ∈ plainReps A M z reserved attach, pw r := by
    simp only [blockList, List.map_append, List.map_map, List.sum_append, sum_map_toList]
    congr 2
    apply sum_congr rfl
    intro r _
    simp [Block.reassign,Block.weight,Block.entries,pw,pairWeight,Nat.add_assoc]
  rw [hweight, sum_add_distrib]
  change _ + ∑ r ∈ reserved, pw r = _
  omega

end GraphBurningProbe.InitialBlocks
