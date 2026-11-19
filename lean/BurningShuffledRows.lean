import BurningPlannedCuts
import BurningFreeLabels

namespace GraphBurningProbe.AssignedRows.Plan
open Finset SpinePairs InitialBlocks SpineCuts

variable {A : Finset ℕ} {M z q : ℕ} {target : ℕ → ℕ}

abbrev Outcome (H : Plan A M z q target) := (↥H.pool → Bool) × Equiv.Perm ↥H.pool

theorem pool_subset (H : Plan A M z q target) : H.pool ⊆ representatives M := sdiff_subset

noncomputable def relabel (H : Plan A M z q target) (p : H.Outcome) :=
  shuffle M H.pool H.pool_subset p.1 p.2

noncomputable def randomRow (H : Plan A M z q target) (p : H.Outcome) (i : ℕ) :=
  (rowLabels M H.active H.member H.reassign H.ordinaryList H.cut i).map (H.relabel p)

theorem row_weights (H : Plan A M z q target) (eligible : pairLabels M ⊆ A) (p : H.Outcome) (w : ℕ → ℕ) :
    (∑ i ∈ range q, weight w (H.randomRow p i)) = ((∑ r ∈ A, w r : ℕ) : ℤ) := by
  have he := H.exact_labels (w ∘ H.relabel p)
  simpa only [randomRow,weight,List.map_map,Function.comp_apply,
    show (∑ r ∈ A, w (H.relabel p r)) = ∑ r ∈ A, w r from shuffle_sum H.pool_subset p.1 p.2 eligible w]
      using he

theorem capacity_shuffled_pair (H : Plan A M z q target) (large : 2000000 ≤ M)
    (shift : 1000000000*z ≤ M) (p : H.Outcome) {r : ℕ} (hr : r ∈ labels M) :
    pairWeight M (capacity z ∘ H.relabel p) r = pairWeight M (capacity z) r := by
  by_cases free : repOf M r ∈ H.pool
  · let pos : ↥H.pool := ⟨repOf M r,free⟩
    have h := shuffle_old_sides H.pool_subset p.1 p.2 hr free
    let rev := upperSide M r ^^ p.1 pos
    change H.relabel p (8*r) = sideLabel M (p.2 pos).val rev ∧
      H.relabel p (8*partner M r) = sideLabel M (p.2 pos).val (!rev) at h
    change capacity z (H.relabel p (8*r))+capacity z (H.relabel p (8*partner M r)) = _
    rw [h.1,h.2]
    exact (Arrangement.orientedLength_complement large shift (H.pool_subset (p.2 pos).prop) rev).trans
      (radius_bounds_and_capacity large shift hr).2.2.symm
  · have h₂ : repOf M (partner M r) ∉ H.pool := by rwa [repOf_partner hr]
    simp only [pairWeight,Function.comp_apply,
      show H.relabel p (8*r) = 8*r from shuffle_of_fixed_rep H.pool_subset _ _ free,
      show H.relabel p (8*partner M r) = 8*partner M r from shuffle_of_fixed_rep H.pool_subset _ _ h₂]

theorem active_unchanged (H : Plan A M z q target) (p : H.Outcome) {b : ℕ} (hb : b ∈ H.active) :
    H.relabel p (8*H.member (b-1) 2) = 8*H.member (b-1) 2 ∧
    H.relabel p (8*H.member b 1) = 8*H.member b 1 := by
  constructor <;> apply shuffle_of_fixed_rep H.pool_subset p.1 p.2 <;> intro free
  · exact (mem_sdiff.mp free).2 (mem_union_left _ (mem_image_of_mem _ hb))
  · exact (mem_sdiff.mp free).2 (mem_union_right _ (mem_image_of_mem _ hb))

theorem transfer_unchanged (H : Plan A M z q target) (p : H.Outcome) (b : ℕ) :
    transfer H.active H.member (capacity z ∘ H.relabel p) b = transfer H.active H.member (capacity z) b := by
  by_cases hb : b ∈ H.active
  · simp [transfer,hb,(H.active_unchanged p hb).1,(H.active_unchanged p hb).2]
  · simp [transfer,hb]

private theorem ordinary_unchanged (H : Plan A M z q target) (large : 2000000 ≤ M)
    (shift : 1000000000*z ≤ M) (p : H.Outcome) {b : Block} (hb : b ∈ H.ordinaryList) :
    (b.reassign H.reassign).weight M (capacity z ∘ H.relabel p) =
      (b.reassign H.reassign).weight M (capacity z) := by
  simp only [ordinaryList,blockList,List.mem_append,List.mem_map,mem_toList] at hb
  rcases hb with (⟨r,hr,rfl⟩ | ⟨t,ht,rfl⟩) | ⟨s,hs,rfl⟩
  · have ho := (mem_sdiff.mp (mem_sdiff.mp hr).1).2
    simp [Block.reassign,Block.weight,Block.entries,
      show H.relabel p r = r from shuffle_of_ordinary H.pool_subset p.1 p.2 ho]
  · have ho := (mem_sdiff.mp (mem_filter.mp ht).1).2
    have hp := H.capacity_shuffled_pair large shift p (representative_mem_labels
      (H.perm.mapsTo (mem_sdiff.mp (H.attached t ht)).1))
    have he : H.relabel p t = t := shuffle_of_ordinary H.pool_subset p.1 p.2 ho
    simpa [Block.reassign,Block.weight,Block.entries,pairWeight,Nat.add_assoc,he]
      using congrArg (·+capacity z t) hp
  · have hp := H.capacity_shuffled_pair large shift p (representative_mem_labels
      (H.perm.mapsTo (mem_sdiff.mp (mem_sdiff.mp hs).1).1))
    simpa [Block.reassign,Block.weight,Block.entries,pairWeight] using hp

private theorem weighted_ordinary (M : ℕ) (f w : ℕ → ℕ) (row : List Block) :
    weight w (ordinaryEntries M f row) = (((row.map (fun b => (b.reassign f).weight M w)).sum : ℕ) : ℤ) := by
  induction row with
  | nil => rfl
  | cons h t ih =>
    simp [weight, ordinaryEntries, Block.weight] at ih ⊢
    omega


/-- Every permutation and orientation preserves the total capacity of every individual row. -/
theorem row_capacity (H : Plan A M z q target) (large : 2000000 ≤ M) (shift : 1000000000*z ≤ M)
    (p : H.Outcome) (i : Fin q) :
    weight (capacity z) (H.randomRow p i.val) = weight (capacity z)
      (rowLabels M H.active H.member H.reassign H.ordinaryList H.cut i.val) := by
  let cs := capacity z ∘ H.relabel p
  have initial : weight (capacity z) (H.randomRow p i.val) = weight cs
      (rowLabels M H.active H.member H.reassign H.ordinaryList H.cut i.val) := by
    simp [randomRow,weight,cs]
  rw [initial]
  rw [rowLabels_weight,rowLabels_weight]
  have same (k : Fin 3) := H.capacity_shuffled_pair large shift p (H.placed i k).1
  simp only [cs,same,H.transfer_unchanged]
  let row := slice H.ordinaryList H.cut i.val
  have eqn : row.map (fun b => (b.reassign H.reassign).weight M (capacity z ∘ H.relabel p)) =
      row.map (fun b => (b.reassign H.reassign).weight M (capacity z)) := by
    apply List.map_congr_left
    intro b hb
    exact H.ordinary_unchanged large shift p (List.mem_of_mem_take (List.mem_of_mem_drop hb))
  have cord : weight (capacity z ∘ H.relabel p) (ordinaryEntries M H.reassign row) =
      weight (capacity z) (ordinaryEntries M H.reassign row) := by rw [weighted_ordinary,weighted_ordinary,eqn]
  dsimp only [row] at cord
  rw [cord]

theorem randomRow_endpoints (H : Plan A M z q target) (large : 2000000 ≤ M)
    (shift : 1000000000*z ≤ M) (p : H.Outcome) (i : Fin q) :
    ∃ a b middle, H.randomRow p i.val = a :: (middle ++ [b]) ∧
      180*M < 1000*capacity z a ∧ 180*M < 1000*capacity z b := by
  let c := H.member i.val 0
  have hc : c ∈ labels M := (H.placed i 0).1
  have free := H.slot_free i 0 (Or.inl rfl)
  let pos : ↥H.pool := ⟨repOf M c,free⟩
  let rev := upperSide M c ^^ p.1 pos
  have hs := shuffle_old_sides H.pool_subset p.1 p.2 hc free
  change H.relabel p (8*c) = sideLabel M (p.2 pos).val rev ∧
    H.relabel p (8*partner M c) = sideLabel M (p.2 pos).val (!rev) at hs
  refine ⟨H.relabel p (8*c),H.relabel p (8*partner M c),
    ((ordinaryEntries M H.reassign (slice H.ordinaryList H.cut i.val)) ++
     [8*incoming H.active H.member i.val,8*partner M (H.member i.val 1),
      8*outgoing H.active H.member i.val,8*partner M (H.member i.val 2)]).map (H.relabel p),
     ?_,?_,?_⟩
  · simp [randomRow,rowLabels,c,List.append_assoc]
  · rw [hs.1]
    exact (orientedLength_bounds large shift rev (H.pool_subset (p.2 pos).prop)).1
  · rw [hs.2]
    exact (orientedLength_bounds large shift (!rev) (H.pool_subset (p.2 pos).prop)).1

end GraphBurningProbe.AssignedRows.Plan
