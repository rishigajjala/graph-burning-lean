import BurningShuffledRows

namespace GraphBurningProbe.AssignedRows.Plan
open Finset SpinePairs InitialBlocks SpineCuts

variable {A : Finset ℕ} {M z q : ℕ} {target : ℕ → ℕ}

noncomputable def adjusted (H : Plan A M z q target) (i : Fin q) (o : ↥H.pool → Bool)
    (j : ↥H.pool) : Bool := by
  classical
  exact if h : ∃ k : Fin 3, repOf M (H.member i.val k) = j.val then
    upperSide M (H.member i.val h.choose) ^^ o j else o j

theorem adjusted_reserved (H : Plan A M z q target) (i : Fin q) (k : Fin 3)
    (o : ↥H.pool → Bool) {j : ↥H.pool} (e : repOf M (H.member i.val k) = j.val) :
    H.adjusted i o j = (upperSide M (H.member i.val k) ^^ o j) := by
  classical
  have h : ∃ t : Fin 3, repOf M (H.member i.val t) = j.val := ⟨k,e⟩
  have eqn := H.same_slot (i := i) (j := i) (s := h.choose) (t := k) (h.choose_spec.trans e.symm)
  simp only [adjusted,dif_pos h,show h.choose=k from congrArg Prod.snd eqn]

theorem adjusted_ordinary (H : Plan A M z q target) (i : Fin q)
    (o : ↥H.pool → Bool) {r : ℕ} (hr : r ∈ representatives M \ H.reserve) {j : ↥H.pool}
    (e : H.reassign r = j.val) : H.adjusted i o j = o j := by
  classical
  have hn : ¬ ∃ k : Fin 3, repOf M (H.member i.val k) = j.val := by
    rintro ⟨k,eqn⟩
    rw [← e,(H.placed i k).2] at eqn
    have he := H.perm.injOn (H.subset (H.tag (i,k)).prop) (mem_sdiff.mp hr).1 eqn
    exact (mem_sdiff.mp hr).2 (he ▸ (H.tag (i,k)).prop)
  simp [adjusted,hn]

noncomputable def physical (H : Plan A M z q target) (p : H.Outcome) (xs : List ℕ) : List ℕ :=
  (xs.map (H.relabel p)).map (capacity z)

noncomputable def small (H : Plan A M z q target) (i : Fin q) (p : H.Outcome) (j : ↥H.pool) :=
  orientedLength M z (H.adjusted i p.1 j) (p.2 j).val

theorem physical_pair (H : Plan A M z q target) (large : 2000000 ≤ M) (shift : 1000000000*z ≤ M)
    (i : Fin q) (p : H.Outcome) {r : ℕ} (hr : r ∈ labels M) {j : ↥H.pool} (he : repOf M r = j.val)
    (dir : H.adjusted i p.1 j = (upperSide M r ^^ p.1 j)) :
    H.physical p [8*r,8*partner M r] = [H.small i p j,pairCapacity M z-H.small i p j] := by
  have free : repOf M r ∈ H.pool := he ▸ j.prop
  have jj : (⟨repOf M r,free⟩ : ↥H.pool) = j := Subtype.ext he
  have hs := shuffle_old_sides H.pool_subset p.1 p.2 hr free
  let rev := upperSide M r ^^ p.1 j
  change H.relabel p (8*r) = sideLabel M (p.2 ⟨_,free⟩).val (upperSide M r ^^ p.1 ⟨_,free⟩) ∧
    H.relabel p (8*partner M r) = sideLabel M (p.2 ⟨_,free⟩).val (!(upperSide M r ^^ p.1 ⟨_,free⟩)) at hs
  rw [jj] at hs
  have hsum := Arrangement.orientedLength_complement large shift (H.pool_subset (p.2 j).prop) rev
  have eqn : orientedLength M z (!rev) (p.2 j).val = pairCapacity M z-orientedLength M z rev (p.2 j).val := by omega
  simp only [physical,List.map_cons,List.map_nil,hs.1,hs.2,small,dir]
  exact congrArg (fun t => [orientedLength M z rev (p.2 j).val,t]) eqn

theorem physical_ordinary_pair (H : Plan A M z q target) (large : 2000000 ≤ M)
    (shift : 1000000000*z ≤ M) (i : Fin q) (p : H.Outcome) {r : ℕ} (hr : r ∈ representatives M \ H.reserve) :
    H.physical p [8*H.reassign r,8*partner M (H.reassign r)] =
      [H.small i p ⟨H.reassign r,H.ordinary_rep_free hr⟩,
       pairCapacity M z-H.small i p ⟨H.reassign r,H.ordinary_rep_free hr⟩] := by
  have hm := H.perm.mapsTo (mem_sdiff.mp hr).1
  apply H.physical_pair large shift i p (representative_mem_labels hm) (repOf_id hm)
  rw [H.adjusted_ordinary i p.1 hr rfl]
  simp [upperSide,repOf_id hm]

theorem ordinary_realizes (H : Plan A M z q target) (large : 2000000 ≤ M)
    (shift : 1000000000*z ≤ M) (bound : ∀ r ∈ A, r < M) (i : Fin q) (p : H.Outcome)
    (b : Block) (hb : b ∈ H.ordinaryList) :
    (H.ordinaryPosition large shift bound i b hb).pattern.pieces (H.small i p) =
      H.physical p ((b.reassign H.reassign).entries M) := by
  change (H.ordinaryPattern b hb).pieces (H.small i p) = _
  simp only [ordinaryList,blockList,List.mem_append,List.mem_map,mem_toList] at hb
  rcases hb with (⟨r,hr,rfl⟩ | ⟨t,ht,rfl⟩) | ⟨s,hs,rfl⟩
  · have ordinary := (mem_sdiff.mp (mem_sdiff.mp hr).1).2
    have same : H.relabel p r=r := shuffle_of_ordinary H.pool_subset _ _ ordinary
    simp [ordinaryPattern,CutBlock.pieces,physical,Block.reassign,Block.entries,same]
  · have hr := H.attached t ht
    have ordinary := (mem_sdiff.mp (mem_filter.mp ht).1).2
    have same : H.relabel p t=t := shuffle_of_ordinary H.pool_subset _ _ ordinary
    have hp := H.physical_ordinary_pair large shift i p hr
    have pos : capacity z t ≠ 0 := by unfold capacity; omega
    simpa [ordinaryPattern,CutBlock.pieces,physical,Block.reassign,Block.entries,pos,same]
      using congrArg (fun l => l ++ [capacity z t]) hp.symm
  · have hr := (mem_sdiff.mp hs).1
    simpa [ordinaryPattern,CutBlock.pieces,Block.reassign,Block.entries]
      using (H.physical_ordinary_pair large shift i p hr).symm

theorem reserve_realizes (H : Plan A M z q target) (large : 2000000 ≤ M) (shift : 1000000000*z ≤ M)
    (i : Fin q) (k : Fin 3) (hk : k ≠ 0) (gain : ℕ) (eligible : gain ∈ labels M)
    (free : Prop) [Decidable free] (freeSlot : free → repOf M (H.member i.val k) ∈ H.pool)
    (unchanged : free → gain = H.member i.val k) (p : H.Outcome)
    (fixed : ¬ free → H.relabel p (8*gain) = 8*gain ∧
      H.relabel p (8*partner M (H.member i.val k)) = 8*partner M (H.member i.val k)) :
    (H.reservePosition large shift i k hk gain eligible free freeSlot unchanged).pattern.pieces (H.small i p) =
      H.physical p [8*gain,8*partner M (H.member i.val k)] := by
  by_cases h : free
  · have hpair := H.physical_pair large shift i p (H.placed i k).1
      (j := ⟨repOf M (H.member i.val k),freeSlot h⟩) rfl (H.adjusted_reserved i k p.1 rfl)
    simpa [reservePosition,h,unchanged h,CutBlock.pieces] using hpair.symm
  · simp [reservePosition,h,CutBlock.pieces,physical,(fixed h).1,(fixed h).2]

private theorem fixed_partner (H : Plan A M z q target) (p : H.Outcome) {r : ℕ}
    (hr : r ∈ labels M) (h : repOf M r ∈ fixedReps M H.active H.member) :
    H.relabel p (8*partner M r) = 8*partner M r := by
  apply shuffle_of_fixed_rep H.pool_subset _ _
  rw [repOf_partner hr]
  exact fun h' => (mem_sdiff.mp h').2 h

theorem lower_realizes (H : Plan A M z q target) (large : 2000000 ≤ M) (shift : 1000000000*z ≤ M)
    (i : Fin q) (p : H.Outcome) :
    (H.lowerPosition large shift i).pattern.pieces (H.small i p) =
      H.physical p [8*incoming H.active H.member i.val,8*partner M (H.member i.val 1)] := by
  unfold lowerPosition
  apply H.reserve_realizes
  intro hn
  have h : i.val ∈ H.active := not_not.mp hn
  refine ⟨by simpa [incoming,h] using (H.active_unchanged p h).1,?_⟩
  exact H.fixed_partner p (H.placed i 1).1 (mem_union_right _ (mem_image_of_mem _ h))

theorem upper_realizes (H : Plan A M z q target) (large : 2000000 ≤ M) (shift : 1000000000*z ≤ M)
    (i : Fin q) (p : H.Outcome) :
    (H.upperPosition large shift i).pattern.pieces (H.small i p) =
      H.physical p [8*outgoing H.active H.member i.val,8*partner M (H.member i.val 2)] := by
  unfold upperPosition
  apply H.reserve_realizes
  intro hn
  have h : i.val+1 ∈ H.active := not_not.mp hn
  refine ⟨by simpa [outgoing,h] using (H.active_unchanged p h).2,?_⟩
  apply H.fixed_partner p (H.placed i 2).1
  have he : repOf M (H.member ((i.val+1)-1) 2) ∈ fixedReps M H.active H.member :=
    mem_union_left _ (mem_image_of_mem _ h)
  simpa using he

end GraphBurningProbe.AssignedRows.Plan
