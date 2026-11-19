import BurningAssignedRows

namespace GraphBurningProbe.AssignedRows.Plan
open Finset
open SpinePairs InitialBlocks SpineCuts

variable {A : Finset ℕ} {M z q : ℕ} {target : ℕ → ℕ}

abbrev pool (H : Plan A M z q target) := representatives M \ fixedReps M H.active H.member

theorem same_slot (H : Plan A M z q target) {i j : Fin q} {s t : Fin 3}
    (eqn : repOf M (H.member i.val s) = repOf M (H.member j.val t)) : (i,s) = (j,t) := by
  rw [(H.placed i s).2,(H.placed j t).2] at eqn
  exact H.tag.injective (Subtype.ext (H.perm.injOn (H.subset (H.tag (i,s)).prop)
    (H.subset (H.tag (j,t)).prop) eqn))

theorem slot_free (H : Plan A M z q target) (i : Fin q) (k : Fin 3)
    (skip : k = 0 ∨ (k = 1 ∧ i.val ∉ H.active) ∨ (k = 2 ∧ i.val+1 ∉ H.active)) :
    repOf M (H.member i.val k) ∈ H.pool := by
  apply mem_sdiff.mpr
  refine ⟨repOf_mem (H.placed i k).1, ?_⟩
  intro hx
  rcases mem_union.mp hx with hx | hx
  · obtain ⟨b,hb,he⟩ := mem_image.mp hx
    have hh := H.internal b hb
    let j : Fin q := ⟨b-1,by omega⟩
    have hs := H.same_slot (i := j) (j := i) (s := 2) (t := k) he
    have hi : b-1=i.val := congrArg (fun p : Fin q × Fin 3 => p.1.val) hs
    have hk : (2 : Fin 3) = k := congrArg Prod.snd hs
    rcases skip with e | ⟨e,_⟩ | ⟨_,hn⟩
    · rw [e] at hk; contradiction
    · rw [e] at hk; contradiction
    · exact hn ((by omega : b = i.val+1) ▸ hb)
  · obtain ⟨b,hb,he⟩ := mem_image.mp hx
    let j : Fin q := ⟨b,(H.internal b hb).2⟩
    have hs := H.same_slot (i := j) (j := i) (s := 1) (t := k) he
    have hi : b=i.val := congrArg (fun p : Fin q × Fin 3 => p.1.val) hs
    have hk : (1 : Fin 3) = k := congrArg Prod.snd hs
    rcases skip with e | ⟨_,hn⟩ | ⟨e,_⟩
    · rw [e] at hk; contradiction
    · exact hn (hi ▸ hb)
    · rw [e] at hk; contradiction

theorem ordinary_rep_free (H : Plan A M z q target) {r : ℕ} (hr : r ∈ representatives M \ H.reserve) :
    H.reassign r ∈ H.pool := by
  obtain ⟨hre,hnot⟩ := mem_sdiff.mp hr
  apply mem_sdiff.mpr
  refine ⟨H.perm.mapsTo hre,?_⟩
  intro hx
  have none (j : Fin q) (k : Fin 3) (eqn : repOf M (H.member j.val k) = H.reassign r) : False := by
    rw [(H.placed j k).2] at eqn
    have h := H.perm.injOn (H.subset (H.tag (j,k)).prop) hre eqn
    exact hnot (h ▸ (H.tag (j,k)).prop)
  rcases mem_union.mp hx with hx | hx
  · obtain ⟨b,hb,he⟩ := mem_image.mp hx
    have h := H.internal b hb
    exact none ⟨b-1,by omega⟩ 2 he
  · obtain ⟨b,hb,he⟩ := mem_image.mp hx
    exact none ⟨b,(H.internal b hb).2⟩ 1 he

theorem ordinary_ne_end (H : Plan A M z q target) {r : ℕ} (hr : r ∈ representatives M \ H.reserve)
    (i : Fin q) : H.reassign r ≠ repOf M (H.member i.val 0) := by
  intro h
  rw [(H.placed i 0).2] at h
  obtain ⟨hr,hn⟩ := mem_sdiff.mp hr
  have he := H.perm.injOn hr (H.subset (H.tag (i,0)).prop) h
  exact hn (he ▸ (H.tag (i,0)).prop)

/-- Interior block together with the checks needed for the cut bound and the
original labels realizing its deterministic width. -/
structure Positioned (H : Plan A M z q target) (i : Fin q) where
  pattern : CutBlock ↥H.pool
  original : List ℕ
  width_eq : pattern.width = (original.map (capacity z)).sum
  spacing : M ≤ 500*pattern.width
  shape : match pattern with
    | .fixed l => l.length ≤ 3
    | .free _ P _ => P = pairCapacity M z
  other : ∀ j, pattern.slot = some j → j.val ≠ repOf M (H.member i.val 0)

noncomputable abbrev ordinaryList (H : Plan A M z q target) := blockList A M z H.reserve H.attach

theorem ordinary_shape (H : Plan A M z q target) {b : Block} (hb : b ∈ H.ordinaryList) :
    match b with
    | .single _ => True
    | .plain r | .triple r _ => r ∈ representatives M \ H.reserve := by
  simp only [ordinaryList,blockList,List.mem_append,List.mem_map,mem_toList] at hb
  rcases hb with (⟨r,_,rfl⟩ | ⟨t,ht,rfl⟩) | ⟨s,hs,rfl⟩
  · trivial
  · exact H.attached t ht
  · exact (mem_sdiff.mp hs).1

def ordinaryPattern (H : Plan A M z q target) : (b : Block) → b ∈ H.ordinaryList → CutBlock ↥H.pool
  | .single r, _ => .fixed [capacity z r]
  | .plain r, h => .free ⟨H.reassign r, H.ordinary_rep_free (H.ordinary_shape h)⟩ (pairCapacity M z) 0
  | .triple r t, h => .free ⟨H.reassign r, H.ordinary_rep_free (H.ordinary_shape h)⟩ (pairCapacity M z) (capacity z t)

def ordinaryPosition (H : Plan A M z q target) (large : 2000000 ≤ M) (shift : 1000000000*z ≤ M)
    (bound : ∀ r ∈ A, r < M) (i : Fin q) (b : Block) (hb : b ∈ H.ordinaryList) : Positioned H i := by
  let P := H.ordinaryPattern b hb
  have w : P.width = (b.reassign H.reassign).weight M (capacity z) := by
    cases b with
    | single r => simp [P,ordinaryPattern,CutBlock.width,Block.reassign,Block.weight,Block.entries]
    | plain r =>
      have hr : r ∈ representatives M \ H.reserve := H.ordinary_shape hb
      have h := pairWeight_capacity large shift (H.perm.mapsTo (mem_sdiff.mp hr).1)
      simpa [P,ordinaryPattern,CutBlock.width,Block.reassign,Block.weight,Block.entries,pairWeight] using h.symm
    | triple r t =>
      have hr : r ∈ representatives M \ H.reserve := H.ordinary_shape hb
      have h := pairWeight_capacity large shift (H.perm.mapsTo (mem_sdiff.mp hr).1)
      simpa [P,ordinaryPattern,CutBlock.width,Block.reassign,Block.weight,Block.entries,pairWeight,Nat.add_assoc]
        using congrArg (·+capacity z t) h.symm
  have same := reassign_block_capacity H.reserve H.attach H.reassign large shift
    (fun _ hr => H.perm.mapsTo hr) H.attached hb
  have small := (block_capacity_bounds H.reserve H.attach large shift bound H.attached hb).1
  refine ⟨P,(b.reassign H.reassign).entries M,w,by omega,?_,?_⟩
  · cases b <;> simp [P,ordinaryPattern]
  · intro j hj
    cases b with
    | single r => simp [P,ordinaryPattern,CutBlock.slot] at hj
    | plain r =>
      have hr : r ∈ representatives M \ H.reserve := H.ordinary_shape hb
      have eqn := Option.some.inj hj
      exact (congrArg Subtype.val eqn) ▸ H.ordinary_ne_end hr i
    | triple r t =>
      have hr : r ∈ representatives M \ H.reserve := H.ordinary_shape hb
      have eqn := Option.some.inj hj
      exact (congrArg Subtype.val eqn) ▸ H.ordinary_ne_end hr i

/-- Realize either a switched reserved pair as two fixed intervals, or an untouched
reserved pair as a free two-interval block. -/
def reservePosition (H : Plan A M z q target) (large : 2000000 ≤ M)
    (shift : 1000000000*z ≤ M) (i : Fin q) (k : Fin 3) (hk : k ≠ 0)
    (gain : ℕ) (eligible : gain ∈ labels M) (free : Prop) [Decidable free]
    (freeSlot : free → repOf M (H.member i.val k) ∈ H.pool)
    (unchanged : free → gain = H.member i.val k) : Positioned H i := by
  let r := H.member i.val k
  have hr : r ∈ labels M := (H.placed i k).1
  let entries := [8*gain,8*partner M r]
  have hw : (entries.map (capacity z)).sum = capacity z (8*gain) + capacity z (8*partner M r) := by
    simp [entries]
  by_cases h : free
  · let p : ↥H.pool := ⟨repOf M r,freeSlot h⟩
    have hp := (radius_bounds_and_capacity large shift hr).2.2
    have he : (entries.map (capacity z)).sum = pairCapacity M z := by rw [hw,unchanged h]; exact hp
    have hbig := (pairCapacity_bounds large shift).1
    refine ⟨.free p (pairCapacity M z) 0,entries,?_,?_,rfl,?_⟩
    · simpa [CutBlock.width] using he.symm
    · change M ≤ 500*(pairCapacity M z+0); omega
    · intro j hj eqn
      have hsame := H.same_slot (i := i) (j := i) (s := k) (t := 0)
        ((congrArg Subtype.val (Option.some.inj hj)).trans eqn)
      exact hk (congrArg Prod.snd hsame)
  · have hbig := (radius_bounds_and_capacity large shift eligible).2.1
    refine ⟨.fixed (entries.map (capacity z)),entries,rfl,?_,by simp [entries],?_⟩
    · change M ≤ 500*(entries.map (capacity z)).sum
      rw [hw]
      unfold capacity
      omega
    · intro j hj; contradiction

def lowerPosition (H : Plan A M z q target) (large : 2000000 ≤ M) (shift : 1000000000*z ≤ M)
    (i : Fin q) : Positioned H i := by
  have eg : incoming H.active H.member i.val ∈ labels M := by
    by_cases hb : i.val ∈ H.active
    · have hh := H.internal i.val hb
      simpa [incoming,hb] using (H.placed (⟨i.val-1,by have := i.isLt; omega⟩ : Fin q) 2).1
    · simpa [incoming,hb] using (H.placed i 1).1
  exact H.reservePosition large shift i 1 (by decide) _ eg (i.val ∉ H.active)
    (fun h => H.slot_free i 1 (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h => by simp [incoming,h])

def upperPosition (H : Plan A M z q target) (large : 2000000 ≤ M) (shift : 1000000000*z ≤ M)
    (i : Fin q) : Positioned H i := by
  have eg : outgoing H.active H.member i.val ∈ labels M := by
    by_cases hb : i.val+1 ∈ H.active
    · simpa [outgoing,hb] using (H.placed (⟨i.val+1,(H.internal _ hb).2⟩ : Fin q) 1).1
    · simpa [outgoing,hb] using (H.placed i 2).1
  exact H.reservePosition large shift i 2 (by decide) _ eg (i.val+1 ∉ H.active)
    (fun h => H.slot_free i 2 (Or.inr (Or.inr ⟨rfl,h⟩))) (fun h => by simp [outgoing,h])

end GraphBurningProbe.AssignedRows.Plan
