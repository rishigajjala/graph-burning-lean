import BurningAttachmentExtensions
import BurningSparseRemainderBridge
import BurningSparseTargets

namespace GraphBurningProbe.SparseSpineLayout

open SimpleGraph Finset
open AssignedRows InitialBlocks
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {cut : Finset (Sym2 V)} {M h : ℕ}

/-- Budgets for the three disjoint uses of labels in the small-attachment case. -/
structure SmallAttachmentBudget (L : SparseSpineLayout G cut M h) (tree : G.IsTree) where
  remainder : Finset ℕ
  remCenter : remainder → V
  remValid : Remainder.Valid M remainder
  remCovers : ∀ x ∈ L.remainderVertices, ∃ r : remainder, G.dist (remCenter r) x ≤ r.val
  repair : Fin (300000*L.interiorLength/M) → ℕ
  repairInjective : Function.Injective repair
  repairSpec : ∀ i, h ≤ repair i ∧ 8 ∣ repair i ∧ 100*repair i < M
  repair_unused : ∀ i, repair i ∉ remainder
  available : Finset ℕ
  available_subset : available ⊆ range M
  available_unused : ∀ r ∈ available, r ∉ remainder
  available_unreserved : ∀ r ∈ available, ∀ i, r ≠ repair i
  eligible : pairLabels M ⊆ available
  target : ℕ → ℕ
  plan : Plan available M 0 L.count target
  room : ∀ i : Fin L.count, L.extendedSpineOrder tree
    ((Fintype.equivFinOfCardEq L.spineIndex_card).symm i) + 32 ≤ target i.val

/-- Reserve the branch-repair radii, keep every eligible pair, and instantiate the plan
on the actual extended spines. -/
theorem prepare_small_attachment_budget (L : SparseSpineLayout G cut M h) (tree : G.IsTree)
    (large : 2000000 ≤ M) (order : Fintype.card V = M*M) (qpos : 0 < L.count)
    (few : 100000000*L.count ≤ M) (long : 999998*(M*M) < 1000000*L.totalLength)
    (height : 1000000000000000*h ≤ M) (leaves : M < 4*leafCount G)
    (small : L.attachedEdges.ncard < 3*(h*M)) : Nonempty (L.SmallAttachmentBudget tree) := by
  classical
  letI : Fintype L.remainderVertices := Fintype.ofFinite _
  obtain ⟨R,center,valid,cover,surplus⟩ := L.remainder_cover_and_surplus tree (by omega) order qpos long
  have lengthSplit := L.end_add_interior_lengths
  have hpos : 0 < h := by
    by_contra! zero
    have eq : h=0 := by omega
    simp [eq] at small
  obtain ⟨repair,inj,bounds,repairCost⟩ := interior_branch_repair_labels hpos height
    (X := L.interiorLength) (by omega)
  let Q := univ.image repair
  have outside (i) : repair i ∉ R := by
    intro used
    exact (valid _ used).2.2 (Nat.mod_eq_zero_of_dvd (bounds i).2.1)
  have subset : Q ⊆ range M \ R := by
    intro r hr
    obtain ⟨i,_,rfl⟩ := mem_image.mp hr
    have b := (bounds i).2.2
    exact mem_sdiff.mpr ⟨mem_range.mpr (by omega),outside i⟩
  let A := (range M \ R) \ Q
  have inRange : A ⊆ range M := fun _ hr => (mem_sdiff.mp (mem_sdiff.mp hr).1).1
  have freeR : ∀ r ∈ A, r ∉ R := fun _ hr => (mem_sdiff.mp (mem_sdiff.mp hr).1).2
  have freeQ : ∀ r ∈ A, ∀ i, r ≠ repair i := by
    rintro r hr i rfl
    exact (mem_sdiff.mp hr).2 (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
  have eligible : pairLabels M ⊆ A := by
    intro r hr
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hr
    have range := SpinePairs.radius_bounds_and_capacity (z := 0) large (by omega) ha
    have outsideR : 8*a ∉ R := fun hit => (valid _ hit).2.2 (by omega)
    have outsideQ : 8*a ∉ Q := by
      intro hit
      obtain ⟨i,_,eq⟩ := mem_image.mp hit
      have size := (bounds i).2.2
      omega
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_range.mpr (by omega),outsideR⟩,outsideQ⟩
  have spent : labelCapacity Q = ∑ i, (2*repair i+1) := by
    unfold labelCapacity Q
    exact sum_image (fun _ _ _ _ e => inj e)
  have capacityEq : labelCapacity A + labelCapacity Q = labelCapacity (range M \ R) :=
    sum_sdiff subset
  have leavesSplit := L.end_add_interior_leaves tree
  have sameLeaf (i j : Fintype L.remainderVertices) :
      @leafCount _ i L.remainderGraph = @leafCount _ j L.remainderGraph := by
    rw [Subsingleton.elim i j]
  have leafBound : leafCount G ≤ leafCount L.remainderGraph +
      (∑ A : L.AttachmentIndex, L.attachmentLeaves tree A) + 2*L.count :=
    (L.leaf_count_le_remainder_attachments_endpoints tree).trans_eq
      (congrArg (fun x => x + (∑ A : L.AttachmentIndex, L.attachmentLeaves tree A) + 2*L.count)
        (sameLeaf _ _))
  have budget : L.totalLength+L.count + L.totalExtension tree + 32*L.count ≤ labelCapacity A :=
    small_attached_branch_surplus (Xend := L.endLength) (Xint := L.interiorLength)
      (endLeaves := L.endLeaves tree) (intLeaves := L.interiorLeaves tree)
      (remainderLeaves := leafCount L.remainderGraph) (reservedCapacity := labelCapacity Q)
      (initial := labelCapacity (range M \ R)) few leaves (by omega)
      (L.interior_leaf_height_bounds tree).1 (by omega) (L.totalExtension_add_endLeaves tree)
      (by rwa [spent]) capacityEq.ge
  let spines : Fin L.count ≃ L.SpineIndex := (Fintype.equivFinOfCardEq L.spineIndex_card).symm
  let need (i : Fin L.count) := L.extendedSpineOrder tree (spines i)
  have allNeed : (∑ i, need i) = L.totalLength+L.count+L.totalExtension tree :=
    (spines.sum_comp (L.extendedSpineOrder tree)).trans (L.sum_extendedSpineOrder tree)
  obtain ⟨target,plan,room⟩ := exists_spine_plan (z := 0) A need large (by omega) qpos (by omega)
    eligible (fun _ hr => ⟨Nat.zero_le _,mem_range.mp (inRange hr)⟩)
    (fun i => (Nat.le_succ _).trans (L.extendedSpineOrder_lower tree (spines i)))
    (by rw [allNeed]; simpa only [capacity,Nat.sub_zero,labelCapacity] using budget)
  exact ⟨⟨R,center,valid,cover,repair,inj,bounds,outside,A,inRange,freeR,freeQ,eligible,
    target,plan,room⟩⟩

end GraphBurningProbe.SparseSpineLayout
