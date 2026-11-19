import BurningAttachmentAccounting

namespace GraphBurningProbe.SparseSpineLayout

open SimpleGraph Finset
open scoped Classical
variable {V : Type*} {G : SimpleGraph V} {cut : Finset (Sym2 V)} {M h : ℕ}

/-- Distances along the spine from the root of the attachment to the two original ends. -/
def leftOffset (L : SparseSpineLayout G cut M h) (A : L.AttachmentIndex) :=
  A.2.val - L.left A.1.1 A.1.2

def rightOffset (L : SparseSpineLayout G cut M h) (A : L.AttachmentIndex) :=
  L.right A.1.1 A.1.2 - A.2.val

def spineOrder (L : SparseSpineLayout G cut M h) (s : L.SpineIndex) :=
  L.right s.1 s.2 - L.left s.1 s.2 + 1

theorem attachment_offsets_add (L : SparseSpineLayout G cut M h) (A : L.AttachmentIndex) :
    L.leftOffset A + L.rightOffset A + 1 = L.spineOrder A.1 := by
  have inside := mem_Ioo.mp A.2.property
  dsimp only [leftOffset,rightOffset,spineOrder]
  omega

/-- End branches have a root within h of an original endpoint. -/
def AtEnd (L : SparseSpineLayout G cut M h) (A : L.AttachmentIndex) : Prop :=
  L.leftOffset A ≤ h ∨ L.rightOffset A ≤ h

abbrev EndIndex (L : SparseSpineLayout G cut M h) := {A : L.AttachmentIndex // L.AtEnd A}
abbrev InteriorIndex (L : SparseSpineLayout G cut M h) := {A : L.AttachmentIndex // ¬ L.AtEnd A}

theorem interior_iff (L : SparseSpineLayout G cut M h) (A : L.AttachmentIndex) :
    ¬ L.AtEnd A ↔ h < L.leftOffset A ∧ h < L.rightOffset A := by
  simp [AtEnd]

/-- False designates the left endpoint and true designates the right endpoint. The left
endpoint is chosen if a branch satisfies both tests. -/
noncomputable def chosenEnd (L : SparseSpineLayout G cut M h) (A : L.EndIndex) : L.SpineIndex × Bool :=
  (A.val.1,if L.leftOffset A.val ≤ h then false else true)

noncomputable def chosenOffset (L : SparseSpineLayout G cut M h) (A : L.EndIndex) :=
  if L.leftOffset A.val ≤ h then L.leftOffset A.val else L.rightOffset A.val

theorem chosenOffset_le (L : SparseSpineLayout G cut M h) (A : L.EndIndex) : L.chosenOffset A ≤ h := by
  by_cases atLeft : L.leftOffset A.val ≤ h
  · simp [chosenOffset,atLeft]
  · simpa [chosenOffset,atLeft] using A.property.resolve_left atLeft

variable [Finite V]

noncomputable def endLength (L : SparseSpineLayout G cut M h) :=
  ∑ A : L.EndIndex, L.attachmentLength A.val

noncomputable def interiorLength (L : SparseSpineLayout G cut M h) :=
  ∑ A : L.InteriorIndex, L.attachmentLength A.val

noncomputable def endLeaves (L : SparseSpineLayout G cut M h) (tree : G.IsTree) :=
  ∑ A : L.EndIndex, L.attachmentLeaves tree A.val

noncomputable def interiorLeaves (L : SparseSpineLayout G cut M h) (tree : G.IsTree) :=
  ∑ A : L.InteriorIndex, L.attachmentLeaves tree A.val

theorem end_add_interior_lengths (L : SparseSpineLayout G cut M h) :
    L.endLength + L.interiorLength = L.attachedEdges.ncard :=
  (Fintype.sum_subtype_add_sum_subtype L.AtEnd L.attachmentLength).trans L.sum_attachment_lengths

theorem end_add_interior_leaves (L : SparseSpineLayout G cut M h) (tree : G.IsTree) :
    L.endLeaves tree + L.interiorLeaves tree = ∑ A : L.AttachmentIndex, L.attachmentLeaves tree A :=
  Fintype.sum_subtype_add_sum_subtype L.AtEnd (L.attachmentLeaves tree)

theorem interior_leaf_height_bounds (L : SparseSpineLayout G cut M h) (tree : G.IsTree) :
    L.interiorLeaves tree ≤ L.interiorLength ∧
    (∑ A : L.InteriorIndex, L.attachmentHeight tree A.val) ≤ L.interiorLength :=
  ⟨sum_le_sum (fun A _ => (L.attachment_height_bounds tree A.val).2.2.1),
   sum_le_sum (fun A _ => (L.attachment_height_bounds tree A.val).2.1)⟩

noncomputable def extensionAt (L : SparseSpineLayout G cut M h) (tree : G.IsTree)
    (endpt : L.SpineIndex × Bool) := endpointExtension L.chosenEnd
      (fun A : L.EndIndex => L.attachmentHeight tree A.val) L.chosenOffset endpt

noncomputable def extLeft (L : SparseSpineLayout G cut M h) (tree : G.IsTree) (s : L.SpineIndex) :=
  L.extensionAt tree (s,false)

noncomputable def extRight (L : SparseSpineLayout G cut M h) (tree : G.IsTree) (s : L.SpineIndex) :=
  L.extensionAt tree (s,true)

noncomputable def totalExtension (L : SparseSpineLayout G cut M h) (tree : G.IsTree) :=
  ∑ s : L.SpineIndex, (L.extLeft tree s + L.extRight tree s)

/-- The actual endpoint extensions satisfy the manuscript's edge and leaf budget. -/
theorem totalExtension_add_endLeaves (L : SparseSpineLayout G cut M h) (tree : G.IsTree) :
    L.totalExtension tree + L.endLeaves tree ≤ L.endLength + 2*L.count := by
  letI fi (A : L.EndIndex) := Fintype.ofFinite (L.AttachmentVertex A.val)
  have budget := endpoint_extensions_of_tree_branches
    (fun A : L.EndIndex => L.attachmentGraph A.val) (fun A => L.attachment_tree tree A.val)
    (fun A => L.attachmentRoot tree A.val) L.chosenEnd L.chosenOffset
  change (∑ e : L.SpineIndex × Bool, L.extensionAt tree e) + L.endLeaves tree ≤
    L.endLength + 2*Fintype.card L.SpineIndex at budget
  rw [Fintype.sum_prod_type] at budget
  simp only [Fintype.sum_bool] at budget
  simpa only [totalExtension,extLeft,extRight,Nat.add_comm (L.extensionAt tree (_,true)) _,
    L.spineIndex_card] using budget

theorem extensionAt_le_height_bound (L : SparseSpineLayout G cut M h) (tree : G.IsTree)
    (e : L.SpineIndex × Bool) : L.extensionAt tree e ≤ h :=
  Finset.sup_le fun A _ => (Nat.sub_le _ _).trans (L.attachment_height_bounds tree A.val).1

noncomputable def extendedSpineOrder (L : SparseSpineLayout G cut M h) (tree : G.IsTree)
    (s : L.SpineIndex) := L.extLeft tree s + L.spineOrder s + L.extRight tree s

/-- Position in the extended spine, with zero at its artificial left end. -/
noncomputable def extendedRootCoord (L : SparseSpineLayout G cut M h) (tree : G.IsTree)
    (A : L.AttachmentIndex) := L.extLeft tree A.1 + L.leftOffset A

theorem extended_offsets_add (L : SparseSpineLayout G cut M h) (tree : G.IsTree) (A : L.AttachmentIndex) :
    L.extendedRootCoord tree A + (L.rightOffset A+L.extRight tree A.1) + 1 =
      L.extendedSpineOrder tree A.1 := by
  have := L.attachment_offsets_add A
  dsimp [extendedRootCoord,extendedSpineOrder]
  omega

/-- Every end branch has its root between its height and 2h from its chosen extended endpoint. -/
theorem end_attachment_margin (L : SparseSpineLayout G cut M h) (tree : G.IsTree) (A : L.EndIndex) :
    L.attachmentHeight tree A.val ≤ L.chosenOffset A + L.extensionAt tree (L.chosenEnd A) ∧
    L.chosenOffset A + L.extensionAt tree (L.chosenEnd A) ≤ 2*h :=
  endpointExtension_margin L.chosenEnd (fun i : L.EndIndex => L.attachmentHeight tree i.val)
    L.chosenOffset h (fun i => (L.attachment_height_bounds tree i.val).1) L.chosenOffset_le A

theorem left_attachment_margin (L : SparseSpineLayout G cut M h) (tree : G.IsTree)
    (A : L.AttachmentIndex) (near : L.leftOffset A ≤ h) :
    L.attachmentHeight tree A ≤ L.extendedRootCoord tree A ∧ L.extendedRootCoord tree A ≤ 2*h := by
  let a : L.EndIndex := ⟨A,Or.inl near⟩
  have bounds := L.end_attachment_margin tree a
  simpa only [a,chosenOffset,chosenEnd,if_pos near,extendedRootCoord,extLeft,
    Nat.add_comm (L.leftOffset A) _] using bounds

theorem right_attachment_margin (L : SparseSpineLayout G cut M h) (tree : G.IsTree)
    (A : L.AttachmentIndex) (notLeft : h < L.leftOffset A) (near : L.rightOffset A ≤ h) :
    let d := L.extendedSpineOrder tree A.1 - 1 - L.extendedRootCoord tree A
    L.attachmentHeight tree A ≤ d ∧ d ≤ 2*h := by
  let a : L.EndIndex := ⟨A,Or.inr near⟩
  have bounds := L.end_attachment_margin tree a
  have right : L.attachmentHeight tree A ≤ L.rightOffset A+L.extRight tree A.1 ∧
      L.rightOffset A+L.extRight tree A.1 ≤ 2*h := by
    simpa only [a,chosenOffset,chosenEnd,if_neg (Nat.not_le.mpr notLeft),extRight] using bounds
  have := L.extended_offsets_add tree A
  dsimp only
  omega

theorem interior_attachment_margins (L : SparseSpineLayout G cut M h) (tree : G.IsTree)
    (a : L.InteriorIndex) :
    h < L.extendedRootCoord tree a.val ∧
    h < L.extendedSpineOrder tree a.val.1 - 1 - L.extendedRootCoord tree a.val := by
  have near := (L.interior_iff a.val).mp a.property
  have frame := L.extended_offsets_add tree a.val
  dsimp only [extendedRootCoord] at *
  omega

/-- Orders of the unextended spines sum to their total edge length plus one vertex per spine. -/
theorem sum_spineOrder (L : SparseSpineLayout G cut M h) :
    (∑ s : L.SpineIndex, L.spineOrder s) = L.totalLength + L.count := by
  classical
  letI : Fintype (CutComponent G cut) := Fintype.ofFinite _
  have lengths : (∑ s : L.SpineIndex, (L.right s.1 s.2-L.left s.1 s.2)) = L.totalLength := by
    rw [Fintype.sum_sigma]
    apply sum_congr rfl
    intro C _
    rw [Finset.univ_eq_attach]
    exact sum_attach (L.kept C) (fun i => L.right C i-L.left C i)
  simp only [spineOrder,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,mul_one]
  rw [L.spineIndex_card,lengths]

theorem sum_extendedSpineOrder (L : SparseSpineLayout G cut M h) (tree : G.IsTree) :
    (∑ s : L.SpineIndex, L.extendedSpineOrder tree s) =
      L.totalLength + L.count + L.totalExtension tree := by
  simp only [extendedSpineOrder,totalExtension,sum_add_distrib,L.sum_spineOrder]
  omega

theorem extendedSpineOrder_lower (L : SparseSpineLayout G cut M h) (tree : G.IsTree) (s : L.SpineIndex) :
    20*M+1 ≤ L.extendedSpineOrder tree s := by
  have inside := (L.within s.1 s.2 s.2.property).2.1
  dsimp only [extendedSpineOrder,spineOrder]
  omega

end GraphBurningProbe.SparseSpineLayout
