import BurningSpineAccounting
import BurningBranchHeight

namespace GraphBurningProbe.SparseSpineLayout

open SimpleGraph Finset
open scoped Classical
variable {V : Type*} {G : SimpleGraph V} {cut : Finset (Sym2 V)} {M h : ℕ}

/-- A retained spine together with its component. -/
abbrev SpineIndex (L : SparseSpineLayout G cut M h) := Σ C : CutComponent G cut, ↥(L.kept C)

/-- One projection fiber at a strict interior coordinate of a retained spine. -/
abbrev AttachmentIndex (L : SparseSpineLayout G cut M h) :=
  Σ s : L.SpineIndex, ↥(Ioo (L.left s.1 s.2) (L.right s.1 s.2))

noncomputable instance spineIndexFintype [Finite V] (L : SparseSpineLayout G cut M h) :
    Fintype L.SpineIndex := by
  letI : Fintype (CutComponent G cut) := Fintype.ofFinite _
  exact inferInstanceAs (Fintype (Σ C : CutComponent G cut, ↥(L.kept C)))

noncomputable instance attachmentIndexFintype [Finite V] (L : SparseSpineLayout G cut M h) :
    Fintype L.AttachmentIndex :=
  inferInstanceAs (Fintype (Σ s : L.SpineIndex, ↥(Ioo (L.left s.1 s.2) (L.right s.1 s.2))))

abbrev AttachmentVertex (L : SparseSpineLayout G cut M h) (A : L.AttachmentIndex) :=
  {x : A.1.1 // L.projection A.1.1 x = A.2.val}

abbrev attachmentGraph (L : SparseSpineLayout G cut M h) (A : L.AttachmentIndex) :
    SimpleGraph (L.AttachmentVertex A) := L.branchGraph A.1.1 A.2.val

private theorem attachment_coordinate_le (L : SparseSpineLayout G cut M h) (A : L.AttachmentIndex) :
    A.2.val ≤ (L.path A.1.1).length := by
  have hr := (mem_Ioo.mp A.2.property).2
  have limit := (L.within A.1.1 A.1.2 A.1.2.property).2.2
  omega

def attachmentRoot (L : SparseSpineLayout G cut M h) (tree : G.IsTree) (A : L.AttachmentIndex) :
    L.AttachmentVertex A :=
  ⟨(L.path A.1.1).getVert A.2.val,L.projection_getVert tree _ (L.attachment_coordinate_le A)⟩

theorem attachment_tree (L : SparseSpineLayout G cut M h) (tree : G.IsTree) (A : L.AttachmentIndex) :
    (L.attachmentGraph A).IsTree :=
  (L.branchGraph_isTree_and_height tree _ (L.attachment_coordinate_le A)).1

noncomputable def attachmentLength (L : SparseSpineLayout G cut M h) (A : L.AttachmentIndex) : ℕ :=
  (L.attachmentGraph A).edgeSet.ncard

noncomputable def attachmentLeaves [Finite V] (L : SparseSpineLayout G cut M h)
    (tree : G.IsTree) (A : L.AttachmentIndex) : ℕ := by
  letI := Fintype.ofFinite (L.AttachmentVertex A)
  exact (leavesAwayFromRoot (L.attachmentGraph A) (L.attachmentRoot tree A)).card

noncomputable def attachmentHeight [Finite V] (L : SparseSpineLayout G cut M h)
    (tree : G.IsTree) (A : L.AttachmentIndex) : ℕ := by
  letI := Fintype.ofFinite (L.AttachmentVertex A)
  exact branchHeight (L.attachmentGraph A) (L.attachmentRoot tree A)

theorem attachment_height_bounds [Finite V] (L : SparseSpineLayout G cut M h)
    (tree : G.IsTree) (A : L.AttachmentIndex) :
    L.attachmentHeight tree A ≤ h ∧ L.attachmentHeight tree A ≤ L.attachmentLength A ∧
    L.attachmentLeaves tree A ≤ L.attachmentLength A ∧
    L.attachmentHeight tree A ≤ L.attachmentLength A - L.attachmentLeaves tree A + 1 := by
  letI := Fintype.ofFinite (L.AttachmentVertex A)
  obtain ⟨ht,root,eqn,bound⟩ := L.branchGraph_isTree_and_height tree A.1.1 (L.attachment_coordinate_le A)
  have same : root = L.attachmentRoot tree A := Subtype.ext eqn
  refine ⟨?_,branchHeight_le_edges ht _,leavesAwayFromRoot_card_le_edges ht _,
    branchHeight_le_edges_sub_leaves ht _⟩
  change (univ.sup fun x => (L.attachmentGraph A).dist (L.attachmentRoot tree A) x) ≤ h
  rw [← same]
  exact Finset.sup_le (fun x _ => bound x)

theorem spineIndex_card [Finite V] (L : SparseSpineLayout G cut M h) :
    Fintype.card L.SpineIndex = L.count := by
  letI : Fintype (CutComponent G cut) := Fintype.ofFinite _
  simp [SpineIndex,count,Fintype.card_sigma]

private theorem attachment_of_same_vertex (L : SparseSpineLayout G cut M h)
    {A B : L.AttachmentIndex} {x : L.AttachmentVertex A} {y : L.AttachmentVertex B}
    (eq : x.val.val = y.val.val) : A = B := by
  obtain ⟨⟨C,i⟩,j⟩ := A
  obtain ⟨⟨D,k⟩,l⟩ := B
  have rhs : x.val.val ∈ D.supp := eq ▸ y.val.property
  have cEq : C = D := ConnectedComponent.eq_of_common_vertex (c := C) (c' := D) x.val.property rhs
  cases cEq
  have xy : x.val = y.val := Subtype.ext eq
  have same : j.val = l.val := x.property.symm.trans ((congrArg (L.projection C) xy).trans y.property)
  have jr := mem_Ioo.mp j.property
  have lr := mem_Ioo.mp l.property
  change L.left C i < j.val ∧ j.val < L.right C i at jr
  change L.left C k < l.val ∧ l.val < L.right C k at lr
  have eqIndex : i = k := by
    apply Subtype.ext
    rcases lt_trichotomy i.val k.val with lt | eq | gt
    · have gap := L.disjoint C i k i.property k.property lt
      omega
    · exact eq
    · have gap := L.disjoint C k i k.property i.property gt
      omega
  subst k
  obtain rfl : j = l := Subtype.ext same
  rfl

private def forgetEdge (L : SparseSpineLayout G cut M h) (A : L.AttachmentIndex)
    (e : (L.attachmentGraph A).edgeSet) : Sym2 V :=
  Sym2.map (fun x : L.AttachmentVertex A => x.val.val) e.val

private theorem attachment_edge_mem (L : SparseSpineLayout G cut M h) (A : L.AttachmentIndex)
    (e : (L.attachmentGraph A).edgeSet) : L.forgetEdge A e ∈ L.attachedEdges := by
  rcases e with ⟨z,hz⟩
  induction z using Sym2.inductionOn with
  | hf x y =>
    have bounds := mem_Ioo.mp A.2.property
    refine ⟨A.1.1,A.1.2,A.1.2.property,x.val,y.val,hz,x.property.trans y.property.symm,?_,?_,rfl⟩
    · rw [x.property];exact bounds.1
    · rw [x.property];exact bounds.2

private theorem attachment_of_same_edge (L : SparseSpineLayout G cut M h) {A B : L.AttachmentIndex}
    {e : (L.attachmentGraph A).edgeSet} {f : (L.attachmentGraph B).edgeSet}
    (eq : L.forgetEdge A e = L.forgetEdge B f) : A = B := by
  rcases e with ⟨z,hz⟩
  rcases f with ⟨w,hw⟩
  induction z using Sym2.inductionOn with
  | hf x y =>
    induction w using Sym2.inductionOn with
    | hf u v =>
      rcases Sym2.eq_iff.mp eq with same | flip
      · exact L.attachment_of_same_vertex (x := x) (y := u) same.1
      · exact L.attachment_of_same_vertex (x := x) (y := v) flip.1

/-- Summing the edge counts of the actual attachment trees counts each attached edge once. -/
theorem sum_attachment_lengths [Finite V] (L : SparseSpineLayout G cut M h) :
    (∑ A : L.AttachmentIndex, L.attachmentLength A) = L.attachedEdges.ncard := by
  let proj (e : Σ A : L.AttachmentIndex, (L.attachmentGraph A).edgeSet) : L.attachedEdges :=
    ⟨L.forgetEdge e.1 e.2,L.attachment_edge_mem e.1 e.2⟩
  have inj : Function.Injective proj := by
    rintro ⟨A,e⟩ ⟨B,f⟩ eq
    have raw : L.forgetEdge A e = L.forgetEdge B f := congrArg Subtype.val eq
    obtain rfl := L.attachment_of_same_edge raw
    have same : e = f := Subtype.ext (Sym2.map.injective
      (f := fun x : L.AttachmentVertex A => x.val.val)
      (Subtype.val_injective.comp Subtype.val_injective) raw)
    subst f
    rfl
  have onto : Function.Surjective proj := by
    rintro ⟨z,C,i,hi,x,y,adj,same,left,right,rfl⟩
    let A : L.AttachmentIndex :=
      ⟨⟨C,⟨i,hi⟩⟩,⟨L.projection C x,mem_Ioo.mpr ⟨left,right⟩⟩⟩
    let X : L.AttachmentVertex A := ⟨x,rfl⟩
    let Y : L.AttachmentVertex A := ⟨y,same.symm⟩
    exact ⟨⟨A,⟨s(X,Y),adj⟩⟩,rfl⟩
  have eqn := Nat.card_congr (Equiv.ofBijective proj ⟨inj,onto⟩)
  rw [Nat.card_sigma] at eqn
  exact eqn

/-- A vertex outside the remainder belongs to exactly one interior projection fiber. -/
theorem unique_attachment_of_not_remainder (L : SparseSpineLayout G cut M h)
    {v : V} (outside : v ∉ L.remainderVertices) :
    ∃! A : L.AttachmentIndex, ∃ x : L.AttachmentVertex A, x.val.val = v := by
  let C := (G.deleteEdges (cut : Set (Sym2 V))).connectedComponentMk v
  let x : C := ⟨v,rfl⟩
  have missing := mt (L.mem_remainderVertices_iff C x).mpr outside
  push Not at missing
  obtain ⟨i,hi,lo,high⟩ := missing
  let A : L.AttachmentIndex := ⟨⟨C,⟨i,hi⟩⟩,⟨L.projection C x,mem_Ioo.mpr ⟨lo,high⟩⟩⟩
  let X : L.AttachmentVertex A := ⟨x,rfl⟩
  refine ⟨A,⟨X,rfl⟩,?_⟩
  rintro B ⟨y,eq⟩
  exact L.attachment_of_same_vertex (x := y) (y := X) eq

/-- Every vertex in an attachment is within the branch height of its actual path root in G. -/
theorem ambient_dist_le_attachment_height [Finite V] (L : SparseSpineLayout G cut M h)
    (tree : G.IsTree) (A : L.AttachmentIndex) (x : L.AttachmentVertex A) :
    G.dist ((L.attachmentRoot tree A).val.val) x.val.val ≤ L.attachmentHeight tree A := by
  letI := Fintype.ofFinite (L.AttachmentVertex A)
  let root := L.attachmentRoot tree A
  let embed : L.attachmentGraph A →g G :=
    { toFun := fun v => v.val.val
      map_rel' := fun adj => (G.deleteEdges_le (cut : Set (Sym2 V))) adj }
  obtain ⟨p,len⟩ := ((L.attachment_tree tree A).connected root x).exists_walk_length_eq_dist
  have short := SimpleGraph.dist_le (p.map embed)
  rw [Walk.length_map,len] at short
  exact short.trans (dist_le_branchHeight (L.attachmentGraph A) root x)

theorem sum_attachment_heights_le [Finite V] (L : SparseSpineLayout G cut M h) (tree : G.IsTree) :
    (∑ A : L.AttachmentIndex, L.attachmentHeight tree A) ≤ L.attachedEdges.ncard := by
  rw [← L.sum_attachment_lengths]
  exact sum_le_sum (fun A _ => (L.attachment_height_bounds tree A).2.1)

theorem sum_attachment_leaves_le [Finite V] (L : SparseSpineLayout G cut M h) (tree : G.IsTree) :
    (∑ A : L.AttachmentIndex, L.attachmentLeaves tree A) ≤ L.attachedEdges.ncard := by
  rw [← L.sum_attachment_lengths]
  exact sum_le_sum (fun A _ => (L.attachment_height_bounds tree A).2.2.1)

private theorem unique_leaf_count {W : Type*} [Fintype W] (H : SimpleGraph W) :
    Nat.card {x : W // ∃! y, H.Adj x y} = leafCount H := by
  classical
  simp [Nat.card_eq_fintype_card,Fintype.card_subtype,leafCount,degree_eq_one_iff_existsUnique_adj]

/-- Every original leaf counts either towards a remainder or attachment leaf total or
towards one of the two endpoints of a kept spine. -/
theorem leaf_count_le_remainder_attachments_endpoints [Fintype V] (L : SparseSpineLayout G cut M h)
    (tree : G.IsTree) : leafCount G ≤ leafCount L.remainderGraph +
      (∑ A : L.AttachmentIndex, L.attachmentLeaves tree A) + 2*L.count := by
  classical
  letI vtx (A : L.AttachmentIndex) := Fintype.ofFinite (L.AttachmentVertex A)
  let R := {x : L.remainderVertices // ∃! y, L.remainderGraph.Adj x y}
  let Ends := L.SpineIndex × Bool
  let Leaf (A : L.AttachmentIndex) := ↥(leavesAwayFromRoot (L.attachmentGraph A) (L.attachmentRoot tree A))
  let D := R ⊕ ((Σ A : L.AttachmentIndex, Leaf A) ⊕ Ends)
  let map : D → V
    | .inl a => a.val.val
    | .inr (.inl ⟨_,a⟩) => a.val.val.val
    | .inr (.inr ⟨⟨C,i⟩,b⟩) =>
      ((L.path C).getVert (if b then L.right C i else L.left C i) : V)
  have includes : {x : V | ∃! y, G.Adj x y} ⊆ Set.range map := by
    intro x leaf
    rcases L.leaf_locations tree leaf with rem | ends | side
    · obtain ⟨z,eq,deg⟩ := rem
      exact ⟨.inl ⟨z,deg⟩,eq⟩
    · obtain ⟨C,i,hi,eq | eq⟩ := ends
      · exact ⟨.inr (.inr ⟨⟨C,⟨i,hi⟩⟩,false⟩),eq.symm⟩
      · exact ⟨.inr (.inr ⟨⟨C,⟨i,hi⟩⟩,true⟩),eq.symm⟩
    · obtain ⟨C,i,hi,j,lo,high,z,eq,ne,leaf⟩ := side
      let A : L.AttachmentIndex := ⟨⟨C,⟨i,hi⟩⟩,⟨j,mem_Ioo.mpr ⟨lo,high⟩⟩⟩
      have degree : ((L.attachmentGraph A).neighborSet z).ncard = 1 := by
        change Nat.card ((L.attachmentGraph A).neighborSet z) = 1
        rw [Nat.card_eq_fintype_card,card_neighborSet_eq_degree]
        exact degree_eq_one_iff_existsUnique_adj.mpr leaf
      let z' : Leaf A := ⟨z,(mem_leavesAwayFromRoot _ _ _).mpr
        ⟨fun h => ne (congrArg Subtype.val h),degree⟩⟩
      exact ⟨.inr (.inl ⟨A,z'⟩),eq⟩
  let ontoRange (d : D) : Set.range map := ⟨map d,d,rfl⟩
  have onto : Function.Surjective ontoRange := by
    rintro ⟨_,d,rfl⟩
    exact ⟨d,rfl⟩
  have bound : leafCount G ≤ Nat.card D := by
    rw [← unique_leaf_count G]
    exact (Set.ncard_le_ncard includes).trans (Nat.card_le_card_of_surjective ontoRange onto)
  have remCount : Nat.card R = leafCount L.remainderGraph := unique_leaf_count _
  have leafCount' (A : L.AttachmentIndex) : Nat.card (Leaf A) = L.attachmentLeaves tree A := by
    change Nat.card ↥(leavesAwayFromRoot (L.attachmentGraph A) (L.attachmentRoot tree A)) = _
    rw [Nat.card_eq_fintype_card,Fintype.card_coe]
    rfl
  have endCount : Nat.card Ends = 2*L.count := by
    rw [show Nat.card Ends = Nat.card L.SpineIndex * Nat.card Bool by exact Nat.card_prod _ _]
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,L.spineIndex_card,Fintype.card_bool,mul_comm]
  dsimp only [D] at bound
  rw [Nat.card_sum,Nat.card_sum,remCount,Nat.card_sigma,endCount] at bound
  simpa only [leafCount',Nat.add_assoc] using bound

end GraphBurningProbe.SparseSpineLayout
