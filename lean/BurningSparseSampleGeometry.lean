import BurningSampledSpineCover
import BurningAttachmentExtensions
import BurningSpineAugmentation

namespace GraphBurningProbe.SparseSpineLayout

open SimpleGraph Finset SpineAugmentation
open scoped BigOperators Classical

variable {V : Type*} [Finite V] {G : SimpleGraph V} {cut : Finset (Sym2 V)} {M h : ℕ}

private noncomputable def insertions (L : SparseSpineLayout G cut M h)
    (tree : G.IsTree) (cap : L.SpineIndex → ℕ) (s : L.SpineIndex) :=
  cap s-L.extendedSpineOrder tree s

private noncomputable def paddedVertex (L : SparseSpineLayout G cut M h)
    (tree : G.IsTree) (cap : L.SpineIndex → ℕ) (s : L.SpineIndex) (j : ℕ) : V :=
  extendedSpine L s.1 s.2 ((L.spineOrder s-1)/2) (L.extLeft tree s) (L.insertions tree cap s) j

private noncomputable def paddedRoot (L : SparseSpineLayout G cut M h)
    (tree : G.IsTree) (cap : L.SpineIndex → ℕ) (A : L.AttachmentIndex) : ℕ :=
  place ((L.spineOrder A.1-1)/2) (L.extLeft tree A.1) (L.insertions tree cap A.1) (L.leftOffset A)

private theorem paddedRoot_image (L : SparseSpineLayout G cut M h)
    (tree : G.IsTree) (cap : L.SpineIndex → ℕ) (A : L.AttachmentIndex) :
    L.paddedVertex tree cap A.1 (L.paddedRoot tree cap A) = (L.attachmentRoot tree A).val.val := by
  have inRange := mem_Ioo.mp A.2.property
  have j : L.leftOffset A ≤ L.right A.1.1 A.1.2-L.left A.1.1 A.1.2 := by
    dsimp [leftOffset]
    omega
  unfold paddedVertex paddedRoot extendedSpine
  rw [contract_place j]
  have eq : L.left A.1.1 A.1.2 + L.leftOffset A = A.2.val := by
    unfold leftOffset
    omega
  rw [eq]
  rfl

private theorem paddedRoot_geometry (L : SparseSpineLayout G cut M h)
    (tree : G.IsTree) (cap : L.SpineIndex → ℕ) (fits : ∀ s, L.extendedSpineOrder tree s ≤ cap s)
    (small : h ≤ M) (A : L.AttachmentIndex) :
    let a := L.paddedRoot tree cap A
    let k := L.attachmentHeight tree A
    let n := cap A.1
    (L.leftOffset A ≤ h → k ≤ a ∧ a ≤ 2*h) ∧
    (h < L.leftOffset A → L.rightOffset A ≤ h → k ≤ n-1-a ∧ n-1-a ≤ 2*h) ∧
    (¬ L.AtEnd A → k ≤ a ∧ a+k < n) := by
  let d := L.spineOrder A.1-1
  let l := L.leftOffset A
  let r := L.rightOffset A
  let a := L.paddedRoot tree cap A
  let k := L.attachmentHeight tree A
  let n := cap A.1
  let eL := L.extLeft tree A.1
  let eR := L.extRight tree A.1
  let p := L.insertions tree cap A.1
  have order : d+eL+eR+p+1 = n := by
    have fit := fits A.1
    have width := (L.within A.1.1 A.1.2 A.1.2.property).2.1
    dsimp [d,eL,eR,p,n,insertions,extendedSpineOrder,spineOrder] at *
    omega
  have tower : l+r = d := by
    have eq := L.attachment_offsets_add A
    dsimp [l,r,d]
    omega
  have width : 20*M ≤ d := by
    have w := (L.within A.1.1 A.1.2 A.1.2.property).2.1
    dsimp [d,spineOrder]
    omega
  have dim : k ≤ h := (L.attachment_height_bounds tree A).1
  change (l ≤ h → k ≤ a ∧ a ≤ 2*h) ∧
    (h < l → r ≤ h → k ≤ n-1-a ∧ n-1-a ≤ 2*h) ∧
    (¬ L.AtEnd A → k ≤ a ∧ a+k < n)
  refine ⟨?_,?_,?_⟩
  · intro left
    have m := L.left_attachment_margin tree A left
    have eq : a = eL+l := place_left_of_middle (show l ≤ d/2 by omega)
    change k ≤ eL+l ∧ eL+l ≤ 2*h at m
    simpa only [eq] using m
  · intro notLeft right
    have m := L.right_attachment_margin tree A notLeft right
    have mr := L.extended_offsets_add tree A
    change eL+l+(r+eR)+1 = L.extendedSpineOrder tree A.1 at mr
    have eq : n-1-a = d-l+eR := by
      have formula := place_from_right (length := d) (addedLeft := eL) (addedRight := eR)
        (extra := p) (middle := d/2) (j := l) (by omega) (by omega)
      change d+eL+eR+p-a = d-l+eR at formula
      omega
    have base : L.extendedSpineOrder tree A.1-1-L.extendedRootCoord tree A = d-l+eR := by
      change L.extendedSpineOrder tree A.1-1-(eL+l) = d-l+eR
      omega
    simpa only [eq,base] using m
  · intro interior
    have sides := (L.interior_iff A).mp interior
    change h < l ∧ h < r at sides
    have margins := margins_increase (length := d) (middle := d/2) (addedLeft := eL)
      (addedRight := eR) (extra := p) (j := l) (by omega)
    change l ≤ a ∧ d-l ≤ d+eL+eR+p-a at margins
    omega

private theorem paddedRoot_lt_capacity (L : SparseSpineLayout G cut M h)
    (tree : G.IsTree) (cap : L.SpineIndex → ℕ) (fits : ∀ s, L.extendedSpineOrder tree s ≤ cap s)
    (B : L.AttachmentIndex) : L.paddedRoot tree cap B < cap B.1 := by
  let d := L.spineOrder B.1-1
  have sum := L.attachment_offsets_add B
  have lo : L.leftOffset B ≤ d := by dsimp [d]; omega
  have pos := place_bounded (middle := d/2) (addedLeft := L.extLeft tree B.1)
    (addedRight := L.extRight tree B.1) (extra := L.insertions tree cap B.1) lo
  change L.paddedRoot tree cap B < _ at pos
  have eq : d+L.extLeft tree B.1+L.extRight tree B.1+L.insertions tree cap B.1+1 = cap B.1 := by
    have room := fits B.1
    dsimp [d,insertions,extendedSpineOrder] at *
    omega
  rwa [eq] at pos

/-- End and interior attachments of the actual layout fit the sampled
    odd intervals. The capacity is constant for each row, so the inserted
    vertices and the root coordinates are fixed before sampling. -/
theorem cover_from_shuffled_rows {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (L : SparseSpineLayout G cut M h) (tree : G.IsTree)
    (Mpos : 0 < M) (small : 1000000000*h ≤ M)
    (spines : Fin L.count ≃ L.SpineIndex)
    (A R : Finset ℕ) (remCenter : R → V)
    (validA : A ⊆ range M) (validR : R ⊆ range M) (separate : Disjoint R A)
    (remCovers : ∀ x ∈ L.remainderVertices, ∃ r : R, G.dist (remCenter r) x ≤ r.val)
    (repair : Fin (300000*L.interiorLength/M) → ℕ)
    (repair_inj : Function.Injective repair)
    (repair_valid : ∀ r, h ≤ repair r ∧ repair r < M ∧ repair r ∉ A ∧ repair r ∉ R)
    (row : Ω → Fin L.count → List ℕ) (cap : L.SpineIndex → ℕ)
    (fits : ∀ s, L.extendedSpineOrder tree s ≤ cap s)
    (rowCapacity : ∀ w i, pathCapacity (row w i) = cap (spines i))
    (accounted : ∀ (w : Ω) (f : ℕ → ℕ), (∑ i, ((row w i).map f).sum) = ∑ r ∈ A, f r)
    (freq : ∀ i x, M*((univ : Finset Ω).filter fun w => IsRowCut (row w i) x).card ≤
      100000*Fintype.card Ω)
    (endpointTiles : ∀ w i, ∃ j k : Fin (row w i).length,
      pathBlockStart (row w i) j = 0 ∧
      180*M < 1000*(2*(row w i).get j+1) ∧
      pathBlockStart (row w i) k+2*(row w i).get k+1 = pathCapacity (row w i) ∧
      180*M < 1000*(2*(row w i).get k+1)) :
    BurnsWithin G M := by
  classical
  let vertex (i : Fin L.count) := L.paddedVertex tree cap (spines i)
  let branch (B : L.AttachmentIndex) : Set V :=
    Set.range (fun x : L.AttachmentVertex B => (x.val : V))
  let interior := (univ : Finset L.AttachmentIndex).filter fun B => ¬ L.AtEnd B
  let spine (B : L.AttachmentIndex) := spines.symm B.1
  let root := L.paddedRoot tree cap
  let height := L.attachmentHeight tree
  have size : h ≤ M := by omega
  have distBound (i : Fin L.count) (x y : ℕ) :
      G.dist (vertex i x) (vertex i y) ≤ (x-y)+(y-x) :=
    extendedSpine_dist L tree (spines i).1 (spines i).2 (spines i).2.property _ _ _ _ _
  have rootBound (B : L.AttachmentIndex) (x : V) (hx : x ∈ branch B) :
      G.dist (vertex (spine B) (root B)) x ≤ height B := by
    obtain ⟨y,rfl⟩ := hx
    dsimp only [vertex,spine,root]
    rw [spines.apply_symm_apply, L.paddedRoot_image tree cap B]
    exact L.ambient_dist_le_attachment_height tree B y
  have capEq (w : Ω) (B : L.AttachmentIndex) :
      pathCapacity (row w (spine B)) = cap B.1 := by
    exact (rowCapacity w _).trans (congrArg cap (spines.apply_symm_apply B.1))
  have heightSum : (∑ b ∈ interior, height b) ≤ L.interiorLength := by
    have a := (L.interior_leaf_height_bounds tree).2
    have eq : (∑ b ∈ interior, height b) =
        ∑ b : L.InteriorIndex, L.attachmentHeight tree b.val := by
      rw [Finset.sum_subtype _ (show ∀ b, b ∈ interior ↔ ¬ L.AtEnd b from by simp [interior])]
    rwa [eq]
  have fit (w : Ω) (B : L.AttachmentIndex) (inside : B ∈ interior) :
      height B ≤ root B ∧ root B+height B < pathCapacity (row w (spine B)) := by
    have hB := (mem_filter.mp inside).2
    rw [capEq]
    exact (L.paddedRoot_geometry tree cap fits size B).2.2 hB
  have ends (w : Ω) (B : L.AttachmentIndex) (outside : B ∉ interior) :
      ∃ k : Fin (row w (spine B)).length,
        pathBlockStart (row w (spine B)) k+height B ≤ root B ∧
        root B+height B < pathBlockStart (row w (spine B)) k+2*(row w (spine B)).get k+1 := by
    have hB : L.AtEnd B := by
      by_contra! c
      exact outside (mem_filter.mpr ⟨mem_univ _,c⟩)
    have hg := L.paddedRoot_geometry tree cap fits size B
    have H : height B ≤ h := (L.attachment_height_bounds tree B).1
    have eq := capEq w B
    obtain ⟨j,k,lzero,lwide,rend,rwide⟩ := endpointTiles w (spine B)
    by_cases left : L.leftOffset B ≤ h
    · have ha := hg.1 left
      change height B ≤ root B ∧ root B ≤ 2*h at ha
      refine ⟨j,?_⟩
      rw [lzero]
      omega
    · have hb := hg.2.1 (Nat.lt_of_not_ge left) (hB.resolve_left left)
      have rpos : root B < cap B.1 := L.paddedRoot_lt_capacity tree cap fits B
      change height B ≤ cap B.1-1-root B ∧ cap B.1-1-root B ≤ 2*h at hb
      rw [eq] at rend
      exact ⟨k,by omega⟩
  have every (x : V) : x ∈ L.remainderVertices ∨ ∃ B, x ∈ branch B := by
    by_cases hx : x ∈ L.remainderVertices
    · exact Or.inl hx
    · obtain ⟨B,hy,_⟩ := L.unique_attachment_of_not_remainder hx
      exact Or.inr ⟨B,hy⟩
  exact burnsWithin_of_sampled_spine_rows tree.connected M h L.interiorLength L.count Mpos
    A R L.remainderVertices remCenter row vertex branch interior spine root height repair
    validA validR separate repair_valid repair_inj accounted freq distBound rootBound
    (fun B => (L.attachment_height_bounds tree B).1) heightSum fit ends remCovers every

#print axioms cover_from_shuffled_rows

end GraphBurningProbe.SparseSpineLayout
