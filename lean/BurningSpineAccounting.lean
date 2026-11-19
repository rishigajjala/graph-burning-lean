import BurningSpineRemainder

namespace GraphBurningProbe.SparseSpineLayout

open SimpleGraph Finset
open scoped BigOperators

variable {V : Type*} {G : SimpleGraph V} {cut : Finset (Sym2 V)} {M h : ℕ}

def pathEdge (L : SparseSpineLayout G cut M h) (C : CutComponent G cut) (j : ℕ) : Sym2 V :=
  s(((L.path C).getVert j : V), ((L.path C).getVert (j+1) : V))

/-- Edges along the retained diameter segments. -/
def spineEdges (L : SparseSpineLayout G cut M h) : Set (Sym2 V) :=
  {e | ∃ (C : CutComponent G cut) (i : Fin (L.n C)), i ∈ L.kept C ∧
    ∃ j, L.left C i ≤ j ∧ j < L.right C i ∧ e = L.pathEdge C j}

/-- Edges within attachments at strict interior coordinates. -/
def attachedEdges (L : SparseSpineLayout G cut M h) : Set (Sym2 V) :=
  {e | ∃ (C : CutComponent G cut) (i : Fin (L.n C)), i ∈ L.kept C ∧
    ∃ x y : C, C.toSimpleGraph.Adj x y ∧ L.projection C x = L.projection C y ∧
      L.left C i < L.projection C x ∧ L.projection C x < L.right C i ∧
      e = s((x : V),(y : V))}

/-- The edges induced by the retained vertices, expressed on the original vertex type. -/
def remainderEdges (L : SparseSpineLayout G cut M h) : Set (Sym2 V) :=
  {e | e ∈ G.edgeSet ∧ ∀ v ∈ e, v ∈ L.remainderVertices}

private theorem unremainder_position (L : SparseSpineLayout G cut M h)
    {C : CutComponent G cut} {x : C} (hi : (x : V) ∉ L.remainderVertices) :
    ∃ i ∈ L.kept C, L.left C i < L.projection C x ∧ L.projection C x < L.right C i := by
  have hn := mt (L.mem_remainderVertices_iff C x).mpr hi
  push Not at hn
  exact hn

private theorem not_retained_at_position (L : SparseSpineLayout G cut M h)
    {C : CutComponent G cut} (x : C) {i : Fin (L.n C)} (hi : i ∈ L.kept C)
    (left : L.left C i < L.projection C x) (right : L.projection C x < L.right C i) :
    (x : V) ∉ L.remainderVertices := by
  intro mem
  have pos := (L.mem_remainderVertices_iff C x).mp mem i hi
  omega

private theorem nonremainder_edge_lies_in_spine_or_attachment (L : SparseSpineLayout G cut M h)
    (tree : G.IsTree) {u v : V} (inside : u ∉ L.remainderVertices) (adj : G.Adj u v) :
    s(u,v) ∈ L.spineEdges ∨ s(u,v) ∈ L.attachedEdges := by
  classical
  let H := G.deleteEdges (↑cut : Set (Sym2 V))
  have hadj : H.Adj u v := deleteEdges_adj.mpr ⟨adj,fun he =>
    inside (L.cut_endpoint_in_remainder he (Sym2.mem_mk_left u v))⟩
  let C := H.connectedComponentMk u
  let x : C := ⟨u,ConnectedComponent.connectedComponentMk_mem⟩
  let y : C := ⟨v,C.mem_supp_of_adj_mem_supp x.property hadj⟩
  have edge : C.toSimpleGraph.Adj x y := hadj
  obtain ⟨i,hi,l,r⟩ := L.unremainder_position (x := x) inside
  by_cases eq : L.projection C x = L.projection C y
  · exact Or.inr ⟨C,i,hi,x,y,edge,eq,l,r,rfl⟩
  · obtain ⟨hx,hy,step⟩ := L.edge_of_distinct_projections tree edge eq
    have hx' : u = ((L.path C).getVert (L.projection C x) : V) := congrArg Subtype.val hx
    have hy' : v = ((L.path C).getVert (L.projection C y) : V) := congrArg Subtype.val hy
    apply Or.inl
    rcases step with step | step
    · refine ⟨C,i,hi,L.projection C x,l.le,r,?_⟩
      rw [pathEdge,step]
      exact Sym2.eq_iff.mpr (Or.inl ⟨hx',hy'⟩)
    · refine ⟨C,i,hi,L.projection C y,by omega,by omega,?_⟩
      rw [pathEdge,step]
      exact Sym2.eq_iff.mpr (Or.inr ⟨hx',hy'⟩)

theorem edgeSet_eq_three_parts (L : SparseSpineLayout G cut M h) (tree : G.IsTree) :
    G.edgeSet = L.remainderEdges ∪ L.spineEdges ∪ L.attachedEdges := by
  ext e
  induction e using Sym2.ind
  rename_i u v
  constructor
  · intro he
    have adj : G.Adj u v := he
    by_cases hu : u ∈ L.remainderVertices
    · by_cases hv : v ∈ L.remainderVertices
      · exact Or.inl (Or.inl ⟨he,fun x hx => (Sym2.mem_iff.mp hx).elim
          (fun e => e.symm ▸ hu) (fun e => e.symm ▸ hv)⟩)
      · have type := L.nonremainder_edge_lies_in_spine_or_attachment tree hv adj.symm
        rw [Sym2.eq_swap] at type
        exact type.elim (fun h => Or.inl (Or.inr h)) Or.inr
    · exact (L.nonremainder_edge_lies_in_spine_or_attachment tree hu adj).elim
        (fun h => Or.inl (Or.inr h)) Or.inr
  · intro he
    change (s(u,v) ∈ L.remainderEdges ∨ s(u,v) ∈ L.spineEdges) ∨ s(u,v) ∈ L.attachedEdges at he
    rcases he with (hr | hs) | hb
    · exact hr.1
    · obtain ⟨C,i,hi,j,_,hj,eq⟩ := hs
      rw [eq]
      have bounded := (L.within C i hi).2.2
      have adj := (L.path C).adj_getVert_succ (show j < (L.path C).length by omega)
      exact (deleteEdges_le (↑cut : Set (Sym2 V)) : G.deleteEdges ↑cut ≤ G) adj
    · obtain ⟨C,_i,_hi,x,y,adj,_,_,_,eq⟩ := hb
      rw [eq]
      exact (deleteEdges_le (↑cut : Set (Sym2 V)) : G.deleteEdges ↑cut ≤ G) adj

private def position (L : SparseSpineLayout G cut M h) (v : V) : ℕ :=
  L.projection ((G.deleteEdges (↑cut : Set (Sym2 V))).connectedComponentMk v)
    ⟨v,ConnectedComponent.connectedComponentMk_mem⟩

private theorem position_of_component (L : SparseSpineLayout G cut M h)
    (C : CutComponent G cut) (x : C) : L.position x.val = L.projection C x := by
  obtain ⟨v,hv⟩ := x
  have eq : (G.deleteEdges (↑cut : Set (Sym2 V))).connectedComponentMk v = C := hv
  cases eq
  rfl

private theorem spine_path_edge_injective (L : SparseSpineLayout G cut M h)
    (tree : G.IsTree) {C D : CutComponent G cut} {j k : ℕ}
    (hj : j < (L.path C).length) (hk : k < (L.path D).length)
    (eq : L.pathEdge C j = L.pathEdge D k) : C = D ∧ j = k := by
  let H := G.deleteEdges (↑cut : Set (Sym2 V))
  have hc : H.connectedComponentMk ((L.path C).getVert j : V) = C :=
    ((L.path C).getVert j).property
  have c_eq : C = D := by
    rcases Sym2.eq_iff.mp eq with hx | hx
    · have hd : H.connectedComponentMk ((L.path D).getVert k : V) = D :=
        ((L.path D).getVert k).property
      rw [hx.1] at hc
      exact hc.symm.trans hd
    · have hd : H.connectedComponentMk ((L.path D).getVert (k+1) : V) = D :=
        ((L.path D).getVert (k+1)).property
      rw [hx.1] at hc
      exact hc.symm.trans hd
  subst D
  refine ⟨rfl,?_⟩
  rcases Sym2.eq_iff.mp eq with he | he
  · exact L.getVert_injective_on_path tree hj.le hk.le (Subtype.ext he.1)
  · have first := L.getVert_injective_on_path tree hj.le hk (Subtype.ext he.1)
    have second := L.getVert_injective_on_path tree hj hk.le (Subtype.ext he.2)
    omega

theorem remainder_disjoint_spine (L : SparseSpineLayout G cut M h)
    (tree : G.IsTree) (positive : 0 < M) : Disjoint L.remainderEdges L.spineEdges := by
  refine Set.disjoint_left.mpr (fun e hr hs => ?_)
  obtain ⟨C,i,hi,j,l,r,rfl⟩ := hs
  have frame := L.within C i hi
  have width : L.left C i+2 ≤ L.right C i := by omega
  by_cases lower : L.left C i < j
  · let x := (L.path C).getVert j
    have proj : L.projection C x = j := L.projection_getVert tree C (by omega)
    refine L.not_retained_at_position x hi (by omega) (by omega) (hr.2 _ ?_)
    exact Sym2.mem_mk_left _ _
  · let x := (L.path C).getVert (j+1)
    have proj : L.projection C x = j+1 := L.projection_getVert tree C (by omega)
    refine L.not_retained_at_position x hi (by omega) (by omega) (hr.2 _ ?_)
    exact Sym2.mem_mk_right _ _

theorem remainder_disjoint_attached (L : SparseSpineLayout G cut M h) :
    Disjoint L.remainderEdges L.attachedEdges := by
  refine Set.disjoint_left.mpr (fun e hr ha => ?_)
  obtain ⟨C,i,hi,x,y,_,_,left,right,rfl⟩ := ha
  exact L.not_retained_at_position x hi left right (hr.2 _ (Sym2.mem_mk_left _ _))

theorem spine_disjoint_attached (L : SparseSpineLayout G cut M h)
    (tree : G.IsTree) : Disjoint L.spineEdges L.attachedEdges := by
  refine Set.disjoint_left.mpr (fun e hs ha => ?_)
  obtain ⟨C,i,hi,j,_,hj,rfl⟩ := hs
  obtain ⟨D,k,hk,x,y,_,same,_,_,eq⟩ := ha
  have frame := L.within C i hi
  have p₁ : L.position ((L.path C).getVert j : V) = j := by
    rw [L.position_of_component, L.projection_getVert tree C (by omega)]
  have p₂ : L.position ((L.path C).getVert (j+1) : V) = j+1 := by
    rw [L.position_of_component, L.projection_getVert tree C (by omega)]
  have e₁ := L.position_of_component D x
  have e₂ := L.position_of_component D y
  rcases Sym2.eq_iff.mp eq with he | he <;>
    rw [he.1] at p₁ <;> rw [he.2] at p₂ <;> omega

private theorem kept_index_unique (L : SparseSpineLayout G cut M h)
    {C : CutComponent G cut} {i k : Fin (L.n C)} (hi : i ∈ L.kept C) (hk : k ∈ L.kept C)
    {j : ℕ} (ij : L.left C i ≤ j ∧ j < L.right C i)
    (kj : L.left C k ≤ j ∧ j < L.right C k) : i = k := by
  rcases lt_trichotomy i k with hl | he | hg
  · have gap := L.disjoint C i k hi hk hl
    omega
  · exact he
  · have gap := L.disjoint C k i hk hi hg
    omega

theorem spineEdges_card [Finite V] (L : SparseSpineLayout G cut M h) (tree : G.IsTree) :
    L.spineEdges.ncard = L.totalLength := by
  classical
  letI : Fintype (CutComponent G cut) := Fintype.ofFinite _
  let P := Σ C : CutComponent G cut, Σ i : ↥(L.kept C), ↥(Ico (L.left C i) (L.right C i))
  letI : Fintype P := inferInstanceAs
    (Fintype (Σ C : CutComponent G cut, Σ i : ↥(L.kept C), ↥(Ico (L.left C i) (L.right C i))))
  let map : P → Sym2 V := fun e => L.pathEdge e.1 e.2.2.val
  have injective : Function.Injective map := by
    rintro ⟨C,i,j⟩ ⟨D,k,l⟩ eq
    have hj := mem_Ico.mp j.property
    have hl := mem_Ico.mp l.property
    change L.pathEdge C j.val = L.pathEdge D l.val at eq
    have hbC : j.val < (L.path C).length := hj.2.trans_le (by have := L.within C i i.property; omega)
    have hbD : l.val < (L.path D).length := hl.2.trans_le (by have := L.within D k k.property; omega)
    obtain ⟨ce,ja⟩ := L.spine_path_edge_injective tree hbC hbD eq
    subst D
    have ik : i = k := Subtype.ext (L.kept_index_unique i.property k.property hj (by rw [ja]; exact hl))
    subst k
    have jl : j = l := Subtype.ext ja
    subst l
    rfl
  have range : Set.range map = L.spineEdges := by
    ext e
    constructor
    · rintro ⟨⟨C,i,j⟩,rfl⟩
      exact ⟨C,i,i.property,j,(mem_Ico.mp j.property).1,(mem_Ico.mp j.property).2,rfl⟩
    · rintro ⟨C,i,hi,j,l,r,rfl⟩
      exact ⟨⟨C,⟨i,hi⟩,⟨j,mem_Ico.mpr ⟨l,r⟩⟩⟩,rfl⟩
  rw [← range, Set.ncard_range_of_injective injective, Nat.card_eq_fintype_card]
  change (Fintype.card (Σ C : CutComponent G cut, Σ i : ↥(L.kept C),
    ↥(Ico (L.left C i) (L.right C i)))) = L.totalLength
  simp only [Fintype.card_sigma, Fintype.card_coe, Nat.card_Ico, totalLength]
  apply sum_congr rfl
  intro C _
  rw [Finset.univ_eq_attach]
  exact sum_attach (L.kept C) (fun i => L.right C i-L.left C i)

theorem remainderEdges_card (L : SparseSpineLayout G cut M h) :
    L.remainderEdges.ncard = L.remainderGraph.edgeSet.ncard := by
  let map := Sym2.map (Subtype.val : L.remainderVertices → V)
  have image : map '' L.remainderGraph.edgeSet = L.remainderEdges := by
    ext e
    constructor
    · rintro ⟨z,hz,rfl⟩
      induction z using Sym2.ind
      rename_i x y
      change G.Adj x.val y.val at hz
      refine ⟨hz, fun u hu => ?_⟩
      rcases Sym2.mem_iff.mp hu with rfl | rfl
      · exact x.property
      · exact y.property
    · induction e using Sym2.ind
      rename_i x y
      rintro ⟨he,hm⟩
      let u : L.remainderVertices := ⟨x,hm _ (Sym2.mem_mk_left _ _)⟩
      let v : L.remainderVertices := ⟨y,hm _ (Sym2.mem_mk_right _ _)⟩
      exact ⟨s(u,v),he,rfl⟩
  rw [← image, Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]

theorem edge_count_spines_attachments_remainder [Finite V] (L : SparseSpineLayout G cut M h)
    (tree : G.IsTree) (Mpos : 0 < M) :
    G.edgeSet.ncard = L.remainderGraph.edgeSet.ncard + L.totalLength + L.attachedEdges.ncard := by
  have d₁ := L.remainder_disjoint_spine tree Mpos
  have d₂ := L.remainder_disjoint_attached
  have d₃ := L.spine_disjoint_attached tree
  have together : Disjoint (L.remainderEdges ∪ L.spineEdges) L.attachedEdges :=
    Set.disjoint_union_left.mpr ⟨d₂,d₃⟩
  rw [L.edgeSet_eq_three_parts tree, Set.ncard_union_eq together,
    Set.ncard_union_eq d₁, L.remainderEdges_card, L.spineEdges_card tree]

#print axioms edgeSet_eq_three_parts
#print axioms spineEdges_card
#print axioms edge_count_spines_attachments_remainder


/-- Each original leaf is a leaf of the induced remainder, a spine
    endpoint, or a nonroot leaf of an attached tree. -/
theorem leaf_locations (L : SparseSpineLayout G cut M h) (tree : G.IsTree)
    {v : V} (leaf : ∃! w, G.Adj v w) :
    (∃ x : L.remainderVertices, x.val = v ∧ ∃! y, L.remainderGraph.Adj x y) ∨
    (∃ (C : CutComponent G cut) (i : Fin (L.n C)), i ∈ L.kept C ∧
      (v = ((L.path C).getVert (L.left C i) : V) ∨
        v = ((L.path C).getVert (L.right C i) : V))) ∨
    (∃ (C : CutComponent G cut) (i : Fin (L.n C)), i ∈ L.kept C ∧
      ∃ j, L.left C i < j ∧ j < L.right C i ∧
      ∃ x : {x : C // L.projection C x = j}, (x.val : V) = v ∧
        x.val ≠ (L.path C).getVert j ∧ ∃! y, (L.branchGraph C j).Adj x y) := by
  classical
  obtain ⟨w,adj,unq⟩ := leaf
  by_cases kept : v ∈ L.remainderVertices
  · by_cases next : w ∈ L.remainderVertices
    · refine Or.inl ⟨⟨v,kept⟩,rfl,⟨w,next⟩,adj,?_⟩
      exact fun _ edge => Subtype.ext (unq _ edge)
    · exact Or.inr (Or.inl (L.exits_at_endpoint tree kept next adj))
  · let H := G.deleteEdges (↑cut : Set (Sym2 V))
    have hadj : H.Adj v w := deleteEdges_adj.mpr ⟨adj,fun he =>
      kept (L.cut_endpoint_in_remainder he (Sym2.mem_mk_left v w))⟩
    let C := H.connectedComponentMk v
    let x : C := ⟨v,ConnectedComponent.connectedComponentMk_mem⟩
    let y : C := ⟨w,C.mem_supp_of_adj_mem_supp x.property hadj⟩
    obtain ⟨i,hi,lo,high⟩ := L.unremainder_position (x := x) kept
    let j := L.projection C x
    have frame := L.within C i hi
    have jpos : 0 < j := by dsimp [j]; omega
    have jend : j < (L.path C).length := by dsimp [j]; omega
    have isOff : x ≠ (L.path C).getVert j := by
      intro equal
      let before := (L.path C).getVert (j-1)
      let after := (L.path C).getVert (j+1)
      have bStep : j-1+1=j := by omega
      have prev : C.toSimpleGraph.Adj before ((L.path C).getVert j) := by
        simpa only [bStep] using (L.path C).adj_getVert_succ
          (show j-1 < (L.path C).length by omega)
      have nex := (L.path C).adj_getVert_succ jend
      have toG : H ≤ G := G.deleteEdges_le _
      have xv : v = ((L.path C).getVert j : V) := congrArg Subtype.val equal
      have gprev : G.Adj v (before : V) := xv ▸ toG prev.symm
      have gnex : G.Adj v (after : V) := xv ▸ toG nex
      have same : before = after := Subtype.ext ((unq _ gprev).trans (unq _ gnex).symm)
      have impossible := L.getVert_injective_on_path tree
        (show j-1 ≤ (L.path C).length by omega) (show j+1 ≤ (L.path C).length by omega) same
      omega
    have same : L.projection C y = j := by
      by_contra different
      have edge : C.toSimpleGraph.Adj x y := hadj
      exact isOff (L.edge_of_distinct_projections tree edge (Ne.symm different)).1
    refine Or.inr (Or.inr ⟨C,i,hi,j,lo,high,⟨x,rfl⟩,rfl,isOff,⟨y,same⟩,hadj,?_⟩)
    intro z edge
    apply Subtype.ext
    apply Subtype.ext
    exact unq _ ((G.deleteEdges_le (↑cut : Set (Sym2 V))) edge)

#print axioms leaf_locations

end GraphBurningProbe.SparseSpineLayout
