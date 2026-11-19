import BurningThreeSubtrees

namespace GraphBurning.OptimalSplit.Tree
open SimpleGraph Finset GraphBurningProbe MetricRealization
open scoped Classical
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

theorem neighbor_in_cone_iff (ht : G.IsTree) {v y : V} {U : Finset V}
    (sub : U ⊆ G.neighborFinset v) (vy : G.Adj v y) : y ∈ cone G v U ↔ y ∈ U := by
  refine ⟨?_,neighbor_mem vy⟩
  intro h
  obtain ⟨u,hu,closer⟩ := h.resolve_left vy.ne.symm
  obtain ⟨t,_,unique⟩ := first_neighbor ht v y vy.ne
  have eq := (unique u ⟨(G.mem_neighborFinset _ _).mp (sub hu),closer⟩).trans
    (unique y ⟨vy,by simp [dist_eq_one_iff_adj.mpr vy]⟩).symm
  exact eq ▸ hu

theorem anchor_degree (ht : G.IsTree) {v : V} {U : Finset V} (sub : U ⊆ G.neighborFinset v) :
    (G.induce (cone G v U)).degree (⟨v,anchor_mem _ _⟩ : cone G v U) = U.card := by
  let H := G.induce (cone G v U)
  let a : cone G v U := ⟨v,anchor_mem _ _⟩
  let e : H.neighborSet a ≃ ↥U :=
    { toFun := fun z => ⟨z.val.val,(neighbor_in_cone_iff ht sub z.prop).mp z.val.prop⟩
      invFun := fun z => ⟨⟨z.val,neighbor_mem ((G.mem_neighborFinset _ _).mp (sub z.prop)) z.prop⟩,
        (G.mem_neighborFinset _ _).mp (sub z.prop)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa only [card_neighborSet_eq_degree,Fintype.card_coe] using Fintype.card_congr e

/-- A proper branch union can create a new leaf at the anchor, compensated by an
ambient leaf in one of the omitted directions. -/
theorem cone_leaf_le (ht : G.IsTree) {v : V} {U : Finset V}
    (sub : U ⊆ G.neighborFinset v) {u : V} (vu : G.Adj v u) (missing : u ∉ U) :
    leafCount (G.induce (cone G v U)) ≤ leafCount G := by
  let S := cone G v U
  let H := G.induce S
  let K := univ.filter fun x : S => H.degree x=1
  let J := univ.filter fun x : V => G.degree x=1
  obtain ⟨z,hz,out⟩ := branch_leaf_outside ht sub vu missing
  let f (x : ↥K) : ↥J := if he : x.val.val=v then ⟨z,mem_filter.mpr ⟨mem_univ _,hz⟩⟩
    else ⟨x.val.val,mem_filter.mpr ⟨mem_univ _,(degree_away ht sub x.val he).symm.trans (mem_filter.mp x.prop).2⟩⟩
  have inj : Function.Injective f := by
    intro x y eq
    have hv := congrArg (fun k : ↥J => k.val) eq
    by_cases xa : x.val.val=v <;> by_cases ya : y.val.val=v
    · exact Subtype.ext (Subtype.ext (xa.trans ya.symm))
    · simp [f,xa,ya] at hv
      exact (out (hv ▸ y.val.prop)).elim
    · simp [f,xa,ya] at hv
      exact (out (hv ▸ x.val.prop)).elim
    · simp [f,xa,ya] at hv
      exact Subtype.ext (Subtype.ext hv)
  have h := Fintype.card_le_of_injective f inj
  rw [Fintype.card_coe,Fintype.card_coe] at h
  unfold leafCount
  dsimp only [K,J,H,S] at h
  convert h using 1
  congr! 8

theorem cone_leaf_le_all (ht : G.IsTree) {v : V} {U : Finset V} (sub : U ⊆ G.neighborFinset v) :
    leafCount (G.induce (cone G v U)) ≤ leafCount G := by
  by_cases missing : ∃ u ∈ G.neighborFinset v, u ∉ U
  · obtain ⟨u,hu,no⟩ := missing
    exact cone_leaf_le ht sub ((G.mem_neighborFinset _ _).mp hu) no
  · have eq : U=G.neighborFinset v := Subset.antisymm sub (by intro u hu; by_contra h; exact missing ⟨u,hu,h⟩)
    subst U
    let S := cone G v (G.neighborFinset v)
    let H := G.induce S
    let a : S := ⟨v,anchor_mem _ _⟩
    let K := univ.filter fun x : S => H.degree x=1
    let J := univ.filter fun x : V => G.degree x=1
    have fixed (x : S) : H.degree x=G.degree x.val := by
      by_cases eq : x.val=v
      · have same : x=a := Subtype.ext eq
        rw [same]
        exact anchor_degree ht (subset_refl (G.neighborFinset v))
      · exact degree_away ht (subset_refl _) x eq
    let f (x : ↥K) : ↥J := ⟨x.val.val,mem_filter.mpr ⟨mem_univ _,(fixed _).symm.trans (mem_filter.mp x.prop).2⟩⟩
    have result := Fintype.card_le_of_injective f (fun x y h => Subtype.ext (Subtype.ext
      (congrArg (fun t : ↥J => t.val) h)))
    rw [Fintype.card_coe,Fintype.card_coe] at result
    unfold leafCount
    dsimp only [K,J,H,S] at result
    convert result using 1
    congr! 8

namespace VertexSplit
variable {v : V} (ht : G.IsTree) (w : Sym2 V → ℝ) (pos : ∀ e ∈ G.edgeSet, 0 < w e) (nt : G.edgeSet.Nonempty)
variable (U : Finset V) (sub : U ⊆ G.neighborFinset v)
variable (half : (model ht w pos nt).mass v U = (model ht w pos nt).length/2)

noncomputable def side (G : SimpleGraph V) (v : V) (U : Finset V) (i : Bool) :=
  if i then U else G.neighborFinset v \ U

include sub in
theorem side_sub (i : Bool) : side G v U i ⊆ G.neighborFinset v := by
  cases i with
  | false => exact (Finset.sdiff_subset : G.neighborFinset v \ U ⊆ G.neighborFinset v)
  | true => exact sub

include sub half in
theorem side_half (i : Bool) :
    (model ht w pos nt).mass v (side G v U i) = (model ht w pos nt).length/2 := by
  cases i with
  | true => exact half
  | false =>
    let T := model ht w pos nt
    have h := sum_sdiff sub (f := T.weight v)
    change T.mass v (side G v U false) + T.mass v U = ∑ e ∈ T.branches v,T.weight v e at h
    rw [T.total] at h
    rw [half] at h
    linarith

include sub half in
theorem side_missing (i : Bool) : ∃ u ∈ G.neighborFinset v, u ∉ side G v U i := by
  let T := model ht w pos nt
  have mass := side_half ht w pos nt U sub half (!i)
  have ne : (side G v U (!i)).Nonempty := by
    by_contra! h
    have L := T.length_pos
    simp [h,BranchModel.mass] at mass
    change 0 < (model ht w pos nt).length at L
    linarith
  obtain ⟨u,hu⟩ := ne
  refine ⟨u,side_sub U sub (!i) hu,?_⟩
  cases i <;> simp_all [side]

noncomputable abbrev vertices (i : Bool) := cone G v (side G v U i)

include ht sub in
theorem tree (i : Bool) : (G.induce (vertices (G:=G) (v:=v) U i)).IsTree :=
  cone_tree ht (side_sub U sub i)

include sub half in
theorem leaf_le (i : Bool) : leafCount (G.induce (vertices (G:=G) (v:=v) U i)) ≤ leafCount G := by
  obtain ⟨u,hu,miss⟩ := side_missing ht w pos nt U sub half i
  exact cone_leaf_le ht (side_sub U sub i) ((G.mem_neighborFinset _ _).mp hu) miss

include sub half in
theorem length_eq (i : Bool) :
    (∑ e ∈ (G.induce (vertices (G:=G) (v:=v) U i)).edgeFinset, restrictedWeight _ w e) =
      (model ht w pos nt).length/2 :=
  (inducedLength_eq_sum (G:=G) _ w).symm.trans
    ((cone_weight ht w (side_sub U sub i)).trans (side_half ht w pos nt U sub half i))

noncomputable abbrev sideModel (i : Bool) := inducedModel (tree ht U sub i)
  (⟨v,anchor_mem _ _⟩ : vertices (G:=G) (v:=v) U i) w (fun e he => (pos e he).le)

noncomputable def sideMap (base : V) (i : Bool) : Space (sideModel ht w pos U sub i) →
    Space (weightedSegments ht base w (fun e he => (pos e he).le)) :=
  (induced_embedding ht base (tree ht U sub i) ⟨v,anchor_mem _ _⟩ w (fun e he => (pos e he).le)).choose

include sub in
theorem length_eq_mass (i : Bool) :
    (∑ e ∈ (G.induce (vertices (G:=G) (v:=v) U i)).edgeFinset, restrictedWeight _ w e) =
      (model ht w pos nt).mass v (side G v U i) :=
  (inducedLength_eq_sum (G:=G) _ w).symm.trans (cone_weight ht w (side_sub U sub i))

theorem map_iso (base : V) (i : Bool) : Isometry (sideMap ht w pos U sub base i) :=
  (induced_embedding ht base (tree ht U sub i) ⟨v,anchor_mem _ _⟩ w (fun e he => (pos e he).le)).choose_spec.1

theorem covered (base : V) (z : Space (weightedSegments ht base w (fun e he => (pos e he).le))) :
    ∃ i : Bool, z ∈ Set.range (sideMap ht w pos U sub base i) := by
  obtain ⟨a,bt⟩ := rays_cover ht base v w (fun e he => (pos e he).le) z
  have find : ∃ i : Bool, a ∈ vertices (G:=G) (v:=v) U i := by
    by_cases eq : a=v
    · exact ⟨true,Or.inl eq⟩
    obtain ⟨u,⟨vu,lower⟩,_⟩ := first_neighbor ht v a (Ne.symm eq)
    by_cases h : u∈U
    · exact ⟨true,Or.inr ⟨u,h,lower⟩⟩
    · exact ⟨false,Or.inr ⟨u,mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr vu,h⟩,lower⟩⟩
  obtain ⟨i,inside⟩ := find
  exact ⟨i,segment_in_induced ht base (tree ht U sub i) ⟨v,anchor_mem _ _⟩ w (fun e he => (pos e he).le)
    (map_iso ht w pos U sub base i)
    (induced_embedding ht base (tree ht U sub i) ⟨v,anchor_mem _ _⟩ w (fun e he => (pos e he).le)).choose_spec.2
    ⟨a,inside⟩ bt⟩

end VertexSplit
end GraphBurning.OptimalSplit.Tree
