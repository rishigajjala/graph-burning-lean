import BurningNegativeStarExtraction

namespace GraphBurning.StarExtraction

open SimpleGraph Finset GraphBurningProbe GraphBurning.IntegerStar
universe u v
variable {V : Type u} {G : SimpleGraph V}

/-- A limb extended back to a chosen hub along a walk in the ambient
graph. Its number of edges increases by at most the walk length. -/
structure StemLimb (G : SimpleGraph V) (hub : V) where
  Vertex : Type u
  finite : Fintype Vertex
  graph : SimpleGraph Vertex
  tree : graph.IsTree
  root : Vertex
  attach : graph →g G
  atHub : attach root=hub

instance {hub : V} (T : StemLimb G hub) : Fintype T.Vertex := T.finite

theorem extend_to_hub {A : Type v} [Fintype A] {T : SimpleGraph A} (tree : T.IsTree)
    (f : T →g G) (root : A) {hub : V} (p : G.Walk hub (f root)) :
    ∃ U : StemLimb G hub, U.graph.edgeSet.ncard ≤ T.edgeSet.ncard+p.length ∧
      (∀ x, f x∈Set.range U.attach) ∧ ∀ x∈p.support, x∈Set.range U.attach := by
  classical
  let I := (univ : Finset A).image f
  let C := p.support.toFinset
  let W := I ∪ C.erase (f root)
  have arm (x : A) : f x∈W := mem_union_left _ (mem_image.mpr ⟨x,mem_univ _,rfl⟩)
  have stem (x : V) (hx : x∈p.support) : x∈W := by
    by_cases e : x=f root
    · exact e ▸ arm root
    · exact mem_union_right _ (mem_erase.mpr ⟨e,List.mem_toFinset.mpr hx⟩)
  let H := G.induce (W : Set V)
  let h : W := ⟨hub,stem hub p.start_mem_support⟩
  have conn : H.Connected := by
    apply (connected_iff_exists_forall_reachable H).mpr
    refine ⟨h,fun x => ?_⟩
    rcases mem_union.mp x.property with onArm | onStem
    · obtain ⟨a,_,ha⟩ := mem_image.mp onArm
      have toRoot : H.Reachable h ⟨f root,arm root⟩ := ⟨p.induce _ stem⟩
      obtain ⟨q⟩ := tree.connected root a
      have inside (v : V) (hv : v∈(q.map f).support) : v∈W := by
        rw [Walk.support_map,List.mem_map] at hv
        obtain ⟨b,_,rfl⟩ := hv
        exact arm b
      have toTip : H.Reachable ⟨f root,arm root⟩ ⟨f a,arm a⟩ := ⟨(q.map f).induce _ inside⟩
      have eq : (⟨f a,arm a⟩ : W)=x := Subtype.ext ha
      exact eq ▸ toRoot.trans toTip
    · have hx : x.val∈p.support := List.mem_toFinset.mp (mem_erase.mp onStem).2
      let q := p.takeUntil x.val hx
      exact ⟨q.induce _ (fun v hv => stem v (p.support_takeUntil_subset_support hx hv))⟩
  obtain ⟨U,sub,isTree⟩ := conn.exists_isTree_le
  let inclusion : U →g G := (Embedding.induce (W : Set V)).toHom.comp (Hom.ofLE sub)
  let piece : StemLimb G hub := ⟨W,inferInstance,U,isTree,h,inclusion,rfl⟩
  refine ⟨piece,?_,fun x => ⟨⟨f x,arm x⟩,rfl⟩,fun x hx => ⟨⟨x,stem x hx⟩,rfl⟩⟩
  letI := Fintype.ofFinite T.edgeSet
  letI := Fintype.ofFinite U.edgeSet
  have left : U.edgeSet.ncard+1=W.card := by
    rw [←U.coe_edgeFinset,Set.ncard_coe_finset]
    exact isTree.card_edgeFinset.trans (by rw [← Nat.card_eq_fintype_card]; exact Set.ncard_coe_finset W)
  have right : T.edgeSet.ncard+1=Fintype.card A := by
    rw [←T.coe_edgeFinset,Set.ncard_coe_finset]
    exact tree.card_edgeFinset
  have bound := card_union_le I (C.erase (f root))
  have first : I.card ≤ Fintype.card A := (card_image_le).trans (by simp)
  have last : C.card ≤ p.length+1 := (List.toFinset_card_le (l := p.support)).trans_eq p.length_support
  have mem : f root∈C := List.mem_toFinset.mpr p.end_mem_support
  have removed := card_erase_add_one mem
  change W.card ≤ _ at bound
  change U.edgeSet.ncard ≤ _
  omega

/-- A family of bounded rooted limbs with a common hub supplies the
homogeneous model, after placing a limb of minimum height first. -/
theorem homogeneous_of_stems {hub : V} {w K : ℕ} (T : Fin (w+1) → StemLimb G hub)
    (size : ∀ i, (T i).graph.edgeSet.ncard≤K) (S : Set V)
    (covers : ∀ x∈S, ∃ i, x∈Set.range (T i).attach) : HomogeneousAt G S w K := by
  classical
  obtain ⟨i,_,minimal⟩ := (univ : Finset (Fin (w+1))).exists_min_image
    (fun j => branchHeight (T j).graph (T j).root) univ_nonempty
  let π := Equiv.swap 0 i
  let P : HubPiece G := ⟨w,fun j => (T (π j)).Vertex,fun j => (T (π j)).finite,
    fun j => (T (π j)).graph,fun j => (T (π j)).tree,fun j => (T (π j)).root,
    fun j => (T (π j)).attach,hub,fun j => (T (π j)).atHub⟩
  refine ⟨P,rfl,?_,?_,fun j => size (π j)⟩
  · intro x hx
    obtain ⟨j,y,eq⟩ := covers x hx
    refine ⟨π.symm j,?_⟩
    change ∃ a : (T (π (π.symm j))).Vertex, (T (π (π.symm j))).attach a=x
    rw [π.apply_symm_apply]
    exact ⟨y,eq⟩
  · intro j
    change branchHeight (T (π 0)).graph (T (π 0)).root≤branchHeight (T (π j)).graph (T (π j)).root
    rw [show π 0=i by simp [π]]
    exact minimal (π j) (mem_univ _)

end GraphBurning.StarExtraction
