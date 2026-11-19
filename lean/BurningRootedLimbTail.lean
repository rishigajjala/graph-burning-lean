import BurningRootedLimbBalls

namespace GraphBurning.RootedLimb

open SimpleGraph Finset GraphBurningProbe
variable {V : Type*} {T : SimpleGraph V}

private theorem tree_order [Finite V] (tree : T.IsTree) :
    T.edgeSet.ncard+1 = Nat.card V := by
  classical
  letI := Fintype.ofFinite V
  letI := Fintype.ofFinite T.edgeSet
  rw [← T.coe_edgeFinset,Set.ncard_coe_finset,Nat.card_eq_fintype_card]
  exact tree.card_edgeFinset

/-- If every vertex beyond depth d projects to a deepest root path at
a coordinate at least k, their connecting subtree can discard at least
k edges. The displayed budget ensures precisely that projection bound. -/
theorem tail_subtree [Fintype V] (tree : T.IsTree) (root : V) {d k : ℕ}
    (inRange : k ≤ branchHeight T root)
    (budget : k+T.edgeSet.ncard ≤ d+1+branchHeight T root) :
    ∃ (S : Set V) (C : (T.induce S).ConnectedComponent), C.toSimpleGraph.IsTree ∧
      C.toSimpleGraph.edgeSet.ncard+k ≤ T.edgeSet.ncard ∧
      ∀ x, d < T.dist root x → ∃ y : C, y.val.val = x := by
  classical
  obtain ⟨tip,ht⟩ := exists_dist_eq_branchHeight T root
  obtain ⟨p,hp,len⟩ := tree.connected.exists_path_of_dist root tip
  have height := len.trans ht
  have coord (j : ℕ) (bound : j ≤ p.length) : T.dist root (p.getVert j) = j := by
    simpa using distance_getVert_of_le tree hp (Nat.zero_le j) bound
  let S := {x : V | k ≤ T.dist root x}
  have tipIn : tip ∈ S := by
    change k ≤ T.dist root tip
    rwa [ht]
  let C := (T.induce S).connectedComponentMk ⟨tip,tipIn⟩
  have treeC : C.toSimpleGraph.IsTree := (tree.isAcyclic.induce S).isTree_connectedComponent C
  refine ⟨S,C,treeC,?_,?_⟩
  · let f (j : Fin k) : ↥(Sᶜ) := ⟨p.getVert j, by
      change ¬ k ≤ T.dist root (p.getVert j)
      rw [coord j (by omega)]
      omega⟩
    have inj : Function.Injective f := by
      intro j j' eq
      have v : p.getVert j = p.getVert j' := congrArg Subtype.val eq
      have a := coord j (by omega)
      have b := coord j' (by omega)
      exact Fin.ext (a.symm.trans ((congrArg (T.dist root) v).trans b))
    have lost : k ≤ Sᶜ.ncard := by
      change k ≤ Nat.card ↥(Sᶜ)
      simpa only [Nat.card_fin] using Nat.card_le_card_of_injective f inj
    have kept : Nat.card C ≤ Nat.card S :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    have split := Set.ncard_add_ncard_compl S
    have a := tree_order tree
    have b := tree_order treeC
    change Nat.card S + Sᶜ.ncard = Nat.card V at split
    omega
  · intro x off
    let q := pathProjection tree p x
    obtain ⟨j,hj,bound⟩ := Walk.mem_support_iff_exists_getVert.mp q.onPath
    have pos : T.dist root q.point = j := hj ▸ coord j bound
    have front := q.distance tree hp p.start_mem_support
    have back := q.distance tree hp p.end_mem_support
    have right : T.dist q.point tip = p.length-j := by
      rw [← hj]
      simpa using distance_getVert_of_le tree hp bound (le_refl _)
    rw [T.dist_comm (u := x) (v := root),T.dist_comm (u := q.point) (v := root),pos] at front
    rw [right] at back
    have perimeter := three_distances_le tree root tip x
    have cutBound : k ≤ j := by omega
    have armIn (w : V) (hw : w ∈ q.arm.support) : w ∈ S := by
      let tail : PathProjection p w :=
        ⟨q.point,q.onPath,q.arm.dropUntil w hw,q.isPath.dropUntil hw,
          fun v hv hP => q.meet v (q.arm.support_dropUntil_subset_support hw hv) hP⟩
      have h := tail.distance tree hp p.start_mem_support
      change T.dist w root = _ + T.dist q.point root at h
      rw [T.dist_comm (u := w) (v := root),T.dist_comm (u := q.point) (v := root),pos] at h
      change k ≤ T.dist root w
      omega
    have suffixIn (w : V) (hw : w ∈ (p.drop j).support) : w ∈ S := by
      obtain ⟨i,hi,hlen⟩ := Walk.mem_support_iff_exists_getVert.mp hw
      rw [Walk.drop_getVert] at hi
      have last : j+i ≤ p.length := by
        rw [Walk.drop_length] at hlen
        omega
      change k ≤ T.dist root w
      rw [← hi,coord _ last]
      omega
    let X : S := ⟨x,armIn x q.arm.start_mem_support⟩
    let Q : S := ⟨q.point,armIn q.point q.arm.end_mem_support⟩
    let J : S := ⟨p.getVert j,suffixIn _ (p.drop j).start_mem_support⟩
    have toQ : (T.induce S).Reachable X Q := ⟨q.arm.induce S armIn⟩
    have toTip : (T.induce S).Reachable J ⟨tip,tipIn⟩ := ⟨(p.drop j).induce S suffixIn⟩
    have eq : J = Q := Subtype.ext hj
    have reach := toQ.trans (eq ▸ toTip)
    exact ⟨⟨X,ConnectedComponent.sound reach⟩,rfl⟩

/-- A radius one smaller than the usual auxiliary radius, together
with a single vertex, covers the full residual part of this limb. -/
theorem auxiliary_zero_repair [Fintype V] (tree : T.IsTree) (root : V) {H R L : ℕ}
    (minimal : H ≤ branchHeight T root) (edgeBound : T.edgeSet.ncard ≤ L)
    (positive : 1 ≤ L-R) :
    ∃ c z : V, ∀ x, R-(H-R) < T.dist root x → T.dist c x ≤ L-R-1 ∨ x = z := by
  classical
  let E := T.edgeSet.ncard
  let F := L-R
  let d := R-(H-R)
  by_cases full : E ≤ 2*F-1
  · obtain ⟨c,z,h⟩ := zero_repair tree (F := F) positive full
    exact ⟨c,z,fun x _ => h x⟩
  by_cases short : branchHeight T root ≤ d
  · exact ⟨root,root,fun x hx =>
      False.elim ((not_lt_of_ge ((dist_le_branchHeight T root x).trans short)) hx)⟩
  have edgeHeight := branchHeight_le_edges tree root
  have room : 2*R ≤ d+branchHeight T root := by dsimp [d] at *; omega
  let k := E+1-2*F
  have start : k ≤ branchHeight T root := by
    dsimp [E,k,F] at *
    omega
  have enough : k+T.edgeSet.ncard ≤ d+1+branchHeight T root := by
    dsimp [E,k,F] at *
    omega
  obtain ⟨S,C,isTree,small,contained⟩ := tail_subtree tree root start enough
  letI := Fintype.ofFinite C
  have fits : C.toSimpleGraph.edgeSet.ncard ≤ 2*F-1 := by
    dsimp [k,E] at small full
    omega
  obtain ⟨c,z,covers⟩ := zero_repair isTree positive fits
  let f : C.toSimpleGraph →g T := (Embedding.induce S).toHom.comp C.toSimpleGraph_hom
  refine ⟨f c,f z,?_⟩
  intro x hx
  obtain ⟨y,rfl⟩ := contained x hx
  rcases covers y with close | last
  · obtain ⟨p,_,len⟩ := isTree.connected.exists_path_of_dist c y
    have bound := SimpleGraph.dist_le (p.map f)
    rw [Walk.length_map,len] at bound
    exact Or.inl (bound.trans close)
  · exact Or.inr (congrArg f last)

end GraphBurning.RootedLimb
