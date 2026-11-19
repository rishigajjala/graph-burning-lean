import BurningRemainderCover

namespace GraphBurningProbe.Remainder

open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {H : SimpleGraph V}

private theorem mem_component_of_mapped_edge (C : H.ConnectedComponent)
    (e : C.toSimpleGraph.edgeSet) {x : V} (hx : x ∈ (C.toSimpleGraph_hom.mapEdgeSet e).val) :
    x ∈ C.supp := by
  obtain ⟨z,hz⟩ := e
  induction z using Sym2.inductionOn with
  | hf y z =>
    change x ∈ s(y.val,z.val) at hx
    rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact y.property
    · exact z.property

/-- Every ambient edge belongs to exactly one connected component. -/
theorem sum_component_edges [Finite V] (H : SimpleGraph V) [Fintype H.ConnectedComponent] :
    (∑ C : H.ConnectedComponent, C.toSimpleGraph.edgeSet.ncard) = H.edgeSet.ncard := by
  classical
  let proj (e : Σ C : H.ConnectedComponent, C.toSimpleGraph.edgeSet) : H.edgeSet :=
    e.1.toSimpleGraph_hom.mapEdgeSet e.2
  have inj : Function.Injective proj := by
    rintro ⟨C,e⟩ ⟨D,f⟩ eqn
    have eq : (C.toSimpleGraph_hom.mapEdgeSet e).val = (D.toSimpleGraph_hom.mapEdgeSet f).val :=
      congrArg Subtype.val eqn
    have anyVertex (z : Sym2 V) : ∃ x, x ∈ z := by
      induction z using Sym2.inductionOn with
      | hf x y => exact ⟨x,Sym2.mem_mk_left x y⟩
    obtain ⟨x,hx⟩ := anyVertex _
    have inC := mem_component_of_mapped_edge C e (x := x) hx
    have inD := mem_component_of_mapped_edge D f (x := x) (eq ▸ hx)
    obtain rfl := ConnectedComponent.eq_of_common_vertex inC inD
    have same : e = f := Subtype.ext ((Sym2.map.injective (f := (Subtype.val : C → V))
      Subtype.val_injective) eq)
    subst f
    rfl
  have surj : Function.Surjective proj := by
    rintro ⟨z,hz⟩
    induction z using Sym2.inductionOn with
    | hf x y =>
      let C := H.connectedComponentMk x
      let X : C := ⟨x,rfl⟩
      let Y : C := ⟨y,(ConnectedComponent.sound (H.mem_edgeSet.mp hz).reachable).symm⟩
      have adj : C.toSimpleGraph.Adj X Y := H.mem_edgeSet.mp hz
      exact ⟨⟨C,⟨s(X,Y),C.toSimpleGraph.mem_edgeSet.mpr adj⟩⟩,rfl⟩
  have eqn := Nat.card_congr (Equiv.ofBijective proj ⟨inj,surj⟩)
  rw [Nat.card_sigma] at eqn
  exact eqn

private theorem component_degree [Fintype V] (C : H.ConnectedComponent) [Fintype C] (x : C) :
    C.toSimpleGraph.degree x = H.degree x.val := by
  let e : C.toSimpleGraph.neighborSet x ≃ H.neighborSet x.val :=
    { toFun := fun y => ⟨y.val.val,y.property⟩
      invFun := fun y => ⟨⟨y.val,(ConnectedComponent.sound y.property.reachable).symm.trans x.property⟩,
        y.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa only [card_neighborSet_eq_degree] using Fintype.card_congr e

private theorem leafCount_eq_sum {W : Type*} [Fintype W] (G : SimpleGraph W) :
    leafCount G = ∑ x, if G.degree x = 1 then 1 else 0 := by
  classical
  simp [leafCount,sum_boole]

/-- Computing leaf counts within the connected components counts each ambient leaf once. -/
theorem sum_component_leaves [Fintype V] (H : SimpleGraph V) [Fintype H.ConnectedComponent]
    [∀ C : H.ConnectedComponent, Fintype C] :
    (∑ C : H.ConnectedComponent, leafCount C.toSimpleGraph) = leafCount H := by
  classical
  simp only [leafCount_eq_sum,component_degree]
  let e : (Σ C : H.ConnectedComponent, C) ≃ V := Equiv.sigmaFiberEquiv H.connectedComponentMk
  calc
    _ = ∑ z : Σ C : H.ConnectedComponent, C, if H.degree z.2.val = 1 then 1 else 0 :=
      (Fintype.sum_sigma _).symm
    _ = ∑ x : V, if H.degree x = 1 then 1 else 0 :=
      Fintype.sum_equiv e (fun z => if H.degree z.2.val = 1 then 1 else 0)
        (fun x => if H.degree x = 1 then 1 else 0) (fun _ => rfl)

/-- The sparse remainder lemma for the connected components of a single forest, expressed
using its own edge and leaf counts. -/
theorem sparse_remainder_components [Fintype V] (H : SimpleGraph V) [Fintype H.ConnectedComponent]
    [∀ C : H.ConnectedComponent, Fintype C] (acyclic : H.IsAcyclic) (M : ℕ) (hM : 1024 ≤ M)
    (density : ℝ) (small : density ≤ 1/10000) (total : (H.edgeSet.ncard : ℝ) ≤ density*(M : ℝ)^2)
    (large : ∀ C : H.ConnectedComponent, 2*M ≤ C.toSimpleGraph.edgeSet.ncard) :
    ∃ R : H.ConnectedComponent → Finset ℕ, (Set.univ : Set H.ConnectedComponent).PairwiseDisjoint R ∧
      (∀ C, Valid M (R C) ∧ Covers C.toSimpleGraph Set.univ (R C) 0) ∧
      ((∑ C, capacity (R C) : ℕ) : ℝ) ≤ (H.edgeSet.ncard : ℝ) -
        (11/12 : ℝ)*leafCount H + 50*density*M := by
  have eqE := sum_component_edges H
  have eqL := sum_component_leaves H
  simpa only [eqE,eqL] using sparse_remainder_cover (fun C : H.ConnectedComponent => C.toSimpleGraph)
    acyclic.isTree_connectedComponent M hM density small (by rwa [eqE]) large

/-- In the ambient forest there is one center per used label, even if the forest is empty. -/
theorem sparse_remainder_forest [Fintype V] (H : SimpleGraph V) (acyclic : H.IsAcyclic)
    (M : ℕ) (hM : 1024 ≤ M) (density : ℝ) (small : density ≤ 1/10000)
    (total : (H.edgeSet.ncard : ℝ) ≤ density*(M : ℝ)^2)
    (large : ∀ C : H.ConnectedComponent, 2*M ≤ C.toSimpleGraph.edgeSet.ncard) :
    ∃ (labels : Finset ℕ) (center : labels → V), Valid M labels ∧
      (∀ x : V, ∃ k : labels, H.dist (center k) x ≤ k.val ∧ H.Reachable (center k) x) ∧
      (capacity labels : ℝ) ≤ (H.edgeSet.ncard : ℝ) - (11/12 : ℝ)*leafCount H + 50*density*M := by
  classical
  letI := Fintype.ofFinite H.ConnectedComponent
  letI fin (C : H.ConnectedComponent) := Fintype.ofFinite C
  obtain ⟨R,separate,good,cap⟩ := sparse_remainder_components H acyclic M hM density small total large
  let labels := univ.biUnion R
  have owner (k : labels) : ∃ C : H.ConnectedComponent, k.val ∈ R C := by
    obtain ⟨C,_,hk⟩ := mem_biUnion.mp k.property
    exact ⟨C,hk⟩
  let localCenter (C : H.ConnectedComponent) := (good C).2.choose
  let center (k : labels) : V := (localCenter (owner k).choose k.val).val
  refine ⟨labels,center,?_,?_,?_⟩
  · intro k hk
    obtain ⟨C,_,hit⟩ := mem_biUnion.mp hk
    exact (good C).1 k hit
  · intro x
    let C := H.connectedComponentMk x
    let X : C := ⟨x,rfl⟩
    obtain ⟨k,hk,d⟩ := (good C).2.choose_spec X trivial
    let K : labels := ⟨k,mem_biUnion.mpr ⟨C,mem_univ _,hk⟩⟩
    have own : (owner K).choose = C := by
      by_contra ne
      exact Finset.disjoint_left.mp (separate trivial trivial ne) (owner K).choose_spec hk
    have whereCenter : center K = (localCenter C k).val := by
      dsimp only [center]; rw [own]
    have connected := C.connected_toSimpleGraph (localCenter C k) X
    obtain ⟨p,len⟩ := connected.exists_walk_length_eq_dist
    have le := SimpleGraph.dist_le (p.map C.toSimpleGraph_hom)
    rw [Walk.length_map,len] at le
    refine ⟨K,?_,?_⟩
    · rw [whereCenter]
      change C.toSimpleGraph.dist (localCenter C k) X + 0 ≤ k at d
      change H.dist (localCenter C k).val x ≤ k
      exact le.trans d
    · rw [whereCenter]
      exact connected.map C.toSimpleGraph_hom
  · change ((∑ k ∈ univ.biUnion R, (2*k+1) : ℕ) : ℝ) ≤ _
    rw [sum_biUnion (by simpa using separate : (↑(univ : Finset H.ConnectedComponent) :
      Set H.ConnectedComponent).PairwiseDisjoint R)]
    exact cap

end GraphBurningProbe.Remainder
