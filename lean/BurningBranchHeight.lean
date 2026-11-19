import BurningRootedEdges
import BurningLeafPruning

namespace GraphBurningProbe

open SimpleGraph Finset
open scoped Classical
variable {V : Type*} {G : SimpleGraph V}

/-- The height of a finite rooted graph is the maximum distance from the root. -/
noncomputable def branchHeight [Fintype V] (G : SimpleGraph V) (root : V) : ℕ :=
  univ.sup (G.dist root)

/-- The leaves of a branch, excluding its point of attachment. -/
noncomputable def leavesAwayFromRoot [Fintype V] (G : SimpleGraph V) (root : V) : Finset V :=
  (univ.filter fun x => (G.neighborSet x).ncard = 1).erase root

@[simp] theorem mem_leavesAwayFromRoot [Fintype V] (G : SimpleGraph V) (r x : V) :
    x ∈ leavesAwayFromRoot G r ↔ x ≠ r ∧ (G.neighborSet x).ncard = 1 := by
  simp [leavesAwayFromRoot]

theorem dist_le_branchHeight [Fintype V] (G : SimpleGraph V) (r x : V) :
    G.dist r x ≤ branchHeight G r := Finset.le_sup (f := G.dist r) (mem_univ x)

theorem exists_dist_eq_branchHeight [Fintype V] (G : SimpleGraph V) (r : V) :
    ∃ x, G.dist r x = branchHeight G r := by
  obtain ⟨x,_,best⟩ := (univ : Finset V).exists_max_image (G.dist r) ⟨r,mem_univ _⟩
  exact ⟨x,le_antisymm (dist_le_branchHeight G r x) (Finset.sup_le fun y _ => best y (mem_univ _))⟩

theorem leafCount_eq_away_add_root [Fintype V] (G : SimpleGraph V) (r : V) :
    leafCount G = (leavesAwayFromRoot G r).card +
      (if (G.neighborSet r).ncard = 1 then 1 else 0) := by
  classical
  have same (v : V) : (G.neighborSet v).ncard = G.degree v := by
    change Nat.card (G.neighborSet v) = G.degree v
    rw [Nat.card_eq_fintype_card,card_neighborSet_eq_degree]
  let S := univ.filter fun x => G.degree x = 1
  change S.card = (leavesAwayFromRoot G r).card + _
  rw [leavesAwayFromRoot]
  simp only [same]
  by_cases member : G.degree r = 1
  · have hr : r ∈ S := mem_filter.mpr ⟨mem_univ _,member⟩
    simpa only [if_pos member] using (Finset.card_erase_add_one hr).symm
  · have hr : r ∉ S := fun h => member (mem_filter.mp h).2
    simpa only [if_neg member,Nat.add_zero] using congrArg Finset.card (Finset.erase_eq_of_notMem hr).symm

/-- A nonroot leaf different from the other endpoint cannot lie on the chosen simple path. -/
theorem leaf_off_root_path [Fintype V] {r x z : V} (p : G.Walk r x) (hp : p.IsPath)
    (hz : z ∈ (leavesAwayFromRoot G r).erase x) : z ∉ p.support := by
  obtain ⟨neEnd,hz⟩ := mem_erase.mp hz
  obtain ⟨neStart,deg⟩ := (mem_leavesAwayFromRoot G r z).mp hz
  intro h
  obtain ⟨i,rfl,hi⟩ := Walk.mem_support_iff_exists_getVert.mp h
  have first : i ≠ 0 := fun h => neStart (by simp [h])
  have last : i < p.length := lt_of_le_of_ne hi (fun h => neEnd (by simp [h]))
  have two := hp.ncard_neighborSet_toSubgraph_internal_eq_two first last
  have sub : p.toSubgraph.neighborSet (p.getVert i) ⊆ G.neighborSet (p.getVert i) :=
    fun _ h => p.toSubgraph.adj_sub h
  have bound := Set.ncard_le_ncard sub
  omega

/-- Each leaf other than the two ends of a rooted simple path supplies a distinct
terminal edge outside that path. -/
theorem off_path_terminal_edges [Fintype V] (tree : G.IsTree) {r x : V}
    (p : G.Walk r x) (hp : p.IsPath) :
    ∃ f : ↥((leavesAwayFromRoot G r).erase x) ↪ G.edgeSet,
      ∀ z, z.val ∈ (f z).val ∧ (f z).val ∉ p.edges := by
  obtain ⟨allEdges,incident⟩ := rooted_tree_vertex_edge_equiv tree r
  let lift (z : ↥((leavesAwayFromRoot G r).erase x)) : {w // w ≠ r} :=
    ⟨z.val,((mem_leavesAwayFromRoot G r z.val).mp (mem_erase.mp z.property).2).1⟩
  let f : ↥((leavesAwayFromRoot G r).erase x) ↪ G.edgeSet :=
    ⟨fun z => allEdges (lift z),fun _ _ eq => Subtype.ext (congrArg (fun v : {w // w ≠ r} => v.val) (allEdges.injective eq))⟩
  refine ⟨f,?_⟩
  intro z
  have hz : z.val ∈ (f z).val := incident (lift z)
  refine ⟨hz,?_⟩
  intro he
  obtain ⟨y,eqn⟩ := Sym2.mem_iff_exists.mp hz
  rw [eqn] at he
  exact leaf_off_root_path p hp z.property (p.fst_mem_support_of_mem_edges he)

/-- The path and all but one of the nonroot terminal edges fit in the edge set. -/
theorem dist_add_leavesAwayFromRoot_le [Fintype V] (tree : G.IsTree) (r x : V) :
    G.dist r x + (leavesAwayFromRoot G r).card ≤ G.edgeSet.ncard + 1 := by
  classical
  letI := Fintype.ofFinite G.edgeSet
  obtain ⟨p,hp,len⟩ := tree.connected.exists_path_of_dist r x
  obtain ⟨f,terminal⟩ := off_path_terminal_edges tree p hp
  let unused := G.edgeFinset \ p.edges.toFinset
  let inject (z : ↥((leavesAwayFromRoot G r).erase x)) : unused :=
    ⟨(f z).val,mem_sdiff.mpr ⟨G.mem_edgeFinset.mpr (f z).property,
      fun h => (terminal z).2 (List.mem_toFinset.mp h)⟩⟩
  have inj : Function.Injective inject := fun _ _ eq => f.injective (Subtype.ext (congrArg (fun e : unused => e.val) eq))
  have enough := Fintype.card_le_of_injective inject inj
  simp only [Fintype.card_coe] at enough
  have sub : p.edges.toFinset ⊆ G.edgeFinset := fun z hz =>
    G.mem_edgeFinset.mpr (p.edges_subset_edgeSet (List.mem_toFinset.mp hz))
  have pathSize : p.edges.toFinset.card = p.length :=
    (List.toFinset_card_of_nodup hp.isTrail.edges_nodup).trans p.length_edges
  have pathBound := hp.isTrail.length_le_card_edgeFinset
  have allSize : G.edgeFinset.card = G.edgeSet.ncard := by rw [← G.coe_edgeFinset,Set.ncard_coe_finset]
  unfold unused at enough
  rw [card_sdiff_of_subset sub,pathSize] at enough
  by_cases hx : x ∈ leavesAwayFromRoot G r
  · have := card_erase_add_one hx
    omega
  · rw [erase_eq_of_notMem hx] at enough
    omega

/-- The height of a finite rooted tree with E edges and l leaves away from the root
is at most E−l+1. -/
theorem branchHeight_le_edges_sub_leaves [Fintype V] (tree : G.IsTree) (r : V) :
    branchHeight G r ≤ G.edgeSet.ncard - (leavesAwayFromRoot G r).card + 1 := by
  obtain ⟨x,far⟩ := exists_dist_eq_branchHeight G r
  have := dist_add_leavesAwayFromRoot_le tree r x
  omega

/-- Nonroot leaves use distinct edges even when no comparison path is specified. -/
theorem leavesAwayFromRoot_card_le_edges [Fintype V] (tree : G.IsTree) (r : V) :
    (leavesAwayFromRoot G r).card ≤ G.edgeSet.ncard := by
  classical
  letI := Fintype.ofFinite G.edgeSet
  obtain ⟨f,_⟩ := rooted_tree_vertex_edge_equiv tree r
  let vertex (z : leavesAwayFromRoot G r) : {v // v ≠ r} :=
    ⟨z.val,((mem_leavesAwayFromRoot G r z.val).mp z.property).1⟩
  have inj : Function.Injective vertex := fun _ _ h =>
    Subtype.ext (congrArg (fun v : {w // w ≠ r} => v.val) h)
  have bound := Fintype.card_le_of_injective (fun z => f (vertex z)) (f.injective.comp inj)
  change _ ≤ Nat.card G.edgeSet
  rw [Nat.card_eq_fintype_card]
  simpa only [Fintype.card_coe] using bound

theorem branchHeight_le_edges [Fintype V] (tree : G.IsTree) (r : V) :
    branchHeight G r ≤ G.edgeSet.ncard := by
  classical
  letI := Fintype.ofFinite G.edgeSet
  obtain ⟨x,far⟩ := exists_dist_eq_branchHeight G r
  obtain ⟨p,hp,len⟩ := tree.connected.exists_path_of_dist r x
  have bound := hp.isTrail.length_le_card_edgeFinset
  rwa [len,far,← Set.ncard_coe_finset,G.coe_edgeFinset] at bound

/-- Branch i is assigned to an endpoint. Its offset is the distance between its root and
this endpoint. Extend each endpoint by the largest height still needing to be covered. -/
noncomputable def endpointExtension {I J : Type*} [Fintype I] (atEnd : I → J)
    (height offset : I → ℕ) (j : J) : ℕ :=
  (univ.filter fun i => atEnd i = j).sup (fun i => height i-offset i)

/-- The root of a branch is at least its height from the extended endpoint.
If all heights and offsets are at most h, this distance is at most 2h. -/
theorem endpointExtension_margin {I J : Type*} [Fintype I] (atEnd : I → J)
    (height offset : I → ℕ) (h : ℕ) (hh : ∀ i, height i ≤ h) (ho : ∀ i, offset i ≤ h) (i : I) :
    height i ≤ offset i + endpointExtension atEnd height offset (atEnd i) ∧
      offset i + endpointExtension atEnd height offset (atEnd i) ≤ 2*h := by
  have inF : i ∈ univ.filter (fun k => atEnd k = atEnd i) := mem_filter.mpr ⟨mem_univ _,rfl⟩
  have enough : height i-offset i ≤ endpointExtension atEnd height offset (atEnd i) :=
    Finset.le_sup (f := fun k => height k-offset k) inF
  have bound : endpointExtension atEnd height offset (atEnd i) ≤ h :=
    Finset.sup_le (fun k _ => (Nat.sub_le _ _).trans (hh k))
  have := ho i
  omega

/-- Summing endpoint extensions loses at most one unit for each endpoint. -/
theorem sum_endpointExtensions_add_leaves {I J : Type*} [Fintype I] [Fintype J]
    (atEnd : I → J) (edges leaves height offset : I → ℕ) (leavesFit : ∀ i, leaves i ≤ edges i)
    (heights : ∀ i, height i ≤ edges i-leaves i+1) :
    (∑ j, endpointExtension atEnd height offset j) + (∑ i, leaves i) ≤
      (∑ i, edges i) + Fintype.card J := by
  classical
  let deficit (i : I) := edges i-leaves i
  let fiber (j : J) := univ.filter (fun i => atEnd i = j)
  have one (j : J) : endpointExtension atEnd height offset j ≤ (∑ i ∈ fiber j, deficit i)+1 := by
    apply Finset.sup_le
    intro i hi
    have bound : deficit i ≤ ∑ k ∈ fiber j, deficit k := single_le_sum (fun k _ => Nat.zero_le _) hi
    have h : height i ≤ deficit i+1 := heights i
    omega
  have total := sum_le_sum (s := (univ : Finset J)) (fun j _ => one j)
  have split : (∑ j, ∑ i ∈ fiber j, deficit i) = ∑ i, deficit i :=
    sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) deficit
  rw [sum_add_distrib,split] at total
  simp only [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,mul_one] at total
  have count : (∑ i, deficit i) + (∑ i, leaves i) = ∑ i, edges i := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun i _ => Nat.sub_add_cancel (leavesFit i))
  omega

/-- Applied to the two ends of each of q spines, the extensions cost at most the total
length of the end branches minus their nonroot leaf count, plus 2q. -/
theorem endpoint_extensions_of_tree_branches {I S : Type*} [Fintype I] [Fintype S]
    {W : I → Type*} [∀ i, Fintype (W i)] (T : ∀ i, SimpleGraph (W i))
    (tree : ∀ i, (T i).IsTree) (root : ∀ i, W i) (atEnd : I → S × Bool) (offset : I → ℕ) :
    (∑ e, endpointExtension atEnd (fun i => branchHeight (T i) (root i)) offset e) +
      (∑ i, (leavesAwayFromRoot (T i) (root i)).card) ≤
      (∑ i, (T i).edgeSet.ncard) + 2*Fintype.card S := by
  simpa only [Fintype.card_prod,Fintype.card_bool,Nat.mul_comm (Fintype.card S) 2] using
    sum_endpointExtensions_add_leaves atEnd (fun i => (T i).edgeSet.ncard)
      (fun i => (leavesAwayFromRoot (T i) (root i)).card) (fun i => branchHeight (T i) (root i))
      offset (fun i => leavesAwayFromRoot_card_le_edges (tree i) _) (fun i =>
        branchHeight_le_edges_sub_leaves (tree i) _)

end GraphBurningProbe
