import BurningCoreQuotient
import Mathlib.Data.Set.Card.Arithmetic

namespace GraphBurningProbe.TerminalPath

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- The deleted interiors have one fewer vertex than edge per selected maximal path. -/
theorem longDeleted_ncard [Finite V] (L : Finset ↥(edgeClasses G)) :
    (longDeleted (· ∈ L)).ncard = ∑ E ∈ L, ((representative E).walk.length - 1) := by
  classical
  induction L using Finset.induction_on with
  | empty => simp [longDeleted]
  | @insert E L hE ih =>
    have split : longDeleted (· ∈ insert E L) =
        chainInterior (representative E).walk ∪ longDeleted (· ∈ L) := by
      ext x
      simp [longDeleted, or_and_right, exists_or]
    have disj : Disjoint (chainInterior (representative E).walk) (longDeleted (· ∈ L)) := by
      apply Set.disjoint_left.mpr
      rintro x hx ⟨F,hF,hxF⟩
      exact hE ((eq_class_of_common_interior hx hxF).symm ▸ hF)
    rw [split, Set.ncard_union_eq disj, ih, Finset.sum_insert hE]
    have h := chainInterior_ncard (representative E).walk (representative E).path
      (representative E).distinct
    omega

/-- Deleting the selected interiors partitions the original vertices exactly. -/
theorem card_retained_add_long_interiors [Finite V] (L : Finset ↥(edgeClasses G)) :
    ((longDeleted (· ∈ L))ᶜ).ncard + (∑ E ∈ L, ((representative E).walk.length - 1)) =
      Nat.card V := by
  rw [← longDeleted_ncard, Set.ncard_compl_add_ncard]

/-- Both endpoints of a retained edge cannot belong to a long path. -/
theorem retained_edge_short [Fintype V] (ht : G.IsTree)
    (long : ↥(edgeClasses G) → Prop) (hlen : ∀ E, long E → 2 ≤ (representative E).walk.length)
    {x y : V} (hx : x ∉ longDeleted long) (hy : y ∉ longDeleted long) (hxy : G.Adj x y)
    {E : ↥(edgeClasses G)} (he : s(x,y) ∈ E.val) : ¬ long E := by
  intro hE
  let C := representative E
  have hmem : s(x,y) ∈ C.walk.edgeSet := by
    change s(x,y) ∈ (representative E).walk.edgeSet
    rw [representative_edges]; exact he
  have endpoint (z : V) (hz : z ∉ longDeleted long) (hs : z ∈ C.walk.support) :
      z = C.start ∨ z = C.finish := by
    by_contra! h
    exact hz ⟨E, hE, hs, h.1, h.2⟩
  have ends : G.Adj C.start C.finish := by
    rcases endpoint x hx (C.walk.fst_mem_support_of_mem_edges hmem) with rfl | rfl <;>
      rcases endpoint y hy (C.walk.snd_mem_support_of_mem_edges hmem) with rfl | rfl
    · exact (hxy.ne rfl).elim
    · exact hxy
    · exact hxy.symm
    · exact (hxy.ne rfl).elim
  have eqwalk : C.walk = ends.toWalk := (ht.existsUnique_path _ _).unique C.path
    (Walk.IsPath.of_adj ends)
  have one : C.walk.length = 1 := by simp [eqwalk]
  have two : 2 ≤ C.walk.length := hlen E hE
  omega

/-- The vertices of one retained component, viewed as original vertices. -/
noncomputable def coreVertices [Finite V] (long : ↥(edgeClasses G) → Prop) (C : Core long) :
    Finset V := by
  classical
  letI := Fintype.ofFinite C
  exact Finset.univ.image fun x : C => x.val.val

theorem mem_coreVertices [Finite V] (long : ↥(edgeClasses G) → Prop) (C : Core long) (x : V) :
    x ∈ coreVertices long C ↔ ∃ hx : x ∉ longDeleted long,
      (coreForest long).connectedComponentMk ⟨x, hx⟩ = C := by
  classical
  letI := Fintype.ofFinite C
  constructor
  · intro h
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp h
    exact ⟨y.val.property, y.property⟩
  · rintro ⟨hx, hc⟩
    exact Finset.mem_image.mpr ⟨⟨⟨x,hx⟩, hc⟩, Finset.mem_univ _, rfl⟩

theorem coreVertices_card [Finite V] (long : ↥(edgeClasses G) → Prop) (C : Core long) :
    (coreVertices long C).card = Nat.card C := by
  classical
  letI := Fintype.ofFinite C
  have inj : Function.Injective (fun x : C => x.val.val) :=
    Subtype.val_injective.comp Subtype.val_injective
  simp [coreVertices, Finset.card_image_of_injective _ inj, Nat.card_eq_fintype_card]

/-- Summing the component orders counts the retained vertices. -/
theorem sum_coreVertices_card [Finite V] (long : ↥(edgeClasses G) → Prop) [Fintype (Core long)] :
    (∑ C : Core long, (coreVertices long C).card) = ((longDeleted long)ᶜ).ncard := by
  classical
  simp only [coreVertices_card]
  have h := Nat.card_congr (Equiv.sigmaFiberEquiv (coreForest long).connectedComponentMk)
  rw [Nat.card_sigma] at h
  exact h

/-- Each maximal path has as many distinct edges as its length. -/
theorem class_ncard (E : ↥(edgeClasses G)) : E.val.ncard = (representative E).walk.length := by
  classical
  let C := representative E
  rw [← representative_edges E]
  change C.walk.edgeSet.ncard = C.walk.length
  rw [← C.walk.coe_edges_toFinset, Set.ncard_coe_finset,
    List.toFinset_card_of_nodup C.path.isTrail.edges_nodup, Walk.length_edges]

/-- A retained component has at most one more vertex than the total length of all short paths. -/
theorem coreVertices_card_le_short [Fintype V] [Fintype ↥(edgeClasses G)] (ht : G.IsTree)
    (long : ↥(edgeClasses G) → Prop) [DecidablePred long]
    (hlen : ∀ E, long E → 2 ≤ (representative E).walk.length) (C : Core long) :
    (coreVertices long C).card ≤
      (∑ E ∈ Finset.univ.filter (fun E => ¬ long E), (representative E).walk.length) + 1 := by
  classical
  let short := Finset.univ.filter (fun E => ¬ long E)
  let f (x : C) : V := x.val.val
  have inj : Function.Injective f := Subtype.val_injective.comp Subtype.val_injective
  have sub : Sym2.map f '' C.toSimpleGraph.edgeSet ⊆ ⋃ E ∈ short, E.val := by
    rintro e ⟨a,ha,rfl⟩
    induction a using Sym2.inductionOn with
    | hf x y =>
      have hxy : G.Adj (f x) (f y) := C.toSimpleGraph.mem_edgeSet.mp ha
      obtain ⟨E, ⟨hc,he⟩, _⟩ := existsUnique_class_of_edge ht (G.mem_edgeSet.mpr hxy)
      let F : ↥(edgeClasses G) := ⟨E,hc⟩
      have hs : F ∈ short := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        retained_edge_short ht long hlen x.val.property y.val.property hxy (E := F) he⟩
      exact Set.mem_iUnion.mpr ⟨F, Set.mem_iUnion.mpr ⟨hs, he⟩⟩
  have bound := (Set.ncard_le_ncard sub).trans (short.set_ncard_biUnion_le fun E => E.val)
  rw [Set.ncard_image_of_injective _ (Sym2.map.injective inj)] at bound
  simp only [class_ncard] at bound
  rw [coreVertices_card]
  exact C.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one.trans (Nat.add_le_add_right bound 1)

/-- The original graph induces a connected graph on each retained component. -/
theorem coreVertices_connected [Finite V] (long : ↥(edgeClasses G) → Prop) (C : Core long) :
    (G.induce (coreVertices long C : Set V)).Connected := by
  let f : C.toSimpleGraph →g G.induce (coreVertices long C : Set V) :=
    { toFun := fun x => ⟨x.val.val, (mem_coreVertices long C x.val.val).mpr
        ⟨x.val.property,x.property⟩⟩
      map_rel' := fun h => h }
  apply SimpleGraph.Connected.map f _ C.connected_toSimpleGraph
  intro x
  obtain ⟨hx,hC⟩ := (mem_coreVertices long C x.val).mp x.property
  exact ⟨⟨⟨x.val, hx⟩, hC⟩, Subtype.ext rfl⟩

/-- Every vertex is in a retained component or the interior of a long path. -/
theorem coreVertices_or_long [Finite V] (long : ↥(edgeClasses G) → Prop) (x : V) :
    (∃ C : Core long, x ∈ coreVertices long C) ∨
      (∃ E, long E ∧ x ∈ chainInterior (representative E).walk) := by
  by_cases hx : x ∈ longDeleted long
  · exact Or.inr hx
  · exact Or.inl ⟨(coreForest long).connectedComponentMk ⟨x,hx⟩,
      (mem_coreVertices long _ x).mpr ⟨hx,rfl⟩⟩

/-- A path endpoint belongs to the original vertex set of its component. -/
theorem endpoints_mem_coreVertices [Finite V] (long : ↥(edgeClasses G) → Prop)
    (E : ↥(edgeClasses G)) :
    (representative E).start ∈ coreVertices long (startCore long E) ∧
    (representative E).finish ∈ coreVertices long (finishCore long E) := by
  exact ⟨(mem_coreVertices long _ _).mpr
      ⟨terminal_retained long (representative E).start_terminal,rfl⟩,
    (mem_coreVertices long _ _).mpr
      ⟨terminal_retained long (representative E).finish_terminal,rfl⟩⟩

/-- Component orders and lengths of the deleted interiors count the whole tree. -/
theorem coreVertices_partition_order [Finite V] [Fintype ↥(edgeClasses G)]
    (long : ↥(edgeClasses G) → Prop) [DecidablePred long] [Fintype (Core long)] :
    (∑ C : Core long, (coreVertices long C).card) +
      (∑ E ∈ Finset.univ.filter long, ((representative E).walk.length - 1)) = Nat.card V := by
  rw [sum_coreVertices_card]
  have h := card_retained_add_long_interiors (Finset.univ.filter long)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
  exact h

theorem coreVertices_partition_order_subtype [Finite V] [Fintype ↥(edgeClasses G)]
    (long : ↥(edgeClasses G) → Prop) [DecidablePred long] [Fintype (Core long)] :
    (∑ C : Core long, (coreVertices long C).card) +
      (∑ E : {E // long E}, ((representative E.val).walk.length - 1)) = Nat.card V := by
  have h := coreVertices_partition_order long
  rwa [Finset.sum_subtype _ (fun E => by simp : ∀ E, E ∈ Finset.univ.filter long ↔ long E)] at h

/-- The order bound for a component after cutting all paths longer than the threshold. -/
theorem coreVertices_card_le_threshold [Fintype V] [Nontrivial V] (ht : G.IsTree) {L : ℕ}
    (hleaves : leafCount G ≤ L) (s : ℕ)
    (hlen : ∀ E : ↥(edgeClasses G), s < (representative E).walk.length →
      2 ≤ (representative E).walk.length)
    (C : Core (fun E : ↥(edgeClasses G) => s < (representative E).walk.length)) :
    (coreVertices (fun E : ↥(edgeClasses G) => s < (representative E).walk.length) C).card ≤
      1 + (2*L)^2*s := by
  classical
  letI := Fintype.ofFinite ↥(edgeClasses G)
  let long (E : ↥(edgeClasses G)) := s < (representative E).walk.length
  let short := Finset.univ.filter (fun E => ¬ long E)
  have hshort : (∑ E ∈ short, (representative E).walk.length) ≤ short.card*s := by
    calc
      _ ≤ ∑ _ ∈ short, s := Finset.sum_le_sum (fun E hE => Nat.le_of_not_gt
        (Finset.mem_filter.mp hE).2)
      _ = _ := by simp
  have hcard : short.card ≤ (2*L)^2 := calc
    _ ≤ Fintype.card ↥(edgeClasses G) := Finset.card_le_univ _
    _ = Nat.card ↥(edgeClasses G) := Nat.card_eq_fintype_card.symm
    _ ≤ (2*leafCount G)^2 := edgeClasses_card_le ht
    _ ≤ (2*L)^2 := Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hleaves) 2
  have bound := coreVertices_card_le_short ht long hlen C
  change (coreVertices long C).card ≤ (∑ E ∈ short, (representative E).walk.length) + 1 at bound
  calc
    _ ≤ _ := bound
    _ ≤ short.card*s + 1 := Nat.add_le_add_right hshort 1
    _ ≤ (2*L)^2*s + 1 := Nat.add_le_add_right (Nat.mul_le_mul_right s hcard) 1
    _ = _ := Nat.add_comm _ _

end GraphBurningProbe.TerminalPath
