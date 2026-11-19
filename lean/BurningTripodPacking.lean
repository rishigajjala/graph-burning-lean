import BurningTripodDegree
import BurningTripodGuards
import BurningRankedPacking
import Mathlib.Combinatorics.SimpleGraph.Diam

namespace GraphBurning.Tripod

open SimpleGraph Finset

variable {V : Type*} {G : SimpleGraph V} {L : ℕ}

theorem edgeSet_subset (T : Tripod G L) : T.edgeSet ⊆ G.edgeSet :=
  Set.union_subset (Set.union_subset T.first.edges_subset_edgeSet T.second.edges_subset_edgeSet)
    T.third.edges_subset_edgeSet

theorem exists_path_using_edges (T : Tripod G L) {e f : Sym2 V}
    (he : e ∈ T.edgeSet) (hf : f ∈ T.edgeSet) {u v : V} (hu : u ∈ e) (hv : v ∈ f) :
    ∃ p : G.Walk u v, p.IsPath ∧ ∀ g ∈ p.edges, g ∈ T.edgeSet := by
  classical
  have toEndpoint {e : Sym2 V} (he : e ∈ T.edgeSet) {x : V} (hx : x ∈ e) :
      ∃ p : G.Walk T.center x, ∀ g ∈ p.edges, g ∈ T.edgeSet := by
    have along {y : V} (arm : G.Walk T.center y) (ha : e ∈ arm.edges)
        (sub : arm.edgeSet ⊆ T.edgeSet) :
        ∃ p : G.Walk T.center x, ∀ g ∈ p.edges, g ∈ T.edgeSet := by
      have h : x ∈ arm.support := Walk.mem_support_of_mem_edges ha hx
      exact ⟨arm.takeUntil x h, fun _ hg => sub (arm.edges_takeUntil_subset_edges h hg)⟩
    rcases he with (h | h) | h
    · exact along T.first h (fun _ hg => Or.inl (Or.inl hg))
    · exact along T.second h (fun _ hg => Or.inl (Or.inr hg))
    · exact along T.third h (fun _ hg => Or.inr hg)
  obtain ⟨p, hp⟩ := toEndpoint he hu
  obtain ⟨q, hq⟩ := toEndpoint hf hv
  let joined := p.reverse.append q
  refine ⟨joined.bypass, joined.bypass_isPath, ?_⟩
  intro g hg
  have h := joined.edges_bypass_subset_edges hg
  simp only [joined, Walk.edges_append, List.mem_append, Walk.edges_reverse, List.mem_reverse] at h
  exact h.elim (hp g) (hq g)

/-- If every packing of tripods has at most ν members, at most 3ν tree edges
    meet every tripod of the prescribed positive arm length. -/
theorem hitting_edges [Finite V] (tree : G.IsTree) (positive : 0 < L) (ν : ℕ)
    (bound : ∀ k (T : Fin k → Tripod G L),
      Pairwise (fun i j => Disjoint (T i).edgeSet (T j).edgeSet) → k ≤ ν) :
    ∃ cut : Finset (Sym2 V), (↑cut : Set (Sym2 V)) ⊆ G.edgeSet ∧ cut.card ≤ 3*ν ∧
      ∀ T : Tripod G L, ¬ Disjoint (↑cut : Set (Sym2 V)) T.edgeSet := by
  classical
  letI : Fintype V := Fintype.ofFinite V
  let I := {E : Finset (Sym2 V) // ∃ T : Tripod G L, (↑E : Set (Sym2 V)) = T.edgeSet}
  letI : Fintype I := Fintype.ofFinite I
  let repr (i : I) : Tripod G L := Classical.choose i.property
  have repr_eq (i : I) : (↑i.val : Set (Sym2 V)) = (repr i).edgeSet := Classical.choose_spec i.property
  have nonempty (i : I) : i.val.Nonempty := by
    have h := (repr i).edgeSet_ncard
    rw [← repr_eq, Set.ncard_coe_finset] at h
    exact card_pos.mp (by omega)
  let root : V := Classical.choice tree.connected.nonempty
  let ends (i : I) : Finset V := univ.filter fun v => ∃ e ∈ i.val, v ∈ e
  have ends_nonempty (i : I) : (ends i).Nonempty := by
    obtain ⟨e, he⟩ := nonempty i
    induction e using Sym2.ind
    rename_i x y
    exact ⟨x, mem_filter.mpr ⟨mem_univ _, _, he, Sym2.mem_mk_left _ _⟩⟩
  choose top top_mem minimal using fun i : I =>
    (ends i).exists_min_image (G.dist root) (ends_nonempty i)
  let guards (i : I) := i.val.filter fun e => top i ∈ e
  have guards_bound (i : I) : (guards i).card ≤ 3 := by
    have eq : (↑(guards i) : Set (Sym2 V)) = (repr i).incidentEdges (top i) := by
      ext e
      change (e ∈ guards i) ↔ e ∈ (repr i).incidentEdges (top i)
      rw [mem_filter]
      change (e ∈ (↑i.val : Set (Sym2 V)) ∧ top i ∈ e) ↔ _
      rw [repr_eq]
      rfl
    rw [← Set.ncard_coe_finset, eq]
    exact (repr i).incidentEdges_ncard_le_three (top i)
  have subsetG (i : I) : (↑i.val : Set (Sym2 V)) ⊆ G.edgeSet :=
    (repr_eq i).symm ▸ (repr i).edgeSet_subset
  have connected (i : I) : ∀ e ∈ i.val, ∀ v ∈ e,
      ∃ p : G.Walk (top i) v, p.IsPath ∧ ∀ f ∈ p.edges, f ∈ i.val := by
    have ht := (mem_filter.mp (top_mem i)).2
    obtain ⟨f, hf, hft⟩ := ht
    intro e he v hv
    change e ∈ (↑i.val : Set (Sym2 V)) at he
    change f ∈ (↑i.val : Set (Sym2 V)) at hf
    rw [repr_eq] at hf he
    obtain ⟨p, hp, edges⟩ := (repr i).exists_path_using_edges hf he hft hv
    exact ⟨p,hp,fun g hg => by simpa only [← repr_eq, mem_coe] using edges g hg⟩
  have hit (i j : I) (rank : G.dist root (top j) ≤ G.dist root (top i))
      (overlap : ¬ Disjoint i.val j.val) : ¬ Disjoint (guards i) j.val :=
    GraphBurningProbe.incident_guards_hit_overlapping_edge_sets tree root (top i) (top j)
      i.val j.val (subsetG i)
      (fun e he v hv => minimal i v (mem_filter.mpr ⟨mem_univ _, e, he, hv⟩))
      rank (connected i)
      (fun e he v hv => by obtain ⟨p, _, hp⟩ := connected j e he v hv; exact ⟨p, hp⟩) overlap
  obtain ⟨selected, _, cut, disjoint, hits, size⟩ :=
    GraphBurningProbe.hitting_set_from_ranked_disjoint_family (univ : Finset I)
      Subtype.val guards (fun i => G.dist root (top i)) 3 nonempty guards_bound hit
  let index : Fin selected.card ≃ ↥selected := (Fintype.equivFinOfCardEq (Fintype.card_coe selected)).symm
  have selected_bound : selected.card ≤ ν := by
    apply bound selected.card (fun i => repr (index i).val)
    intro i j hij
    rw [← repr_eq, ← repr_eq, disjoint_coe]
    exact disjoint _ (index i).property _ (index j).property
      (fun eq => hij (index.injective (Subtype.ext eq)))
  let E : Finset (Sym2 V) := (Set.toFinite G.edgeSet).toFinset
  refine ⟨cut ∩ E, ?_, (card_le_card inter_subset_left).trans
    (size.trans (Nat.mul_le_mul_left 3 selected_bound)), ?_⟩
  · intro f hf
    exact (Set.Finite.mem_toFinset _).mp (mem_inter.mp hf).2
  · intro T h
    let i : I := ⟨(Set.toFinite T.edgeSet).toFinset, ⟨T, Set.Finite.coe_toFinset _⟩⟩
    obtain ⟨e, hcut, hT⟩ := Finset.not_disjoint_iff.mp (hits i (mem_univ i))
    have hT' : e ∈ T.edgeSet := (Set.Finite.mem_toFinset _).mp hT
    exact Set.disjoint_left.mp h
      (mem_inter.mpr ⟨hcut,(Set.Finite.mem_toFinset _).mpr (T.edgeSet_subset hT')⟩) hT'

#print axioms hitting_edges


/-- An injective graph homomorphism carries a tripod to a tripod of the same length. -/
def map {W : Type*} {H : SimpleGraph W} (T : Tripod G L)
    (f : G →g H) (inj : Function.Injective f) : Tripod H L where
  center := f T.center
  tip₁ := f T.tip₁
  tip₂ := f T.tip₂
  tip₃ := f T.tip₃
  first := T.first.map f
  second := T.second.map f
  third := T.third.map f
  first_path := T.first_path.map inj
  second_path := T.second_path.map inj
  third_path := T.third_path.map inj
  first_length := by simp [T.first_length]
  second_length := by simp [T.second_length]
  third_length := by simp [T.third_length]
  first_second := by
    intro x h₁ h₂
    rw [Walk.support_map, List.mem_map] at h₁ h₂
    obtain ⟨a, ha, rfl⟩ := h₁
    obtain ⟨b, hb, eq⟩ := h₂
    exact congrArg f (T.first_second a ha (inj eq ▸ hb))
  first_third := by
    intro x h₁ h₃
    rw [Walk.support_map, List.mem_map] at h₁ h₃
    obtain ⟨a, ha, rfl⟩ := h₁
    obtain ⟨b, hb, eq⟩ := h₃
    exact congrArg f (T.first_third a ha (inj eq ▸ hb))
  second_third := by
    intro x h₂ h₃
    rw [Walk.support_map, List.mem_map] at h₂ h₃
    obtain ⟨a, ha, rfl⟩ := h₂
    obtain ⟨b, hb, eq⟩ := h₃
    exact congrArg f (T.second_third a ha (inj eq ▸ hb))

end GraphBurning.Tripod

namespace GraphBurningProbe

open SimpleGraph

/-- This version of the tripod cutting lemma records a diameter path in each component. -/
theorem forest_near_diameters_of_tripod_packing [Finite V] {G : SimpleGraph V}
    (tree : G.IsTree) (h ν : ℕ)
    (bound : ∀ k (T : Fin k → GraphBurning.Tripod G (h+1)),
      Pairwise (fun i j => Disjoint (T i).edgeSet (T j).edgeSet) → k ≤ ν) :
    ∃ cut : Finset (Sym2 V), (↑cut : Set (Sym2 V)) ⊆ G.edgeSet ∧ cut.card ≤ 3*ν ∧
      ∀ C : (G.deleteEdges (↑cut : Set (Sym2 V))).ConnectedComponent,
        ∃ (a b : C) (p : C.toSimpleGraph.Walk a b), p.IsPath ∧
          p.length = C.toSimpleGraph.diam ∧
          ∀ x, ∃ v ∈ p.support, C.toSimpleGraph.dist x v ≤ h := by
  classical
  obtain ⟨cut, sub, size, hits⟩ := GraphBurning.Tripod.hitting_edges tree
    (Nat.succ_pos h) ν bound
  refine ⟨cut, sub, size, fun C => ?_⟩
  let H := G.deleteEdges (↑cut : Set (Sym2 V))
  have mono : H ≤ G := G.deleteEdges_le _
  have acyclic : H.IsAcyclic := tree.isAcyclic.comap (Hom.ofLE mono) Function.injective_id
  have ctree : C.toSimpleGraph.IsTree := acyclic.isTree_connectedComponent C
  have noTripod : ¬ Nonempty (GraphBurning.Tripod C.toSimpleGraph (h+1)) := by
    rintro ⟨T⟩
    let f := (Hom.ofLE mono).comp C.toSimpleGraph_hom
    have inj : Function.Injective f := Subtype.val_injective
    have edge_mem {a b : C} (p : C.toSimpleGraph.Walk a b)
        {e : Sym2 V} (he : e ∈ (p.map f).edges) : e ∈ H.edgeSet := by
      apply (p.map C.toSimpleGraph_hom).edges_subset_edgeSet
      have eq : (f : C → V) = C.toSimpleGraph_hom := by
        funext x
        rfl
      rw [Walk.edges_map, eq] at he
      simpa only [Walk.edges_map] using he
    have sub : (T.map f inj).edgeSet ⊆ H.edgeSet := by
      intro e he
      rcases he with (he | he) | he
      · exact edge_mem T.first he
      · exact edge_mem T.second he
      · exact edge_mem T.third he
    have sep : Disjoint (↑cut : Set (Sym2 V)) H.edgeSet := by
      rw [show H = G.deleteEdges (↑cut : Set (Sym2 V)) from rfl, edgeSet_deleteEdges]
      exact Set.disjoint_sdiff_right
    exact hits (T.map f inj) (sep.mono_right sub)
  letI : Nonempty C := ctree.connected.nonempty
  obtain ⟨a, b, hab⟩ := C.toSimpleGraph.exists_dist_eq_diam
  obtain ⟨p, hp, hlen⟩ := ctree.connected.exists_path_of_dist a b
  have isDiam := hlen.trans hab
  have finiteDiam : C.toSimpleGraph.ediam ≠ ⊤ :=
    C.toSimpleGraph.connected_iff_ediam_ne_top.mp ctree.connected
  have diam (y z : C) : C.toSimpleGraph.dist y z ≤ p.length :=
    (C.toSimpleGraph.dist_le_diam finiteDiam).trans_eq isDiam.symm
  exact ⟨a, b, p, hp, isDiam, GraphBurning.near_diameter_of_no_tripod ctree hp diam h noTripod⟩

#print axioms forest_near_diameters_of_tripod_packing

end GraphBurningProbe
