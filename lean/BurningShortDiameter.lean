import BurningTripodPacking
import BurningForestComponents
import BurningShortSpines

namespace GraphBurningProbe

open SimpleGraph
open scoped BigOperators

/-- Sum of the diameter lengths after deleting the specified edges. -/
noncomputable def forestDiameterSum {V : Type*} [Finite V] (G : SimpleGraph V)
    (cut : Finset (Sym2 V)) : ℕ :=
  letI : Fintype (G.deleteEdges (↑cut : Set (Sym2 V))).ConnectedComponent := Fintype.ofFinite _
  ∑ C : (G.deleteEdges (↑cut : Set (Sym2 V))).ConnectedComponent, C.toSimpleGraph.diam

/-- Cover components by first covering paths when the total diameter length leaves slack. -/
theorem burnsWithin_of_short_forest_diameters {V : Type*} [Finite V] {G : SimpleGraph V}
    (conn : G.Connected) (cut : Finset (Sym2 V)) (M h : ℕ)
    (hM : 2000000 ≤ M)
    (short : 1000000 * forestDiameterSum G cut ≤ 999999 * (M*M))
    (smallHeight : 1000000000*h ≤ M) (smallCut : 1000000000*cut.card ≤ 3*M)
    (cover : ∀ C : (G.deleteEdges (↑cut : Set (Sym2 V))).ConnectedComponent,
      ∃ (a b : C) (p : C.toSimpleGraph.Walk a b), p.IsPath ∧
        p.length = C.toSimpleGraph.diam ∧
        ∀ x, ∃ v ∈ p.support, C.toSimpleGraph.dist x v ≤ h) :
    BurnsWithin G M := by
  classical
  let H := G.deleteEdges (↑cut : Set (Sym2 V))
  let I := H.ConnectedComponent
  letI : Fintype I := Fintype.ofFinite I
  let q := Fintype.card I
  let index : Fin q ≃ I := (Fintype.equivFin I).symm
  choose a b path _ length near using cover
  let inclusion (C : I) : C.toSimpleGraph →g G :=
    (Hom.ofLE (G.deleteEdges_le (↑cut : Set (Sym2 V)))).comp C.toSimpleGraph_hom
  let walk (C : I) := (path C).map (inclusion C)
  let spine (C : I) := SpineList.ofWalk (walk C)
  let paths : List (SpineList G) := List.ofFn fun i => spine (index i)
  have pathsLength : paths.length = q := List.length_ofFn
  have order (C : I) : (spine C).order = C.toSimpleGraph.diam + 1 := by
    change (walk C).length + 1 = _
    rw [Walk.length_map, length]
  have sumOrder : SpineList.totalOrder paths = forestDiameterSum G cut + paths.length := by
    rw [SpineList.totalOrder, pathsLength]
    change (List.map SpineList.order (List.ofFn fun i => spine (index i))).sum = _
    rw [List.map_ofFn, List.sum_ofFn]
    change (∑ i, (fun C : I => (spine C).order) (index i)) = _
    rw [index.sum_comp (fun C : I => (spine C).order)]
    simp only [order, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    rfl
  have close : ∀ x, ∃ S ∈ paths, ∃ k : Fin S.order, G.dist (S.vertex k) x ≤ h := by
    intro x
    let C : I := H.connectedComponentMk x
    let y : C := ⟨x, ConnectedComponent.connectedComponentMk_mem⟩
    obtain ⟨v, hv, dist⟩ := near C y
    have hdist : G.dist (v : V) x ≤ h := by
      obtain ⟨p, hp⟩ := C.connected_toSimpleGraph.exists_walk_length_eq_dist v y
      exact (G.dist_le (p.map (inclusion C))).trans (by rw [Walk.length_map, hp, C.toSimpleGraph.dist_comm]; exact dist)
    have onPath : (v : V) ∈ (walk C).support := by
      rw [Walk.support_map, List.mem_map]
      exact ⟨v, hv, rfl⟩
    have path_mem : spine C ∈ paths :=
      List.mem_ofFn.mpr ⟨index.symm C, by rw [index.apply_symm_apply]⟩
    obtain ⟨k,hk⟩ := SpineList.exists_ofWalk_vertex_of_mem_support onPath
    exact ⟨spine C, path_mem, k, by change G.dist ((SpineList.ofWalk (walk C)).vertex k) x ≤ h; rw [hk]; exact hdist⟩
  have qBound : q ≤ cut.card + 1 := by
    have b := card_components_deleteEdges_le conn cut
    rw [Nat.card_eq_fintype_card] at b
    exact b
  have nPaths : 1000000000*(paths.length-1) ≤ 3*M := by
    rw [pathsLength]
    exact (Nat.mul_le_mul_left _ (by omega : q - 1 ≤ cut.card)).trans smallCut
  exact SpineList.burnsWithin_of_short_diameter conn paths close sumOrder hM short smallHeight nPaths

/-- With a small packing of long tripods, any tree still requiring more than
    M rounds admits a small edge cut into components close to diameter paths
    whose total length exceeds (1 − 10⁻⁶)M². -/
theorem long_forest_diameters_of_counterexample {V : Type*} [Finite V] {G : SimpleGraph V}
    (tree : G.IsTree) (M h ν : ℕ) (hM : 2000000 ≤ M)
    (smallHeight : 1000000000*h ≤ M) (smallPacking : 1000000000*ν ≤ M)
    (packing : ∀ k (T : Fin k → GraphBurning.Tripod G (h+1)),
      Pairwise (fun i j => Disjoint (T i).edgeSet (T j).edgeSet) → k ≤ ν)
    (bad : ¬ BurnsWithin G M) :
    ∃ cut : Finset (Sym2 V), (↑cut : Set (Sym2 V)) ⊆ G.edgeSet ∧ cut.card ≤ 3*ν ∧
      999999*(M*M) < 1000000*forestDiameterSum G cut ∧
      ∀ C : (G.deleteEdges (↑cut : Set (Sym2 V))).ConnectedComponent,
        ∃ (a b : C) (p : C.toSimpleGraph.Walk a b), p.IsPath ∧
          p.length = C.toSimpleGraph.diam ∧
          ∀ x, ∃ v ∈ p.support, C.toSimpleGraph.dist x v ≤ h := by
  obtain ⟨cut, sub, size, paths⟩ := forest_near_diameters_of_tripod_packing tree h ν packing
  refine ⟨cut, sub, size, lt_of_not_ge fun short => bad ?_, paths⟩
  have hcut : 1000000000*cut.card ≤ 3*M := by omega
  exact burnsWithin_of_short_forest_diameters tree.connected cut M h hM short smallHeight hcut paths

#print axioms burnsWithin_of_short_forest_diameters
#print axioms long_forest_diameters_of_counterexample

end GraphBurningProbe
