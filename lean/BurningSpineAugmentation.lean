import BurningSpineRemainder
import BurningBranchRepair

namespace GraphBurningProbe.SpineAugmentation

open SimpleGraph

/-- Coordinates of the original path inside the path with endpoint
    extensions and extra vertices after the coordinate middle. -/
def place (middle addedLeft extra j : ℕ) : ℕ :=
  addedLeft+j+(if middle < j then extra else 0)

/-- Clamping either endpoint and contracting the inserted vertices gives
    the original path coordinate. -/
def contract (length middle addedLeft extra j : ℕ) : ℕ :=
  min length ((j-addedLeft)-min extra (j-addedLeft-middle))

theorem contract_place {length middle addedLeft extra j : ℕ} (bound : j ≤ length) :
    contract length middle addedLeft extra (place middle addedLeft extra j) = j := by
  by_cases side : middle < j
  · have small : extra ≤ addedLeft+j+extra-addedLeft-middle := by omega
    rw [place, if_pos side, contract, min_eq_left small]
    omega
  · have gone : addedLeft+j+0-addedLeft-middle = 0 := by omega
    rw [place, if_neg side, contract, gone]
    omega

theorem place_bounded {length middle addedLeft addedRight extra j : ℕ} (bound : j ≤ length) :
    place middle addedLeft extra j < length+addedLeft+addedRight+extra+1 := by
  unfold place
  split <;> omega

theorem contract_le_length (length middle addedLeft extra j : ℕ) :
    contract length middle addedLeft extra j ≤ length := min_le_left _ _

/-- Contracting consecutively inserted vertices never increases distances. -/
theorem contract_nonexpansive (length middle addedLeft extra x y : ℕ) :
    contract length middle addedLeft extra x-contract length middle addedLeft extra y +
      (contract length middle addedLeft extra y-contract length middle addedLeft extra x) ≤ (x-y)+(y-x) := by
  unfold contract
  omega

theorem margins_increase {length middle addedLeft addedRight extra j : ℕ} (bound : j ≤ length) :
    j ≤ place middle addedLeft extra j ∧
    length-j ≤ length+addedLeft+addedRight+extra-place middle addedLeft extra j := by
  unfold place
  split <;> omega

/-- The map onto the original spine contracts all artificial intervals. -/
def extendedSpine {V : Type*} {G : SimpleGraph V} {cut : Finset (Sym2 V)} {M h : ℕ}
    (L : SparseSpineLayout G cut M h) (C : CutComponent G cut) (i : Fin (L.n C))
    (middle addedLeft extra j : ℕ) : V :=
  (L.path C).getVert (L.left C i + contract (L.right C i-L.left C i) middle addedLeft extra j)

theorem extendedSpine_dist {V : Type*} {G : SimpleGraph V} {cut : Finset (Sym2 V)} {M h : ℕ}
    (L : SparseSpineLayout G cut M h) (tree : G.IsTree)
    (C : CutComponent G cut) (i : Fin (L.n C)) (hi : i ∈ L.kept C)
    (middle addedLeft extra x y : ℕ) :
    G.dist (extendedSpine L C i middle addedLeft extra x) (extendedSpine L C i middle addedLeft extra y) ≤
      (x-y)+(y-x) := by
  let Gc := C.toSimpleGraph
  have treeC : Gc.IsTree :=
    (tree.isAcyclic.comap (Hom.ofLE (G.deleteEdges_le _))
      Function.injective_id).isTree_connectedComponent C
  let d := L.right C i-L.left C i
  let u := contract d middle addedLeft extra x
  let v := contract d middle addedLeft extra y
  have boundX : u ≤ d := contract_le_length _ _ _ _ _
  have boundY : v ≤ d := contract_le_length _ _ _ _ _
  have f := L.within C i hi
  have ulen : L.left C i+u ≤ (L.path C).length := by dsimp [d] at boundX; omega
  have vlen : L.left C i+v ≤ (L.path C).length := by dsimp [d] at boundY; omega
  let incl : Gc →g G := (Hom.ofLE (G.deleteEdges_le (↑cut : Set (Sym2 V)))).comp C.toSimpleGraph_hom
  let start := (L.path C).getVert (L.left C i+u)
  let finish := (L.path C).getVert (L.left C i+v)
  have dist : Gc.dist start finish ≤ (u-v)+(v-u) := by
    rcases le_total u v with ht | ht
    · have eq := GraphBurning.distance_getVert_of_le treeC (L.isPath C)
        (Nat.add_le_add_left ht (L.left C i)) vlen
      change Gc.dist start finish = _ at eq
      omega
    · have eq := GraphBurning.distance_getVert_of_le treeC (L.isPath C)
        (Nat.add_le_add_left ht (L.left C i)) ulen
      change Gc.dist finish start = _ at eq
      rw [Gc.dist_comm] at eq
      omega
  obtain ⟨p, plen⟩ := treeC.connected.exists_walk_length_eq_dist start finish
  exact (G.dist_le (p.map incl)).trans ((Walk.length_map _ _).trans_le
    (plen.trans_le (dist.trans (contract_nonexpansive d middle addedLeft extra x y))))

#print axioms contract_nonexpansive
#print axioms extendedSpine_dist


theorem place_left_of_middle {middle addedLeft extra j : ℕ} (hj : j ≤ middle) :
    place middle addedLeft extra j = addedLeft+j := by
  simp [place, Nat.not_lt.mpr hj]

theorem place_from_right {length middle addedLeft addedRight extra j : ℕ}
    (bound : j ≤ length) (side : middle < j) :
    length+addedLeft+addedRight+extra-place middle addedLeft extra j = length-j+addedRight := by
  rw [place,if_pos side]
  omega

/-- At a placed branch root the extension map recovers the original
    projection, and the ambient distance to the branch vertex is bounded
    by the within-component distance. -/
theorem placed_root_dist {V : Type*} {G : SimpleGraph V} {cut : Finset (Sym2 V)} {M h : ℕ}
    (L : SparseSpineLayout G cut M h) (C : CutComponent G cut)
    (i : Fin (L.n C)) (middle addedLeft extra : ℕ) (x : C)
    (lo : L.left C i ≤ L.projection C x) (hi : L.projection C x ≤ L.right C i) :
    G.dist (extendedSpine L C i middle addedLeft extra
      (place middle addedLeft extra (L.projection C x-L.left C i))) x.val ≤
      C.toSimpleGraph.dist ((L.path C).getVert (L.projection C x)) x := by
  unfold extendedSpine
  rw [contract_place (by omega), Nat.add_sub_of_le lo]
  let incl : C.toSimpleGraph →g G :=
    (Hom.ofLE (G.deleteEdges_le (↑cut : Set (Sym2 V)))).comp C.toSimpleGraph_hom
  obtain ⟨p, hp⟩ := C.connected_toSimpleGraph.exists_walk_length_eq_dist
    ((L.path C).getVert (L.projection C x)) x
  exact (G.dist_le (p.map incl)).trans ((Walk.length_map _ _).trans_le hp.le)

#print axioms placed_root_dist

end GraphBurningProbe.SpineAugmentation
