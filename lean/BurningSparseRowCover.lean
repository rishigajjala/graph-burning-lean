import BurningSpineCoverTools
import BurningSpineAugmentation

namespace GraphBurningProbe.SparseSpineLayout

open SimpleGraph Finset
open SpineAugmentation
open scoped BigOperators

variable {V : Type*} {G : SimpleGraph V} {cut : Finset (Sym2 V)} {M h : ℕ}

/-- The center for one tile, after contracting the artificial extensions
    and inserted vertices back onto the original spine. -/
def tileCenter (L : SparseSpineLayout G cut M h) (C : CutComponent G cut)
    (i : Fin (L.n C)) (radii : List ℕ) (middle addedLeft extra : ℕ) (k : Fin radii.length) : V :=
  extendedSpine L C i middle addedLeft extra (pathBlockStart radii k + radii.get k)

private theorem tileCenter_dist_bound (L : SparseSpineLayout G cut M h)
    (tree : G.IsTree) (C : CutComponent G cut) (i : Fin (L.n C)) (hi : i ∈ L.kept C)
    (radii : List ℕ) (middle addedLeft extra : ℕ) (k : Fin radii.length) (x : C)
    (lo : L.left C i ≤ L.projection C x) (up : L.projection C x ≤ L.right C i)
    (height : ℕ) (near : C.toSimpleGraph.dist x ((L.path C).getVert (L.projection C x)) ≤ height) :
    let p := place middle addedLeft extra (L.projection C x-L.left C i)
    let c := pathBlockStart radii k+radii.get k
    G.dist (L.tileCenter C i radii middle addedLeft extra k) x.val ≤ (c-p)+(p-c)+height := by
  let p := place middle addedLeft extra (L.projection C x-L.left C i)
  let c := pathBlockStart radii k+radii.get k
  have rootBound := placed_root_dist L C i middle addedLeft extra x lo up
  rw [C.toSimpleGraph.dist_comm] at near
  exact tree.connected.dist_triangle.trans (Nat.add_le_add
    (extendedSpine_dist L tree C i hi middle addedLeft extra c p) (rootBound.trans near))

/-- The midpoint covers the entire branch when both ends of its tile
    have the required margin around the root. -/
theorem tile_covers_attachment (L : SparseSpineLayout G cut M h)
    (tree : G.IsTree) (C : CutComponent G cut) (i : Fin (L.n C)) (hi : i ∈ L.kept C)
    (radii : List ℕ) (middle addedLeft extra : ℕ) (k : Fin radii.length) (x : C)
    (lo : L.left C i ≤ L.projection C x) (up : L.projection C x ≤ L.right C i)
    (height : ℕ) (near : C.toSimpleGraph.dist x ((L.path C).getVert (L.projection C x)) ≤ height)
    (lower : pathBlockStart radii k+height ≤ place middle addedLeft extra (L.projection C x-L.left C i))
    (upper : place middle addedLeft extra (L.projection C x-L.left C i)+height <
      pathBlockStart radii k+2*radii.get k+1) :
    G.dist (L.tileCenter C i radii middle addedLeft extra k) x.val ≤ radii.get k := by
  refine (L.tileCenter_dist_bound tree C i hi radii middle addedLeft extra k x lo up height near).trans ?_
  omega

/-- A row with every label reduced by h covers the whole spine and its
    attachments after the original labels are restored. -/
theorem cover_spine_with_reduced_row (L : SparseSpineLayout G cut M h)
    (tree : G.IsTree) (C : CutComponent G cut) (i : Fin (L.n C)) (hi : i ∈ L.kept C)
    (labels : List ℕ) (valid : ∀ r ∈ labels, h ≤ r)
    (long : L.right C i - L.left C i + 1 ≤ pathCapacity (labels.map fun r => r-h)) :
    ∃ center : Fin labels.length → V,
      ∀ x : C, L.left C i ≤ L.projection C x → L.projection C x ≤ L.right C i →
        ∃ k : Fin labels.length, G.dist (center k) x.val ≤ labels.get k := by
  let radii := labels.map fun r => r-h
  have lengthEq : radii.length = labels.length := List.length_map _
  let d := L.right C i-L.left C i
  let extra := pathCapacity radii-(d+1)
  have order : d+1+extra = pathCapacity radii := Nat.add_sub_of_le long
  let center (k : Fin labels.length) :=
    L.tileCenter C i radii (d/2) 0 extra (Fin.cast lengthEq.symm k)
  refine ⟨center,fun x lo up => ?_⟩
  let j := L.projection C x-L.left C i
  have hJ : j ≤ d := Nat.sub_le_sub_right up _
  let p := place (d/2) 0 extra j
  have bound := place_bounded (middle := d/2) (addedLeft := 0) (addedRight := 0)
    (extra := extra) hJ
  have pBound : p < pathCapacity radii := by
    rw [← order]
    simpa [p,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using bound
  obtain ⟨k,tile,_⟩ := existsUnique_pathBlock radii pBound
  let t : Fin labels.length := Fin.cast lengthEq k
  have rev : Fin.cast lengthEq.symm t = k := Fin.ext rfl
  have rEq : radii.get k = labels.get t-h := by
    simp [radii, t, List.get_eq_getElem]
  have ge := valid (labels.get t) (List.get_mem labels t)
  have dBound := L.tileCenter_dist_bound tree C i hi radii (d/2) 0 extra k x lo up h
    (L.projection_dist C x)
  change G.dist (L.tileCenter C i radii (d/2) 0 extra k) x.val ≤
      (pathBlockStart radii k+radii.get k-p)+(p-(pathBlockStart radii k+radii.get k))+h at dBound
  obtain ⟨tl,tr⟩ := tile
  refine ⟨t,?_⟩
  dsimp only [center]
  rw [rev]
  exact dBound.trans (by omega)

#print axioms tile_covers_attachment
#print axioms cover_spine_with_reduced_row

end GraphBurningProbe.SparseSpineLayout
