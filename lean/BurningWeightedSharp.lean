import BurningWeightedDiameterFamily
import BurningOptimalChildren
import BurningSharpConcentration

open SimpleGraph Set
open GraphBurning.MetricRealization GraphBurning.OptimalSplit
open GraphBurning.BudgetDiscretization GraphBurning.ConcentrationReplacement
open GraphBurning.SharpConcentration
open scoped Classical

namespace GraphBurning.OptimalSplit.WeightedChild

universe u
variable {Y : Type u} [MetricSpace Y]

noncomputable abbrev Model (C : WeightedChild Y) := Tree.ambientSpace C.tree C.weight C.positive C.root

/-- Transfer an isometrically embedded child along its parent's inclusion. -/
noncomputable def includeChild (C : WeightedChild Y) (P : WeightedChild C.Model) : WeightedChild Y where
  V := P.V
  vertices := P.vertices
  G := P.G
  tree := P.tree
  root := P.root
  weight := P.weight
  positive := P.positive
  toParent := C.toParent ∘ P.toParent
  iso := C.iso.comp P.iso

@[simp] theorem include_length (C : WeightedChild Y) (P : WeightedChild C.Model) :
    (C.includeChild P).length = P.length := rfl

@[simp] theorem include_leaves (C : WeightedChild Y) (P : WeightedChild C.Model) :
    (C.includeChild P).leaves = P.leaves := rfl

theorem include_mem (C : WeightedChild Y) (P : WeightedChild C.Model) {z : C.Model}
    (in_P : z ∈ P.carrier) : C.toParent z ∈ (C.includeChild P).carrier := by
  obtain ⟨x,rfl⟩ := in_P
  exact ⟨x,rfl⟩

abbrev Piece (Y : Type u) [MetricSpace Y] := {C : WeightedChild Y // C.G.edgeSet.Nonempty}

namespace Piece

noncomputable def cut (C : Piece Y) : ℝ := by
  letI : Nonempty C.val.V := ⟨C.val.root⟩
  exact Classical.choose ((Tree.model C.val.tree C.val.weight C.val.positive C.property).attained)

theorem cut_spec (C : Piece Y) :
    (Tree.model C.val.tree C.val.weight C.val.positive C.property).Optimal C.cut := by
  letI : Nonempty C.val.V := ⟨C.val.root⟩
  exact Classical.choose_spec ((Tree.model C.val.tree C.val.weight C.val.positive C.property).attained)

noncomputable def splitLength (C : Piece Y) : ℝ :=
  (Tree.model C.val.tree C.val.weight C.val.positive C.property).score C.cut

theorem length_pos (C : Piece Y) : 0 < C.val.length :=
  (Tree.model C.val.tree C.val.weight C.val.positive C.property).length_pos

theorem half_le (C : Piece Y) : C.val.length/2 ≤ C.splitLength :=
  (Tree.model C.val.tree C.val.weight C.val.positive C.property).half_le_score C.cut

end Piece
end GraphBurning.OptimalSplit.WeightedChild

namespace GraphBurning.SharpConcentration

universe u
variable {Y : Type u} [MetricSpace Y]
open WeightedChild

private theorem balanced_children (C : Piece Y) (h : C.splitLength = C.val.length/2) :
    ∃ sub : Bool → Piece Y, (∀ i, (sub i).val.length = C.val.length/2) ∧
      (∀ i, (sub i).val.leaves ≤ C.val.leaves) ∧
      (∀ x ∈ C.val.carrier, ∃ i, x ∈ (sub i).val.carrier) := by
  obtain ⟨P,Q,hP,hQ,lP,lQ,cover⟩ := Tree.optimal_pair C.val.tree C.val.weight C.val.positive
    C.property C.cut_spec C.val.root
  change P.length = C.splitLength at hP
  change Q.length = C.val.length-C.splitLength at hQ
  have left : P.length = C.val.length/2 := hP.trans h
  have right : Q.length = C.val.length/2 := by rw [hQ,h]; ring
  let A : Piece Y := ⟨C.val.includeChild P, by
    apply WeightedChild.has_edge
    rw [include_length,left]
    linarith [C.length_pos]⟩
  let B : Piece Y := ⟨C.val.includeChild Q, by
    apply WeightedChild.has_edge
    rw [include_length,right]
    linarith [C.length_pos]⟩
  let sub : Bool → Piece Y := fun i => if i then A else B
  refine ⟨sub, ?_, ?_, ?_⟩
  · intro i
    cases i
    · exact right
    · exact left
  · intro i
    cases i
    · exact lQ
    · exact lP
  · intro x hx
    obtain ⟨z,rfl⟩ := hx
    rcases cover z with pu | qu
    · exact ⟨true,C.val.include_mem P pu⟩
    · exact ⟨false,C.val.include_mem Q qu⟩

private theorem triple_children (C : Piece Y) (h : C.val.length/2 < C.splitLength) :
    ∃ sub : Fin 3 → Piece Y, (∀ i, C.splitLength ≤ (sub i).val.length) ∧
      (∀ i, (sub i).val.leaves < C.val.leaves) ∧ (∑ i, (sub i).val.length) = 2*C.val.length ∧
      (∀ x ∈ C.val.carrier, ∃ i j, i ≠ j ∧ x ∈ (sub i).val.carrier ∧ x ∈ (sub j).val.carrier) := by
  have unbalanced : C.cut ≠ C.val.length/2 := by
    intro eq
    apply h.ne
    have ns : C.splitLength = C.val.length/2 := by
      unfold Piece.splitLength BranchModel.score
      rw [eq]
      change max (C.val.length/2) (C.val.length-C.val.length/2) = C.val.length/2
      rw [max_eq_left (by linarith)]
    exact ns.symm
  obtain ⟨P,info,add,cover⟩ := Tree.optimal_triple C.val.tree C.val.weight C.val.positive C.property
    C.cut_spec unbalanced C.val.root
  let sub (i : Fin 3) : Piece Y := ⟨C.val.includeChild (P i), by
    apply WeightedChild.has_edge
    rw [include_length]
    have bound : C.splitLength ≤ (P i).length := (info i).1
    linarith [C.length_pos]⟩
  refine ⟨sub,fun i => (info i).1,fun i => (info i).2,add,?_⟩
  intro x hx
  obtain ⟨z,rfl⟩ := hx
  obtain ⟨omitIndex,other⟩ := cover z
  obtain ⟨i,j,ij,oi,oj⟩ : ∃ i j : Fin 3, i ≠ j ∧ omitIndex ≠ i ∧ omitIndex ≠ j := by
    fin_cases omitIndex
    · exact ⟨1,2,by decide,by decide,by decide⟩
    · exact ⟨0,2,by decide,by decide,by decide⟩
    · exact ⟨0,1,by decide,by decide,by decide⟩
  exact ⟨i,j,ij,C.val.include_mem _ (other i oi),C.val.include_mem _ (other j oj)⟩

private theorem local_on_piece (C : Piece Y) :
    ∃ u, 0 ≤ u ∧ u ≤ C.val.length/12 ∧ C.val.length/4+u ≤ C.splitLength/2 ∧
      (∀ r ≥ C.val.length/2-2*u, ∃ c : Y, ∀ x ∈ C.val.carrier, dist c x ≤ r) ∧
      (∀ t, 0 ≤ t → t ≤ C.val.length/4-3*u → ∃ c d : Y, ∀ x ∈ C.val.carrier,
        dist c x ≤ C.val.length/4-3*u-t ∨ dist d x ≤ C.val.length/4+u+t) := by
  obtain ⟨P,Q,hP,hQ,_,_,cover⟩ := Tree.optimal_pair C.val.tree C.val.weight C.val.positive
    C.property C.cut_spec C.val.root
  change P.length = C.splitLength at hP
  change Q.length = C.val.length-C.splitLength at hQ
  have lenQ : Q.length ≤ C.splitLength := by linarith [C.half_le]
  have split : ∃ A B : Set C.val.Model, A ∪ B = univ ∧
      (∀ x ∈ A, ∀ y ∈ A, dist x y ≤ C.splitLength) ∧
      (∀ x ∈ B, ∀ y ∈ B, dist x y ≤ C.splitLength) := by
    refine ⟨P.carrier,Q.carrier,?_,?_,?_⟩
    · ext z
      exact ⟨fun _ => mem_univ z, fun _ => cover z⟩
    · intro x hx y hy
      exact (P.carrier_dist_le hx hy).trans_eq hP
    · intro x hx y hy
      exact (Q.carrier_dist_le hx hy).trans lenQ
  obtain ⟨u,u₀,cap,ucut,one,two⟩ := DiameterFamily.weighted_diameter_family C.val.tree C.val.root C.val.weight
    (fun e he => (C.val.positive e he).le) C.length_pos C.half_le split
  refine ⟨u,u₀,cap,ucut,?_,?_⟩
  · intro r hr
    obtain ⟨c,cc⟩ := one r hr
    refine ⟨C.val.toParent c,?_⟩
    rintro x ⟨z,rfl⟩
    rw [C.val.iso.dist_eq]
    exact cc z
  · intro t tn tc
    obtain ⟨c,d,cd⟩ := two t tn tc
    refine ⟨C.val.toParent c,C.val.toParent d,?_⟩
    rintro x ⟨z,rfl⟩
    rw [C.val.iso.dist_eq,C.val.iso.dist_eq]
    exact cd z


/-- The actual positive-weight tree pieces supply the decomposition used in
the sharp finite-demand recursion. -/
noncomputable def weightedDecomposition (Y : Type u) [MetricSpace Y] : Decomposition (Piece Y) Y where
  carrier C := C.val.carrier
  length C := C.val.length
  leaves C := C.val.leaves
  splitSize C := C.splitLength
  size_pos := Piece.length_pos
  diam_bound C _ _ := C.val.carrier_dist_le
  half_le_split := Piece.half_le
  balanced := balanced_children
  nonbalanced := triple_children
  local_family := local_on_piece

/-- Sharp concentration on every positively weighted finite metric tree
for every finite nonnegative demand. The scale may be any positive real
number no larger than half the total edge length. -/
theorem sharp_weighted_tree {V X : Type u} [Fintype V] [Fintype X] {G : SimpleGraph V}
    (tree : G.IsTree) (base : V) (w : Sym2 V → ℝ)
    (positive : ∀ e ∈ G.edgeSet, 0 < w e) (nt : G.edgeSet.Nonempty)
    {r : ℝ} (hr : 0 < r) (scale : 2*r ≤ ∑ e ∈ G.edgeFinset, w e)
    (site : X → Tree.ambientSpace tree w positive base)
    (weight : X → ℝ) (nonneg : ∀ x, 0 ≤ weight x) :
    demandMass weight*r^2 ≤ (∑ e ∈ G.edgeFinset, w e)*primitive (metricConcentration site weight) r := by
  let R := weightedSegments tree base w (fun e he => (positive e he).le)
  letI : Nonempty (Space R) := ⟨vertex R base⟩
  let C : Piece (Space R) := ⟨{
    V := V, G := G, tree := tree, root := base, weight := w, positive := positive
    toParent := id, iso := isometry_id
  },nt⟩
  exact sharp_of_decomposition site (space_geometry R) (weightedDecomposition (Space R))
    C weight nonneg (fun x _ => ⟨site x,rfl⟩) hr scale

end GraphBurning.SharpConcentration

#print axioms GraphBurning.SharpConcentration.weightedDecomposition
#print axioms GraphBurning.SharpConcentration.sharp_weighted_tree
