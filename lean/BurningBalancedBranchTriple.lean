import BurningOptimalChildren
import BurningThreeLeafCopies

open Set SimpleGraph Finset GraphBurningProbe GraphBurning.MetricRealization
open scoped Classical

namespace GraphBurning.OptimalSplit.BranchModel

variable {V E : Type*} [DecidableEq E] {T : BranchModel V E} {v : V}

/-- Splitting one side of an existing balanced partition into two
nonempty groups makes three groups with all pairwise unions at least
half the total weight. -/
private theorem split_half_side {S : Finset E} (sub : S ⊆ T.branches v)
    (half : T.mass v S=T.length/2) (big : 1<S.card) :
    Nonempty (T.ThreeGroups v (T.length/2) (T.length/2)) := by
  classical
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp big
  let U := T.branches v \ S
  let R := S.erase a
  have sm : T.mass v U + T.mass v S=T.length :=
    (Finset.sum_sdiff sub (f := T.weight v)).trans (T.total v)
  have um : T.mass v U=T.length/2 := by linarith only [sm,half]
  have une : U.Nonempty := by
    by_contra! he
    have z : T.mass v U=0 := by simp [he,mass]
    linarith [T.length_pos]
  have rn : R.Nonempty := ⟨b,mem_erase.mpr ⟨ab.symm,hb⟩⟩
  have ds : Disjoint U S := sdiff_disjoint
  have s₁ : ({a}:Finset E) ⊆ S := singleton_subset_iff.mpr ha
  have s₂ : R ⊆ S := erase_subset a S
  have un : U ∪ {a} ∪ R=T.branches v := by
    have de : {a} ∪ R=S := by simp [R,ha]
    rw [Finset.union_assoc,de]
    exact Finset.sdiff_union_of_subset sub
  have m : T.mass v {a}+T.mass v R=T.length/2 := by
    have h := S.sum_erase_add (T.weight v) ha
    simpa [mass,R,add_comm,←half] using h
  have mr : 0 ≤ T.mass v R :=
    sum_nonneg fun e he => (T.weight_pos v e (sub (s₂ he))).le
  have ma : 0 ≤ T.mass v {a} := by simpa [mass] using (T.weight_pos v a (sub ha)).le
  exact ⟨⟨U,{a},R,une,singleton_nonempty _,rn,ds.mono_right s₁,ds.mono_right s₂,
    disjoint_singleton_left.mpr (by simp [R]),un,
    ⟨um,by linarith only [m,mr],by linarith only [m,ma]⟩,
    ⟨by linarith only [um,ma],by linarith only [um,mr],m.symm⟩⟩⟩

/-- At every balanced cut with at least three incident directions, one
half has two directions and can be split. -/
theorem balanced_three_groups {U : Finset E} (sub : U ⊆ T.branches v)
    (half : T.mass v U=T.length/2) (degree : 3≤(T.branches v).card) :
    Nonempty (T.ThreeGroups v (T.length/2) (T.length/2)) := by
  classical
  by_cases big : 1<U.card
  · exact split_half_side sub half big
  have card := Finset.card_sdiff_of_subset sub
  have m := Finset.sum_sdiff sub (f := T.weight v)
  change T.mass v (T.branches v \ U)+T.mass v U=_ at m
  rw [T.total] at m
  exact split_half_side (S := T.branches v \ U) sdiff_subset (by linarith only [m,half]) (by omega)

end GraphBurning.OptimalSplit.BranchModel

namespace GraphBurning.OptimalSplit.Tree

variable {V : Type*} [Fintype V] {G : SimpleGraph V}
variable (ht : G.IsTree) (w : Sym2 V → ℝ) (pos : ∀ e ∈ G.edgeSet,0<w e) (nt : G.edgeSet.Nonempty)

/-- For an actual balanced cut through a vertex of degree at least three,
all three new children have length at least half the parent's, fewer
leaves, and double coverage. At least one has three or more leaves. -/
theorem balanced_branch_children {v : V} (U : Finset V) (sub : U ⊆ G.neighborFinset v)
    (half : (model ht w pos nt).mass v U=(model ht w pos nt).length/2)
    (degree : 3≤G.degree v) (many : 4≤leafCount G) (base : V) :
    ∃ C : Fin 3 → WeightedChild (ambientSpace ht w pos base),
      (∀ i, (model ht w pos nt).length/2 ≤ (C i).length ∧ (C i).leaves < leafCount G) ∧
      (∑ i, (C i).length) = 2*(model ht w pos nt).length ∧
      (∀ z, ∃ i : Fin 3, ∀ j, i≠j → z∈(C j).carrier) ∧ (∃ i, 3≤(C i).leaves) := by
  let T := model ht w pos nt
  obtain ⟨g⟩ := BranchModel.balanced_three_groups (T:=T) sub half degree
  let C (i : Fin 3) : WeightedChild (ambientSpace ht w pos base) :=
    { V := childVertices ht w pos nt g i
      G := G.induce _
      tree := child_tree ht w pos nt g i
      root := ⟨v,anchor_mem _ _⟩
      weight := restrictedWeight _ w
      positive := EdgeSplit.restricted_positive pos _
      toParent := childMap ht w pos nt g base i
      iso := child_isometry ht w pos nt g base i }
  have hlen (i : Fin 3) : (C i).length=T.mass v (g.kept i) :=
    (child_length ht w pos nt g i).trans (g.kept_mass i).symm
  refine ⟨C,?_,?_,covered_twice ht w pos nt g base,some_child_three_leaves ht w pos nt g many⟩
  · intro i
    refine ⟨?_,child_fewer ht w pos nt g i⟩
    rw [hlen,g.kept_mass]
    linarith only [g.part_mass i]
  · simp_rw [hlen]
    exact g.kept_total

end GraphBurning.OptimalSplit.Tree
#print axioms GraphBurning.OptimalSplit.Tree.balanced_branch_children
