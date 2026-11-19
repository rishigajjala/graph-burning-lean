import BurningBranchMetric
import BurningBranchMass

namespace GraphBurning.OptimalSplit
open SimpleGraph Finset GraphBurningProbe MetricRealization
open scoped Classical

namespace BranchModel.ThreeGroups
variable {V E : Type*} [DecidableEq E] {T : BranchModel V E} {v : V} {L b : ℝ}
variable (g : T.ThreeGroups v L b)

def part : Fin 3 → Finset E := ![g.first,g.second,g.third]

theorem part_nonempty (i : Fin 3) : (g.part i).Nonempty := by
  fin_cases i
  · exact g.first_ne
  · exact g.second_ne
  · exact g.third_ne

theorem part_disjoint {i j : Fin 3} (ne : i ≠ j) : Disjoint (g.part i) (g.part j) := by
  fin_cases i <;> fin_cases j <;>
    first | exact (ne rfl).elim | exact g.disjoint₁₂ | exact g.disjoint₁₂.symm |
      exact g.disjoint₁₃ | exact g.disjoint₁₃.symm | exact g.disjoint₂₃ | exact g.disjoint₂₃.symm

theorem part_subset (i : Fin 3) : g.part i ⊆ T.branches v := by
  rw [← g.covers]
  fin_cases i <;> simp [part] <;> grind

theorem some_part {u : E} (hu : u ∈ T.branches v) : ∃ i : Fin 3, u∈g.part i := by
  rw [←g.covers] at hu
  rcases mem_union.mp hu with h|h
  · rcases mem_union.mp h with h|h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
  · exact ⟨2,h⟩

def kept (i : Fin 3) := T.branches v \ g.part i

theorem keeps_others {i j : Fin 3} (ne : i≠j) : g.part i ⊆ g.kept j := by
  intro u hu
  exact mem_sdiff.mpr ⟨g.part_subset i hu,fun hv => disjoint_left.mp (g.part_disjoint ne) hu hv⟩

theorem kept_two (i : Fin 3) : 1 < (g.kept i).card := by
  have two : ∀ i : Fin 3, ∃ j k : Fin 3, j≠i ∧ k≠i ∧ j≠k := by decide
  obtain ⟨j,k,hj,hk,dj⟩ := two i
  obtain ⟨a,ha⟩ := g.part_nonempty j
  obtain ⟨b,hb⟩ := g.part_nonempty k
  exact one_lt_card.mpr ⟨a,g.keeps_others hj ha,b,g.keeps_others hk hb,
    fun eq => disjoint_left.mp (g.part_disjoint dj) ha (eq ▸ hb)⟩

theorem part_mass (i : Fin 3) : T.mass v (g.part i) ≤ b := by
  fin_cases i
  · exact g.sizes.1.le
  · exact g.sizes.2.1
  · exact g.sizes.2.2

theorem kept_mass (i : Fin 3) : T.mass v (g.kept i) = T.length-T.mass v (g.part i) := by
  have H := sum_sdiff (g.part_subset i) (f := T.weight v)
  rw [T.total] at H
  unfold BranchModel.mass kept
  linarith

theorem part_total : (∑ i : Fin 3,T.mass v (g.part i)) = T.length := by
  have dj : Disjoint (g.first ∪ g.second) g.third := disjoint_union_left.mpr ⟨g.disjoint₁₃,g.disjoint₂₃⟩
  have h := T.total v
  rw [←g.covers,sum_union dj,sum_union g.disjoint₁₂] at h
  simpa [Fin.sum_univ_three,part,BranchModel.mass,add_assoc] using h

theorem kept_total : (∑ i : Fin 3,T.mass v (g.kept i)) = 2*T.length := by
  simp_rw [g.kept_mass]
  rw [sum_sub_distrib,g.part_total]
  simp
  ring

end BranchModel.ThreeGroups

namespace Tree
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {v : V} {L b : ℝ}
variable (ht : G.IsTree) (w : Sym2 V → ℝ) (pos : ∀ e ∈ G.edgeSet, 0<w e) (nt : G.edgeSet.Nonempty)
variable (g : (model ht w pos nt).ThreeGroups v L b)

def childVertices (i : Fin 3) := cone G v (g.kept i)

theorem child_tree (i : Fin 3) : (G.induce (childVertices ht w pos nt g i)).IsTree :=
  cone_tree ht (Finset.sdiff_subset)

theorem child_fewer (i : Fin 3) : leafCount (G.induce (childVertices ht w pos nt g i)) < leafCount G := by
  obtain ⟨u,hu⟩ := g.part_nonempty i
  have vu := (G.mem_neighborFinset _ _).mp (g.part_subset i hu)
  exact fewer_leaves ht sdiff_subset (g.kept_two i) vu (fun h => (mem_sdiff.mp h).2 hu)

theorem child_length (i : Fin 3) : (∑ e ∈ (G.induce (childVertices ht w pos nt g i)).edgeFinset,
    restrictedWeight _ w e) = (model ht w pos nt).length - (model ht w pos nt).mass v (g.part i) := by
  exact (inducedLength_eq_sum (G:=G) (childVertices ht w pos nt g i) w).symm.trans
    ((cone_weight ht w (U:=g.kept i) sdiff_subset).trans (g.kept_mass i))

noncomputable abbrev childModel (i : Fin 3) :=
  inducedModel (child_tree ht w pos nt g i) (⟨v,anchor_mem _ _⟩ : childVertices ht w pos nt g i) w (fun e he => (pos e he).le)

noncomputable def childMap (base : V) (i : Fin 3) : Space (childModel ht w pos nt g i) →
    Space (weightedSegments ht base w (fun e he => (pos e he).le)) :=
  (induced_embedding ht base (child_tree ht w pos nt g i) ⟨v,anchor_mem _ _⟩ w (fun e he => (pos e he).le)).choose

theorem child_isometry (base : V) (i : Fin 3) : Isometry (childMap ht w pos nt g base i) :=
  (induced_embedding ht base (child_tree ht w pos nt g i) ⟨v,anchor_mem _ _⟩ w (fun e he => (pos e he).le)).choose_spec.1

theorem child_vertex (base : V) (i : Fin 3) (a : childVertices ht w pos nt g i) :
    childMap ht w pos nt g base i (vertex _ a) = vertex _ a.val :=
  (induced_embedding ht base (child_tree ht w pos nt g i) ⟨v,anchor_mem _ _⟩ w (fun e he => (pos e he).le)).choose_spec.2 a

/-- Every metric point of the parent belongs to two of the three pairwise unions. -/
theorem covered_twice (base : V) (z : Space (weightedSegments ht base w (fun e he => (pos e he).le))) :
    ∃ i : Fin 3, ∀ j, i ≠ j → z∈Set.range (childMap ht w pos nt g base j) := by
  obtain ⟨a,bt⟩ := rays_cover ht base v w (fun e he => (pos e he).le) z
  have find : ∃ i : Fin 3, ∀ j, i≠j → a ∈ childVertices ht w pos nt g j := by
    by_cases eq : a=v
    · exact ⟨0,fun _ _ => Or.inl eq⟩
    obtain ⟨u,⟨vu,lower⟩,_⟩ := first_neighbor ht v a (Ne.symm eq)
    obtain ⟨i,hit⟩ := g.some_part ((G.mem_neighborFinset _ _).mpr vu)
    exact ⟨i,fun j ne => Or.inr ⟨u,g.keeps_others ne hit,lower⟩⟩
  obtain ⟨i,all⟩ := find
  refine ⟨i,fun j ne => ?_⟩
  exact segment_in_induced ht base (child_tree ht w pos nt g j) ⟨v,anchor_mem _ _⟩ w (fun e he => (pos e he).le)
    (child_isometry ht w pos nt g base j) (child_vertex ht w pos nt g base j) ⟨a,all j ne⟩ bt

end Tree
end GraphBurning.OptimalSplit
