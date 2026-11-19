import BurningBranchMass

namespace GraphBurning.TripodPartition
open SimpleGraph Finset OptimalSplit.Tree
open scoped Classical
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

noncomputable def directions (G : SimpleGraph V) (r v : V) :=
  (G.neighborFinset v).filter (fun u => G.dist r v < G.dist r u)

noncomputable def size (G : SimpleGraph V) (v u : V) :=
  (G.edgeFinset.filter (inBranch G v u)).card

private theorem cast_size (v u : V) : (size G v u : ℝ)=branchWeight G (fun _ => 1) v u := by
  unfold size branchWeight
  rw [← Finset.sum_filter]
  simp

theorem sizes_total (ht : G.IsTree) (v : V) : (∑ u ∈ G.neighborFinset v, size G v u) = G.edgeFinset.card := by
  have h := sum_branch_weight ht (fun _ => 1) v
  simp_rw [← cast_size] at h
  simp only [sum_const,nsmul_eq_mul,mul_one] at h
  exact_mod_cast h

theorem sizes_opposite (ht : G.IsTree) {v u : V} (vu : G.Adj v u) :
    size G v u + size G u v = G.edgeFinset.card+1 := by
  have h := opposite_weight ht (fun _ => 1) vu
  simp_rw [← cast_size] at h
  simp only [sum_const,nsmul_eq_mul,mul_one] at h
  exact_mod_cast h

noncomputable def belowSize (G : SimpleGraph V) (r v : V) :=
  ∑ u ∈ directions G r v,size G v u

theorem root_directions (r : V) : directions G r r = G.neighborFinset r := by
  ext u
  simp only [directions,mem_filter,mem_neighborFinset]
  exact ⟨And.left,fun ru => ⟨ru,by simp [dist_eq_one_iff_adj.mpr ru]⟩⟩

theorem child_directions (ht : G.IsTree) {r v u : V} (vu : G.Adj v u)
    (away : G.dist r v < G.dist r u) : directions G r u=(G.neighborFinset u).erase v := by
  ext t
  simp only [directions,mem_filter,mem_neighborFinset,mem_erase]
  constructor
  · rintro ⟨ut,far⟩
    exact ⟨fun eq => by rw [eq] at far; omega,ut⟩
  · rintro ⟨ne,ut⟩
    refine ⟨ut,?_⟩
    have ur : u ≠ r := fun eq => by simp [eq] at away
    obtain ⟨p,_,uniq⟩ := first_neighbor ht u r ur
    rcases adjacent_levels ht ut r with h|h
    · omega
    · have h₁ := uniq t ⟨ut,by rw [G.dist_comm (u:=t) (v:=r),G.dist_comm (u:=u) (v:=r)]; omega⟩
      have h₂ := uniq v ⟨vu.symm,by rw [G.dist_comm (u:=v) (v:=r),G.dist_comm (u:=u) (v:=r)]; exact away⟩
      exact (ne (h₁.trans h₂.symm)).elim

theorem below_child (ht : G.IsTree) {r v u : V} (vu : G.Adj v u)
    (away : G.dist r v < G.dist r u) : belowSize G r u + 1 = size G v u := by
  unfold belowSize
  rw [child_directions ht vu away]
  have h := sum_erase_add (G.neighborFinset u) (size G u) ((G.mem_neighborFinset _ _).mpr vu.symm)
  rw [sizes_total ht u] at h
  have opp := sizes_opposite ht vu
  omega

/-- At a deepest vertex whose child branches contain at least a edges in total,
every single child branch, including its incident edge, has at most a edges. -/
theorem deepest_cut (ht : G.IsTree) (r : V) (a : ℕ) (enough : a≤G.edgeFinset.card) :
    ∃ v : V, a ≤ belowSize G r v ∧ ∀ u∈directions G r v,size G v u≤a := by
  let S := univ.filter (fun v => a ≤ belowSize G r v)
  have hr : r ∈ S := mem_filter.mpr ⟨mem_univ _,by simpa only [belowSize,root_directions,sizes_total ht] using enough⟩
  obtain ⟨v,hv,greatest⟩ := S.exists_max_image (G.dist r) ⟨r,hr⟩
  refine ⟨v,(mem_filter.mp hv).2,?_⟩
  intro u hu
  obtain ⟨hu,far⟩ := mem_filter.mp hu
  have size := below_child ht ((G.mem_neighborFinset _ _).mp hu) far
  by_contra! big
  have mem : u∈S := mem_filter.mpr ⟨mem_univ _,by omega⟩
  exact (not_lt_of_ge (greatest u mem)) far

end GraphBurning.TripodPartition
