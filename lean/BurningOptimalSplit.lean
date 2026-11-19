import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

namespace GraphBurning.OptimalSplit
open Finset Set

/-- The branches incident at each vertex of a weighted tree. The weight of a branch includes
its incident edge. At the opposite endpoint, the same edge is included from both directions. -/
structure BranchModel (V E : Type*) where
  branches : V → Finset E
  weight : V → E → ℝ
  edge : V → E → ℝ
  length : ℝ
  length_pos : 0 < length
  weight_pos : ∀ v e, e ∈ branches v → 0 < weight v e
  edge_pos : ∀ v e, e ∈ branches v → 0 < edge v e
  total : ∀ v, ∑ e ∈ branches v, weight v e = length
  opposite : ∀ v e, e ∈ branches v → ∃ u f, f ∈ branches u ∧
    weight v e - edge v e = length - weight u f

namespace BranchModel
variable {V E : Type*} (T : BranchModel V E)

noncomputable def mass (v : V) (s : Finset E) : ℝ := ∑ e ∈ s, T.weight v e

noncomputable def vertexCuts (v : V) : Set ℝ := T.mass v '' (↑(T.branches v).powerset : Set (Finset E))

noncomputable def candidates : Set ℝ := (⋃ v, T.vertexCuts v) ∪
  ⋃ b : Σ v : V, ↥(T.branches v), Icc (T.weight b.1 b.2 - T.edge b.1 b.2) (T.weight b.1 b.2)

noncomputable def score (x : ℝ) := max x (T.length-x)

def Optimal (x : ℝ) : Prop := x ∈ T.candidates ∧ ∀ y ∈ T.candidates, T.score x ≤ T.score y

theorem vertex_mem {v : V} {s : Finset E} (hs : s ⊆ T.branches v) : T.mass v s ∈ T.candidates := by
  exact Or.inl (Set.mem_iUnion.mpr ⟨v,⟨s,mem_powerset.mpr hs,rfl⟩⟩)

theorem along_mem {v : V} {e : E} (he : e ∈ T.branches v) {x : ℝ}
    (lo : T.weight v e-T.edge v e ≤ x) (hi : x ≤ T.weight v e) : x ∈ T.candidates :=
  Or.inr (Set.mem_iUnion.mpr ⟨⟨v,⟨e,he⟩⟩,lo,hi⟩)

theorem attained [Finite V] [Nonempty V] : ∃ x, T.Optimal x := by
  classical
  have compact : IsCompact T.candidates := (isCompact_iUnion (fun v : V =>
    (T.branches v).powerset.finite_toSet.image (T.mass v) |>.isCompact)).union
      (isCompact_iUnion (fun _ => isCompact_Icc))
  obtain ⟨v⟩ := ‹Nonempty V›
  have hn : T.candidates.Nonempty := ⟨_,T.vertex_mem (v := v) (s := ∅) (empty_subset _)⟩
  have cont : Continuous T.score := continuous_id.max (continuous_const.sub continuous_id)
  obtain ⟨x,hx,h⟩ := compact.exists_isMinOn hn cont.continuousOn
  exact ⟨x,hx,fun y hy => h hy⟩

theorem score_compl (x : ℝ) : T.score (T.length-x)=T.score x := by
  unfold score
  rw [sub_sub_cancel,max_comm]

/-- An interior minimizer of an edge interval has equal side lengths. -/
theorem optimal_interval {x a b : ℝ} (hx : T.Optimal x) (ha : a ≤ x) (hb : x ≤ b)
    (allowed : ∀ y ∈ Icc a b, y ∈ T.candidates) :
    x = T.length / 2 ∨ x=a ∨ x=b := by
  by_contra! hn
  obtain ⟨une,big,small⟩ := hn
  rcases lt_or_gt_of_ne une with lt | gt
  · let y := min b (T.length/2)
    have hy : x < y := lt_min (lt_of_le_of_ne hb small) lt
    have h := hx.2 _ (allowed y ⟨ha.trans hy.le,min_le_left _ _⟩)
    have middle : y ≤ T.length/2 := min_le_right _ _
    simp only [score,max_eq_right (by linarith : x ≤ T.length-x),
      max_eq_right (by linarith : y ≤ T.length-y)] at h
    linarith
  · let y := max a (T.length/2)
    have hy : y < x := max_lt (lt_of_le_of_ne ha big.symm) gt
    have h := hx.2 _ (allowed y ⟨le_max_left _ _,hy.le.trans hb⟩)
    have middle : T.length/2 ≤ y := le_max_right _ _
    simp only [score,max_eq_left (by linarith : T.length-x ≤ x),
      max_eq_left (by linarith : T.length-y ≤ y)] at h
    linarith

private theorem singleton_mem {v : V} {e : E} (he : e ∈ T.branches v) :
    T.weight v e ∈ T.candidates := by
  classical
  simpa [mass] using T.vertex_mem (singleton_subset_iff.mpr he)

private theorem mass_compl [DecidableEq E] {v : V} {s : Finset E} (hs : s ⊆ T.branches v) :
    T.mass v (T.branches v \ s) = T.length - T.mass v s := by
  classical
  have he := sum_sdiff hs (f := T.weight v)
  rw [T.total] at he
  unfold mass
  linarith

/-- If an optimal split is unbalanced, its larger side is a union of whole branches
at a vertex. The closed edge intervals include splits through edge interiors. -/
theorem optimal_vertex [DecidableEq E] {x : ℝ} (hx : T.Optimal x) (hne : x ≠ T.length/2) :
    ∃ v s, s ⊆ T.branches v ∧ T.mass v s = T.score x := by
  have lift {v : V} {s : Finset E} (hs : s ⊆ T.branches v) (eqn : T.score (T.mass v s) = T.score x) :
      ∃ v s, s ⊆ T.branches v ∧ T.mass v s = T.score x := by
    rcases le_total (T.length-T.mass v s) (T.mass v s) with hi | lo
    · exact ⟨v,s,hs,(max_eq_left hi).symm.trans eqn⟩
    · exact ⟨v,T.branches v \ s,sdiff_subset,(T.mass_compl hs).trans ((max_eq_right lo).symm.trans eqn)⟩
  rcases hx.1 with hva | hed
  · obtain ⟨v,s,hs,rfl⟩ := Set.mem_iUnion.mp hva
    exact lift (mem_powerset.mp hs) rfl
  · obtain ⟨⟨v,e,he⟩,lo,hi⟩ := Set.mem_iUnion.mp hed
    rcases T.optimal_interval hx lo hi (fun _ h => T.along_mem he h.1 h.2) with bal | l | r
    · exact (hne bal).elim
    · obtain ⟨u,f,hf,eqn⟩ := T.opposite v e he
      apply lift (singleton_subset_iff.mpr hf)
      rw [l,eqn,T.score_compl]
      simp [mass]
    · apply lift (singleton_subset_iff.mpr he)
      simp [mass,r]

theorem half_le_score (x : ℝ) : T.length/2 ≤ T.score x := by
  have a := le_max_left x (T.length-x)
  have b := le_max_right x (T.length-x)
  unfold score
  linarith

/-- Optimality excludes any feasible branch sum strictly between the two side lengths. -/
theorem gap {x y : ℝ} (hx : T.Optimal x) (hy : y ∈ T.candidates) :
    y ≤ T.length-T.score x ∨ T.score x ≤ y := by
  have hs := hx.2 y hy
  unfold score at hs
  rcases le_max_iff.mp hs with h | h
  · exact Or.inr h
  · left
    change y ≤ T.length-max x (T.length-x)
    linarith

private theorem singleton_not_heavy {x : ℝ} (hx : T.Optimal x) (unbalanced : T.length-T.score x < T.score x)
    {v : V} {e : E} (he : e ∈ T.branches v) : T.weight v e ≠ T.score x := by
  intro eqn
  let gap := T.score x-(T.length-T.score x)
  let t := min (T.edge v e) (gap/2)
  have h₁ : 0 < t := lt_min (T.edge_pos v e he) (by dsimp [gap]; linarith)
  have h₂ : t ≤ T.edge v e := min_le_left _ _
  have h₃ : t ≤ gap / 2 := min_le_right _ _
  have allowed : T.score x-t ∈ T.candidates := T.along_mem he (by linarith) (by linarith)
  rcases T.gap hx allowed with low | high
  · dsimp [gap] at h₃
    linarith
  · linarith

/-- Three nonempty groups of branches at one vertex; the two larger-side groups are
a single branch and the branches remaining on the larger side. -/
structure ThreeGroups (v : V) (larger smaller : ℝ) [DecidableEq E] where
  first : Finset E
  second : Finset E
  third : Finset E
  first_ne : first.Nonempty
  second_ne : second.Nonempty
  third_ne : third.Nonempty
  disjoint₁₂ : Disjoint first second
  disjoint₁₃ : Disjoint first third
  disjoint₂₃ : Disjoint second third
  covers : first ∪ second ∪ third = T.branches v
  sizes : T.mass v first = smaller ∧ T.mass v second ≤ smaller ∧ T.mass v third ≤ smaller
  union_sizes : larger ≤ T.mass v first + T.mass v second ∧
    larger ≤ T.mass v first + T.mass v third ∧ larger = T.mass v second + T.mass v third

/-- Branch-weight form of Wu–Lu Proposition 3.10. -/
theorem three_groups [DecidableEq E] {x : ℝ} (hx : T.Optimal x) (hne : x ≠ T.length/2) :
    ∃ v, Nonempty (T.ThreeGroups v (T.score x) (T.length-T.score x)) := by
  let L := T.score x
  let b := T.length-L
  have unbalanced : b < L := by
    dsimp [b,L,score]
    rcases lt_or_gt_of_ne hne with lt | gt
    · rw [max_eq_right (by linarith : x ≤ T.length-x)]; linarith
    · rw [max_eq_left (by linarith : T.length-x ≤ x)]; linarith
  have pos : 0 < L := by have := T.length_pos; have := T.half_le_score x; dsimp [L]; linarith
  obtain ⟨v,s,hs,big⟩ := T.optimal_vertex hx hne
  change T.mass v s=L at big
  have neS : s.Nonempty := by
    by_contra! e
    simp [e,mass] at big
    linarith
  obtain ⟨e,he⟩ := neS
  let d := s.erase e
  let c := T.branches v \ s
  have rest : T.mass v d + T.weight v e = L := (sum_erase_add _ _ he).trans big
  have single : T.weight v e < L := lt_of_le_of_ne (by
    have nn : 0 ≤ T.mass v d := sum_nonneg (fun f hf => (T.weight_pos v f (hs (mem_of_mem_erase hf))).le)
    linarith) (T.singleton_not_heavy hx unbalanced (hs he))
  have dpos : 0 < T.mass v d := by linarith
  have dsmall : T.mass v d < L := by have := T.weight_pos v e (hs he); linarith
  have dsub : d ⊆ T.branches v := (erase_subset _ _).trans hs
  have hd := (T.gap hx (T.vertex_mem dsub)).resolve_right (not_le.mpr dsmall)
  have he' := (T.gap hx (T.singleton_mem (hs he))).resolve_right (not_le.mpr single)
  change T.mass v d ≤ b at hd
  change T.weight v e ≤ b at he'
  have comp : T.mass v c = b := (T.mass_compl hs).trans (by rw [big])
  have cp : 0 < T.mass v c := by have := T.weight_pos v e (hs he); linarith
  have nonempty_of_mass {a : Finset E} (ha : 0 < T.mass v a) : a.Nonempty := by
    by_contra! hh
    simp [hh,mass] at ha
  refine ⟨v,⟨c,{e},d,nonempty_of_mass cp,singleton_nonempty _,nonempty_of_mass dpos,?_,?_,?_,?_,?_,?_⟩⟩
  · exact disjoint_singleton_right.mpr (fun h => (mem_sdiff.mp h).2 he)
  · exact disjoint_left.mpr (fun _ h f => (mem_sdiff.mp h).2 (mem_of_mem_erase f))
  · exact disjoint_singleton_left.mpr (notMem_erase _ _)
  · ext a
    simp only [c,d,Finset.mem_union,Finset.mem_sdiff,Finset.mem_singleton,Finset.mem_erase]
    by_cases h : a=e <;> by_cases m : a ∈ s <;> grind
  · simpa [mass] using And.intro comp (And.intro he' hd)
  · have eqn : T.mass v {e}=T.weight v e := by simp [mass]
    rw [eqn,comp]
    exact ⟨by linarith,by linarith,by linarith⟩

/-- The optimal larger side is between half and two-thirds of total length. -/
theorem optimal_bounds [DecidableEq E] {x : ℝ} (hx : T.Optimal x) :
    T.length/2 ≤ T.score x ∧ T.score x ≤ 2*T.length/3 := by
  refine ⟨T.half_le_score x,?_⟩
  by_cases bal : x=T.length/2
  · rw [bal]
    unfold score
    have := T.length_pos
    rw [max_eq_left (by linarith : T.length-T.length/2 ≤ T.length/2)]
    linarith
  · obtain ⟨_,⟨g⟩⟩ := T.three_groups hx bal
    linarith [g.union_sizes.2.2,g.sizes.2.1,g.sizes.2.2]

end BranchModel
end GraphBurning.OptimalSplit
