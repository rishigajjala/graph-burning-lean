import BurningDiameterFamily
import BurningBranchMetric

open SimpleGraph Set
open GraphBurning.MetricRealization
open GraphBurning.TerminalSubgraphs
open GraphBurning.OptimalSplit.Tree
open GraphBurning.TreeFourPoint
open GraphBurning.StarOverlap
open scoped Classical

namespace GraphBurning.DiameterFamily

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

private theorem projection_lengths (tree : G.IsTree) (base : V) (w : Sym2 V → ℝ)
    (nn : ∀ e ∈ G.edgeSet, 0 ≤ w e) {a b x : V} {p : G.Walk a b}
    (hp : p.IsPath) (q : PathProjection p x) :
    let J := vertex (weightedSegments tree base w nn)
    position (J a) (J b) (J x) = weightedPathDist G w a q.point ∧
      height (J a) (J b) (J x) = ∑ e ∈ q.arm.edges.toFinset, w e := by
  classical
  let J := vertex (weightedSegments tree base w nn)
  let l := (p.takeUntil q.point q.onPath).append q.arm.reverse
  let r := (p.dropUntil q.point q.onPath).reverse.append q.arm.reverse
  have lp : q.point ∈ l.support := (Walk.mem_support_append_iff ..).2
    (Or.inr (Walk.start_mem_support _))
  have rp : q.point ∈ r.support := (Walk.mem_support_append_iff ..).2
    (Or.inr (Walk.start_mem_support _))
  have a_dist := weighted_split tree w l (q.left_join hp) lp
  have b_dist := weighted_split tree w r (q.right_join hp) rp
  have a_b := weighted_split tree w p hp q.onPath
  have symm : weightedPathDist G w b q.point = weightedPathDist G w q.point b := by
    rw [← weighted_vertex_dist tree base w nn b q.point,
      ← weighted_vertex_dist tree base w nn q.point b, _root_.dist_comm]
  rw [symm] at b_dist
  have arm : weightedPathDist G w q.point x = ∑ e ∈ q.arm.edges.toFinset, w e := by
    rw [weightedPathDist_eq_sum tree w q.arm.reverse q.isPath.reverse]
    simp [Walk.edges_reverse]
  change position (J a) (J b) (J x) = _ ∧ height (J a) (J b) (J x) = _
  unfold position height J
  rw [weighted_vertex_dist, weighted_vertex_dist, weighted_vertex_dist]
  constructor <;> linarith only [a_dist,b_dist,a_b,arm]

private theorem one_arm_budget (tree : G.IsTree) (base : V) (w : Sym2 V → ℝ)
    (nn : ∀ e ∈ G.edgeSet, 0 ≤ w e) {a b x : V} {p : G.Walk a b} (hp : p.IsPath) :
    let J := vertex (weightedSegments tree base w nn)
    dist (J a) (J b) + height (J a) (J b) (J x) ≤ ∑ e ∈ G.edgeFinset, w e := by
  classical
  let q := pathProjection tree p x
  have disj := List.disjoint_toFinset_iff_disjoint.mpr q.spine_edges_disjoint
  dsimp only
  rw [(projection_lengths tree base w nn hp q).2, weighted_vertex_dist,
    weightedPathDist_eq_sum tree w p hp, ← Finset.sum_union disj]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro e he
    rcases Finset.mem_union.mp he with left | right
    · exact mem_edgeFinset.mpr (p.edges_subset_edgeSet (List.mem_toFinset.mp left))
    · exact mem_edgeFinset.mpr (q.arm.edges_subset_edgeSet (List.mem_toFinset.mp right))
  · exact fun e he _ => nn e (mem_edgeFinset.mp he)

private theorem two_arm_budget (tree : G.IsTree) (base : V) (w : Sym2 V → ℝ)
    (nn : ∀ e ∈ G.edgeSet, 0 ≤ w e) {a b x y : V} {p : G.Walk a b} (hp : p.IsPath) :
    let J := vertex (weightedSegments tree base w nn)
    position (J a) (J b) (J x) ≠ position (J a) (J b) (J y) →
    dist (J a) (J b) + height (J a) (J b) (J x) + height (J a) (J b) (J y) ≤
      ∑ e ∈ G.edgeFinset, w e := by
  classical
  let q := pathProjection tree p x
  let s := pathProjection tree p y
  dsimp only
  intro distinct
  have qcoord := projection_lengths tree base w nn hp q
  have scoord := projection_lengths tree base w nn hp s
  dsimp only at qcoord scoord
  have apart : q.point ≠ s.point := by
    intro eq
    apply distinct
    rw [qcoord.1,scoord.1,eq]
  have dq := List.disjoint_toFinset_iff_disjoint.mpr q.spine_edges_disjoint
  have ds := List.disjoint_toFinset_iff_disjoint.mpr s.spine_edges_disjoint
  have dqs := List.disjoint_toFinset_iff_disjoint.mpr (q.distinct_arms_edges_disjoint tree hp s apart)
  have d := Finset.disjoint_union_left.mpr ⟨ds,dqs⟩
  rw [qcoord.2,scoord.2,weighted_vertex_dist,weightedPathDist_eq_sum tree w p hp,
    ← Finset.sum_union dq, ← Finset.sum_union d]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro e he
    rcases Finset.mem_union.mp he with prev | last
    · rcases Finset.mem_union.mp prev with spine | arm
      · exact mem_edgeFinset.mpr (p.edges_subset_edgeSet (List.mem_toFinset.mp spine))
      · exact mem_edgeFinset.mpr (q.arm.edges_subset_edgeSet (List.mem_toFinset.mp arm))
    · exact mem_edgeFinset.mpr (s.arm.edges_subset_edgeSet (List.mem_toFinset.mp last))
  · exact fun e he _ => nn e (mem_edgeFinset.mp he)

private theorem on_ray {Z : Type*} [PseudoMetricSpace Z] (tree : TreeGeometry Z)
    (u v x y : Z) (between : dist u y = dist u x+dist x y) :
    height u v x ≤ height u v y ∧ (0 < height u v x → position u v x = position u v y) := by
  have eq := segment_distance tree u y x v between
  rw [_root_.dist_comm x v, _root_.dist_comm y v, _root_.dist_comm y x] at eq
  rcases max_cases (dist u v-dist u x) (dist v y-dist x y) with h | h
  · rw [h.1] at eq
    have z : height u v x = 0 := by unfold height; linarith
    rw [z]
    exact ⟨height_nonneg u v y, fun impossible => (lt_irrefl _ impossible).elim⟩
  · rw [h.1] at eq
    refine ⟨?_, fun _ => ?_⟩
    · unfold height
      linarith [dist_nonneg (x := x) (y := y)]
    · unfold position
      linarith


private theorem oriented_diameter_witness (tree : G.IsTree) (base : V) (w : Sym2 V → ℝ)
    (nn : ∀ e ∈ G.edgeSet, 0 ≤ w e) :
    let J := vertex (weightedSegments tree base w nn)
    let L := ∑ e ∈ G.edgeFinset, w e
    ∃ a b z : V, dist (J a) (J z) ≤ dist (J b) (J z) ∧
      (∀ x, dist (J a) x ≤ dist (J a) (J b) ∧ dist (J b) x ≤ dist (J a) (J b)) ∧
      dist (J a) (J b) + height (J a) (J b) (J z) ≤ L ∧
      (∀ x, height (J a) (J b) x ≤ height (J a) (J b) (J z)) ∧
      (∀ x, position (J a) (J b) x ≠ position (J a) (J b) (J z) →
        dist (J a) (J b) + height (J a) (J b) (J z) + height (J a) (J b) x ≤ L) := by
  classical
  let H := weightedSegments tree base w nn
  let J := vertex H
  letI : Nonempty V := ⟨base⟩
  obtain ⟨ab,_,maxAB⟩ := Finset.exists_max_image (Finset.univ : Finset (V×V))
    (fun p => dist (J p.1) (J p.2)) Finset.univ_nonempty
  obtain ⟨z,_,maxZ⟩ := Finset.exists_max_image (Finset.univ : Finset V)
    (fun x => height (J ab.1) (J ab.2) (J x)) Finset.univ_nonempty
  have diameter (a b : V) : dist (J a) (J b) ≤ dist (J ab.1) (J ab.2) :=
    maxAB (a,b) (Finset.mem_univ _)
  have gheight (a b : V) : height (J a) (J b) = height (J b) (J a) := by
    funext x
    unfold height
    rw [_root_.dist_comm (J b) (J a)]
    ring
  have good (a b : V)
      (da : ∀ c d : V, dist (J c) (J d) ≤ dist (J a) (J b))
      (ha : ∀ c : V, height (J a) (J b) (J c) ≤ height (J a) (J b) (J z))
      (h : dist (J a) (J z) ≤ dist (J b) (J z)) :
      (dist (J a) (J z) ≤ dist (J b) (J z)) ∧
      (∀ x, dist (J a) x ≤ dist (J a) (J b) ∧ dist (J b) x ≤ dist (J a) (J b)) ∧
      dist (J a) (J b) + height (J a) (J b) (J z) ≤ ∑ e ∈ G.edgeFinset, w e ∧
      (∀ x, height (J a) (J b) x ≤ height (J a) (J b) (J z)) ∧
      (∀ x, position (J a) (J b) x ≠ position (J a) (J b) (J z) →
        dist (J a) (J b) + height (J a) (J b) (J z) + height (J a) (J b) x ≤
          ∑ e ∈ G.edgeFinset, w e) := by
    obtain ⟨p,hp⟩ := tree.connected.exists_isPath a b
    have len := one_arm_budget tree base w nn (x := z) hp
    refine ⟨h,?_,len,?_,?_⟩
    · intro x
      obtain ⟨c,bc⟩ := rays_cover tree base a w nn x
      obtain ⟨d,bd⟩ := rays_cover tree base b w nn x
      have le₁ := da a c
      have le₂ := da b d
      exact ⟨by linarith [dist_nonneg (x := x) (y := J c)],
        by linarith [dist_nonneg (x := x) (y := J d)]⟩
    · intro x
      obtain ⟨c,bc⟩ := rays_cover tree base a w nn x
      exact (on_ray (space_geometry H) (J a) (J b) x (J c) bc).1.trans (ha c)
    · intro x distinct
      by_cases zero : height (J a) (J b) x = 0
      · rw [zero, add_zero]
        exact len
      obtain ⟨c,bc⟩ := rays_cover tree base a w nn x
      have hray := on_ray (space_geometry H) (J a) (J b) x (J c) bc
      have trans := hray.2 (lt_of_le_of_ne (height_nonneg ..) (Ne.symm zero))
      have apart : position (J a) (J b) (J z) ≠ position (J a) (J b) (J c) := by
        rw [← trans]
        exact distinct.symm
      have budget := two_arm_budget tree base w nn hp apart
      exact (add_le_add le_rfl hray.1).trans budget
  dsimp only
  rcases le_total (dist (J ab.1) (J z)) (dist (J ab.2) (J z)) with left | right
  · exact ⟨ab.1,ab.2,z,good ab.1 ab.2 diameter (fun c => maxZ c (Finset.mem_univ c)) left⟩
  · refine ⟨ab.2,ab.1,z,good ab.2 ab.1 ?_ ?_ right⟩
    · intro a b
      rw [_root_.dist_comm (J ab.2) (J ab.1)]
      exact diameter a b
    · intro c
      rw [gheight ab.2 ab.1]
      exact maxZ c (Finset.mem_univ c)

/-- The one- and two-ball families on a finite weighted tree follow from
a split covering the space with two sets of diameter at most the larger
length. The argument uses the diameter and one longest attaching path. -/
theorem weighted_diameter_family (tree : G.IsTree) (base : V) (w : Sym2 V → ℝ)
    (nn : ∀ e ∈ G.edgeSet, 0 ≤ w e) {cut : ℝ}
    (len : 0 < ∑ e ∈ G.edgeFinset, w e)
    (half : (∑ e ∈ G.edgeFinset, w e)/2 ≤ cut)
    (split : let H := weightedSegments tree base w nn
      ∃ A B : Set (Space H), A ∪ B = univ ∧
        (∀ x ∈ A, ∀ y ∈ A, dist x y ≤ cut) ∧ (∀ x ∈ B, ∀ y ∈ B, dist x y ≤ cut)) :
    let H := weightedSegments tree base w nn
    let L := ∑ e ∈ G.edgeFinset, w e
    ∃ a, 0 ≤ a ∧ a ≤ L/12 ∧ L/4+a ≤ cut/2 ∧
      (∀ r ≥ L/2-2*a, ∃ c : Space H, ∀ x, dist c x ≤ r) ∧
      (∀ t, 0 ≤ t → t ≤ L/4-3*a → ∃ c d : Space H, ∀ x,
        dist c x ≤ L/4-3*a-t ∨ dist d x ≤ L/4+a+t) := by
  let H := weightedSegments tree base w nn
  let J := vertex H
  obtain ⟨u,v,z,orient,ends,spanning,highest,disjoint⟩ := oriented_diameter_witness tree base w nn
  obtain ⟨A,B,cover,dA,dB⟩ := split
  have all (x : Space H) : x ∈ A ∪ B := cover.symm ▸ mem_univ x
  have uw := (ends (J z)).1
  have short := triple_lower_bound (J u) (J v) (J z) A B
    (all _) (all _) (all _) dA dB uw le_rfl orient
  simpa using local_family_of_diameter (space_geometry H) univ (J u) (J v) (J z)
    len half (mem_univ _) (fun x _ => ends x) orient spanning (fun x _ => highest x)
    (fun x _ ne => disjoint x ne) short

end GraphBurning.DiameterFamily

#print axioms GraphBurning.DiameterFamily.weighted_diameter_family
