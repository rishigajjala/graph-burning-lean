import BurningSuppressedTree
import BurningTerminalSubgraphs

open SimpleGraph GraphBurningProbe GraphBurning.MetricRealization GraphBurning.TerminalSubgraphs
open GraphBurning.StarOverlap GraphBurning.TreeFourPoint
open scoped Classical

namespace GraphBurning.SuppressedTree

variable {V : Type*} {G : SimpleGraph V} [Fintype V] [Fintype G.edgeSet]

/-- Every point of the original realization is between a pair of vertices
retained by suppression, regardless of the root used to realize the tree. -/
theorem terminals_span (ambient : G.IsTree) (base : V) (w : Sym2 V → ℝ)
    (nonneg : ∀ e ∈ G.edgeSet,0 ≤ w e) (z : Space (weightedSegments ambient base w nonneg)) :
    let T := weightedSegments ambient base w nonneg
    ∃ s t : Terminal G,dist (vertex T s.val) (vertex T t.val) =
      dist (vertex T s.val) z+dist z (vertex T t.val) := by
  intro T
  obtain ⟨a,b,h⟩ := vertices_span ambient base w nonneg z
  obtain ⟨p,sp⟩ := ambient.connected.exists_isPath a b
  obtain ⟨t,ht,q,sq,_⟩ := exists_terminal_extension ambient p sp
  obtain ⟨s,hs,l,sl,_⟩ := exists_terminal_extension ambient (p.append q).reverse sq.reverse
  have throughB : b ∈ (p.append q).support := (Walk.mem_support_append_iff ..).mpr (Or.inl p.end_mem_support)
  have throughA : a ∈ ((p.append q).reverse.append l).support :=
    (Walk.mem_support_append_iff ..).mpr (Or.inr l.start_mem_support)
  have first := weighted_split ambient w (p.append q) sq throughB
  have last := weighted_split ambient w _ sl throughA
  change weightedPathDist G w a t=weightedPathDist G w a b+weightedPathDist G w b t at first
  change weightedPathDist G w t s=weightedPathDist G w t a+weightedPathDist G w a s at last
  let v := vertex T
  have distW (x y : V) : dist (v x) (v y) = weightedPathDist G w x y := weighted_vertex_dist ambient base w nonneg x y
  simp only [← distW] at first last
  change dist (v a) (v b)=dist (v a) z+dist z (v b) at h
  refine ⟨⟨t,ht⟩,⟨s,hs⟩,le_antisymm (dist_triangle _ _ _) ?_⟩
  change dist (v t) z+dist z (v s) ≤ dist (v t) (v s)
  rw [_root_.dist_comm (v t) (v a)] at last
  have left := dist_triangle (v t) (v b) z
  rw [_root_.dist_comm (v t) (v b),_root_.dist_comm (v b) z] at left
  have right := dist_triangle z (v a) (v s)
  rw [_root_.dist_comm z (v a)] at right
  linarith

/-- A landmark-preserving isometry between real trees is onto when the
target is spanned by those landmarks and the source contains their segments. -/
theorem surjective_of_spans {I X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (T : TreeGeometry X) (U : TreeGeometry Y) (a : I → X) (b : I → Y) (f : X → Y)
    (iso : Isometry f) (maps : ∀ i,f (a i)=b i)
    (span : ∀ y,∃ i j,dist (b i) (b j)=dist (b i) y+dist y (b j)) :
    Function.Surjective f := by
  intro y
  obtain ⟨i,j,between⟩ := span y
  have ab : dist (a i) (a j)=dist (b i) (b j) := by rw [← maps,← maps,iso.dist_eq]
  obtain ⟨x,left,right⟩ := T.split (a i) (a j) (dist (b i) y) dist_nonneg (by linarith [dist_nonneg (x := y) (y := b j)])
  have ix : dist (b i) (f x)=dist (b i) y := by rw [← maps,iso.dist_eq,left,maps]
  have jx : dist (b j) (f x)=dist (b j) y := by
    rw [_root_.dist_comm (b j) _,← maps,iso.dist_eq,right,ab,between,maps,_root_.dist_comm (b j) y]; ring
  refine ⟨x,Eq.symm (dist_eq_zero.mp ?_)⟩
  rw [segment_distance U (b i) (b j) y (f x) between,ix,jx,sub_self,sub_self,max_self]

/-- Root choices may differ on the two sides. The isometry identifies
all retained vertices and all points on the segments between them. -/
theorem realization [Fintype (graph G).edgeSet] (ambient : G.IsTree) (base : V) (root : Terminal G)
    (w : Sym2 V → ℝ) (nonneg : ∀ e ∈ G.edgeSet,0 ≤ w e) :
    let S := weightedSegments (tree ambient) root (weight ambient w) (weight_nonneg ambient w nonneg)
    let T := weightedSegments ambient base w nonneg
    ∃ F : Space S ≃ᵢ Space T,∀ i : Terminal G,F (vertex S i)=vertex T i.val := by
  intro S T
  let a := vertex S
  let b (i : Terminal G) := vertex T i.val
  have preserve (x y : Terminal G) : dist (b x) (b y)=dist (a x) (a y) := by
    dsimp only [a,b,S,T]
    rw [weighted_vertex_dist,weighted_vertex_dist,distance ambient]
  have coverS : ∀ z,∃ i j,dist (a i) (a j)=dist (a i) z+dist z (a j) :=
    vertices_span (tree ambient) root (weight ambient w) (weight_nonneg ambient w nonneg)
  have coverT : ∀ z,∃ i j,dist (b i) (b j)=dist (b i) z+dist z (b j) :=
    terminals_span ambient base w nonneg
  obtain ⟨f,iso,maps⟩ := extend_landmarks (space_geometry S) (space_geometry T) a b preserve coverS
  have onto := surjective_of_spans (space_geometry S) (space_geometry T) a b f iso maps coverT
  exact ⟨⟨Equiv.ofBijective f ⟨iso.injective,onto⟩,iso⟩,maps⟩

#print axioms terminals_span
#print axioms realization
end GraphBurning.SuppressedTree
