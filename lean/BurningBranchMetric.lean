import BurningBranchSubtrees
import BurningTerminalSubgraphs

namespace GraphBurning.OptimalSplit.Tree
open SimpleGraph Finset GraphBurningProbe GraphBurning.TreeFourPoint
open MetricRealization TerminalSubgraphs
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

def restrictedWeight (S : Set V) (w : Sym2 V → ℝ) : Sym2 S → ℝ :=
  w ∘ Sym2.map Subtype.val

omit [Fintype V] in
theorem restricted_nonneg {S : Set V} {w : Sym2 V → ℝ} (nn : ∀ e ∈ G.edgeSet, 0≤w e) :
    ∀ e ∈ (G.induce S).edgeSet, 0 ≤ restrictedWeight S w e := by
  intro e he
  induction e using Sym2.inductionOn with
  | _ a b => exact nn s(a.val,b.val) he

theorem restricted_dist (tree : G.IsTree) {S : Set V} (subtree : (G.induce S).IsTree)
    (w : Sym2 V → ℝ) (x y : S) :
    weightedPathDist (G.induce S) (restrictedWeight S w) x y = weightedPathDist G w x.val y.val := by
  let f : G.induce S →g G := ⟨Subtype.val,fun h => h⟩
  have inj : Function.Injective f := Subtype.val_injective
  obtain ⟨p,hp⟩ := subtree.connected.exists_isPath x y
  change _ = weightedPathDist G w (f x) (f y)
  rw [weightedPathDist_eq_sum subtree _ p hp,weightedPathDist_eq_sum tree w (p.map f) (hp.map inj),Walk.edges_map]
  have image : (p.edges.map (Sym2.map f)).toFinset = p.edges.toFinset.image (Sym2.map f) := by ext; simp
  rw [image,sum_image (Sym2.map.injective inj).injOn]
  apply sum_congr _ (fun _ _ => rfl)
  ext; simp

noncomputable abbrev inducedModel {S : Set V} (subtree : (G.induce S).IsTree) (anchor : S)
    (w : Sym2 V → ℝ) (nn : ∀ e ∈ G.edgeSet, 0≤w e) :=
  weightedSegments subtree anchor (restrictedWeight S w) (restricted_nonneg nn)

theorem induced_embedding (tree : G.IsTree) (base : V) {S : Set V} (subtree : (G.induce S).IsTree)
    (anchor : S) (w : Sym2 V → ℝ) (nn : ∀ e ∈ G.edgeSet, 0≤w e) :
    ∃ f : Space (inducedModel subtree anchor w nn) → Space (weightedSegments tree base w nn),
      Isometry f ∧ ∀ a : S, f (vertex _ a) = vertex _ a.val := by
  apply extend_landmarks (space_geometry _) (space_geometry _)
  · intro x y
    rw [weighted_vertex_dist,weighted_vertex_dist]
    exact (restricted_dist tree subtree w x y).symm
  · exact vertices_span subtree anchor (restrictedWeight S w) (restricted_nonneg nn)

/-- Every point in a segment between two image points is itself in the embedded subtree. -/
theorem segment_in_range {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (s : StarOverlap.TreeGeometry X) (t : StarOverlap.TreeGeometry Y) {f : X → Y} (iso : Isometry f)
    {a b : X} {z : Y} (bt : dist (f a) (f b) = dist (f a) z + dist z (f b)) :
    z ∈ Set.range f := by
  have eq := iso.dist_eq a b
  obtain ⟨x,ax,xb⟩ := s.split a b (dist (f a) z) dist_nonneg (by linarith [dist_nonneg (x:=z) (y:=f b)])
  have left : dist (f a) (f x) = dist (f a) z := (iso.dist_eq _ _).trans ax
  have right : dist (f b) (f x) = dist (f b) z := by
    rw [iso.dist_eq,_root_.dist_comm b x,xb,_root_.dist_comm (f b) z]
    linarith
  refine ⟨x,dist_eq_zero.mp ?_⟩
  rw [_root_.dist_comm,segment_distance t _ _ _ _ bt,left,right]
  simp

/-- Starting at any chosen vertex, the union of rays to all original vertices is the
whole weighted realization, even if the chosen vertex differs from the model's root. -/
theorem rays_cover (tree : G.IsTree) (base v : V) (w : Sym2 V → ℝ) (nn : ∀ e ∈ G.edgeSet, 0≤w e)
    (z : Space (weightedSegments tree base w nn)) :
    ∃ a : V, dist (vertex (weightedSegments tree base w nn) v) (vertex _ a) = dist (vertex _ v) z + dist z (vertex _ a) := by
  let H := weightedSegments tree base w nn
  obtain ⟨a,b,bt⟩ := vertices_span tree base w nn z
  have h := segment_distance (space_geometry H) _ _ _ (vertex H v) bt
  rcases max_cases (dist (vertex H a) (vertex H v)-dist (vertex H a) z)
      (dist (vertex H b) (vertex H v)-dist (vertex H b) z) with left|right
  · rw [left.1] at h
    refine ⟨a,?_⟩
    rw [_root_.dist_comm (vertex H v) (vertex H a),_root_.dist_comm (vertex H v) z,_root_.dist_comm z (vertex H a)]
    linarith
  · rw [right.1] at h
    refine ⟨b,?_⟩
    rw [_root_.dist_comm (vertex H v) (vertex H b),_root_.dist_comm (vertex H v) z,_root_.dist_comm z (vertex H b)]
    linarith

/-- The two embedded copies agree on every segment between their common vertices.
In particular, taking induced subtrees that cover every vertex and share an
anchor covers every point of the metric realization. -/
theorem segment_in_induced (tree : G.IsTree) (base : V) {S : Set V} (st : (G.induce S).IsTree)
    (anchor : S) (w : Sym2 V → ℝ) (nn : ∀ e ∈ G.edgeSet, 0≤w e)
    {f : Space (inducedModel st anchor w nn) → Space (weightedSegments tree base w nn)}
    (iso : Isometry f) (agree : ∀ a : S, f (vertex _ a) = vertex _ a.val) (a : S)
    {z : Space (weightedSegments tree base w nn)}
    (bt : dist (vertex (weightedSegments tree base w nn) anchor.val) (vertex _ a.val) = dist (vertex _ anchor.val) z + dist z (vertex _ a.val)) :
    z ∈ Set.range f := by
  apply segment_in_range (space_geometry _) (space_geometry _) iso (a := vertex _ anchor) (b := vertex _ a)
  simpa only [agree] using bt

end GraphBurning.OptimalSplit.Tree
