import BurningIntervalTourCover
import Mathlib.Topology.MetricSpace.GromovHausdorff

namespace GraphBurning.IntervalCover

open SimpleGraph Finset GraphBurning.MetricRealization GraphBurning.StarExtraction Set Metric
open GromovHausdorff
open scoped Classical

/-- Transport both endpoints along an optimal Gromov--Hausdorff
coupling. Only their mutual distance is needed for the open tour. -/
theorem transfer_pair {X Y : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MetricSpace Y] [CompactSpace Y] [Nonempty Y] (x y : X) {ε : ℝ} (close : ghDist X Y<ε) :
    ∃ a b : Y,dist x y≤dist a b+2*ε := by
  obtain ⟨f,g,if_,ig,eq⟩ := ghDist_eq_hausdorffDist X Y
  have near (z : X) : ∃ v : Y,dist (f z) (g v)<ε := by
    obtain ⟨w,⟨v,rfl⟩,h⟩ := exists_dist_lt_of_hausdorffDist_lt (mem_range_self z) (eq ▸ close)
      (hausdorffEDist_ne_top_of_nonempty_of_bounded (range_nonempty f) (range_nonempty g)
        (isCompact_range if_.continuous).isBounded (isCompact_range ig.continuous).isBounded)
    exact ⟨v,h⟩
  obtain ⟨a,ha⟩ := near x
  obtain ⟨b,hb⟩ := near y
  refine ⟨a,b,?_⟩
  have h := dist_triangle (f x) (g a) (f y)
  have h' := dist_triangle (g a) (g b) (f y)
  rw [if_.dist_eq] at h
  rw [ig.dist_eq,_root_.dist_comm (g b) (f y)] at h'
  linarith

/-- If normalized length and Gromov--Hausdorff distance put a tree
near an interval, choose actual graph vertices whose distance is
within M edges of its full edge count. Rounding endpoints costs two
edges in total. -/
theorem endpoints_of_interval {V : Type*} [Fintype V] {G : SimpleGraph V}
    (tree : G.IsTree) (root : V) {n M : ℕ} (positive : 0<n) {ℓ ε : ℝ} (length0 : 0≤ℓ)
    [Nonempty (Set.Icc (0:ℝ) ℓ)] [Nonempty (Space (scaledSegments tree root n))]
    (close : ghDist (Set.Icc (0:ℝ) ℓ) (Space (scaledSegments tree root n))<ε)
    (length : ((G.edgeSet.ncard:ℕ):ℝ)/n≤ℓ+ε) (budget : 3*(n:ℝ)*ε+2≤M) :
    ∃ a b : V,G.edgeSet.ncard≤G.dist a b+M := by
  let l : Set.Icc (0:ℝ) ℓ := ⟨0,le_rfl,length0⟩
  let r : Set.Icc (0:ℝ) ℓ := ⟨ℓ,length0,le_rfl⟩
  obtain ⟨x,y,len⟩ := transfer_pair l r close
  have ends : dist l r=ℓ := by change |0-ℓ|=ℓ; simp [abs_of_nonneg length0]
  rw [ends] at len
  let S := scaledSegments tree root n
  change dist x y+2*ε≥ℓ at len
  have net (x : Space S) : ∃ a : V,dist x (vertex S a)≤1/(n:ℝ) :=
    SeparatedMetricTips.vertex_net tree root (fun _ => 1/(n:ℝ)) (fun _ _ => by positivity)
      (by positivity) (fun _ _ => le_rfl) x
  obtain ⟨a,ha⟩ := net x
  obtain ⟨b,hb⟩ := net y
  have tri := dist_triangle x (vertex S a) y
  have tri' := dist_triangle (vertex S a) (vertex S b) y
  rw [_root_.dist_comm (vertex S b) y] at tri'
  have eqn : dist (vertex S a) (vertex S b)=(G.dist a b:ℝ)/n :=
    (weighted_vertex_dist tree root _ _ a b).trans (scaled_tree_distance tree n a b)
  rw [eqn] at tri'
  have cover : ((G.edgeSet.ncard:ℕ):ℝ)/n≤(G.dist a b:ℝ)/n+3*ε+2/(n:ℝ) := by
    linarith only [length,len,ha,hb,tri,tri',show 2/(n:ℝ)=1/(n:ℝ)+1/(n:ℝ) by ring]
  have np : 0<(n:ℝ) := by exact_mod_cast positive
  have scaled := mul_le_mul_of_nonneg_right cover np.le
  field_simp at scaled
  refine ⟨a,b,?_⟩
  exact_mod_cast (show ((G.edgeSet.ncard:ℕ):ℝ)≤(G.dist a b:ℝ)+M by nlinarith only [budget,scaled])

end GraphBurning.IntervalCover
