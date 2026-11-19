import BurningLimitPieceShapes

namespace GraphBurning.LimitTransport

open SimpleGraph Filter Finset GraphBurning.MetricRealization
open scoped Classical Topology

/-- Lift any designated list of limit points and round them to original
vertices. Their matching coordinates are retained, and every distance
changes by at most the distortion plus two mesh lengths. -/
theorem rounded_coordinates {I A V Y : Type*} [PseudoMetricSpace Y] {G : SimpleGraph V}
    [Fintype G.edgeSet] (tree : G.IsTree) (root : V) (w : Sym2 V→ℝ) (wn : ∀ e∈G.edgeSet,0≤w e)
    (old : A→Space (weightedSegments tree root w wn)) (limit : A→Y) (onto : Function.Surjective limit)
    {E μ : ℝ} (distort : ∀ a b,|dist (old a) (old b)-dist (limit a) (limit b)|≤E)
    (nn : 0≤μ) (mesh : ∀ e∈G.edgeSet,w e≤μ) (s : I→Y) :
    ∃ (c : I→A) (v : I→V),(∀ i,limit (c i)=s i ∧
      dist (old (c i)) (vertex (weightedSegments tree root w wn) (v i))≤μ) ∧
      ∀ i j,|TreeFourPoint.weightedPathDist G w (v i) (v j)-dist (s i) (s j)|≤E+2*μ := by
  let U := weightedSegments tree root w wn
  choose c whereC using fun i => onto (s i)
  choose v near using fun i => SeparatedMetricTips.vertex_net tree root w wn nn mesh (old (c i))
  refine ⟨c,v,fun i => ⟨whereC i,near i⟩,?_⟩
  intro i j
  have bound := abs_le.mp (distort (c i) (c j))
  rw [whereC,whereC] at bound
  rw [←weighted_vertex_dist tree root w wn]
  change |dist (vertex U (v i)) (vertex U (v j))-dist (s i) (s j)|≤_
  have down := dist_triangle (old (c i)) (vertex U (v i)) (old (c j))
  have down' := dist_triangle (vertex U (v i)) (vertex U (v j)) (old (c j))
  rw [_root_.dist_comm (vertex U (v j)) (old (c j))] at down'
  have up := dist_triangle (vertex U (v i)) (old (c i)) (vertex U (v j))
  have up' := dist_triangle (old (c i)) (old (c j)) (vertex U (v j))
  rw [_root_.dist_comm (vertex U (v i)) (old (c i))] at up
  exact abs_le.mpr ⟨by linarith only [bound.1,down,down',near i,near j],
    by linarith only [bound.2,up,up',near i,near j]⟩

/-- A fixed list of limit landmarks, in particular the two designated
endpoints of an interval, is simultaneously realized by original
vertices with convergent normalized pairwise distances. -/
theorem convergent_marks {I Y : Type*} {A : ℕ→Type*} [MetricSpace Y] {V : ℕ→Type*} [∀ j,Fintype (V j)]
    {G : ∀ j,SimpleGraph (V j)} (tree : ∀ j,(G j).IsTree) (root : ∀ j,V j) (n : ℕ→ℕ)
    (old : ∀ j,A j→Space (scaledSegments (tree j) (root j) (n j))) (limit : ∀ j,A j→Y)
    (onto : ∀ j,Function.Surjective (limit j)) {err : ℕ→ℝ} (converge : Tendsto err atTop (𝓝 0))
    (fine : Tendsto (fun j => 1/(n j:ℝ)) atTop (𝓝 0))
    (distort : ∀ j x y,|dist (old j x) (old j y)-dist (limit j x) (limit j y)|≤err j) (s : I→Y) :
    ∃ v : ∀ j,I→V j, ∀ i l,Tendsto (fun j => ((G j).dist (v j i) (v j l):ℝ)/n j)
      atTop (𝓝 (dist (s i) (s l))) := by
  let w (j : ℕ) := fun _ : Sym2 (V j) => 1/(n j:ℝ)
  have wn (j : ℕ) (e) (_ : e∈(G j).edgeSet) : 0≤w j e := by dsimp [w]; positivity
  choose _ v _ bound using fun j => rounded_coordinates (tree j) (root j) (w j) (wn j) (old j) (limit j) (onto j)
    (distort j) (by positivity : 0≤1/(n j:ℝ)) (fun _ _ => le_rfl) s
  refine ⟨v,fun i l => ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε ep
  have eventual : ∀ᶠ j in atTop,err j+2*(1/(n j:ℝ))<ε := by
    apply Filter.Tendsto.eventually_lt_const ep
    simpa using converge.add (fine.const_mul 2)
  filter_upwards [eventual] with j small
  have h := bound j i l
  rw [show TreeFourPoint.weightedPathDist (G j) (w j) (v j i) (v j l)=_ from
    StarExtraction.scaled_tree_distance (tree j) _ _ _] at h
  exact h.trans_lt small

end GraphBurning.LimitTransport
