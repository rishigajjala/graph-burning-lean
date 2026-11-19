import BurningLimitGeometryTransport
import BurningPackedStarModels

namespace GraphBurning.LimitTransport

open SimpleGraph Finset Filter Metric GromovHausdorff
open GraphBurning.MetricRealization GraphBurning.StarExtraction GraphBurning.GraphStarStability
open GraphBurning.IntervalCover
open scoped Classical Topology

/-- The coarse data in the packing alternative, on the actual vertex
set and with the prescribed normalized length scale. -/
structure PackingAt {V : Type*} [Fintype V] (G : SimpleGraph V) (n k : ℕ) (ε : ℝ) : Prop where
  mesh : 1/(n:ℝ)≤ε
  length : |(G.edgeFinset.card:ℝ)/n-((k:ℝ)+1)|≤ε
  separated : ∃ P : Finset V,P.card=k+1 ∧
    ∀ x∈P,∀ y∈P,x≠y → 2*(1-ε)≤(G.dist x y:ℝ)/n

/-- Embed a recovered packing in the chosen ambient tree without
changing any of its local vertices, lengths, or marked sites. -/
noncomputable def PackingAt.toPackedStar {V W : Type u} [Fintype V] {G : SimpleGraph V}
    {H : SimpleGraph W} (tree : G.IsTree) (root : V) (f : G →g H) (inj : Function.Injective f)
    {n k : ℕ} {ε : ℝ} (two : 2≤k) (S : Scales ((k:ℝ)+1))
    (tiny : 50*((k:ℝ)+1+1)^2*ε≤S.error) (P : PackingAt G n k ε) : PackedStar H n where
  Vertex := V
  graph := G
  tree := tree
  base := root
  attach := f
  injective := inj
  extra := k
  many := two
  scales := S
  first := Classical.choose P.separated
  count := (Classical.choose_spec P.separated).1
  error := ε
  mesh := P.mesh
  tiny := tiny
  length := P.length
  separation := (Classical.choose_spec P.separated).2

variable {Y : Type*} {A : ℕ→Type*} [MetricSpace Y]
variable {V : ℕ→Type*} [∀ j,Fintype (V j)] {G : ∀ j,SimpleGraph (V j)}
variable (tree : ∀ j,(G j).IsTree) (root : ∀ j,V j) (n : ℕ→ℕ)
variable (old : ∀ j,A j→Space (scaledSegments (tree j) (root j) (n j))) (limit : ∀ j,A j→Y)
variable {err : ℕ→ℝ}

theorem eventually_packing (onto : ∀ j,Function.Surjective (limit j))
    (converge : Tendsto err atTop (𝓝 0)) (refineMesh : Tendsto (fun j => 1/(n j:ℝ)) atTop (𝓝 0))
    (distort : ∀ j x y,|dist (old j x) (old j y)-dist (limit j x) (limit j y)|≤err j)
    (k : ℕ) (size : Tendsto (fun j => ((G j).edgeFinset.card:ℝ)/n j) atTop (𝓝 ((k:ℝ)+1)))
    (tip : Fin (k+1)→Y) (far : ∀ i j,i≠j → 2≤dist (tip i) (tip j))
    {ε : ℝ} (ep : 0<ε) (e1 : ε<1) : ∀ᶠ j in atTop, PackingAt (G j) (n j) k ε := by
  have absSize : Tendsto (fun j => |((G j).edgeFinset.card:ℝ)/n j-((k:ℝ)+1)|) atTop (𝓝 0) := by
    simpa using (size.sub_const ((k:ℝ)+1)).abs
  filter_upwards [converge.eventually_lt_const (show 0<ε/2 by linarith),
    refineMesh.eventually_lt_const (show 0<ε/2 by linarith),absSize.eventually_lt_const ep] with j small mesh length
  let wt := fun _ : Sym2 (V j) => 1/(n j:ℝ)
  have wn (e) (_ : e∈(G j).edgeSet) : 0≤wt e := by dsimp [wt]; positivity
  have rem : 0<1-err j/2-1/(n j:ℝ) := by linarith
  obtain ⟨P,card,sep⟩ := vertex_marks_of_limit (tree j) (root j) wt wn (old j) (limit j) (onto j)
    (distort j) (by positivity : 0≤1/(n j:ℝ)) (fun _ _ => le_rfl) tip
    (r := 1) (fun i l ne => by simpa using far i l ne) rem
  refine ⟨by linarith,length.le,P,by simpa using card,?_⟩
  intro x hx y hy ne
  have h := sep x hx y hy ne
  rw [show TreeFourPoint.weightedPathDist (G j) wt x y=_ from scaled_tree_distance (tree j) (n j) x y] at h
  linarith

/-- When the limit is an interval of matching length, the original
unit-edge pieces acquire genuine interval models at every sufficiently
small fixed positive tolerance. -/
theorem eventually_interval (ontoOld : ∀ j,Function.Surjective (old j)) (onto : ∀ j,Function.Surjective (limit j))
    (en : ∀ j,0≤err j) (converge : Tendsto err atTop (𝓝 0)) (fine : ∀ᶠ j in atTop,4≤n j)
    (distort : ∀ j x y,|dist (old j x) (old j y)-dist (limit j x) (limit j y)|≤err j)
    {ℓ : ℝ} (ln : 0≤ℓ) (size : Tendsto (fun j => ((G j).edgeFinset.card:ℝ)/n j) atTop (𝓝 ℓ))
    (segment : Set.Icc (0:ℝ) ℓ ≃ᵢ Y) {ε : ℝ} (ep : 0<ε) (e1 : 6*ε≤1) :
    ∀ᶠ j in atTop, ∃ model : IntervalModel (tree j) (n j) (n j),model.length=ℓ ∧ model.error=ε := by
  filter_upwards [converge.eventually_lt_const (show 0<2*ε by linarith),
    size.eventually_lt_const (show ℓ<ℓ+ε by linarith),fine] with j small length big
  let S := scaledSegments (tree j) (root j) (n j)
  letI : Nonempty (Space S) := ⟨vertex _ (root j)⟩
  letI : Nonempty (Set.Icc (0:ℝ) ℓ) := ⟨⟨0,le_rfl,ln⟩⟩
  let L := segment.symm ∘ limit j
  have h := gh_le_of_coordinates L (old j) (segment.symm.surjective.comp (onto j)) (ontoOld j) (en j) (by
    intro a b
    dsimp [L]
    rw [segment.symm.dist_eq,abs_sub_comm]
    exact distort j a b)
  have pos : (4:ℝ)≤n j := by exact_mod_cast big
  refine ⟨⟨root j,ℓ,ln,ε,h.trans_lt (by linarith),?_,?_⟩,rfl,rfl⟩
  · have edge : (G j).edgeSet.ncard=(G j).edgeFinset.card := by rw [←(G j).coe_edgeFinset,Set.ncard_coe_finset]
    rw [edge]; exact length.le
  · nlinarith [mul_le_mul_of_nonneg_right e1 (Nat.cast_nonneg (n j) : 0≤(n j:ℝ))]

end GraphBurning.LimitTransport
