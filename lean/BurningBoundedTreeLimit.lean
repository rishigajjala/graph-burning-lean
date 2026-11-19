import BurningWeightedModelEquivalence
import BurningEdgeWeightTransport

open SimpleGraph Filter GraphBurningProbe GraphBurning.MetricRealization
open GraphBurning.BoundedTopologyCompactness
open scoped Classical Topology

namespace GraphBurning.BoundedTreeLimit

/-- A finite positive-weight limit model indexed by a finite vertex type. -/
structure Model where
  V : Type
  [vertices : Fintype V]
  G : SimpleGraph V
  [edges : Fintype G.edgeSet]
  tree : G.IsTree
  root : V
  w : Sym2 V → ℝ
  positive : ∀ e∈G.edgeSet,0 < w e

attribute [instance] Model.vertices Model.edges

namespace Model
noncomputable abbrev segments (M : Model) := weightedSegments M.tree M.root M.w
  (fun e he => (M.positive e he).le)
noncomputable abbrev length (M : Model) := ∑ e ∈ M.G.edgeFinset,M.w e
end Model

/-- Compactness of finite weighted trees with bounded leaves and length.
The limit has strictly positive edge lengths. Explicit surjective maps
from a common set of coordinates exhibit distortion tending uniformly
to zero, and total lengths converge separately. -/
theorem compactness {V : ℕ → Type*} [∀ i,Fintype (V i)] [∀ i,Nontrivial (V i)]
    (G : ∀ i,SimpleGraph (V i)) [∀ i,Fintype (G i).edgeSet] (ambient : ∀ i,(G i).IsTree)
    (base : ∀ i,V i) (w : ∀ i,Sym2 (V i) → ℝ) (wn : ∀ i e,e∈(G i).edgeSet → 0 ≤ w i e)
    (L : ℕ) (leaves : ∀ i,leafCount (G i) ≤ L) {A : ℝ}
    (lengthBound : ∀ i,(∑ e ∈ (G i).edgeFinset,w i e) ≤ A) :
    ∃ M : Model,Fintype.card M.V+2 ≤ 2*L ∧ ∃ σ : ℕ → ℕ,StrictMono σ ∧
      Tendsto (fun j => ∑ e ∈ (G (σ j)).edgeFinset,w (σ j) e) atTop (𝓝 M.length) ∧
      ∃ err : ℕ → ℝ,(∀ j,0 ≤ err j) ∧ Tendsto err atTop (𝓝 0) ∧
      ∃ n : ℕ,n+2 ≤ 2*L ∧
      ∃ point : ∀ j,EdgeWeightTransport.Site (Fin n) →
        Space (weightedSegments (ambient (σ j)) (base (σ j)) (w (σ j)) (wn (σ j))),
      ∃ limit : EdgeWeightTransport.Site (Fin n) → Space M.segments,
        (∀ j,Function.Surjective (point j)) ∧ Function.Surjective limit ∧
        ∀ j x y,|dist (point j x) (point j y)-dist (limit x) (limit y)| ≤ err j := by
  classical
  obtain ⟨n,count,H,ht,σ,mono,f,b,bBound,_,converge,len⟩ :=
    weighted_subsequence G ambient w wn L leaves lengthBound
  let root : Fin n := Classical.choice ht.connected.nonempty
  let bn (e : Sym2 (Fin n)) (_ : e∈H.edgeSet) := (bBound e).1
  let R := weightedSegments ht root b bn
  let Q := ZeroEdgeQuotient.graph H b
  let π := ZeroEdgeQuotient.project H b
  letI : Finite (ZeroEdgeQuotient.Classes H b) := Finite.of_surjective π (ZeroEdgeQuotient.project_surjective b)
  letI : Fintype (ZeroEdgeQuotient.Classes H b) := Fintype.ofFinite _
  letI : Fintype Q.edgeSet := Fintype.ofFinite _
  let M : Model := {
    V := ZeroEdgeQuotient.Classes H b
    G := Q
    tree := ZeroEdgeQuotient.tree b ht
    root := π root
    w := ZeroEdgeQuotient.weight H b
    positive := ZeroEdgeQuotient.weight_positive b bn }
  have num : Fintype.card M.V ≤ n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_surjective π (ZeroEdgeQuotient.project_surjective b)
  have limLength : M.length=(∑ e∈H.edgeFinset,b e) := ZeroEdgeQuotient.length b ht
  obtain ⟨limIso,_⟩ := WeightedModelEquivalence.contract ht root b bn
  let v (j : ℕ) := SuppressedTree.weight (ambient (σ j)) (w (σ j))
  let v' (j : ℕ) (e : Sym2 (Fin n)) := v j (Sym2.map (f j) e)
  have vn (j e) (he : e ∈ (SuppressedTree.graph (G (σ j))).edgeSet) : 0 ≤ v j e :=
    SuppressedTree.weight_nonneg (ambient _) (w _) (wn _) e he
  have vn' (j e) (he : e ∈ H.edgeSet) : 0 ≤ v' j e := vn _ _ (((f j).mapEdgeSet ⟨e,he⟩).property)
  let Rj (j : ℕ) := weightedSegments ht root (v' j) (vn' j)
  let Tj (j : ℕ) := weightedSegments (ambient (σ j)) (base (σ j)) (w (σ j)) (wn (σ j))
  have matchModel (j : ℕ) : Nonempty (Space (Rj j) ≃ᵢ Space (Tj j)) := by
    obtain ⟨rename,_⟩ := WeightedModelEquivalence.relabel ht (SuppressedTree.tree (ambient (σ j))) (f j)
      root (f j root) (v j) (vn j) (vn' j)
    obtain ⟨suppress,_⟩ := SuppressedTree.realization (ambient (σ j)) (base (σ j)) (f j root) (w (σ j)) (wn (σ j))
    exact ⟨rename.trans suppress⟩
  let eqv j := Classical.choice (matchModel j)
  let err (j : ℕ) := 5*(∑ e∈H.edgeFinset,|v' j e-b e|)
  have err0 (j : ℕ) : 0 ≤ err j := by dsimp [err]; positivity
  have errLim : Tendsto err atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := (5:ℝ))).mul converge
  let point (j : ℕ) := eqv j ∘ EdgeWeightTransport.point (Rj j)
  let limit := limIso ∘ EdgeWeightTransport.point R
  refine ⟨M,by omega,σ,mono,limLength.symm ▸ len,err,err0,errLim,n,count,point,limit,
    fun j => (eqv j).surjective.comp (EdgeWeightTransport.point_surjective _),
    limIso.surjective.comp (EdgeWeightTransport.point_surjective _),?_⟩
  intro j x y
  change |dist (eqv j (EdgeWeightTransport.point (Rj j) x)) (eqv j (EdgeWeightTransport.point (Rj j) y))-
    dist (limIso (EdgeWeightTransport.point R x)) (limIso (EdgeWeightTransport.point R y))| ≤ err j
  rw [(eqv j).dist_eq,limIso.dist_eq]
  exact EdgeWeightTransport.dist_change ht root (v' j) b (vn' j) bn x y

#print axioms compactness
end GraphBurning.BoundedTreeLimit
