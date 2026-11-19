import BurningTripodTail

open MeasureTheory Set SimpleGraph
open GraphBurning.ConcentrationReplacement GraphBurning.BudgetDiscretization
open GraphBurning.SharpConcentration GraphBurning.StarOverlap GraphBurning.FiniteTreeDemand
open GraphBurning.MetricRealization GraphBurning.OptimalSplit GraphBurning.TreeFourPoint
open scoped Classical

namespace GraphBurning.TripodGain.Model

noncomputable local instance (priority := 2000) : DecidableRel G.Adj :=
  fun a b => Classical.propDecidable (G.Adj a b)

private theorem nontriv : G.edgeSet.Nonempty :=
  ⟨s(none,some 0),SimpleGraph.mem_edgeSet .. |>.mpr (starGraph_center_adj (by simp))⟩

noncomputable def whole (A : Fin 3 → ℝ) (pos : ∀ i, 0<A i) :
    WeightedChild.Piece (Space (segments A pos)) := ⟨{
  V := V, G := G, tree := tree, root := none, weight := weights A,
  positive := positive A pos, toParent := id, iso := isometry_id
}, nontriv⟩

/-- Any point of the arm incident to leaf zero provides a cut with side
length in [L−A₀,L]. Its best available score is at most
max(L/2,A₁+A₂). This upper bound suffices in the strict scale transfer. -/
theorem split_le (A : Fin 3 → ℝ) (pos : ∀ i, 0<A i) :
    (whole A pos).splitLength ≤ max ((∑ i,A i)/2) (A 1+A 2) := by
  classical
  let B := Tree.model tree (weights A) (positive A pos) nontriv
  let C := whole A pos
  have optimum : B.Optimal C.cut := C.cut_spec
  have bl : B.length = ∑ i,A i := length_eq A
  have br : B.branches (some 0) = {none} := by
    ext z
    change z ∈ G.neighborFinset (some 0) ↔ _
    rw [SimpleGraph.mem_neighborFinset]
    cases z <;> simp [starGraph_adj]
  have w : B.weight (some 0) none = B.length := by simpa [br] using B.total (some 0)
  have e : B.edge (some 0) none=A 0 := by
    change weights A s(some 0,none)=A 0
    rw [Sym2.eq_swap,weights_edge]
  let x := max (B.length/2) (B.length-A 0)
  have low : B.weight (some 0) none-B.edge (some 0) none≤x := by rw [w,e]; exact le_max_right .. 
  have high : x≤B.weight (some 0) none := by
    rw [w]
    exact max_le (by linarith [B.length_pos]) (by linarith [pos 0])
  have allowed := B.along_mem (v := some 0) (e := none) (by simp [br]) low high
  have score := optimum.2 x allowed
  have ge : B.length-x ≤ x := by linarith [le_max_left (B.length/2) (B.length-A 0)]
  have sx : B.score x=x := max_eq_left ge
  rw [sx] at score
  change B.score C.cut ≤ _
  have rem : B.length-A 0 = A 1+A 2 := by rw [bl,Fin.sum_univ_three]; ring
  rw [←bl,←rem]
  exact score

end GraphBurning.TripodGain.Model

namespace GraphBurning.TripodGain

universe u v
variable {Y : Type v} [PseudoMetricSpace Y] [Nonempty Y]

/-- The local family for the true weighted tripod, transported to
arbitrary finite distributions on its three parametrized arms. -/
theorem tripod_local (T : TreeGeometry Y) (leg : Fin 3 → ℝ → Y) (hub : Y)
    (root : ∀ i, leg i 0=hub) (short : ∀ i x y, dist (leg i x) (leg i y) ≤ |x-y|)
    (A : Fin 3 → ℝ) (pos : ∀ i, 0<A i) :
    let L := ∑ i,A i
    ∃ cut b : ℝ, L/2≤cut ∧ cut≤max (L/2) (A 1+A 2) ∧ 0≤b ∧ b≤L/12 ∧ L/4+b≤cut/2 ∧
      ∀ {X : Type u} [Fintype X] (arm : X → Fin 3) (t w : X → ℝ),
        (∀ x, 0≤w x) → (∀ x, 0≤t x) → (∀ x, t x≤A (arm x)) →
        let f := metricConcentration (fun x => leg (arm x) (t x)) w
        (∀ R ≥ L/2-2*b, demandMass w≤f R) ∧
        (∀ z, 0≤z → z≤L/4-3*b → demandMass w≤f (L/4-3*b-z)+f (L/4+b+z)) := by
  classical
  let C := Model.whole A pos
  let R := Model.segments A pos
  let L := ∑ i,A i
  letI : Nonempty (Space R) := ⟨vertex R none⟩
  have length : C.val.length=L := Model.length_eq A
  have lp : 0<L := by rw [←length]; exact C.length_pos
  have all (z : Space R) : z∈C.val.carrier := ⟨z,rfl⟩
  obtain ⟨b,bn,bcap,bcut,one,two⟩ := (weightedDecomposition (Space R)).local_family C
  change b≤C.val.length/12 at bcap
  change C.val.length/4+b≤C.splitLength/2 at bcut
  change ∀ t≥C.val.length/2-2*b, ∃ c : Space R, ∀ x∈C.val.carrier,Dist.dist c x ≤ t at one
  change ∀ z, 0≤z → z≤C.val.length/4-3*b → ∃ c d : Space R, ∀ x∈C.val.carrier,
    Dist.dist c x ≤ C.val.length/4-3*b-z ∨ Dist.dist d x ≤ C.val.length/4+b+z at two
  rw [length] at bcap bcut one two
  refine ⟨C.splitLength,b,by simpa only [length] using C.half_le,Model.split_le A pos,bn,bcap,bcut,?_⟩
  intro X _ arm t w nn tn cap
  obtain ⟨q,mono⟩ := model_profile T leg hub root short A pos arm t w nn tn cap
  constructor
  · intro r hr
    obtain ⟨c,hc⟩ := one r hr
    exact (cover_mass_one q w nn r c (fun x _ => hc _ (all _))).trans (mono r (by linarith))
  · intro z zn zcap
    obtain ⟨c,d,hd⟩ := two z zn zcap
    exact (cover_mass_two q w nn _ _ c d (fun x _ => hd _ (all _))).trans
      (add_le_add (mono _ (by linarith)) (mono _ (by linarith)))

end GraphBurning.TripodGain
#print axioms GraphBurning.TripodGain.tripod_local
#print axioms GraphBurning.TripodGain.Model.split_le
