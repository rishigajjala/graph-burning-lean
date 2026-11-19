import BurningUnequalTripod
import Mathlib.Combinatorics.SimpleGraph.Star

open MeasureTheory Set SimpleGraph
open GraphBurning.ConcentrationReplacement GraphBurning.BudgetDiscretization
open GraphBurning.SharpConcentration GraphBurning.StarOverlap GraphBurning.FiniteTreeDemand
open GraphBurning.MetricRealization GraphBurning.OptimalSplit GraphBurning.TreeFourPoint
open scoped Classical

namespace GraphBurning.TripodGain

namespace Model

abbrev V := Option (Fin 3)
abbrev G := starGraph (none : V)
noncomputable local instance (priority := 2000) : DecidableRel G.Adj :=
  fun a b => Classical.propDecidable (G.Adj a b)

abbrev tree : G.IsTree := isTree_starGraph none

private def height (A : Fin 3 → ℝ) : V → ℝ
  | none => 0
  | some i => A i

noncomputable def weights (A : Fin 3 → ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun i j => height A i + height A j,fun _ _ => add_comm ..⟩

@[simp] theorem weights_edge (A : Fin 3 → ℝ) (i : Fin 3) : weights A s(none,some i)=A i := by
  simp [weights,height,Sym2.lift_mk]

private theorem edge_form {e : Sym2 V} : e ∈ G.edgeSet ↔ ∃ i : Fin 3, e = s(none,some i) := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    cases x <;> cases y <;> simp [SimpleGraph.mem_edgeSet,starGraph_adj]

theorem positive (A : Fin 3 → ℝ) (pos : ∀ i, 0 < A i) (e : Sym2 V) (he : e∈G.edgeSet) : 0<weights A e := by
  obtain ⟨i,rfl⟩ := edge_form.mp he
  simpa using pos i

theorem length_eq (A : Fin 3 → ℝ) : ∑ e ∈ G.edgeFinset, weights A e = ∑ i, A i := by
  classical
  have eq : G.edgeFinset = Finset.univ.image (fun i : Fin 3 => s((none : V),some i)) := by
    ext e
    simp [edge_form,SimpleGraph.mem_edgeFinset,eq_comm]
  rw [eq,Finset.sum_image]
  · simp
  · intro x hx y hy h
    simpa [Sym2.eq_iff] using h

noncomputable def segments (A : Fin 3 → ℝ) (pos : ∀ i, 0 < A i) : RootedSegments V :=
  weightedSegments tree none (weights A) (fun e he => (positive A pos e he).le)

theorem segments_height (A : Fin 3 → ℝ) (pos : ∀ i, 0 < A i) (i : Fin 3) :
    (segments A pos).height (some i)=A i := by
  change weightedPathDist G (weights A) none (some i) = _
  have adj : G.Adj none (some i) := starGraph_center_adj (by simp)
  exact (Tree.adjacent_weighted tree (weights A) adj).trans (weights_edge A i)

theorem segments_overlap (A : Fin 3 → ℝ) (pos : ∀ i, 0 < A i) {i j : Fin 3} (different : i≠j) :
    (segments A pos).overlap (some i) (some j)=0 := by
  have adj (k : Fin 3) : G.Adj none (some k) := starGraph_center_adj (by simp)
  have root_dist (k : Fin 3) : weightedPathDist G (weights A) none (some k)=A k := segments_height A pos k
  change (weightedPathDist G (weights A) none (some i)+weightedPathDist G (weights A) none (some j)
    -weightedPathDist G (weights A) (some i) (some j))/2=0
  let p : G.Walk (some i) (some j) := .cons (adj i).symm (adj j).toWalk
  have hp : p.IsPath := by simp [p,Walk.cons_isPath_iff,different]
  have reversed : weights A s(some i,none)=A i := by rw [Sym2.eq_swap,weights_edge]
  rw [weightedPathDist_eq_sum tree (weights A) p hp,root_dist,root_dist]
  have ne : s(some i,(none:V)) ≠ s(none,some j) := by simpa [Sym2.eq_iff] using different
  simp [p,ne,reversed]

end Model

noncomputable local instance (priority := 2000) : DecidableRel Model.G.Adj :=
  fun a b => Classical.propDecidable (Model.G.Adj a b)

variable {X Y : Type*} [Fintype X] [PseudoMetricSpace Y] [Nonempty Y]

/-- Each finite configuration has a lift to the canonical, uncontracted
weighted star, with the ambient concentration bounded below by that lift. -/
theorem model_profile (T : TreeGeometry Y) (leg : Fin 3 → ℝ → Y) (hub : Y)
    (root : ∀ i, leg i 0=hub) (short : ∀ i x y, dist (leg i x) (leg i y) ≤ |x-y|)
    (A : Fin 3 → ℝ) (pos : ∀ i, 0 < A i) (arm : X → Fin 3) (t w : X → ℝ)
    (nn : ∀ x, 0≤w x) (tn : ∀ x, 0≤t x) (bound : ∀ x, t x≤A (arm x)) :
    ∃ q : X → Space (Model.segments A pos), ∀ r : ℝ, 0≤r →
      metricConcentration q w r ≤ metricConcentration (fun x => leg (arm x) (t x)) w r := by
  classical
  let R := Model.segments A pos
  letI : Nonempty (Space R) := ⟨vertex R none⟩
  let p (x : X) := leg (arm x) (t x)
  let h (x : X) : t x ≤ R.height (some (arm x)) := by
    rw [Model.segments_height]; exact bound x
  let q (x : X) := ray R (some (arm x)) ⟨t x,tn x,h x⟩
  have pair (x y : X) : dist (p x) (p y) ≤ dist (q x) (q y) := by
    by_cases eq : arm x=arm y
    · have same : dist (q x) (q y)=|t x-t y| := by
        change t x+t y-2*min (t x) (min (t y) (R.overlap (some (arm x)) (some (arm y))))=_
        rw [eq,R.self,min_eq_left (h y)]
        rcases le_total (t x) (t y) with le|le
        · rw [min_eq_left le,abs_of_nonpos (sub_nonpos.mpr le)]; ring
        · rw [min_eq_right le,abs_of_nonneg (sub_nonneg.mpr le)]; ring
      simpa [p,eq,same] using short (arm y) (t x) (t y)
    · have cross : dist (q x) (q y)=t x+t y := by
        change t x+t y-2*min (t x) (min (t y) (R.overlap (some (arm x)) (some (arm y))))=_
        rw [Model.segments_overlap _ _ eq,min_eq_right (tn y),min_eq_right (tn x)]
        ring
      have toHub (x : X) : dist hub (p x) ≤ t x := by
        have hh := short (arm x) 0 (t x)
        rw [root] at hh
        simpa [p,abs_of_nonneg (tn x)] using hh
      rw [cross]
      calc
        _ ≤ dist (p x) hub+dist hub (p y) := dist_triangle _ _ _
        _ ≤ _ := add_le_add (by rw [dist_comm (p x) hub]; exact toHub x) (toHub y)
  exact ⟨q,fun r hr => concentration_le_of_pairwise T q p w nn hr (fun x y h => (pair x y).trans h)⟩

set_option maxHeartbeats 1200000 in
/-- Transport sharpness from the canonical three-edge weighted star to
any three unit-speed arms in a metric tree. Different arms are joined
through their common hub, and a contracted pair remains coverable. -/
theorem tripod_sharp (T : TreeGeometry Y) (leg : Fin 3 → ℝ → Y) (hub : Y)
    (root : ∀ i, leg i 0=hub) (short : ∀ i x y, dist (leg i x) (leg i y) ≤ |x-y|)
    (A : Fin 3 → ℝ) (pos : ∀ i, 0 < A i) (arm : X → Fin 3) (t w : X → ℝ)
    (nn : ∀ x, 0≤w x) (tn : ∀ x, 0≤t x) (bound : ∀ x, t x≤A (arm x))
    {s : ℝ} (sp : 0<s) (scale : 2*s ≤ ∑ i, A i) :
    demandMass w*s^2 ≤ (∑ i, A i)*primitive (metricConcentration (fun x => leg (arm x) (t x)) w) s := by
  classical
  let R := Model.segments A pos
  letI : Nonempty (Space R) := ⟨vertex R none⟩
  let p (x : X) := leg (arm x) (t x)
  obtain ⟨q,cmp⟩ := model_profile T leg hub root short A pos arm t w nn tn bound
  have mono : primitive (metricConcentration q w) s ≤ primitive (metricConcentration p w) s :=
    intervalIntegral.integral_mono_on sp.le (metricConcentration_mono q w nn).intervalIntegrable
      (metricConcentration_mono p w nn).intervalIntegrable (fun r hr => cmp r hr.1)
  let C : WeightedChild.Piece (Space R) := ⟨{
    V := Model.V, G := Model.G, tree := Model.tree, root := none, weight := Model.weights A,
    positive := Model.positive A pos, toParent := id, iso := isometry_id
  },⟨s(none,some 0),SimpleGraph.mem_edgeSet .. |>.mpr (starGraph_center_adj (by simp))⟩⟩
  have length : C.val.length = ∑ i, A i := Model.length_eq A
  have baseline := sharp_of_decomposition q (space_geometry R) (weightedDecomposition (Space R))
    C w nn (fun x _ => ⟨q x,rfl⟩) sp (show 2*s ≤ C.val.length by rwa [length])
  change demandMass w*s^2 ≤ C.val.length*primitive (metricConcentration q w) s at baseline
  rw [length] at baseline
  exact baseline.trans (mul_le_mul_of_nonneg_left mono (Finset.sum_nonneg fun i _ => (pos i).le))

end GraphBurning.TripodGain
#print axioms GraphBurning.TripodGain.tripod_sharp
