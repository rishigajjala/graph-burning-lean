import BurningBoundedTreeLimit
import BurningUniformWeightStability
import BurningLinearStarBudget

namespace GraphBurning.LimitTransport

open SimpleGraph Filter Finset Set GraphBurning.MetricRealization GraphBurning.StarOverlap
open GraphBurning.SharpConcentration GraphBurning.StarStability GraphBurning.BudgetDiscretization
open GraphBurning.LinearStarBudget
open scoped Topology Classical

/-- A uniform lower bound for the scale-one concentration integral of
every finite probability demand, allowing sites anywhere in the metric space. -/
def UniformFloor (Y : Type*) [PseudoMetricSpace Y] (κ : ℝ) : Prop :=
  ∀ n (s : Fin n→Y) (w : Fin n→ℝ), (∀ x,0≤w x) → demandMass w=1 →
    κ≤J (metricConcentration s w) 0 1

theorem concentration_reindex {X W Y : Type*} [Fintype X] [Fintype W] [PseudoMetricSpace Y]
    (e : W ≃ X) (s : X→Y) (w : X→ℝ) :
    metricConcentration (s ∘ e) (w ∘ e)=metricConcentration s w := by
  classical
  funext r
  unfold metricConcentration
  congr 2
  funext c
  simp only [metricBallMass,sum_filter,Function.comp_apply]
  exact e.sum_comp (fun x => if dist c (s x)≤r then w x else 0)

theorem UniformFloor.test {X Y : Type*} [Fintype X] [PseudoMetricSpace Y] {κ : ℝ}
    (H : UniformFloor Y κ) (s : X→Y) (w : X→ℝ) (nn : ∀ x,0≤w x) (unit : demandMass w=1) :
    κ≤J (metricConcentration s w) 0 1 := by
  let e := (Fintype.equivFin X).symm
  have mass : demandMass (w ∘ e)=1 := (e.sum_comp w).trans unit
  have val := H _ (s ∘ e) (w ∘ e) (fun i => nn _) mass
  rwa [concentration_reindex] at val

/-- If a common coordinate set parametrizes all sites of the original
tree, a distortion of at most E reduces the limit's uniform integral
bound by at most E/2. Repeated sites and interior sites are allowed. -/
theorem floor_of_coordinates {A X Y : Type*} [PseudoMetricSpace X] [Nonempty X]
    [PseudoMetricSpace Y] [Nonempty Y] (tree : TreeGeometry X) (old : A→X) (limit : A→Y)
    (onto : Function.Surjective old) {E κ : ℝ} (en : 0≤E) (small : E≤2)
    (distortion : ∀ a b,dist (old a) (old b)-dist (limit a) (limit b)≤E)
    (test : UniformFloor Y κ) : UniformFloor X (κ-E/2) := by
  intro n site w wn unit
  choose coord coordEq using fun i => onto (site i)
  let moved := limit ∘ coord
  have comp (i j : Fin n) : dist (site i) (site j)≤dist (moved i) (moved j)+2*(E/2) := by
    have h := distortion (coord i) (coord j)
    rw [coordEq,coordEq] at h
    dsimp [moved]; linarith
  have loss := concentration_loses_at_most tree site moved w wn (by linarith : 0≤E/2) (by linarith) comp
  rw [unit,mul_one] at loss
  linarith only [loss,test n moved w wn unit]

/-- A strict gain at the limit gives fixed positive slack on every
sufficiently late piece. The same index threshold works for all finite
site lists and all probability weights on each late piece. -/
theorem eventual_gain {A : ℕ→Type*} {Y : Type*} [PseudoMetricSpace Y] [Nonempty Y]
    {X : ℕ→Type*} [∀ j,PseudoMetricSpace (X j)] [∀ j,Nonempty (X j)]
    (tree : ∀ j,TreeGeometry (X j)) (old : ∀ j,A j→X j) (limit : ∀ j,A j→Y)
    (onto : ∀ j,Function.Surjective (old j)) {err len : ℕ→ℝ} {L b : ℝ}
    (nn : ∀ j,0≤err j) (converge : Tendsto err atTop (𝓝 0))
    (lengths : Tendsto len atTop (𝓝 L))
    (distortion : ∀ j a c,|dist (old j a) (old j c)-dist (limit j a) (limit j c)|≤err j)
    (bp : 0<b) (gain : b<L) (test : UniformFloor Y (1/b)) :
    ∃ η : ℝ,0<η ∧ ∀ᶠ j in atTop,
      (0<len j-η ∧ UniformFloor (X j) (1/(len j-η))) := by
  let mid := (L+b)/2
  have bm : b<mid := by dsimp [mid]; linarith
  have mp := bp.trans bm
  have slack : 0<1/b-1/mid := sub_pos.mpr (one_div_lt_one_div_of_lt bp bm)
  let η := (L-b)/4
  have ep : 0<η := by dsimp [η]; linarith
  have limitGap : mid+η<L := by dsimp [mid,η]; linarith
  refine ⟨η,ep,?_⟩
  filter_upwards [converge.eventually_lt_const (show 0<(2:ℝ) by norm_num),
    converge.eventually_lt_const (show 0<2*(1/b-1/mid) by positivity),
    lengths.eventually_const_lt limitGap] with j small allowance room
  have room' : mid<len j-η := by linarith
  have late := floor_of_coordinates (tree j) (old j) (limit j) (onto j) (nn j) small.le
    (fun a c => (abs_le.mp (distortion j a c)).2) test
  refine ⟨mp.trans room',?_⟩
  intro n s w wn unit
  have l := late n s w wn unit
  have inv := one_div_lt_one_div_of_lt mp room'
  linarith

/-- In particular the ordinary coefficient of any chosen vertex or
interior site family has a uniform positive deficit below piece length. -/
theorem eventual_deficit {X : ℕ→Type*} [∀ j,PseudoMetricSpace (X j)] {len : ℕ→ℝ}
    {η : ℝ} (gain : ∀ᶠ j in atTop,0<len j-η ∧ UniformFloor (X j) (1/(len j-η)))
    {D : ℕ→Type*} [∀ j,Fintype (D j)] (sites : ∀ j,D j→X j) :
    ∀ᶠ j in atTop,η≤len j-coefficient (sites j) := by
  filter_upwards [gain] with j h
  apply le_sub_iff_add_le.mpr
  have c : coefficient (sites j)≤len j-η := by
    apply coefficient_le _ h.1.le
    intro w wn unit
    have integral := h.2.test (sites j) w wn unit
    linarith only [(div_le_iff₀ h.1).mp integral,mul_comm (J (metricConcentration (sites j) w) 0 1) (len j-η)]
  linarith

end GraphBurning.LimitTransport
