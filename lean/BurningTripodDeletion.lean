import BurningConcentrationGain

open MeasureTheory Set
open GraphBurning.BudgetDiscretization GraphBurning.ConcentrationReplacement
open GraphBurning.SharpConcentration
open scoped Classical

namespace GraphBurning.TripodGain

variable {X Y Ω : Type*} [Fintype X] [PseudoMetricSpace Y] [Nonempty Y]
variable [MeasurableSpace Ω]

omit [Nonempty Y] in
private theorem ball_le (p : X → Y) (w : X → ℝ) (nn : ∀ x, 0 ≤ w x) (s : ℝ) (z : Y) :
    metricBallMass p w s z ≤ metricConcentration p w s := by
  apply le_csSup _ (Set.mem_range_self z)
  use demandMass w
  rintro _ ⟨y,rfl⟩
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) (fun x _ _ => nn x)

omit [Nonempty Y] in
/-- A fixed finite cover by radius-s balls gives a lower bound for the
concentration at s, uniformly over all distributions of the demand. -/
theorem net_mass {I : Type*} [Fintype I] (p : X → Y) (w : X → ℝ)
    (nn : ∀ x, 0 ≤ w x) (s : ℝ) (c : I → Y)
    (cover : ∀ x, ∃ i, dist (c i) (p x) ≤ s) :
    demandMass w ≤ Fintype.card I * metricConcentration p w s := by
  classical
  calc
    _ ≤ ∑ x, ∑ i : I, (if dist (c i) (p x) ≤ s then w x else 0) := by
      apply Finset.sum_le_sum
      intro x _
      obtain ⟨i,hi⟩ := cover x
      have h := Finset.single_le_sum (s := (Finset.univ : Finset I))
        (f := fun i => if dist (c i) (p x) ≤ s then w x else 0)
        (fun j _ => by split <;> simp [nn]) (Finset.mem_univ i)
      simpa [hi] using h
    _ = ∑ i, metricBallMass p w s (c i) := by
      rw [Finset.sum_comm]
      simp [metricBallMass,Finset.sum_filter]
    _ ≤ ∑ _i : I, metricConcentration p w s :=
      Finset.sum_le_sum fun i _ => ball_le p w nn s (c i)
    _ = _ := by simp

/-- The scalar form of fractional deletion. Surplus coverage on a hub
neighborhood pays for deleting a positive fraction of the selected balls
lying there. Their radii exceed s, so deletion earns concentration at s.
The index measure counts individual balls and need not be a probability. -/
theorem fractional_deletion (μ : Measure Ω) [IsFiniteMeasure μ]
    (p : X → Y) (w : X → ℝ) (nn : ∀ x, 0 ≤ w x)
    (radius : Ω → ℝ) (center : Ω → Y) (near : Finset X) (selected : Set Ω)
    (meas : MeasurableSet selected) (hitMeas : ∀ x, MeasurableSet {z | dist (center z) (p x) ≤ radius z})
    {s ε θ budget : ℝ} (theta : 0 ≤ θ) (theta_one : θ ≤ 1)
    (paid : θ * μ.real selected ≤ ε)
    (surplus : ∀ x, 1 + (if x ∈ near then ε else 0) ≤
      μ.real {z | dist (center z) (p x) ≤ radius z})
    (locality : ∀ z ∈ selected, ∀ x, dist (center z) (p x) ≤ radius z → x ∈ near)
    (large : ∀ z ∈ selected, s ≤ radius z)
    (costInt : Integrable (fun z => metricConcentration p w (radius z)) μ)
    (cost : (∫ z, metricConcentration p w (radius z) ∂μ) ≤ budget) :
    demandMass w + θ * μ.real selected * metricConcentration p w s ≤ budget := by
  classical
  let f := metricConcentration p w
  let b (z : Ω) := metricBallMass p w (radius z) (center z)
  let A (x : X) := {z | dist (center z) (p x) ≤ radius z}
  let N := ∑ x ∈ near, w x
  have hb (z : Ω) : b z = ∑ x, (A x).indicator (fun _ => w x) z := by
    simp [b,metricBallMass,Finset.sum_filter,A,Set.indicator]
  have bInt : Integrable b μ := by
    rw [funext hb]
    exact integrable_finsetSum _ fun x _ => (integrable_const _).indicator (hitMeas x)
  have mean : ∫ z, b z ∂μ = ∑ x, μ.real (A x) * w x := by
    rw [funext hb,integral_finsetSum _ fun x _ => (integrable_const _).indicator (hitMeas x)]
    exact Finset.sum_congr rfl fun x _ => integral_indicator_const _ (hitMeas x)
  have total : demandMass w + ε*N ≤ ∫ z, b z ∂μ := by
    rw [mean]
    calc
      _ = ∑ x, (1+(if x ∈ near then ε else 0))*w x := by
        simp [demandMass,N,add_mul,Finset.sum_add_distrib,ite_mul,
          ← Finset.mul_sum]
      _ ≤ _ := Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (surplus x) (nn x)
  have localMass (z : Ω) (hz : z ∈ selected) : b z ≤ N := by
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun x _ _ => nn x)
    exact fun x hx => locality z hz x (Finset.mem_filter.mp hx).2
  let diff := f s - N
  have gain (z : Ω) : b z + selected.indicator (fun _ => θ*diff) z ≤ f (radius z) := by
    have base := ball_le p w nn (radius z) (center z)
    by_cases hz : z ∈ selected
    · simp only [hz,Set.indicator_of_mem]
      have loc := localMass z hz
      have mono := metricConcentration_mono p w nn (large z hz)
      have h1 := mul_le_mul_of_nonneg_left (show f s-N ≤ f (radius z)-b z by linarith) theta
      have h2 := mul_le_mul_of_nonneg_right theta_one (show 0 ≤ f (radius z)-b z by exact sub_nonneg.mpr base)
      dsimp only [diff]
      linarith
    · simpa [hz] using base
  have compare := integral_mono (bInt.add ((integrable_const _).indicator meas)) costInt gain
  change (∫ z, b z + selected.indicator (fun _ => θ*diff) z ∂μ) ≤ _ at compare
  rw [integral_add bInt ((integrable_const _).indicator meas), integral_indicator_const _ meas] at compare
  have npos : 0 ≤ N := Finset.sum_nonneg fun x _ => nn x
  have reserve := mul_le_mul_of_nonneg_right paid npos
  change (∫ z, b z ∂μ) + μ.real selected * (θ*(f s-N)) ≤ _ at compare
  change demandMass w + θ * μ.real selected * f s ≤ budget
  have algebra : θ * μ.real selected * f s = μ.real selected * (θ * (f s - N)) + θ * μ.real selected * N := by ring
  linarith only [cost, total, compare, reserve, algebra]

/-- Dividing by a fixed covering number converts the radius-s surplus
into a strict uniform coefficient independent of the finite demand. -/
theorem deficit_to_uniform {mass q value L gain k : ℝ}
    (length : 0 < L) (gpos : 0 < gain) (kpos : 0 < k)
    (net : mass ≤ k*value) (budget : mass+gain*value ≤ L*q) :
    mass ≤ (L/(1+gain/k))*q ∧ L/(1+gain/k) < L := by
  have pos : 0 < 1+gain/k := by positivity
  have moment : (1+gain/k)*mass ≤ L*q := by
    have cmp := mul_le_mul_of_nonneg_left net (div_nonneg gpos.le kpos.le)
    calc
      _ = mass+(gain/k)*mass := by ring
      _ ≤ mass+(gain/k)*(k*value) := by linarith only [cmp]
      _ = mass+gain*value := by field_simp
      _ ≤ _ := budget
  constructor
  · rw [div_mul_eq_mul_div,le_div_iff₀ pos]
    linarith only [moment]
  · rw [div_lt_iff₀ pos]
    have h := mul_pos length (div_pos gpos kpos)
    linarith

end GraphBurning.TripodGain
#print axioms GraphBurning.TripodGain.fractional_deletion
#print axioms GraphBurning.TripodGain.deficit_to_uniform
