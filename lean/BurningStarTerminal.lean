import BurningBudgetDiscretization
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic

open MeasureTheory
open GraphBurning.BudgetDiscretization
open scoped BigOperators

namespace GraphBurning.StarTerminal

variable {X : Type*} [Fintype X]

private noncomputable def band (a b : ℝ) : ℝ → ℝ :=
  (Set.Ioc a b).indicator (fun _ => 1)

private theorem band_nonneg (a b r : ℝ) : 0 ≤ band a b r :=
  Set.indicator_nonneg (fun _ _ => zero_le_one) _

private theorem band_integrable (a b : ℝ) : Integrable (band a b) := by
  exact (continuous_const.integrableOn_Ioc (μ := volume) (a := a) (b := b)).integrable_indicator measurableSet_Ioc

private theorem band_integral (a b : ℝ) : (∫ r, band a b r) = max (b-a) 0 := by
  simp [band, integral_indicator_const, Real.volume_real_Ioc]

private noncomputable def tail (τ w : X → ℝ) (t : ℝ) : ℝ :=
  ∑ x, if t < τ x then w x else 0

private theorem ball_bound {Y : Type*} [PseudoMetricSpace Y] (τ : X → Y) (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (r : ℝ) (c : Y) : metricBallMass τ w r c ≤ metricConcentration τ w r := by
  unfold metricConcentration
  apply le_csSup _ (Set.mem_range_self c)
  use ∑ x, w x
  rintro _ ⟨v, rfl⟩
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun x _ _ => hw x)

private theorem trace_tail_bounds (τ w : X → ℝ) (hn : ∀ x, 0 ≤ τ x)
    (hw : ∀ x, 0 ≤ w x) (hs : ∑ x, w x = 1) (r : ℝ) :
    1 - metricConcentration τ w r ≤ tail τ w (2*r) ∧
    2*(1-metricConcentration τ w r) ≤ 1+tail τ w (4*r) := by
  classical
  let c := metricConcentration τ w r
  have h₁ := ball_bound τ w hw r r
  have h₂ := ball_bound τ w hw r (3*r)
  unfold metricBallMass at h₁ h₂
  simp only [Finset.sum_filter, Real.dist_eq] at h₁ h₂
  have one : ∑ x, w x ≤ (∑ x, if |r-τ x| ≤ r then w x else 0) + tail τ w (2*r) := by
    unfold tail
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro x _
    by_cases hx : 2*r < τ x
    · simp [hx]; split <;> linarith [hw x]
    · have hb : |r-τ x| ≤ r := abs_le.mpr ⟨by linarith, by linarith [hn x]⟩
      simp [hx, hb]
  have two : ∑ x, w x ≤ (∑ x, if |r-τ x| ≤ r then w x else 0) +
      (∑ x, if |3*r-τ x| ≤ r then w x else 0) + tail τ w (4*r) := by
    unfold tail
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro x _
    by_cases hx : 4*r < τ x
    · simp only [if_pos hx]
      split <;> split <;> linarith [hw x]
    · simp only [if_neg hx, add_zero]
      by_cases hy : 2*r < τ x
      · have hb : |3*r-τ x| ≤ r := abs_le.mpr ⟨by linarith, by linarith⟩
        rw [if_pos hb]; split <;> linarith [hw x]
      · have hb : |r-τ x| ≤ r := abs_le.mpr ⟨by linarith, by linarith [hn x]⟩
        rw [if_pos hb]; split <;> linarith [hw x]
  rw [hs] at one two
  constructor <;> linarith

private noncomputable def weightedBand (τ w : X → ℝ) (B k : ℝ) (r : ℝ) : ℝ :=
  ∑ x, w x * band (B/k) (τ x/k) r

private theorem weightedBand_integrable (τ w : X → ℝ) (B k : ℝ) :
    Integrable (weightedBand τ w B k) :=
  integrable_finsetSum _ (fun x _ => (band_integrable _ _).const_mul (w x))

private theorem weightedBand_nonneg (τ w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (B k r : ℝ) :
    0 ≤ weightedBand τ w B k r := Finset.sum_nonneg fun x _ =>
  mul_nonneg (hw x) (band_nonneg _ _ _)

private theorem weightedBand_integral (τ w : X → ℝ) (B k : ℝ) (hk : 0 < k) :
    (∫ r, weightedBand τ w B k r) = (∑ x, w x * max (τ x-B) 0)/k := by
  simp only [weightedBand, integral_finsetSum _ (fun x _ => (band_integrable _ _).const_mul (w x)),
    integral_const_mul, band_integral, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  rw [← sub_div]
  by_cases h : 0 ≤ τ x-B
  · rw [max_eq_left h, max_eq_left (div_nonneg h hk.le)]
    ring
  · rw [max_eq_right (le_of_not_ge h), max_eq_right (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) hk.le)]
    simp

private theorem tail_le_weightedBand (τ w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    {B k r : ℝ} (hk : 0 < k) (hr : B/k < r) :
    tail τ w (k*r) ≤ weightedBand τ w B k r := by
  unfold tail weightedBand
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : k*r < τ x
  · have hm : r ∈ Set.Ioc (B/k) (τ x/k) :=
      ⟨hr, (le_div_iff₀ hk).mpr (by linarith)⟩
    simp [hx, band, hm]
  · simpa [hx] using mul_nonneg (hw x) (band_nonneg (B/k) (τ x/k) r)

/-- The integrated concentration deficit of finite nonnegative first-visit times.
The two adjacent intervals of length 2r cover all times up to 4r. -/
theorem trace_deficit (τ w : X → ℝ) (hn : ∀ x, 0 ≤ τ x)
    (hw : ∀ x, 0 ≤ w x) (hs : ∑ x, w x = 1) {B : ℝ} (hb : 0 ≤ B) :
    (∫ r in Set.Ioi 0, 1-metricConcentration τ w r) ≤
      3*B/8 + (5/8)*(∑ x, w x*max (τ x-B) 0) := by
  classical
  let c := metricConcentration τ w
  let f := (Set.Ioi (0 : ℝ)).indicator (fun r => 1-c r)
  let major (r : ℝ) := band 0 (B/4) r + (1/2)*band (B/4) (B/2) r +
    (1/2)*weightedBand τ w B 4 r + weightedBand τ w B 2 r
  have majorInt : Integrable major :=
    (((band_integrable _ _).add ((band_integrable _ _).const_mul _)).add
      ((weightedBand_integrable τ w B 4).const_mul _)).add (weightedBand_integrable τ w B 2)
  have c₀ (r : ℝ) : 0 ≤ c r := by
    obtain ⟨v,hv⟩ := metricConcentration_attained τ w r
    exact (Finset.sum_nonneg (fun x _ => hw x)).trans_eq hv
  have c₁ (r : ℝ) : c r ≤ 1 := by
    obtain ⟨v,hv⟩ := metricConcentration_attained τ w r
    rw [← hs]
    exact hv.ge.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun x _ _ => hw x))
  have point (r : ℝ) : f r ≤ major r := by
    dsimp only [major, f]
    have h₁ := band_nonneg 0 (B/4) r
    have h₂ := band_nonneg (B/4) (B/2) r
    have h₃ := weightedBand_nonneg τ w hw B 4 r
    have h₄ := weightedBand_nonneg τ w hw B 2 r
    by_cases hr : 0 < r
    · rw [Set.indicator_of_mem (show r ∈ Set.Ioi (0 : ℝ) from hr)]
      by_cases hlow : r ≤ B/4
      · have hm : r ∈ Set.Ioc 0 (B/4) := ⟨hr, hlow⟩
        have he : band 0 (B/4) r = 1 := by simp [band, hm]
        linarith [c₀ r]
      · have bound := trace_tail_bounds τ w hn hw hs r
        change 1-c r ≤ _ ∧ 2*(1-c r) ≤ _ at bound
        by_cases hmid : r ≤ B/2
        · have hm : r ∈ Set.Ioc (B/4) (B/2) := ⟨lt_of_not_ge hlow, hmid⟩
          have he : band (B/4) (B/2) r = 1 := by simp [band, hm]
          linarith [bound.2, tail_le_weightedBand τ w hw (by norm_num : (0:ℝ)<4) (lt_of_not_ge hlow)]
        · linarith [bound.1, tail_le_weightedBand τ w hw (by norm_num : (0:ℝ)<2) (lt_of_not_ge hmid)]
    · rw [Set.indicator_of_notMem (show r ∉ Set.Ioi (0 : ℝ) from hr)]
      linarith
  have f₀ (r : ℝ) : 0 ≤ f r := Set.indicator_nonneg (fun x _ => sub_nonneg.mpr (c₁ x)) r
  have bound := integral_mono_of_nonneg (μ := volume) (ae_of_all _ f₀) majorInt (ae_of_all _ point)
  rw [← integral_indicator measurableSet_Ioi]
  change (∫ r, f r) ≤ _
  apply bound.trans
  dsimp only [major]
  have T₁ := band_integrable 0 (B/4)
  have T₂ := (band_integrable (B/4) (B/2)).const_mul (1/2 : ℝ)
  have T₃ := (weightedBand_integrable τ w B 4).const_mul (1/2 : ℝ)
  have T₄ := weightedBand_integrable τ w B 2
  have split₃ := integral_add ((T₁.add T₂).add T₃) T₄
  have split₂ := integral_add (T₁.add T₂) T₃
  have split₁ := integral_add T₁ T₂
  simp only [Pi.add_apply] at split₃ split₂ split₁
  rw [split₃, split₂, split₁]
  simp only [integral_const_mul, band_integral, weightedBand_integral τ w B 4 (by norm_num),
    weightedBand_integral τ w B 2 (by norm_num), sub_zero,
    max_eq_left (by linarith : 0 ≤ B/2-B/4), max_eq_left (by linarith : 0 ≤ B/4)]
  linarith

/-- Using only the interval [0,2r] bounds the integrated deficit by half
the mean first-visit time. This gives the other terminal loss estimate. -/
theorem trace_deficit_half_mean (τ w : X → ℝ) (hn : ∀ x, 0 ≤ τ x)
    (hw : ∀ x, 0 ≤ w x) (hs : ∑ x, w x = 1) :
    (∫ r in Set.Ioi 0, 1-metricConcentration τ w r) ≤ (∑ x, w x*τ x)/2 := by
  classical
  let f := (Set.Ioi (0 : ℝ)).indicator (fun r => 1-metricConcentration τ w r)
  have f₀ (r : ℝ) : 0 ≤ f r := by
    apply Set.indicator_nonneg
    intro x _
    obtain ⟨v,hv⟩ := metricConcentration_attained τ w x
    apply sub_nonneg.mpr
    rw [← hv, ← hs]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun x _ _ => hw x)
  have point (r : ℝ) : f r ≤ weightedBand τ w 0 2 r := by
    by_cases hr : 0 < r
    · rw [show f r = 1-metricConcentration τ w r from Set.indicator_of_mem hr _]
      apply (trace_tail_bounds τ w hn hw hs r).1.trans
      exact tail_le_weightedBand τ w hw (by norm_num) (by simpa using hr)
    · simpa [f, Set.indicator, hr] using weightedBand_nonneg τ w hw 0 2 r
  rw [← integral_indicator measurableSet_Ioi]
  have h := integral_mono_of_nonneg (μ := volume) (ae_of_all _ f₀)
    (weightedBand_integrable τ w 0 2) (ae_of_all _ point)
  change (∫ r, f r) ≤ _
  simpa [weightedBand_integral τ w 0 2 (by norm_num), max_eq_left (hn _)] using h

/-- For a terminal walk, each interval of visit times is covered by the ball at
the image of its midpoint. Summing the local bounds converts equal terminal
masses into the p² factor in the deficit estimate. -/
theorem terminal_trace_sum {I Y : Type*} [Fintype I] [Nonempty I]
    [PseudoMetricSpace Y] (X : I → Type*) [∀ i, Fintype (X i)]
    (τ w : ∀ i, X i → ℝ) (hw : ∀ i x, 0 ≤ w i x)
    (point : (Σ i, X i) → Y) (walk : I → ℝ → Y)
    (trace : ∀ i t x, dist (walk i t) (point ⟨i,x⟩) ≤ |t-τ i x|)
    (r : ℝ) :
    let p : ℝ := Fintype.card I
    let m := metricConcentration point (fun z => w z.1 z.2 / p) r
    (∑ i, metricConcentration (τ i) (w i) r) ≤ p^2*m := by
  classical
  let p : ℝ := Fintype.card I
  let m := metricConcentration point (fun z => w z.1 z.2 / p) r
  have hp : 0 < p := Nat.cast_pos.mpr Fintype.card_pos
  have step (i : I) : metricConcentration (τ i) (w i) r ≤ p*m := by
    obtain ⟨t,ht⟩ := metricConcentration_attained (τ i) (w i) r
    let c := walk i t
    let part (j : I) := ∑ x : X j, if dist c (point ⟨j,x⟩) ≤ r then w j x / p else 0
    have bounds (j : I) : 0 ≤ part j := Finset.sum_nonneg fun x _ => by
      split <;> first | exact div_nonneg (hw _ _) hp.le | exact le_rfl
    have incl : metricBallMass (τ i) (w i) r t / p ≤ part i := by
      unfold metricBallMass part
      simp only [Finset.sum_filter, Finset.sum_div, Real.dist_eq]
      apply Finset.sum_le_sum
      intro x _
      by_cases hx : |t-τ i x| ≤ r
      · simp [hx, (trace i t x).trans hx, c]
      · simp only [if_neg hx, zero_div]
        split <;> first | exact div_nonneg (hw _ _) hp.le | exact le_rfl
    have total : (∑ j, part j) = metricBallMass point (fun z => w z.1 z.2 / p) r c := by
      simp [part, metricBallMass, Finset.sum_filter, Fintype.sum_sigma]
    have maxBall := ball_bound point (fun z => w z.1 z.2 / p)
      (fun z => div_nonneg (hw _ _) hp.le) r c
    have hmass := incl.trans (Finset.single_le_sum (fun j _ => bounds j) (Finset.mem_univ i))
    rw [total] at hmass
    rw [← ht, mul_comm]
    exact (div_le_iff₀ hp).mp (hmass.trans maxBall)
  change _ ≤ p^2*m
  calc
    _ ≤ ∑ _i : I, p*m := Finset.sum_le_sum fun i _ => step i
    _ = p^2*m := by simp [p, nsmul_eq_mul, pow_two, mul_assoc]

/-- If every directed pair has mass at most ψ, and simultaneous activity at level
z gives mass at least 2z, one directed pair saves at least ψ/2. -/
theorem directed_overlap {I : Type*} [Fintype I] [Nonempty I] (α : I → ℝ) (ψ : ℝ)
    (cap : ∀ i, α i ≤ ψ) (allActive : ∀ z, (∀ i, z ≤ α i) → 2*z ≤ ψ) :
    ∑ i, α i ≤ ((Fintype.card I : ℝ) - 1/2)*ψ := by
  classical
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ α Finset.univ_nonempty
  have small := allActive (α j) (fun i => hj i (Finset.mem_univ _))
  have h := Finset.sum_le_sum (s := Finset.univ.erase j) (fun i _ => cap i)
  have hc : (Finset.univ.erase j).card + 1 = Fintype.card I := by
    simpa using Finset.card_erase_add_one (Finset.mem_univ j)
  have hc' : ((Finset.univ.erase j).card : ℝ) + 1 = Fintype.card I := by exact_mod_cast hc
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
  simp only [Finset.sum_const, nsmul_eq_mul] at h
  nlinarith [congrArg (fun z : ℝ => z*ψ) hc']

/-- The gain and the sharper first-visit deficit imply a uniform terminal
skew even when the total tree length is slightly above or below p. -/
theorem terminal_skew_of_estimates {p a b g : ℝ} (hp : 3 ≤ p)
    (close : |a-p| ≤ 1/1000) (hb : 0 ≤ b) (hg : 0 ≤ g)
    (gain : b-(a-p)/p^2 ≤ (1-1/(4*p))*g)
    (loss : b ≤ (3/4)*((a-p)/p^2)+2*g) :
    (b+g)/(30*p) ≤ (1/p+g-b)-1/a := by
  let D := g-b+(a-p)/p^2
  have ppos : 0 < p := by linarith
  have near := abs_le.mp close
  have apos : 0 < a := by linarith
  have h₁ : g/(4*p) ≤ D := by
    rw [show (1-1/(4*p))*g = g-g/(4*p) by ring] at gain
    dsimp [D]; linarith
  have gd : g ≤ 4*p*D := by
    have := (div_le_iff₀ (by positivity : 0 < 4*p)).mp h₁
    linarith
  have dn : 0 ≤ D := (div_nonneg hg (by positivity)).trans h₁
  have bd : b ≤ 3*D+5*g := by dsimp [D]; linarith
  have bg : b+g ≤ 25*p*D := by nlinarith [mul_nonneg (sub_nonneg.mpr hp) dn]
  have pret : -(1/1000)*(b+g) ≤ (a-p)*(g-b) := by
    nlinarith [mul_nonneg (show 0 ≤ a-p+1/1000 by linarith) hg,
      mul_nonneg (show 0 ≤ 1/1000-(a-p) by linarith) hb]
  have slope : a*(b+g) ≤ (1+1/1000)*p*(b+g) := by
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    linarith
  have eqn : a*((1/p+g-b)-1/a) = p*D + (a-p)*(g-b) := by
    dsimp [D]; field_simp; ring
  have enough : a*(b+g) ≤ (30*p)*(p*D + (a-p)*(g-b)) := by
    have base : (39/1000)*(b+g) ≤ p*D+(a-p)*(g-b) := by linarith
    nlinarith [mul_nonneg ppos.le (sub_nonneg.mpr base),
      mul_nonneg ppos.le (show 0 ≤ b+g by linarith)]
  rw [← eqn] at enough
  apply (div_le_iff₀ (by positivity)).mpr
  apply (le_of_mul_le_mul_left (a := a) _ apos)
  linarith

/-- Combine the tour length, off-path lengths and first-visit inequalities.
All quantities are ordinary edge lengths, times, or normalized masses. -/
theorem terminal_skew_of_tour {p a b g hull off deficit thresholds overflow : ℝ}
    (hp : 3 ≤ p) (close : |a-p| ≤ 1/1000) (hb : 0 ≤ b) (hg : 0 ≤ g)
    (outside : off ≤ a-hull)
    (gain : 2*(p-hull)+deficit ≤ p*(2*p-1/2)*g)
    (basicLoss : p^2*b ≤ deficit/2+off)
    (radii : thresholds ≤ 2*(a-p)+2*p^2*g)
    (late : overflow ≤ 2*p^2*g)
    (traceLoss : p^2*b ≤ 3*thresholds/8+5*overflow/8) :
    (b+g)/(30*p) ≤ (1/p+g-b)-1/a := by
  have ppos : 0 < p := by linarith
  apply terminal_skew_of_estimates hp close hb hg
  · apply (le_of_mul_le_mul_left (a := p^2) _ (by positivity))
    field_simp
    nlinarith [outside, gain, basicLoss]
  · apply (le_of_mul_le_mul_left (a := p^2) _ (by positivity))
    field_simp
    nlinarith [radii, late, traceLoss]

#print axioms trace_deficit_half_mean
#print axioms terminal_skew_of_tour
#print axioms terminal_trace_sum
#print axioms trace_deficit
#print axioms directed_overlap
#print axioms terminal_skew_of_estimates

end GraphBurning.StarTerminal
