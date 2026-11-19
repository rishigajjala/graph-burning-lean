import Mathlib.Probability.ConditionalProbability
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory

namespace GraphBurning

/-- The tradeoff between the count lost on discarded outcomes and the increase in
a conditional tail has a factor of the distance to the nearer endpoint. -/
private theorem conditioning_tail_arithmetic {a A B d t h f n y : ℝ}
    (ha : 0 ≤ a) (haA : a ≤ A) (hAB : A < B) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hd : 0 ≤ d) (hd' : d ≤ 1) (hh : 0 ≤ h) (hn : 0 ≤ n) (hy : y ≤ n)
    (form : f = a*(1-t)-d*a*min t (1-t)) (hf : 0 ≤ f)
    (count : n + h*(B-a) ≤ a) (tail : y ≤ (1+h)*f) :
    n ≤ a ∧ y ≤ f + (2*A/(B-A))*a*min t (1-t) := by
  have den : 0 < B-A := sub_pos.mpr hAB
  have mpos : 0 ≤ min t (1-t) := le_min ht (sub_nonneg.mpr ht')
  have hA : 0 ≤ A := ha.trans haA
  have shift : 0 ≤ h*(B-a) := mul_nonneg hh (by linarith)
  refine ⟨by linarith, ?_⟩
  have correction : 0 ≤ (2*A/(B-A))*a*min t (1-t) := by positivity
  by_cases low : y ≤ f
  · linarith
  have bal : h*(B-A) ≤ h*(B-a) := mul_le_mul_of_nonneg_left (by linarith) hh
  have highOdds : h*(B-A) ≤ A := by linarith only [hn, count, bal, haA]
  have dle : d*(a*min t (1-t)) ≤ 1*(a*min t (1-t)) :=
    mul_le_mul_of_nonneg_right hd' (mul_nonneg ha mpos)
  have mle : a*min t (1-t) ≤ a*t := mul_le_mul_of_nonneg_left (min_le_left ..) ha
  have diff : a-f ≤ 2*a*t := by nlinarith [dle, mle]
  have lowOdds : h*(B-A) ≤ 2*a*t := by linarith
  have fhi : f ≤ a*(1-t) := by
    nlinarith [mul_nonneg (mul_nonneg hd ha) mpos]
  have fA : f ≤ A := by nlinarith [mul_nonneg ha ht]
  have excess : (y-f)*(B-A) ≤ (h*(B-A))*f := by
    have e : y-f ≤ h*f := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right e den.le]
  have bound : (y-f)*(B-A) ≤ (2*A)*a*min t (1-t) := by
    by_cases split : t ≤ 1-t
    · rw [min_eq_left split]
      calc
        _ ≤ (h*(B-A))*f := excess
        _ ≤ (2*a*t)*A := mul_le_mul lowOdds fA hf (by positivity)
        _ = _ := by ring
    · rw [min_eq_right (by linarith)]
      calc
        _ ≤ (h*(B-A))*f := excess
        _ ≤ A*(a*(1-t)) := mul_le_mul highOdds fhi hf hA
        _ ≤ _ := by nlinarith [mul_nonneg hA (mul_nonneg ha (sub_nonneg.mpr ht'))]
  have quotient := (le_div_iff₀ den).2 bound
  calc
    y = f+(y-f) := by ring
    _ ≤ f+((2*A)*a*min t (1-t))/(B-A) := by linarith
    _ = _ := by ring

/-- An integrable request count remains integrable after conditioning on a nonnull event. -/
theorem integrable_conditioned_cover {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Set Ω} {Z : Ω → ℝ} (intZ : Integrable Z μ) (positive : μ S ≠ 0) :
    Integrable Z (ProbabilityTheory.cond μ S) :=
  intZ.integrableOn.smul_measure (by simpa using positive)

private theorem mass_mul_cond_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (S : Set Ω) (Z : Ω → ℝ) (mass : 0 < μ.real S) :
    μ.real S * (∫ w, Z w ∂(cond μ S)) = ∫ w in S, Z w ∂μ := by
  rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
  change μ.real S * ((μ.real S)⁻¹ * _) = _
  rw [← mul_assoc, mul_inv_cancel₀ mass.ne', one_mul]

/-- Conditioning a cover on the event that at most B balls are used gives a probability
measure supported on this event. The conditional average count stays at most a, and the
strict-tail allowance increases by a multiple of min(t,1-t). The outcome space may be
infinite and the initial count need not be bounded. -/
theorem condition_cover_at {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (N H : Ω → ℝ) (a A B d t : ℝ)
    (measN : Measurable N) (intN : Integrable N μ) (intH : Integrable H μ)
    (counts : ∀ w, 0 ≤ H w ∧ H w ≤ N w)
    (meanN : (∫ w, N w ∂μ) ≤ a) (haA : a ≤ A) (hAB : A < B)
    (hd : 0 ≤ d) (hd' : d ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (tail : (∫ w, H w ∂μ) ≤ a*(1-t)-d*a*min t (1-t)) :
    let S := {w | N w ≤ B}
    let ν := cond μ S
    0 < μ.real S ∧ IsProbabilityMeasure ν ∧ (∀ᵐ w ∂ν, N w ≤ B) ∧
      (∫ w, N w ∂ν) ≤ a ∧
      (∫ w, H w ∂ν) ≤ a*(1-t)-d*a*min t (1-t)+(2*A/(B-A))*a*min t (1-t) := by
  let S := {w | N w ≤ B}
  let ν := cond μ S
  let q := μ.real S
  let v := μ.real Sᶜ
  let f := a*(1-t)-d*a*min t (1-t)
  have hS : MeasurableSet S := measurableSet_le measN measurable_const
  have probs : q+v = 1 := (measureReal_add_measureReal_compl hS).trans probReal_univ
  have nonnegN (w : Ω) : 0 ≤ N w := (counts w).1.trans (counts w).2
  have ha : 0 ≤ a := (integral_nonneg nonnegN).trans meanN
  have hq0 : 0 ≤ q := measureReal_nonneg
  have hv : 0 ≤ v := measureReal_nonneg
  have discarded : v*B ≤ ∫ w in Sᶜ, N w ∂μ := by
    have bound := setIntegral_mono_on (μ := μ) (f := fun _ => B) (g := N)
      (integrable_const B).integrableOn intN.integrableOn hS.compl
      (fun w hw => le_of_not_ge (show ¬ N w ≤ B from hw))
    simpa only [setIntegral_const, smul_eq_mul] using bound
  have budget : (∫ w in S, N w ∂μ) + v*B ≤ a := calc
    _ ≤ (∫ w in S, N w ∂μ) + ∫ w in Sᶜ, N w ∂μ := by linarith
    _ = ∫ w, N w ∂μ := integral_add_compl hS intN
    _ ≤ a := meanN
  have hq : 0 < q := by
    by_contra! zero
    have one : v = 1 := by linarith
    rw [one, one_mul] at budget
    linarith [setIntegral_nonneg (μ := μ) hS (fun w _ => nonnegN w)]
  change 0 < q ∧ IsProbabilityMeasure ν ∧ (∀ᵐ w ∂ν, N w ≤ B) ∧ _
  refine ⟨hq, cond_isProbabilityMeasure ((measureReal_ne_zero_iff (measure_ne_top μ S)).mp hq.ne'),
    ae_cond_mem hS, ?_⟩
  let h := v / q
  let n := ∫ w, N w ∂ν
  let y := ∫ w, H w ∂ν
  have odds : q*h = v := by dsimp [h]; field_simp
  have normN : q*n = ∫ w in S, N w ∂μ := mass_mul_cond_integral μ S N hq
  have normH : q*y = ∫ w in S, H w ∂μ := mass_mul_cond_integral μ S H hq
  have hn : 0 ≤ n := integral_nonneg nonnegN
  have hy : y ≤ n := by
    apply (mul_le_mul_iff_right₀ hq).mp
    rw [normN,normH]
    exact setIntegral_mono_on intH.integrableOn intN.integrableOn hS (fun w _ => (counts w).2)
  have fullTail : (∫ w in S, H w ∂μ) ≤ f :=
    (setIntegral_le_integral intH (Filter.Eventually.of_forall fun w => (counts w).1)).trans tail
  have cn : n+h*(B-a) ≤ a := by
    apply (mul_le_mul_iff_right₀ hq).mp
    calc
      q*(n+h*(B-a)) = q*n+(q*h)*(B-a) := by ring
      _ ≤ a-v*a := by rw [normN,odds]; nlinarith
      _ = q*a := by nlinarith [congrArg (fun z : ℝ => z*a) probs]
  have cy : y ≤ (1+h)*f := by
    apply (mul_le_mul_iff_right₀ hq).mp
    calc
      q*y = ∫ w in S, H w ∂μ := normH
      _ ≤ f := fullTail
      _ = q*((1+h)*f) := by
        have one : q*(1+h) = 1 := by linarith [show q*(1+h)=q+q*h by ring]
        rw [← mul_assoc, one, one_mul]
  apply conditioning_tail_arithmetic ha haA hAB ht ht' hd hd' (div_nonneg hv hq.le) hn hy rfl
    ((integral_nonneg fun w => (counts w).1).trans tail) cn cy

/-- One conditioning event works simultaneously at all real radius thresholds. -/
theorem condition_cover {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (N : Ω → ℝ) (H : ℝ → Ω → ℝ) (a A B d : ℝ)
    (measN : Measurable N) (intN : Integrable N μ)
    (meanN : (∫ w, N w ∂μ) ≤ a) (haA : a ≤ A) (hAB : A < B)
    (hd : 0 ≤ d) (hd' : d ≤ 1)
    (assumptions : ∀ t ∈ Set.Icc (0 : ℝ) 1, Integrable (H t) μ ∧
      (∀ w, 0 ≤ H t w ∧ H t w ≤ N w) ∧
      (∫ w, H t w ∂μ) ≤ a*(1-t)-d*a*min t (1-t)) :
    let S := {w | N w ≤ B}
    let ν := ProbabilityTheory.cond μ S
    0 < μ.real S ∧ IsProbabilityMeasure ν ∧ (∀ᵐ w ∂ν, N w ≤ B) ∧
      (∫ w, N w ∂ν) ≤ a ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (∫ w, H t w ∂ν) ≤ a*(1-t)-d*a*min t (1-t)+(2*A/(B-A))*a*min t (1-t) := by
  have atThreshold (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :=
    condition_cover_at μ N (H t) a A B d t measN intN (assumptions t ht).1
      (assumptions t ht).2.1 meanN haA hAB hd hd' ht.1 ht.2 (assumptions t ht).2.2
  have atZero := atThreshold 0 ⟨le_rfl,zero_le_one⟩
  exact ⟨atZero.1,atZero.2.1,atZero.2.2.1,atZero.2.2.2.1,
    fun t ht => (atThreshold t ht).2.2.2.2⟩

end GraphBurning
