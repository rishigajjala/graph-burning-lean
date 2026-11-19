import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace GraphBurning.FourthMoment

variable {Ω ι : Type*} [MeasurableSpace Ω] [Finite Ω] [MeasurableSingletonClass Ω]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
private theorem mixed {X Y : Ω → ℝ} (h : IndepFun X Y μ) (m n : ℕ) :
    (∫ w, X w ^ m * Y w ^ n ∂μ) = (∫ w, X w ^ m ∂μ) * ∫ w, Y w ^ n ∂μ := by
  exact h.integral_fun_comp_mul_comp (.of_discrete) (.of_discrete)
    ((continuous_id.pow m).aestronglyMeasurable) ((continuous_id.pow n).aestronglyMeasurable)

private theorem moments_add {X Y : Ω → ℝ} (h : IndepFun X Y μ)
    (hx : ∫ w, X w ∂μ = 0) (hy : ∫ w, Y w ∂μ = 0) :
    (∫ w, (X w + Y w)^2 ∂μ) = (∫ w, X w^2 ∂μ) + (∫ w, Y w^2 ∂μ) ∧
    (∫ w, (X w + Y w)^4 ∂μ) = (∫ w, X w^4 ∂μ) +
      6 * (∫ w, X w^2 ∂μ) * (∫ w, Y w^2 ∂μ) + (∫ w, Y w^4 ∂μ) := by
  have h₁ := mixed h 1 1
  have h₃ := mixed h 3 1
  have h₂ := mixed h 2 2
  have h₄ := mixed h 1 3
  simp only [pow_one, hx, hy, zero_mul, mul_zero] at h₁ h₃ h₄
  constructor
  · simp_rw [show ∀ a b : ℝ, (a+b)^2 = a^2+2*(a*b)+b^2 by intros; ring]
    simp only [integral_add Integrable.of_finite Integrable.of_finite,
      integral_const_mul, h₁, mul_zero, add_zero]
  · simp_rw [show ∀ a b : ℝ, (a+b)^4 =
        a^4+4*(a^3*b)+6*(a^2*b^2)+4*(a*b^3)+b^4 by intros; ring]
    simp only [integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul,
      h₂, h₃, h₄, mul_zero, add_zero]
    ring

/-- The variance sum and the fourth moment of a finite sum of independent
centered variables with a common bound on absolute value. -/
theorem centered_sum_moments (X : ι → Ω → ℝ) (h : iIndepFun X μ)
    (centered : ∀ i, ∫ w, X i w ∂μ = 0) (B : ℝ) (bound : ∀ i w, |X i w| ≤ B)
    (s : Finset ι) :
    let V := ∑ i ∈ s, ∫ w, (X i w)^2 ∂μ
    (∫ w, (∑ i ∈ s, X i w)^2 ∂μ) = V ∧
    (∫ w, (∑ i ∈ s, X i w)^4 ∂μ) ≤ 3 * V^2 + B^2 * V := by
  classical
  dsimp only
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    let Y := fun w => ∑ j ∈ s, X j w
    have hind : IndepFun (X i) Y μ := by
      have he : (∑ j ∈ s, X j) = Y := by ext w; simp [Y, Finset.sum_apply]
      rw [← he]
      exact
        (h.indepFun_finsetSum_of_notMem (fun _ => .of_discrete) hi).symm
    have hy : ∫ w, Y w ∂μ = 0 := by
      simp [Y, integral_finsetSum, Integrable.of_finite, centered]
    have step := moments_add hind (centered i) hy
    have one : (∫ w, X i w ^ 4 ∂μ) ≤ B^2 * (∫ w, X i w ^ 2 ∂μ) := by
      rw [← integral_const_mul]
      apply integral_mono Integrable.of_finite Integrable.of_finite
      intro w
      have hb := abs_le.mp (bound i w)
      have hs : (X i w)^2 ≤ B^2 := by nlinarith [mul_nonneg (by linarith : 0 ≤ B-X i w) (by linarith : 0 ≤ B+X i w)]
      nlinarith [mul_nonneg (sq_nonneg (X i w)) (sub_nonneg.mpr hs)]
    simp only [Finset.sum_insert hi]
    change (∫ w, (X i w + Y w)^2 ∂μ) = _ ∧ (∫ w, (X i w + Y w)^4 ∂μ) ≤ _
    change (∫ w, Y w ^ 2 ∂μ) = _ ∧ (∫ w, Y w ^ 4 ∂μ) ≤ _ at ih
    rw [step.1, step.2, ih.1]
    exact ⟨rfl, by nlinarith [ih.2, sq_nonneg (∫ w, X i w ^ 2 ∂μ)]⟩

/-- For bounded nonnegative counts, the mean controls the variance sum.
The same fourth-moment estimate applies to total, upper-tail and lower-tail counts. -/
theorem bounded_count_moments (X : ι → Ω → ℝ) (h : iIndepFun X μ)
    {B : ℝ} (bounds : ∀ i w, X i w ∈ Set.Icc 0 B) (s : Finset ι) :
    let m := ∑ i ∈ s, ∫ w, X i w ∂μ
    let Y := fun w => (∑ i ∈ s, X i w)-m
    ∃ V : ℝ, 0 ≤ V ∧ V ≤ B*m ∧ (∫ w, Y w ∂μ) = 0 ∧
      (∫ w, Y w ^ 2 ∂μ) = V ∧ (∫ w, Y w ^ 4 ∂μ) ≤ 3*V^2+B^2*V := by
  classical
  let e := fun i => ∫ w, X i w ∂μ
  let Z := fun i w => X i w-e i
  have ez (i : ι) : 0 ≤ e i := integral_nonneg fun w => (bounds i w).1
  have eB (i : ι) : e i ≤ B := by
    simpa [e] using integral_mono (μ := μ) (f := X i) (g := fun _ => B)
      Integrable.of_finite Integrable.of_finite (fun w => (bounds i w).2)
  have hZ : iIndepFun Z μ := h.comp (fun i x => x-e i) (fun _ => measurable_id.sub_const _)
  have cent (i : ι) : ∫ w, Z i w ∂μ = 0 := by
    simp [Z, e, integral_sub Integrable.of_finite Integrable.of_finite]
  have zb (i : ι) (w : Ω) : |Z i w| ≤ B := by
    rw [abs_le]
    dsimp [Z]
    constructor <;> linarith [(bounds i w).1, (bounds i w).2, ez i, eB i]
  have var (i : ι) : (∫ w, (Z i w)^2 ∂μ) ≤ B*e i := by
    have aux : (∫ w, (X i w)^2 ∂μ) ≤ B*e i := by
      rw [← integral_const_mul]
      apply integral_mono Integrable.of_finite Integrable.of_finite
      intro w
      nlinarith [mul_nonneg (bounds i w).1 (sub_nonneg.mpr (bounds i w).2)]
    have expand (w : Ω) : (Z i w)^2 = (X i w)^2 - (2*e i)*X i w + (e i)^2 := by
      dsimp [Z]; ring
    simp_rw [expand]
    rw [integral_add Integrable.of_finite Integrable.of_finite,
      integral_sub Integrable.of_finite Integrable.of_finite, integral_const_mul]
    simp only [integral_const, probReal_univ, one_smul]
    change _ - 2 * e i * e i + e i ^ 2 ≤ _
    nlinarith [sq_nonneg (e i)]
  let V := ∑ i ∈ s, ∫ w, (Z i w)^2 ∂μ
  let m := ∑ i ∈ s, e i
  have v₀ : 0 ≤ V := Finset.sum_nonneg fun i _ => integral_nonneg fun _ => sq_nonneg _
  have v₁ : V ≤ B*m := by
    dsimp [V, m]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => var i
  refine ⟨V, v₀, v₁, ?_⟩
  change (∫ w, (∑ i ∈ s, X i w)-m ∂μ) = 0 ∧
    (∫ w, ((∑ i ∈ s, X i w)-m)^2 ∂μ) = V ∧
    (∫ w, ((∑ i ∈ s, X i w)-m)^4 ∂μ) ≤ 3*V^2+B^2*V
  have shift (w : Ω) : (∑ i ∈ s, X i w)-m = ∑ i ∈ s, Z i w := by
    simp [Z, m, Finset.sum_sub_distrib]
  simp_rw [shift]
  refine ⟨?_, centered_sum_moments Z hZ cent B zb s⟩
  simp [integral_finsetSum, Integrable.of_finite, cent]

/-- The fourth central moment in terms of the sum of the individual means. -/
theorem bounded_count_fourth (X : ι → Ω → ℝ) (h : iIndepFun X μ)
    {B : ℝ} (bounds : ∀ i w, X i w ∈ Set.Icc 0 B) (s : Finset ι) :
    let m := ∑ i ∈ s, ∫ w, X i w ∂μ
    (∫ w, ((∑ i ∈ s, X i w)-m)^4 ∂μ) ≤ 3*B^2*m^2 + B^3*m := by
  obtain ⟨V, v₀, v₁, _, _, est⟩ := bounded_count_moments X h bounds s
  let m := ∑ i ∈ s, ∫ w, X i w ∂μ
  change V ≤ B*m at v₁
  change (∫ w, ((∑ i ∈ s, X i w)-m)^4 ∂μ) ≤ 3*V^2+B^2*V at est
  change (∫ w, ((∑ i ∈ s, X i w)-m)^4 ∂μ) ≤ 3*B^2*m^2+B^3*m
  nlinarith [sq_le_sq' (by linarith : -(B*m) ≤ V) v₁, mul_nonneg (sq_nonneg B) (sub_nonneg.mpr v₁)]

/-- Markov's inequality for an event with a fourth-power deviation. Both strict
and weak threshold events can be included via the pointwise hypothesis. -/
theorem event_mass_mul_fourth_le {X : Ω → ℝ} {A : Set Ω} {d : ℝ}
    (gap : ∀ w ∈ A, d^4 ≤ (X w)^4) :
    d^4 * μ.real A ≤ ∫ w, (X w)^4 ∂μ := by
  have inc : A ⊆ {w | d^4 ≤ (X w)^4} := gap
  exact (mul_le_mul_of_nonneg_left (measureReal_mono inc) (by positivity)).trans
    (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => by positivity)
      Integrable.of_finite (d^4))

/-- A centered bounded-count sum has fixed probability of lying within
four group bounds above its mean, independently of its variance. -/
theorem total_count_lower_mass {X : Ω → ℝ} {B V : ℝ} (hB : 0 < B)
    (mean : ∫ w, X w ∂μ = 0) (var : (∫ w, (X w)^2 ∂μ) = V)
    (fourth : (∫ w, (X w)^4 ∂μ) ≤ 3*V^2+B^2*V) :
    1/32 ≤ μ.real {w | X w ≤ 4*B} := by
  classical
  let A := {w | X w ≤ 4*B}
  let I := A.indicator (fun _ => (1 : ℝ))
  have mass : (∫ w, I w ∂μ) = μ.real A := by
    exact integral_indicator_one ((Set.toFinite A).measurableSet)
  change 1/32 ≤ μ.real A
  by_cases small : V ≤ B^2
  · have point (w : Ω) : (4*B)^2 ≤ (X w)^2 + (4*B)^2*I w := by
      by_cases hw : w ∈ A
      · simp [I, Set.indicator_of_mem hw, sq_nonneg]
      · have hx : 4*B < X w := lt_of_not_ge hw
        simp only [I, Set.indicator_of_notMem hw, mul_zero, add_zero]
        exact pow_le_pow_left₀ (by positivity) hx.le 2
    have avg := integral_mono (μ := μ) Integrable.of_finite Integrable.of_finite point
    simp only [integral_const, probReal_univ, one_smul,
      integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul, mass, var] at avg
    by_contra! contra
    nlinarith [mul_pos (sq_pos_of_pos hB) (sub_pos.mpr contra)]
  · let r := Real.sqrt V
    have vpos : 0 < V := lt_of_le_of_lt (sq_nonneg B) (lt_of_not_ge small)
    have rsq : r^2 = V := Real.sq_sqrt vpos.le
    have rpos : 0 ≤ r := Real.sqrt_nonneg _
    have point (w : Ω) : (8*r^2)*(X w)^2 ≤
        (X w)^4 + (16*r^3)*X w + (128*r^4)*I w := by
      by_cases hw : w ∈ A
      · simp only [I, Set.indicator_of_mem hw, mul_one]
        nlinarith [sq_nonneg ((X w)^2-8*r^2),
          mul_nonneg (sq_nonneg r) (sq_nonneg (X w+r)),
          sq_nonneg (r^2)]
      · have hx : 4*B < X w := lt_of_not_ge hw
        simp only [I, Set.indicator_of_notMem hw, mul_zero, add_zero]
        have xpos : 0 ≤ X w := by linarith
        nlinarith [mul_nonneg xpos (mul_nonneg (sq_nonneg (X w-2*r)) (by linarith : 0 ≤ X w + 4*r)),
          mul_nonneg (sq_nonneg r) (sq_nonneg (X w))]
    have avg := integral_mono (μ := μ) Integrable.of_finite Integrable.of_finite point
    simp only [integral_add Integrable.of_finite Integrable.of_finite,
      integral_const_mul, mass, var, mean, mul_zero, add_zero, rsq,
      show r^4 = V^2 by rw [← rsq]; ring] at avg
    by_contra! contra
    nlinarith [mul_pos (sq_pos_of_pos vpos) (sub_pos.mpr contra),
      mul_nonneg vpos.le (sub_nonneg.mpr (lt_of_not_ge small).le)]

/-- The total count of independent bounded groups satisfies the one-sided
bound used to select a simultaneous outcome for all thresholds. -/
theorem bounded_total_count_lower_mass (X : ι → Ω → ℝ) (h : iIndepFun X μ)
    {B : ℝ} (hB : 0 < B) (bounds : ∀ i w, X i w ∈ Set.Icc 0 B) (s : Finset ι) :
    let m := ∑ i ∈ s, ∫ w, X i w ∂μ
    1/32 ≤ μ.real {w | (∑ i ∈ s, X i w) ≤ m+4*B} := by
  obtain ⟨V, _, _, mean, var, fourth⟩ := bounded_count_moments X h bounds s
  simpa only [sub_le_iff_le_add, add_comm] using total_count_lower_mass hB mean var fourth

/-- A threshold with margin at least γn and mean at most 2d/γ has
a summable exceptional probability. The same estimate works for both tails. -/
theorem threshold_mass {X : Ω → ℝ} {A : Set Ω} {B m d γ n : ℝ}
    (b : 0 ≤ B) (hm : 0 ≤ m) (g : 0 < γ) (hn : 1 ≤ n)
    (margin : γ*n ≤ d) (meanRatio : γ*m ≤ 2*d)
    (gap : ∀ w ∈ A, d^4 ≤ (X w)^4)
    (fourth : (∫ w, (X w)^4 ∂μ) ≤ 3*B^2*m^2+B^3*m) :
    μ.real A ≤ (12*B^2+2*B^3)/(γ^4*n^2) := by
  have npos : 0 < n := by linarith
  have dpos : 0 < d := (mul_pos g npos).trans_le margin
  have mk := (event_mass_mul_fourth_le gap).trans fourth
  apply (le_div_iff₀ (by positivity)).mpr
  have rat : m ≤ 2*d/γ := (le_div_iff₀ g).mpr (by linarith)
  have upper : μ.real A ≤ (3*B^2*(2*d/γ)^2+B^3*(2*d/γ))/d^4 := by
    apply (le_div_iff₀ (by positivity)).mpr
    rw [mul_comm]
    exact mk.trans (add_le_add (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hm rat 2) (by positivity)) (mul_le_mul_of_nonneg_left rat (by positivity)))
  have den₂ : (γ*n)^2 ≤ d^2 := pow_le_pow_left₀ (by positivity) margin 2
  have den₃ : γ^3*n^2 ≤ d^3 := by
    calc
      γ^3*n^2 ≤ (γ*n)^3 := by nlinarith [mul_nonneg (by positivity : 0 ≤ γ^3*n^2) (sub_nonneg.mpr hn)]
      _ ≤ d^3 := pow_le_pow_left₀ (by positivity) margin 3
  calc
    μ.real A * (γ^4*n^2) ≤ ((3*B^2*(2*d/γ)^2+B^3*(2*d/γ))/d^4) * (γ^4*n^2) :=
      mul_le_mul_of_nonneg_right upper (by positivity)
    _ = (12*B^2)*((γ*n)^2/d^2)+(2*B^3)*(γ^3*n^2/d^3) := by field_simp; ring
    _ ≤ (12*B^2)*1+(2*B^3)*1 := add_le_add
      (mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr den₂) (by positivity))
      (mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr den₃) (by positivity))
    _ = _ := by ring

#print axioms bounded_count_fourth
#print axioms bounded_total_count_lower_mass
#print axioms threshold_mass

end GraphBurning.FourthMoment
