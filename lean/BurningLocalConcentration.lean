import BurningConcentrationReplacement
import BurningFiniteTreeDemand
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open MeasureTheory Set
open scoped BigOperators

namespace GraphBurning.ConcentrationReplacement

noncomputable def primitive (f : ℝ → ℝ) (r : ℝ) := ∫ x in (0 : ℝ)..r, f x

theorem primitive_sub {f : ℝ → ℝ} (h : ∀ a b, IntervalIntegrable f volume a b)
    (a b : ℝ) : primitive f b - primitive f a = ∫ x in a..b, f x := by
  unfold primitive
  linarith [intervalIntegral.integral_add_adjacent_intervals (h 0 a) (h a b)]

/-- An average of scalar two-ball coverage inequalities. The two radius
coordinates traverse their full intervals in opposite directions. -/
theorem two_interval_averages {f : ℝ → ℝ} (h : ∀ a b, IntervalIntegrable f volume a b)
    {mass A C r : ℝ} (ca : C < A) (ar : A < r)
    (covers : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      mass ≤ f (A - (A-C)*t) + f (A + (r-A)*t)) :
    mass ≤ (primitive f A-primitive f C)/(A-C) +
      (primitive f r-primitive f A)/(r-A) := by
  have dc : A-C ≠ 0 := sub_ne_zero.mpr (ne_of_gt ca)
  have dr : r-A ≠ 0 := sub_ne_zero.mpr (ne_of_gt ar)
  have low : IntervalIntegrable (fun t => f (A - (A-C)*t)) volume 0 1 := by
    have h' := ((h A C).comp_sub_left A).comp_mul_left (c := A-C)
    simpa [dc] using h'
  have high : IntervalIntegrable (fun t => f (A + (r-A)*t)) volume 0 1 := by
    have h' := ((h A r).comp_add_left A).comp_mul_left (c := r-A)
    simpa [dr] using h'
  have compare := intervalIntegral.integral_mono_on zero_le_one
    (intervalIntegrable_const (c := mass)) (low.add high)
    (fun t ht => covers t ht.1 ht.2)
  rw [intervalIntegral.integral_add low high] at compare
  rw [intervalIntegral.integral_comp_sub_mul f dc A,
    intervalIntegral.integral_comp_add_mul f dr A] at compare
  rw [primitive_sub h C A, primitive_sub h A r]
  have hC : A-(A-C)*1 = C := by ring
  have hr : A+(r-A)*1 = r := by ring
  rw [hC,hr] at compare
  simpa [div_eq_mul_inv, mul_comm] using compare

/-- A one-ball cover at every radius in an interval gives its scalar budget. -/
theorem single_interval_average {f : ℝ → ℝ} (h : ∀ a b, IntervalIntegrable f volume a b)
    {mass S r : ℝ} (rs : S ≤ r) (cover : ∀ x ≥ S, mass ≤ f x) :
    mass*(r-S) ≤ primitive f r-primitive f S := by
  rw [primitive_sub h S r]
  have cmp := intervalIntegral.integral_mono_on rs
    (intervalIntegrable_const (c := mass)) (h S r) (fun x hx => cover x hx.1)
  simpa [mul_comm] using cmp

private theorem lower_scale_in_pair_range {f : ℝ → ℝ}
    (h : ∀ a b, IntervalIntegrable f volume a b) {L cut u mass r : ℝ}
    (length : 0 < L) (weight : 0 ≤ mass)
    (u₀ : 0 ≤ u) (ulam : L/4+u ≤ cut/2)
    (rlo : cut/2 < r) (rhi : r ≤ L/2-2*u)
    (coverTwo : ∀ x, 0 ≤ x → x ≤ L/4-3*u →
      mass ≤ f (L/4-3*u-x) + f (L/4+u+x))
    (mono : Monotone f)
    (child : ∀ s, 0 < s → s ≤ cut/2 → mass*s^2 ≤ L*primitive f s) :
    mass*r^2 ≤ L*primitive f r ∧
      (2*r < L →
        (∀ s, 0 < s → s ≤ cut/2 → mass*s^2 < L*primitive f s) →
        mass*r^2 < L*primitive f r) := by
  let A := L/4+u
  let B := L/4-3*u
  let C := A+B-r
  have Apos : 0 < A := by dsimp [A]; linarith
  have AC : A ≤ cut/2 := ulam
  have ar : A < r := AC.trans_lt rlo
  have ca : C < A := by dsimp [C, A, B] at *; linarith
  have cn : 0 ≤ C := by dsimp [C, A, B]; linarith
  have gap : r-A ≤ A-C := by dsimp [C, A, B]; linarith
  have cost : 2*A+C+r ≤ L := by dsimp [C, A, B]; linarith
  have cap : r-A ≤ B := by dsimp [A, B]; linarith
  have coverage := two_interval_averages h ca ar (mass := mass) (by
    intro t tn t1
    let x := (r-A)*t
    have xr : 0 ≤ x := mul_nonneg (sub_nonneg.mpr ar.le) tn
    have maxx : x ≤ r-A := mul_le_of_le_one_right (sub_nonneg.mpr ar.le) t1
    have compare : B-x ≤ A-(A-C)*t := by
      dsimp [x, C, A, B]
      nlinarith [mul_nonneg u₀ (sub_nonneg.mpr t1)]
    have Eq : A+x = A+(r-A)*t := rfl
    have covered := coverTwo x xr (maxx.trans cap)
    change mass ≤ f (B-x)+f (A+x) at covered
    exact covered.trans (add_le_add (mono compare) (Eq ▸ le_rfl)))
  have childC : mass*C^2 ≤ L*primitive f C := by
    rcases lt_or_eq_of_le cn with pos | zero
    · exact child C pos (ca.le.trans AC)
    · simp [← zero, primitive]
  have h' := two_bands length.le weight ca ar gap cost (primitive f) coverage childC
    (child A Apos AC)
  refine ⟨h'.1, fun LT strict => h'.2 ?_⟩
  rcases lt_or_eq_of_le cn with pos | zero
  · exact Or.inl (strict C pos (ca.le.trans AC))
  · right
    refine ⟨?_,strict A Apos AC⟩
    dsimp [C,A,B] at zero ⊢
    linarith

/-- The analytic form of the small-scale replacement. A two-ball family
with the Norin–Turcotte ranges reduces a scale above cut/2 immediately to
scales at most cut/2. Strict gains at every positive child scale propagate
when there is slack in the length bound. -/
theorem local_replacement {f : ℝ → ℝ}
    (h : ∀ a b, IntervalIntegrable f volume a b) {L cut u mass r : ℝ}
    (length : 0 < L) (weight : 0 ≤ mass)
    (u₀ : 0 ≤ u) (ucap : u ≤ L/12) (ulam : L/4+u ≤ cut/2)
    (rlo : cut/2 < r) (rhi : 2*r ≤ L)
    (coverOne : ∀ x ≥ L/2-2*u, mass ≤ f x)
    (coverTwo : ∀ x, 0 ≤ x → x ≤ L/4-3*u →
      mass ≤ f (L/4-3*u-x) + f (L/4+u+x))
    (mono : Monotone f)
    (child : ∀ s, 0 < s → s ≤ cut/2 → mass*s^2 ≤ L*primitive f s) :
    mass*r^2 ≤ L*primitive f r ∧
      (2*r < L →
        (∀ s, 0 < s → s ≤ cut/2 → mass*s^2 < L*primitive f s) →
        mass*r^2 < L*primitive f r) := by
  let S := L/2-2*u
  by_cases hr : r ≤ S
  · exact lower_scale_in_pair_range h length weight u₀ ulam rlo hr coverTwo mono child
  · have sr : S < r := lt_of_not_ge hr
    have sp : 0 < S := by dsimp [S]; linarith only [length, ucap]
    have avg := single_interval_average h sr.le coverOne
    have bridge := one_band length.le weight sr (show r+S ≤ L by linarith)
      (primitive f) avg
    by_cases sc : S ≤ cut/2
    · have z := bridge (child S sp sc)
      exact ⟨z.1, fun _ strict => z.2 (strict S sp sc)⟩
    · have z := lower_scale_in_pair_range h length weight u₀ ulam
        (lt_of_not_ge sc) (rhi := show S ≤ L/2-2*u from le_rfl) coverTwo mono child
      exact ⟨(bridge z.1).1, fun large strict => (bridge z.1).2 (z.2 (by linarith) strict)⟩

end GraphBurning.ConcentrationReplacement

#print axioms GraphBurning.ConcentrationReplacement.two_interval_averages
#print axioms GraphBurning.ConcentrationReplacement.local_replacement
