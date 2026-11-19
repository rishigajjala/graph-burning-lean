import BurningConcentrationGain

open Set MeasureTheory
open GraphBurning.StarOverlap GraphBurning.BudgetDiscretization
open GraphBurning.ConcentrationReplacement GraphBurning.SharpConcentration
open scoped Classical

namespace GraphBurning.TripodGain

structure IntervalPiece where
  left : ℝ
  right : ℝ
  ordered : left < right

variable {Y X : Type*} [PseudoMetricSpace Y] [Fintype X]

/-- Every subinterval of a unit-speed curve bisects exactly. Two
complementary radii cover it by placing their centers at the midpoints
of the corresponding two contiguous subintervals. -/
noncomputable def curveDecomposition (γ : ℝ → Y)
    (short : ∀ u v, dist (γ u) (γ v) ≤ |u-v|) : Decomposition IntervalPiece Y where
  carrier P := γ '' Icc P.left P.right
  length P := P.right-P.left
  splitSize P := (P.right-P.left)/2
  leaves _ := 2
  size_pos P := sub_pos.mpr P.ordered
  diam_bound P _ _ := by
    rintro ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩
    exact (short u v).trans (abs_le.mpr ⟨by linarith [hu.1,hv.2],by linarith [hu.2,hv.1]⟩)
  half_le_split _ := le_rfl
  balanced P _ := by
    let m := (P.left+P.right)/2
    let A : IntervalPiece := ⟨P.left,m,by dsimp [m]; linarith [P.ordered]⟩
    let B : IntervalPiece := ⟨m,P.right,by dsimp [m]; linarith [P.ordered]⟩
    refine ⟨fun b => if b then A else B,?_,fun _ => le_rfl,?_⟩
    · intro i
      cases i <;> simp [A,B,m] <;> ring
    · rintro _ ⟨u,hu,rfl⟩
      by_cases h : u ≤ m
      · exact ⟨true,u,⟨hu.1,h⟩,rfl⟩
      · exact ⟨false,u,⟨le_of_not_ge h,hu.2⟩,rfl⟩
  nonbalanced _ h := (lt_irrefl _ h).elim
  local_family P := by
    refine ⟨0,le_rfl,by linarith [P.ordered],by linarith,?_,?_⟩
    · intro r hr
      refine ⟨γ ((P.left+P.right)/2),?_⟩
      rintro _ ⟨v,hv,rfl⟩
      exact (short _ _).trans (abs_le.mpr ⟨by linarith [hv.2],by linarith [hv.1]⟩)
    · intro t tn cap
      let a := (P.right-P.left)/4-t
      let b := (P.right-P.left)/4+t
      refine ⟨γ (P.left+a),γ (P.right-b),?_⟩
      rintro _ ⟨v,hv,rfl⟩
      by_cases h : v ≤ P.left+2*a
      · left
        apply (short _ _).trans (abs_le.mpr ⟨?_,?_⟩) <;> dsimp [a] at * <;> linarith [hv.1]
      · right
        apply (short _ _).trans (abs_le.mpr ⟨?_,?_⟩) <;> dsimp [a,b] at * <;> linarith [hv.2]

/-- Scalar interval sharpness remains true for a (possibly contracting)
curve in a common ambient metric tree. Demand outside the indicated
subinterval may be supplied and is discarded via zero weights. -/
theorem curve_sharp [Nonempty Y] (T : TreeGeometry Y) (γ : ℝ → Y)
    (short : ∀ u v, dist (γ u) (γ v) ≤ |u-v|)
    (point : X → Y) (w : X → ℝ) (nn : ∀ x, 0 ≤ w x) {a b r : ℝ}
    (hr : 0 < r) (length : 2*r ≤ b-a)
    (supported : ∀ x, 0 < w x → point x ∈ γ '' Icc a b) :
    demandMass w*r^2 ≤ (b-a)*primitive (metricConcentration point w) r :=
  sharp_of_decomposition point T (curveDecomposition γ short) ⟨a,b,by linarith⟩
    w nn supported hr length

/-- Joining two unit-speed arms at their common initial point gives a
unit-speed parametrization of the path between their tips. -/
noncomputable def joinArms (left right : ℝ → Y) (t : ℝ) : Y :=
  if t ≤ 0 then left (-t) else right t

theorem joinArms_short (left right : ℝ → Y) (hub : left 0 = right 0)
    (L : ∀ a b, dist (left a) (left b) ≤ |a-b|)
    (R : ∀ a b, dist (right a) (right b) ≤ |a-b|) :
    ∀ a b, dist (joinArms left right a) (joinArms left right b) ≤ |a-b| := by
  intro a b
  by_cases ha : a ≤ 0 <;> by_cases hb : b ≤ 0
  · have eq : -a - -b = -(a-b) := by ring
    simpa only [joinArms,ha,hb,if_true, eq,abs_neg] using L (-a) (-b)
  · have t := dist_triangle (left (-a)) (left 0) (right b)
    rw [hub] at t
    simp only [joinArms,ha,hb,if_true,if_false,abs_of_nonpos (show a-b ≤ 0 by linarith)]
    have hL := L (-a) 0
    have hR := R 0 b
    rw [←hub] at hR
    rw [←hub] at t
    simp [abs_of_nonpos ha,abs_of_nonneg (by linarith : 0 ≤ b)] at hL hR
    linarith
  · have t := dist_triangle (right a) (right 0) (left (-b))
    rw [←hub] at t
    have hR := R a 0
    rw [←hub] at hR
    have hL := L 0 (-b)
    simp [abs_of_nonneg (by linarith : 0 ≤ a),abs_of_nonpos hb] at hR hL
    simp only [joinArms,ha,hb,if_true,if_false,abs_of_nonneg (show 0 ≤ a-b by linarith)]
    linarith
  · simpa [joinArms,ha,hb] using R a b

end GraphBurning.TripodGain
#print axioms GraphBurning.TripodGain.curve_sharp
