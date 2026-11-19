import BurningLongTripodGain
import BurningTripodDeletion

open Set MeasureTheory GraphBurning.StarOverlap GraphBurning.BudgetDiscretization
open GraphBurning.SharpConcentration GraphBurning.ConcentrationReplacement
open scoped Classical

namespace GraphBurning.TripodGain

variable {X Y : Type*} [Fintype X] [PseudoMetricSpace Y] [Nonempty Y]

/-- Omitting a central segment of length 2r saves its full sharp budget
at scale r. The only cost is the demand in the hub neighborhood N. -/
theorem omit_hub_segment (T : TreeGeometry Y) (γ : ℝ → Y)
    (short : ∀ u v, dist (γ u) (γ v) ≤ |u-v|)
    (p : X → Y) (w t : X → ℝ) (nn : ∀ x, 0 ≤ w x) (D N : Finset X)
    {a b h r : ℝ} (pos : 0 < r) (left_len : 3*r ≤ h-a) (right_len : 3*r ≤ b-h)
    (coordinates : ∀ x ∈ D, a ≤ t x ∧ t x ≤ b ∧ γ (t x) = p x)
    (near : ∀ x ∈ D, |t x-h| < r → x ∈ N) :
    (∑ x ∈ D, w x)*r^2 ≤ ((b-a)-2*r)*primitive (metricConcentration p w) r
      +(∑ x ∈ N, w x)*r^2 := by
  classical
  let O := D \ N
  let left := O.filter (fun x => t x ≤ h-r)
  let right := O.filter (fun x => ¬t x ≤ h-r)
  have Hleft := restricted_curve T γ short p w nn left pos
    (a := a) (b := h-r) (by linarith) (by
      intro x hx
      obtain ⟨mem,hi⟩ := Finset.mem_filter.mp hx
      have data := coordinates x (Finset.mem_sdiff.mp mem).1
      exact ⟨t x,⟨data.1,hi⟩,data.2.2⟩)
  have Hright := restricted_curve T γ short p w nn right pos
    (a := h+r) (b := b) (by linarith) (by
      intro x hx
      obtain ⟨mem,hi⟩ := Finset.mem_filter.mp hx
      have data := coordinates x (Finset.mem_sdiff.mp mem).1
      refine ⟨t x,⟨?_,data.2.1⟩,data.2.2⟩
      by_contra! far
      exact (Finset.mem_sdiff.mp mem).2 (near x (Finset.mem_sdiff.mp mem).1
        (abs_lt.mpr ⟨by linarith, by linarith⟩)))
  have sides : (∑ x ∈ left, w x)+(∑ x ∈ right, w x) = ∑ x ∈ O, w x := by
    simp only [left,right,Finset.sum_filter,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun x _ => by by_cases hc : t x ≤ h-r <;> simp [hc])
  have loss : ∑ x ∈ D, w x ≤ (∑ x ∈ O, w x)+(∑ x ∈ N, w x) := by
    have cmp : (∑ x ∈ D ∩ N, w x) ≤ ∑ x ∈ N, w x :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun x _ _ => nn x)
    have cover : O ∪ (D ∩ N) = D := by ext; simp [O]; tauto
    have disj : Disjoint O (D ∩ N) := Finset.disjoint_left.mpr fun x hx hy =>
      (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mp hy).2
    have eq := Finset.sum_union (f := w) disj
    rw [cover] at eq
    linarith only [eq,cmp]
  have h := mul_le_mul_of_nonneg_right loss (sq_nonneg r)
  rw [←sides,add_mul,add_mul] at h
  linarith only [h,Hleft,Hright]

/-- One fixed finite radius-(r/2) net supplies a lower bound for the
primitive on [0,r], uniformly over finite nonnegative demands. -/
theorem net_primitive {I : Type*} [Fintype I] (p : X → Y) (w : X → ℝ)
    (nn : ∀ x, 0 ≤ w x) {r : ℝ} (pos : 0 < r) (c : I → Y)
    (cover : ∀ x, ∃ i, dist (c i) (p x) ≤ r/2) :
    r*demandMass w ≤ 2*Fintype.card I*primitive (metricConcentration p w) r := by
  let f := metricConcentration p w
  have fn (t : ℝ) : 0 ≤ f t := by
    obtain ⟨z,h⟩ := metricConcentration_attained p w t
    change 0 ≤ metricConcentration p w t
    rw [←h]
    exact Finset.sum_nonneg (fun x _ => nn x)
  have init : 0 ≤ primitive f (r/2) :=
    intervalIntegral.integral_nonneg (by linarith) (fun t _ => fn t)
  have band := single_interval_average
    (fun _ _ => (metricConcentration_mono p w nn).intervalIntegrable)
    (show r/2 ≤ r by linarith) (fun t ht => metricConcentration_mono p w nn ht)
  change f (r/2)*(r-r/2) ≤ primitive f r - primitive f (r/2) at band
  have net := net_mass p w nn (r/2) c cover
  change demandMass w ≤ _ * f (r/2) at net
  have first := mul_le_mul_of_nonneg_left net pos.le
  have second := mul_le_mul_of_nonneg_left (show f (r/2)*(r-r/2) ≤ primitive f r by linarith)
    (show 0 ≤ 2*(Fintype.card I : ℝ) by positivity)
  change r*demandMass w ≤ 2*Fintype.card I*primitive f r
  linarith only [first,second]

/-- The top pair-path tilings provide extra coverage on the hub neighborhood.
In the longest path, stop at a lower scale r and delete a central segment.
When r² ≤ ε the top surplus fully absorbs its demand. -/
theorem small_hole_test {mass near len markedLen q qr m₀ m₁ m₂ ε r k : ℝ}
    (lp : 0 < len) (rp : 0 < r) (kp : 0 < k) (nn : 0 ≤ near) (tiny : r^2 ≤ ε)
    (pair_mass : m₀+m₁+m₂ = 2*mass)
    (top : m₀*(1-r^2)+m₁+m₂+ε*near ≤ 2*len*q-markedLen*qr)
    (omission : m₀*r^2 ≤ (markedLen-2*r)*qr+near*r^2)
    (net : r*mass ≤ 2*k*qr) :
    mass ≤ (len/(1+r^2/(2*k)))*q ∧ len/(1+r^2/(2*k)) < len := by
  have paid := mul_le_mul_of_nonneg_right tiny nn
  have sum : mass+r*qr ≤ len*q := by linarith only [top,omission,paid,pair_mass]
  have h := deficit_to_uniform (mass := mass) (q := q) lp (show 0 < r^2 by positivity) (show 0 < 2*k by positivity)
    (value := qr/r) (by
      rw [←mul_div_assoc,le_div_iff₀ rp]
      linarith) (by
      have eq : r^2*(qr/r)=r*qr := by field_simp
      rw [eq]; exact sum)
  exact h


/-- The same deletion comparison at an arbitrary outer radius R. -/
theorem small_hole_scaled {mass near len markedLen q qr m₀ m₁ m₂ ε r R k : ℝ}
    (_lp : 0 < len) (rp : 0 < r) (Rp : 0<R) (kp : 0 < k) (nn : 0 ≤ near) (tiny : r^2 ≤ ε)
    (pair_mass : m₀+m₁+m₂ = 2*mass)
    (top : m₀*(R^2-r^2)+(m₁+m₂)*R^2+ε*near ≤ 2*len*q-markedLen*qr)
    (omission : m₀*r^2 ≤ (markedLen-2*r)*qr+near*r^2)
    (net : r*mass ≤ 2*k*qr) :
    mass*R^2 ≤ (len/(1+r^2/(2*k*R^2)))*q := by
  have paid := mul_le_mul_of_nonneg_right tiny nn
  have pair := congrArg (fun x : ℝ => x*R^2) pair_mass
  have sum : mass*R^2+r*qr ≤ len*q := by linarith only [top,omission,paid,pair]
  let β := r^2/(2*k*R^2)
  have gain : β*(mass*R^2) ≤ r*qr := calc
    _ = (r/(2*k))*(r*mass) := by dsimp [β]; field_simp
    _ ≤ (r/(2*k))*(2*k*qr) := mul_le_mul_of_nonneg_left net (by positivity)
    _ = _ := by field_simp
  have bp : 0 < 1+β := by dsimp [β]; positivity
  change mass*R^2 ≤ (len/(1+β))*q
  rw [div_mul_eq_mul_div,le_div_iff₀ bp]
  linarith only [gain,sum]

end GraphBurning.TripodGain
#print axioms GraphBurning.TripodGain.omit_hub_segment
#print axioms GraphBurning.TripodGain.small_hole_test
