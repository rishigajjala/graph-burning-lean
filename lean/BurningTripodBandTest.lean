import BurningTripodMovingCuts

open Set MeasureTheory
open GraphBurning.ConcentrationReplacement GraphBurning.BudgetDiscretization
open scoped Classical

namespace GraphBurning.TripodGain

variable {X Y : Type*} [Fintype X] [PseudoMetricSpace Y] [Nonempty Y]

omit [Nonempty Y] in
theorem finset_ball_cost {I : Type*} [Fintype I] (p : X → Y) (w : X → ℝ)
    (nn : ∀ x, 0 ≤ w x) (D : Finset X) (z : I → Y) (radius : I → ℝ)
    (hit : ∀ x ∈ D, ∃ i, dist (z i) (p x) ≤ radius i) :
    (∑ x ∈ D, w x) ≤ ∑ i, metricConcentration p w (radius i) := by
  classical
  have hi (i : I) : (∑ x ∈ D, if dist (z i) (p x) ≤ radius i then w x else 0)
      ≤ metricConcentration p w (radius i) := by
    apply le_trans (b := metricBallMass p w (radius i) (z i))
    · rw [← Finset.sum_filter,metricBallMass]
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun x _ _ => nn x)
      intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hx).2⟩
    · apply le_csSup _ (Set.mem_range_self (z i))
      use ∑ x, w x
      rintro _ ⟨c,rfl⟩
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) (fun x _ _ => nn x)
  calc
    _ ≤ ∑ x ∈ D, ∑ i, if dist (z i) (p x) ≤ radius i then w x else 0 := by
      apply Finset.sum_le_sum; intro x hx
      obtain ⟨i,hi⟩ := hit x hx
      have c := Finset.single_le_sum (s := (Finset.univ : Finset I))
        (f := fun i => if dist (z i) (p x) ≤ radius i then w x else 0)
        (fun j _ => by split <;> simp [nn]) (Finset.mem_univ i)
      simpa [hi] using c
    _ ≤ _ := by rw [Finset.sum_comm]; exact Finset.sum_le_sum (fun i _ => hi i)

private theorem cost_fin (T : List Tile) (f : ℝ → ℝ) (t : ℝ) :
    tileCost T f t = ∑ j : Fin T.length, f (T[j.val] t) := by
  unfold tileCost
  conv_lhs => rw [←List.ofFn_get T,List.map_ofFn,List.sum_ofFn]
  rfl

private theorem band_average {g : ℝ → ℝ} (gi : IntervalIntegrable g volume 0 1)
    {l u base extra : ℝ} (lo : 0 ≤ l) (lu : l ≤ u) (hi : u ≤ 1)
    (main : ∀ t ∈ Icc (0:ℝ) 1, base ≤ g t)
    (better : ∀ t ∈ Icc l u, base+extra ≤ g t) :
    base+(u-l)*extra ≤ ∫ t in (0:ℝ)..1, g t := by
  have interval {v z : ℝ} (v0 : 0≤v) (vz : v≤z) (z1 : z≤1) : IntervalIntegrable g volume v z :=
    gi.mono_set (by rw [uIcc_of_le vz,uIcc_of_le zero_le_one]; exact Icc_subset_Icc v0 z1)
  have a := interval (v := 0) le_rfl lo (lu.trans hi)
  have b := interval lo lu hi
  have c := interval (lo.trans lu) hi le_rfl
  have ba := intervalIntegral.integral_mono_on lo (intervalIntegrable_const (c := base)) a
    fun t ht => main t ⟨ht.1,ht.2.trans (lu.trans hi)⟩
  have bb := intervalIntegral.integral_mono_on lu (intervalIntegrable_const (c := base+extra)) b better
  have bc := intervalIntegral.integral_mono_on hi (intervalIntegrable_const (c := base)) c
    fun t ht => main t ⟨(lo.trans lu).trans ht.1,ht.2⟩
  simp only [intervalIntegral.integral_const,smul_eq_mul,sub_zero] at ba bb bc
  have H := add_le_add (add_le_add ba bb) bc
  rw [intervalIntegral.integral_add_adjacent_intervals a b,intervalIntegral.integral_add_adjacent_intervals (a.trans b) c] at H
  linarith only [H]

universe u

/-- For a path with a marked interior hub, the entire radius band pays
for points on the path. It also pays a uniform positive multiple of all
additional demand within a fixed distance of the hub. The constants
depend only on the band and hub, independently of the demand. -/
theorem band_hub_gain {s r a h : ℝ} {T : List Tile} (B : AffineBand s r T)
    (spos : 0 ≤ s) (sr : s < r) (count : 0 < T.length)
    (left : a < h) (right : h < a+T.length*(s+r)) :
    ∃ δ ε : ℝ, 0 < δ ∧ 0 < ε ∧
      ∀ {X : Type u} [Fintype X] (γ : ℝ → Y) (_short : ∀ x y, dist (γ x) (γ y) ≤ |x-y|)
        (p : X → Y) (w : X → ℝ) (_nn : ∀ x, 0 ≤ w x) (D E : Finset X),
        Disjoint D E → (∀ x ∈ D, p x ∈ γ '' Icc a (a+T.length*(s+r))) →
        (∀ x ∈ E, dist (γ h) (p x) ≤ δ) →
        (∑ x ∈ D, w x)*(r^2-s^2)+ε*(∑ x ∈ E, w x) ≤
          (T.length*(s+r))*(primitive (metricConcentration p w) r-primitive (metricConcentration p w) s) := by
  classical
  obtain ⟨δ,l,u,dp,lo,lu,hi,j,window⟩ := hub_window B count left right
  have area : 0 < r^2-s^2 := by nlinarith [mul_pos (sub_pos.mpr sr) (show 0 < r+s by linarith)]
  refine ⟨δ,(u-l)*(r^2-s^2),dp,mul_pos (sub_pos.mpr lu) area,?_⟩
  intro X _ γ short p w nn D E disj path near
  let f := metricConcentration p w
  let z (i : Fin T.length) (t : ℝ) := γ (boundary a T i t+T[i.val] t)
  have ordinary (t : ℝ) (x : X) (hx : x ∈ D) :
      ∃ i : Fin T.length, dist (z i t) (p x) ≤ T[i.val] t := by
    obtain ⟨v,hv,hp⟩ := path x hx
    obtain ⟨i,il,ir⟩ := exists_tile (t := t) B count hv.1 hv.2
    rw [boundary_step _ _ i.isLt] at ir
    refine ⟨i,?_⟩
    rw [←hp]
    exact (short _ _).trans (abs_le.mpr ⟨by linarith,by linarith⟩)
  have extra (t : ℝ) (ht : t ∈ Icc l u) (x : X) (hx : x ∈ E) :
      dist (z j t) (p x) ≤ T[j.val] t := by
    obtain ⟨a₁,a₂⟩ := window t ht
    rw [boundary_step _ _ j.isLt] at a₂
    have c := short (boundary a T j t+T[j.val] t) h
    have ab : |boundary a T j t+T[j.val] t-h| ≤ T[j.val] t-δ :=
      abs_le.mpr ⟨by linarith,by linarith⟩
    exact (dist_triangle (z j t) (γ h) (p x)).trans (by dsimp [z]; linarith [c.trans ab,near x hx])
  obtain ⟨ci,cm⟩ := B.average f (fun _ _ => (metricConcentration_mono p w nn).intervalIntegrable)
  have av := band_average ci lo lu.le hi
    (base := ∑ x ∈ D, w x) (extra := ∑ x ∈ E, w x) (by
      intro t _; rw [cost_fin]
      exact finset_ball_cost p w nn D (fun i => z i t) (fun i => T[i.val] t) (ordinary t)) (by
      intro t ht
      rw [←Finset.sum_union disj,cost_fin]
      apply finset_ball_cost p w nn _ (fun i => z i t) (fun i => T[i.val] t)
      intro x hx
      rcases Finset.mem_union.mp hx with hd|he
      · exact ordinary t x hd
      · exact ⟨j,extra t ht x he⟩)
  rw [cm] at av
  have H := mul_le_mul_of_nonneg_right av area.le
  have cancel : (T.length:ℝ)*((primitive f r-primitive f s)/(r-s))*(r^2-s^2) =
      (T.length*(s+r))*(primitive f r-primitive f s) := by field_simp [sub_ne_zero.mpr sr.ne']; ring
  rw [cancel] at H
  change _ ≤ (T.length*(s+r))*(primitive f r-primitive f s)
  linarith only [H]

end GraphBurning.TripodGain
#print axioms GraphBurning.TripodGain.band_hub_gain
