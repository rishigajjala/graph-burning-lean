import BurningAllTripods
import BurningStarStability

open Set MeasureTheory
open GraphBurning.ConcentrationReplacement GraphBurning.BudgetDiscretization
open GraphBurning.SharpConcentration GraphBurning.StarStability
open scoped Classical

namespace GraphBurning.TripodGain

variable {I X Y : Type*} [Fintype I] [Nonempty I] [Fintype X] [PseudoMetricSpace Y] [Nonempty Y]

omit [Nonempty Y] in
private theorem shifted_star {R : ℝ} (leg : I → ℝ → Y) (hub : Y)
    (root : ∀ i,leg i 0=hub) (short : ∀ i x y,dist (leg i x) (leg i y)≤|x-y|)
    (arm : X → I) (t w : X → ℝ) (nn : ∀ x,0≤w x)
    (tn : ∀ x,0≤t x) (cap : ∀ x,t x≤R) {u : ℝ} (un : 0≤u) (small : u≤R/2) :
    let f := metricConcentration (fun x => leg (arm x) (t x)) w
    demandMass w ≤ ((Fintype.card I : ℝ)-1)*f u + f (R-u) := by
  classical
  let j : I := Classical.choice inferInstance
  let p (x : X) := leg (arm x) (t x)
  let f := metricConcentration p w
  let c (i : I) := if i=j then leg j u else leg i (R-u)
  let rad (i : I) := if i=j then R-u else u
  have cover (x : X) : ∃ i, dist (c i) (p x) ≤ rad i := by
    by_cases ai : arm x=j
    · refine ⟨j,?_⟩
      simp only [c,p,ai,if_true,rad]
      exact (short j _ _).trans (abs_le.mpr ⟨by linarith [cap x],by linarith [tn x]⟩)
    by_cases shallow : t x≤R-2*u
    · refine ⟨j,?_⟩
      have h₁ := short j u 0
      have h₂ := short (arm x) 0 (t x)
      rw [root] at h₁ h₂
      simp [abs_of_nonneg un] at h₁
      simp [abs_of_nonneg (tn x)] at h₂
      simpa only [c,rad,if_true,p] using (dist_triangle (leg j u) hub (leg (arm x) (t x))).trans
        (show dist (leg j u) hub+dist hub (leg (arm x) (t x))≤R-u by linarith)
    · refine ⟨arm x,?_⟩
      simp only [c,p,rad,ai,if_false]
      exact (short _ _ _).trans (abs_le.mpr ⟨by linarith [cap x],by linarith⟩)
  have H := finset_ball_cost p w nn Finset.univ c rad (fun x _ => cover x)
  have eq (i : I) : f (rad i)=f u+(if i=j then f (R-u)-f u else 0) := by
    by_cases h : i=j <;> simp [h,rad]
  change demandMass w ≤ ∑ i, f (rad i) at H
  simp_rw [eq] at H
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true] at H
  change demandMass w ≤ ((Fintype.card I:ℝ)-1)*f u+f (R-u)
  linarith only [H]

private theorem star_profile_integral {mass p : ℝ} {f : ℝ → ℝ} (hm : Monotone f) (large : 3≤p)
    (balls : ∀ u ∈ Icc (0:ℝ) (2/5), mass≤(p-1)*f u+f (1-u)) :
    mass ≤ p*(primitive f 1-skew f/6) := by
  let Q := primitive f
  have reverse : IntervalIntegrable (fun t => f (1-t)) volume 0 (2/5) := by
    convert (hm.intervalIntegrable (μ:=volume) (a:=1) (b:=3/5)).comp_sub_left 1 using 1 <;> norm_num
  have hc := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ)≤2/5)
    (intervalIntegrable_const (c:=mass)) ((hm.intervalIntegrable.const_mul (p-1)).add reverse) balls
  rw [intervalIntegral.integral_add (hm.intervalIntegrable.const_mul (p-1)) reverse,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_sub_left,
    intervalIntegral.integral_const] at hc
  norm_num at hc
  rw [←primitive_sub (fun _ _ => hm.intervalIntegrable) (3/5) 1] at hc
  change 2/5*mass ≤ (p-1)*Q (2/5)+(Q 1-Q (3/5)) at hc
  have low : Q (2/5) ≤ (2/5)*f (2/5) := by
    apply le_trans (intervalIntegral.integral_mono_on (by norm_num) hm.intervalIntegrable
      (intervalIntegrable_const (c:=f (2/5))) (fun t ht => hm ht.2))
    simp
  have later {a b : ℝ} (a0 : 2/5≤a) (ab : a≤b) :
      (b-a)*f (2/5) ≤ Q b-Q a := by
    change _ ≤ primitive f b-primitive f a
    rw [primitive_sub (fun _ _ => hm.intervalIntegrable)]
    have c := intervalIntegral.integral_mono_on (μ := volume) ab (intervalIntegrable_const (c:=f (2/5)))
      hm.intervalIntegrable (fun t ht => hm (a0.trans ht.1))
    simpa using c
  have left := mul_le_mul_of_nonneg_left low (show 0≤(5/2)*(p-1)-(7/6)*p by linarith)
  have mid := mul_le_mul_of_nonneg_left (later (a:=2/5) (b:=1/2) le_rfl (by norm_num))
    (show 0≤7*p/6 by linarith)
  have mid' := mul_le_mul_of_nonneg_left (later (a:=1/2) (b:=3/5) (by norm_num) (by norm_num))
    (show 0≤5*p/6 by linarith)
  have far := mul_le_mul_of_nonneg_left (later (a:=3/5) (b:=1) (by norm_num) (by norm_num))
    (show 0≤5*p/6-5/2 by linarith)
  have sk : skew f = Q 1-2*Q (1/2) := by
    unfold skew J
    rw [←primitive_sub (fun _ _ => hm.intervalIntegrable) (1/2) 1]
    change primitive f 1-primitive f (1/2)-primitive f (1/2)=_
    dsimp [Q]; ring
  rw [sk]
  change mass ≤ p*(Q 1-(Q 1-2*Q (1/2))/6)
  linarith only [hc,left,mid,mid',far]

/-- Unit-arm stars with p≥3 admit the one-sixth skew improvement,
including the exceptional unit tripod. -/
theorem unit_star_skew (n : 3≤Fintype.card I) (leg : I → ℝ → Y) (hub : Y)
    (root : ∀ i,leg i 0=hub) (short : ∀ i x y,dist (leg i x) (leg i y)≤|x-y|)
    (arm : X → I) (t w : X → ℝ) (nn : ∀ x,0≤w x)
    (tn : ∀ x,0≤t x) (cap : ∀ x,t x≤1) :
    let f := metricConcentration (fun x => leg (arm x) (t x)) w
    demandMass w ≤ (Fintype.card I:ℝ)*(primitive f 1-skew f/6) := by
  apply star_profile_integral (metricConcentration_mono _ _ nn) (by exact_mod_cast n)
  exact fun u hu => shifted_star (R := 1) leg hub root short arm t w nn tn cap hu.1 (by linarith [hu.2])


/-- An equilateral star at cutoff equal to its arm length has uniform skew one sixth. -/
theorem equilateral_star_skew {R : ℝ} (rp : 0<R) (n : 3≤Fintype.card I)
    (leg : I → ℝ → Y) (hub : Y)
    (root : ∀ i,leg i 0=hub) (short : ∀ i x y,dist (leg i x) (leg i y)≤|x-y|)
    (arm : X → I) (t w : X → ℝ) (nn : ∀ x,0≤w x)
    (tn : ∀ x,0≤t x) (cap : ∀ x,t x≤R) :
    let f := metricConcentration (fun x => leg (arm x) (t x)) w
    demandMass w*R^2 ≤ ((Fintype.card I:ℝ)*R)*
      (J f 0 R-(J f (R/2) R-J f 0 (R/2))/6) := by
  let f := metricConcentration (fun x => leg (arm x) (t x)) w
  let F u := f (R*u)
  have mono := metricConcentration_mono (fun x => leg (arm x) (t x)) w nn
  have hn : Monotone F := fun _ _ h => mono (mul_le_mul_of_nonneg_left h rp.le)
  have h := star_profile_integral (mass := demandMass w) hn (show 3≤(Fintype.card I : ℝ) by exact_mod_cast n) (by
    intro u hu
    have small : R*u≤R/2 := by
      have h := mul_le_mul_of_nonneg_left (show u≤1/2 by linarith [hu.2]) rp.le
      linarith
    have cover := shifted_star leg hub root short arm t w nn tn cap (mul_nonneg rp.le hu.1) small
    change demandMass w ≤ ((Fintype.card I:ℝ)-1)*f (R*u)+f (R*(1-u))
    rw [show R*(1-u)=R-R*u by ring]
    exact cover)
  have rescale (a b : ℝ) : R*J F a b = J f (R*a) (R*b) := by
    simpa only [F,J,smul_eq_mul] using intervalIntegral.smul_integral_comp_mul_left (a := a) (b := b) f R
  have total : R*primitive F 1 = J f 0 R := by simpa [primitive,J] using rescale 0 1
  have delta : R*skew F=J f (R/2) R-J f 0 (R/2) := by
    unfold skew
    rw [mul_sub,rescale,rescale]
    simp only [mul_one,mul_zero,←mul_div_assoc]
  calc
    demandMass w*R^2 ≤ ((Fintype.card I:ℝ)*(primitive F 1-skew F/6))*R^2 :=
      mul_le_mul_of_nonneg_right h (sq_nonneg _)
    _ = ((Fintype.card I:ℝ)*R)*(R*primitive F 1-(R*skew F)/6) := by ring
    _ = _ := by rw [total,delta]

end GraphBurning.TripodGain
#print axioms GraphBurning.TripodGain.unit_star_skew
#print axioms GraphBurning.TripodGain.equilateral_star_skew
