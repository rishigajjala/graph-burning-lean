import BurningBandTests
import BurningCheapCoverGain

open MeasureTheory
open GraphBurning.StarStability

namespace GraphBurning.CheapCoverGain

/-- The cheap-cover argument at a general radius cutoff and for an
arbitrary positive total demand. The gain depends only on the cutoffs,
length, cover count and skew coefficient. -/
theorem uniform_saving_scaled {f : ℝ → ℝ} (mono : Monotone f)
    {r L k R d m : ℝ} (rp : 0 < r) (kp : 0 < k) (small : k*r < L)
    (Rn : 0 ≤ R) (Rr : R < r) (dp : 0 < d) (mp : 0 < m)
    (band : m*r^2 ≤ L*(J f 0 r-d*(J f (r/2) r-J f 0 (r/2))))
    (ball : m ≤ k*f R) :
    let c := d*(1-R/r)/2
    let b := L*(k+k*c)/(k+(L/r)*c)
    0 ≤ b ∧ b < L ∧ m*r^2 ≤ b*J f 0 r := by
  let a := L/r
  let R' := R/r
  let c := d*(1-R')/2
  let b := L*(k+k*c)/(k+a*c)
  let g (t : ℝ) := f (r*t)/m
  have ka : k < a := (lt_div_iff₀ rp).2 small
  have ap : 0 < a := kp.trans ka
  have Lp : 0 < L := (mul_pos kp rp).trans small
  have R'n : 0 ≤ R' := div_nonneg Rn rp.le
  have R'1 : R' < 1 := (div_lt_iff₀ rp).2 (by simpa only [one_mul] using Rr)
  have cp : 0 < c := div_pos (mul_pos dp (sub_pos.mpr R'1)) (by norm_num)
  have den : 0 < k+a*c := add_pos kp (mul_pos ap cp)
  have bb : k+k*c < k+a*c := add_lt_add_right (mul_lt_mul_of_pos_right ka cp) k
  have bn : 0 ≤ b := div_nonneg
    (mul_nonneg Lp.le (add_nonneg kp.le (mul_nonneg kp.le cp.le))) den.le
  have bL : b < L := (div_lt_iff₀ den).2 (mul_lt_mul_of_pos_left bb Lp)
  refine ⟨bn,bL,?_⟩
  have gm : Monotone g := fun _ _ h =>
    div_le_div_of_nonneg_right (mono (mul_le_mul_of_nonneg_left h rp.le)) mp.le
  have norm (x y : ℝ) : J g x y = J f (r*x) (r*y)/(m*r) := by
    unfold J g
    rw [intervalIntegral.integral_div,intervalIntegral.integral_comp_mul_left f rp.ne',smul_eq_mul]
    field_simp
  have full : J g 0 1 = J f 0 r/(m*r) := by rw [norm,mul_zero,mul_one]
  have left : J g 0 (1/2) = J f 0 (r/2)/(m*r) := by
    rw [norm,mul_zero]
    congr 2
    ring
  have right : J g (1/2) 1 = J f (r/2) r/(m*r) := by
    rw [norm,mul_one]
    congr 2
    ring
  have inva : 1/a = r/L := by dsimp [a]; field_simp
  have scaled : r/L ≤ (J f 0 r-d*(J f (r/2) r-J f 0 (r/2)))/(m*r) :=
    (div_le_div_iff₀ Lp (mul_pos mp rp)).2 (by nlinarith only [band])
  have test : d*skew g ≤ J g 0 1-1/a := by
    rw [skew,full,left,right,inva]
    have eq : d*(J f (r/2) r/(m*r)-J f 0 (r/2)/(m*r)) =
        J f 0 r/(m*r)-(J f 0 r-d*(J f (r/2) r-J f 0 (r/2)))/(m*r) := by ring
    linarith only [eq,scaled]
  have ball' : 1/k ≤ g R' := by
    change 1/k ≤ f (r*(R/r))/m
    rw [show r*(R/r)=R by field_simp]
    exact (div_le_div_iff₀ kp mp).2 (by simpa only [mul_one,mul_comm] using ball)
  have gain := uniform_saving gm kp ka R'n R'1 dp.le cp.le
    (show c ≤ d*(1-R') from by dsimp [c]; linarith only [mul_nonneg dp.le (sub_nonneg.mpr R'1.le)])
    test ball'
  have scaled_gain : m*r ≤ (a-a*c*(a-k)/(k+a*c))*J f 0 r := by
    rw [full,← mul_div_assoc] at gain
    simpa only [one_mul] using (le_div_iff₀ (mul_pos mp rp)).1 gain
  have eq : (a-a*c*(a-k)/(k+a*c))*r = b := by
    dsimp [b]
    have ar : a*r=L := by dsimp [a]; field_simp
    field_simp
    nlinarith only [congrArg (fun z => z*(k+k*c)) ar]
  calc
    m*r^2 = (m*r)*r := by ring
    _ ≤ ((a-a*c*(a-k)/(k+a*c))*J f 0 r)*r := mul_le_mul_of_nonneg_right scaled_gain rp.le
    _ = b*J f 0 r := by rw [← eq]; ring

end GraphBurning.CheapCoverGain

#print axioms GraphBurning.CheapCoverGain.uniform_saving_scaled
