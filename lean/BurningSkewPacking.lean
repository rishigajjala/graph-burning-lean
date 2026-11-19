import BurningScaledCheapCoverGain
import BurningCompactPacking

open Finset MeasureTheory
open GraphBurning.StarOverlap GraphBurning.SharpConcentration
open GraphBurning.BudgetDiscretization GraphBurning.StarStability
open scoped Classical

namespace GraphBurning.BandTests

universe u
variable {Y : Type u} [MetricSpace Y] [CompactSpace Y] [Nonempty Y]

/-- A positive skew either gives a strict uniform saving or yields a
packing with one point per unit of length, rounded up. -/
theorem improved_or_packing (tree : TreeGeometry Y) (base : Y) {r L d : ℝ}
    (rp : 0 < r) (scale : 2*r ≤ L) (dp : 0 < d) (band : Skew Y r L d) :
    Improved Y r L ∨
      ∃ p : Fin ⌈L/r⌉₊ → Y, ∀ i j, i ≠ j → 2*r ≤ dist (p i) (p j) := by
  let k := ⌈L/r⌉₊ - 1
  have twoR : 2 ≤ L/r := (le_div_iff₀ rp).2 scale
  have two : 2 ≤ ⌈L/r⌉₊ := by exact_mod_cast twoR.trans (Nat.le_ceil _)
  have k0 : 0 < k := by dsimp [k]; omega
  have card : k+1 = ⌈L/r⌉₊ := by dsimp [k]; omega
  have kReal : (k:ℝ) < L/r := (Nat.lt_ceil).mp (by omega)
  have small : (k:ℝ)*r < L := (lt_div_iff₀ rp).mp kReal
  rcases MetricPackingCover.compact_cover_or_packing tree base k0 rp with
    ⟨R,Rn,Rr,cover⟩|pack
  · left
    let c := d*(1-R/r)/2
    let b := L*(k+k*c)/(k+(L/r)*c)
    have kr : (0:ℝ) < k := by exact_mod_cast k0
    have Lp : 0 < L := (mul_pos kr rp).trans small
    have cp : 0 < c := div_pos (mul_pos dp (sub_pos.mpr
      ((div_lt_iff₀ rp).2 (by simpa only [one_mul] using Rr)))) (by norm_num)
    have den : 0 < (k:ℝ)+(L/r)*c := add_pos kr (mul_pos (div_pos Lp rp) cp)
    have bn : 0 ≤ b := div_nonneg
      (mul_nonneg Lp.le (add_nonneg kr.le (mul_nonneg kr.le cp.le))) den.le
    have bl : b < L := (div_lt_iff₀ den).2
      (mul_lt_mul_of_pos_left (add_lt_add_right (mul_lt_mul_of_pos_right kReal cp) _) Lp)
    refine ⟨b,bn,bl,ordinary_iff.mpr ?_⟩
    intro X _ point w wn
    let m := demandMass w
    let f := metricConcentration point w
    have mn : 0 ≤ m := Finset.sum_nonneg fun x _ => wn x
    rcases eq_or_lt_of_le mn with mz|mp
    · have intn : 0 ≤ J f 0 r := intervalIntegral.integral_nonneg rp.le fun t _ => by
        obtain ⟨y,hy⟩ := metricConcentration_attained point w t
        change 0 ≤ metricConcentration point w t
        rw [← hy]
        exact Finset.sum_nonneg fun x _ => wn x
      change m*r^2 ≤ b*J f 0 r
      rw [← mz,zero_mul]
      exact mul_nonneg bn intn
    obtain ⟨C,count,hit⟩ := cover X point
    let prob (x : X) := m⁻¹*w x
    have pnon (x : X) : 0 ≤ prob x := mul_nonneg (inv_nonneg.mpr mn) (wn x)
    have mass_one : ∑ x,prob x = 1 := by
      unfold prob
      rw [← mul_sum,show (∑ x,w x)=m from rfl, inv_mul_cancel₀ mp.ne']
    have ball := CheapCoverGain.common_mass point prob pnon mass_one C kr
      (by exact_mod_cast count) (fun x _ => hit x)
    change 1/(k:ℝ) ≤ metricConcentration point (fun x => m⁻¹*w x) R at ball
    rw [metricConcentration_mul point w R m⁻¹ (inv_nonneg.mpr mn),← div_eq_inv_mul] at ball
    have enough : m ≤ (k:ℝ)*f R := by
      have eq := (div_le_div_iff₀ kr mp).1 ball
      simpa only [one_mul,mul_comm] using eq
    exact (CheapCoverGain.uniform_saving_scaled (metricConcentration_mono point w wn) rp kr
      small Rn Rr dp mp (skew_iff.mp band X point w wn) enough).2.2
  · exact Or.inr (card ▸ pack)

end GraphBurning.BandTests

#print axioms GraphBurning.BandTests.improved_or_packing
