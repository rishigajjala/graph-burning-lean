import BurningSharpConcentration
import BurningStarStability

open MeasureTheory Set Finset
open GraphBurning.BudgetDiscretization GraphBurning.SharpConcentration GraphBurning.StarStability
open scoped Classical

namespace GraphBurning.BandTests

universe u

/-- The two-half radius test with its factor of r² cleared. -/
def Valid (Y : Type u) [PseudoMetricSpace Y] (r lo hi : ℝ) : Prop :=
  ∀ (X : Type u) [Fintype X] (point : X → Y) (w : X → ℝ), (∀ x, 0 ≤ w x) →
    let m := metricConcentration point w
    demandMass w*r^2 ≤ lo*J m 0 (r/2)+hi*J m (r/2) r

/-- The two halves of the ordinary sharp budget. -/
def Ordinary (Y : Type u) [PseudoMetricSpace Y] (r L : ℝ) : Prop :=
  Valid Y r L L

/-- A skew budget of total coefficient L. -/
def Skew (Y : Type u) [PseudoMetricSpace Y] (r L d : ℝ) : Prop :=
  Valid Y r (L*(1+d)) (L*(1-d))

/-- A positive saving in the uniform coefficient. -/
def Improved (Y : Type u) [PseudoMetricSpace Y] (r L : ℝ) : Prop :=
  ∃ b, 0 ≤ b ∧ b < L ∧ Ordinary Y r b

theorem ordinary_iff {Y : Type u} [PseudoMetricSpace Y] [Nonempty Y] {r L : ℝ} :
    Ordinary Y r L ↔
      ∀ (X : Type u) [Fintype X] (point : X → Y) (w : X → ℝ), (∀ x, 0 ≤ w x) →
        demandMass w*r^2 ≤ L*J (metricConcentration point w) 0 r := by
  unfold Ordinary Valid
  constructor <;> intro H X _ point w wn
  all_goals
    let m := metricConcentration point w
    have mono := metricConcentration_mono point w wn
    have eq : J m 0 (r/2)+J m (r/2) r = J m 0 r :=
      intervalIntegral.integral_add_adjacent_intervals mono.intervalIntegrable mono.intervalIntegrable
  · have h := H X point w wn
    change _ ≤ L*J m 0 (r/2)+L*J m (r/2) r at h
    rw [← mul_add,eq] at h
    exact h
  · change _ ≤ L*J m 0 (r/2)+L*J m (r/2) r
    rw [← mul_add,eq]
    exact H X point w wn

theorem skew_iff {Y : Type u} [PseudoMetricSpace Y] [Nonempty Y] {r L d : ℝ} :
    Skew Y r L d ↔
      ∀ (X : Type u) [Fintype X] (point : X → Y) (w : X → ℝ), (∀ x, 0 ≤ w x) →
        let m := metricConcentration point w
        demandMass w*r^2 ≤ L*(J m 0 r-d*(J m (r/2) r-J m 0 (r/2))) := by
  unfold Skew Valid
  constructor <;> intro H X _ point w wn
  all_goals
    let m := metricConcentration point w
    have mono := metricConcentration_mono point w wn
    have eq : J m 0 (r/2)+J m (r/2) r = J m 0 r :=
      intervalIntegral.integral_add_adjacent_intervals mono.intervalIntegrable mono.intervalIntegrable
    have same : L*(1+d)*J m 0 (r/2)+L*(1-d)*J m (r/2) r =
        L*(J m 0 r-d*(J m (r/2) r-J m 0 (r/2))) := by rw [← eq]; ring
  · have h := H X point w wn
    change _ ≤ L*(J m 0 r-d*(J m (r/2) r-J m 0 (r/2)))
    rw [← same]
    exact h
  · have h := H X point w wn
    change _ ≤ L*(1+d)*J m 0 (r/2)+L*(1-d)*J m (r/2) r
    rw [same]
    exact h

/-- A saving in a uniform budget immediately gives a positive skew. -/
theorem skew_of_improved {Y : Type u} [PseudoMetricSpace Y] [Nonempty Y]
    {r L : ℝ} (rp : 0 < r) (imp : Improved Y r L) :
    ∃ d, 0 < d ∧ d ≤ 1 ∧ Skew Y r L d := by
  obtain ⟨b,bn,bs,test⟩ := imp
  have Lp : 0 < L := bn.trans_lt bs
  let d := (L-b)/L
  have dp : 0 < d := div_pos (sub_pos.mpr bs) Lp
  have d1 : d ≤ 1 := (div_le_iff₀ Lp).2 (by linarith)
  have eq : L*(1-d) = b := by dsimp [d]; field_simp; ring
  refine ⟨d,dp,d1,?_⟩
  intro X _ point w wn
  obtain h := test X point w wn
  let m := metricConcentration point w
  have mi : ∀ t, 0 ≤ m t := by
    intro t
    obtain ⟨c,hc⟩ := metricConcentration_attained point w t
    change 0 ≤ metricConcentration point w t
    rw [← hc]
    exact sum_nonneg fun x _ => wn x
  have early : 0 ≤ J m 0 (r/2) := intervalIntegral.integral_nonneg (by positivity) fun t _ => mi t
  change _ ≤ L*(1+d)*J m 0 (r/2)+L*(1-d)*J m (r/2) r
  rw [eq]
  apply h.trans
  exact add_le_add (mul_le_mul_of_nonneg_right (by
    have q := mul_nonneg Lp.le dp.le
    nlinarith) early) le_rfl

private theorem concentration_of_subweights_le {X Y Z : Type*} [Fintype X] [PseudoMetricSpace Y]
    [Nonempty Y] [PseudoMetricSpace Z] [Nonempty Z]
    (embed : Z → Y) (iso : Isometry embed) (point : X → Y) (lift : X → Z)
    (w u : X → ℝ) (wn : ∀ x, 0 ≤ w x) (un : ∀ x, 0 ≤ u x)
    (le : ∀ x, u x ≤ w x) (kept : ∀ x, 0 < u x → embed (lift x) = point x) (r : ℝ) :
    metricConcentration lift u r ≤ metricConcentration point w r := by
  obtain ⟨c,hc⟩ := metricConcentration_attained lift u r
  rw [← hc]
  have above : metricBallMass point w r (embed c) ≤ metricConcentration point w r := by
    apply le_csSup _ (Set.mem_range_self _)
    use demandMass w
    rintro _ ⟨a,rfl⟩
    exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun x _ _ => wn x
  refine le_trans ?_ above
  unfold metricBallMass
  rw [sum_filter,sum_filter]
  apply sum_le_sum
  intro x _
  by_cases inside : dist c (lift x) ≤ r
  · by_cases active : 0 < u x
    · have contain : dist (embed c) (point x) ≤ r := by rw [← kept x active,iso.dist_eq]; exact inside
      simp only [if_pos inside,if_pos contain]
      exact le x
    · have zero : u x = 0 := le_antisymm (le_of_not_gt active) (un x)
      rw [if_pos inside,zero]
      split
      · exact wn x
      · exact le_rfl
  · rw [if_neg inside]
    split
    · exact wn x
    · exact le_rfl

/-- Combine radius tests for isometrically included pieces with a
prescribed coverage multiplicity. The input and output are scalar
finite-demand tests. -/
theorem combine {I : Type*} [Fintype I] {Y : Type u} [PseudoMetricSpace Y] [Nonempty Y]
    {Z : I → Type u} [∀ i, PseudoMetricSpace (Z i)] [∀ i, Nonempty (Z i)]
    (embed : ∀ i, Z i → Y) (iso : ∀ i, Isometry (embed i))
    {r mult lo hi : ℝ} (rn : 0 ≤ r) (mp : 0 < mult)
    (lo' hi' : I → ℝ) (lon : ∀ i, 0 ≤ lo' i) (hin : ∀ i, 0 ≤ hi' i)
    (lower : (∑ i, lo' i) = mult*lo) (upper : (∑ i, hi' i) = mult*hi)
    (cover : ∀ y : Y, mult ≤ ∑ i, if y ∈ Set.range (embed i) then (1:ℝ) else 0)
    (loc : ∀ i, Valid (Z i) r (lo' i) (hi' i)) : Valid Y r lo hi := by
  intro X _ point w wn
  let pieces (i : I) (x : X) := if point x ∈ Set.range (embed i) then w x else 0
  have pn (i : I) (x : X) : 0 ≤ pieces i x := by dsimp [pieces]; split <;> first | exact wn x | exact le_rfl
  have ple (i : I) (x : X) : pieces i x ≤ w x := by dsimp [pieces]; split <;> first | exact le_rfl | exact wn x
  have mult_le (x : X) : mult*w x ≤ ∑ i, pieces i x := calc
    _ ≤ (∑ i, if point x ∈ Set.range (embed i) then (1:ℝ) else 0)*w x :=
      mul_le_mul_of_nonneg_right (cover (point x)) (wn x)
    _ = _ := by
      rw [sum_mul]
      apply sum_congr rfl
      intro i _
      by_cases hit : point x ∈ Set.range (embed i)
      · rw [if_pos hit,one_mul]
        exact (if_pos hit).symm
      · rw [if_neg hit,zero_mul]
        exact (if_neg hit).symm
  have sumMass : mult*demandMass w ≤ ∑ i, demandMass (pieces i) := by
    unfold demandMass
    rw [mul_sum,sum_comm]
    exact sum_le_sum fun x _ => mult_le x
  let f := metricConcentration point w
  have parentMono : Monotone f := metricConcentration_mono point w wn
  have local_bound (i : I) :
      demandMass (pieces i)*r^2 ≤ lo' i*J f 0 (r/2)+hi' i*J f (r/2) r := by
    let q (x : X) : Z i := if h : point x ∈ Set.range (embed i) then Classical.choose h
      else Classical.choice inferInstance
    have same (x : X) (pos : 0 < pieces i x) : embed i (q x) = point x := by
      by_cases h : point x ∈ Set.range (embed i)
      · have eq : q x = Classical.choose h := dif_pos h
        rw [eq]
        exact Classical.choose_spec h
      · have zero : pieces i x = 0 := if_neg h
        linarith only [zero,pos]
    let m := metricConcentration q (pieces i)
    have sub (s : ℝ) : m s ≤ f s :=
      concentration_of_subweights_le (embed i) (iso i) point q w (pieces i) wn (pn i) (ple i) same s
    have mm : Monotone m := metricConcentration_mono q (pieces i) (pn i)
    have first : J m 0 (r/2) ≤ J f 0 (r/2) := intervalIntegral.integral_mono_on
      (by positivity) mm.intervalIntegrable parentMono.intervalIntegrable (fun s _ => sub s)
    have last : J m (r/2) r ≤ J f (r/2) r := intervalIntegral.integral_mono_on
      (by linarith) mm.intervalIntegrable parentMono.intervalIntegrable (fun s _ => sub s)
    exact (loc i X q (pieces i) (pn i)).trans (add_le_add
      (mul_le_mul_of_nonneg_left first (lon i)) (mul_le_mul_of_nonneg_left last (hin i)))
  change demandMass w*r^2 ≤ lo*J f 0 (r/2)+hi*J f (r/2) r
  apply le_of_mul_le_mul_left _ mp
  calc
    _ = (mult*demandMass w)*r^2 := by ring
    _ ≤ (∑ i, demandMass (pieces i))*r^2 := mul_le_mul_of_nonneg_right sumMass (sq_nonneg _)
    _ = ∑ i, demandMass (pieces i)*r^2 := sum_mul .. 
    _ ≤ ∑ i, (lo' i*J f 0 (r/2)+hi' i*J f (r/2) r) :=
      sum_le_sum fun i _ => local_bound i
    _ = mult*(lo*J f 0 (r/2)+hi*J f (r/2) r) := by
      rw [sum_add_distrib,← sum_mul,← sum_mul,lower,upper]
      ring

/-- A single skewed piece gives a skew for the whole cover, using the
ordinary sharp test on the remaining pieces. -/
theorem combine_with_skew {I : Type*} [Fintype I] {Y : Type u}
    [PseudoMetricSpace Y] [Nonempty Y] {Z : I → Type u}
    [∀ i, PseudoMetricSpace (Z i)] [∀ i, Nonempty (Z i)]
    (embed : ∀ i, Z i → Y) (iso : ∀ i, Isometry (embed i))
    {r mult L : ℝ} (rn : 0 ≤ r) (mp : 0 < mult) (Lp : 0 < L)
    (len : I → ℝ) (ln : ∀ i, 0 ≤ len i) (total : (∑ i, len i) = mult*L)
    (cover : ∀ y : Y, mult ≤ ∑ i, if y ∈ Set.range (embed i) then (1:ℝ) else 0)
    (ord : ∀ i, Ordinary (Z i) r (len i)) (j : I) (jp : 0 < len j)
    {d : ℝ} (dp : 0 < d) (d1 : d ≤ 1) (skew : Skew (Z j) r (len j) d) :
    ∃ e, 0 < e ∧ e ≤ 1 ∧ Skew Y r L e := by
  let extra := len j*d
  let e := extra/(mult*L)
  have extra_pos : 0 < extra := mul_pos jp dp
  have denom : 0 < mult*L := mul_pos mp Lp
  have ep : 0 < e := div_pos extra_pos denom
  have bound : extra ≤ len j := mul_le_of_le_one_right (ln j) d1
  have jle : len j ≤ mult*L := total ▸ single_le_sum (f := len) (fun i _ => ln i) (mem_univ j)
  have e1 : e ≤ 1 := (div_le_iff₀ denom).2 (by simpa only [one_mul] using bound.trans jle)
  have eq : mult*(L*e) = extra := by
    dsimp [e]
    field_simp
  let shift (i : I) := if i=j then extra else 0
  let a (i : I) := len i+shift i
  let b (i : I) := len i-shift i
  have an (i : I) : 0 ≤ a i := by
    by_cases h : i=j
    · exact add_nonneg (ln i) (by simp [shift,h,extra_pos.le])
    · simpa [a,shift,h] using ln i
  have bn (i : I) : 0 ≤ b i := by
    by_cases h : i=j
    · simpa [b,shift,h] using sub_nonneg.mpr bound
    · simpa [b,shift,h] using ln i
  have shifts : (∑ i, shift i) = extra := by simp [shift]
  have sum_a : (∑ i, a i) = mult*(L*(1+e)) := by
    dsimp only [a]
    rw [sum_add_distrib,total,shifts]
    nlinarith only [eq]
  have sum_b : (∑ i, b i) = mult*(L*(1-e)) := by
    dsimp only [b]
    rw [sum_sub_distrib,total,shifts]
    nlinarith only [eq]
  have local_test (i : I) : Valid (Z i) r (a i) (b i) := by
    by_cases h : i=j
    · subst i
      have lo : a j = len j*(1+d) := by
        dsimp only [a,shift,extra]
        rw [if_pos rfl]
        ring
      have hi : b j = len j*(1-d) := by
        dsimp only [b,shift,extra]
        rw [if_pos rfl]
        ring
      rw [lo,hi]
      exact skew
    · simpa only [Ordinary,a,b,shift,if_neg h,add_zero,sub_zero] using ord i
  exact ⟨e,ep,e1,combine embed iso rn mp a b an bn sum_a sum_b cover local_test⟩

end GraphBurning.BandTests

#print axioms GraphBurning.BandTests.skew_of_improved
#print axioms GraphBurning.BandTests.combine

#print axioms GraphBurning.BandTests.combine_with_skew
