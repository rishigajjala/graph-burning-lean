import BurningPackedStarModels
import BurningCoefficientTest

open SimpleGraph Finset Set MeasureTheory
open GraphBurning.StarStability GraphBurning.MetricRealization GraphBurning.LinearStarBudget
open GraphBurning.BudgetDiscretization
open scoped Classical

namespace GraphBurning.StarExtraction

/-- The probability profile of uniform demand on p separated sites stays below
1/p up to the separation radius. -/
theorem packing_profile {X Y : Type*} [Fintype X] [PseudoMetricSpace Y] [Nonempty Y]
    (point : X → Y) (S : Finset X) {p : ℕ} (count : S.card=p) (pp : 0<p)
    {ε : ℝ} (en : 0≤ε) (e1 : ε≤1)
    (far : ∀ x∈S,∀ y∈S,x≠y → 2*(1-ε)≤dist (point x) (point y)) :
    ∃ w∈stdSimplex ℝ X, J (metricConcentration point w) 0 1 ≤ 1/(p:ℝ)+ε := by
  classical
  have rp : 0<(p:ℝ) := Nat.cast_pos.mpr pp
  let w (x : X) : ℝ := if x∈S then 1/(p:ℝ) else 0
  have weight (A : Finset X) : ∑ x∈A,w x = ((A.filter (·∈S)).card:ℝ)/p := by
    dsimp only [w]
    rw [←sum_filter]
    simp [div_eq_mul_inv]
  have wn (x : X) : 0≤w x := by dsimp only [w]; split <;> positivity
  have unit : ∑ x,w x=1 := by
    rw [weight,show (univ.filter (·∈S))=S by ext; simp,count,div_self rp.ne']
  refine ⟨w,⟨wn,unit⟩,?_⟩
  let m := metricConcentration point w
  have mono : Monotone m := metricConcentration_mono point w wn
  have all (r : ℝ) : m r≤1 := by
    obtain ⟨c,h⟩ := metricConcentration_attained point w r
    have sub := sum_le_sum_of_subset_of_nonneg (filter_subset (fun x => dist c (point x)≤r) univ) (fun x _ _ => wn x)
    change _ ≤ 1
    rw [←unit]
    change metricConcentration point w r≤_
    rw [←h]
    exact sub
  have low (r : ℝ) (hr : r<1-ε) : m r≤1/(p:ℝ) := by
    obtain ⟨c,h⟩ := metricConcentration_attained point w r
    let A := univ.filter (fun x => dist c (point x)≤r)
    have card : (A.filter (·∈S)).card≤1 := by
      apply Finset.card_le_one.mpr
      intro x hx y hy
      by_contra ne
      have ⟨xa,xs⟩ := mem_filter.mp hx
      have ⟨ya,ys⟩ := mem_filter.mp hy
      have dx := (mem_filter.mp xa).2
      have dy := (mem_filter.mp ya).2
      have tri := dist_triangle (point x) c (point y)
      rw [_root_.dist_comm (point x) c] at tri
      linarith only [dx,dy,tri,far x xs y ys ne,hr]
    change m r≤_
    rw [show m r=∑ x∈A,w x from h.symm,weight]
    exact div_le_div_of_nonneg_right (by exact_mod_cast card) rp.le
  have l := intervalIntegral.integral_mono_on_of_le_Ioo (μ:=volume) (show 0≤1-ε by linarith)
    mono.intervalIntegrable (intervalIntegrable_const (c:=1/(p:ℝ))) (fun r hr => low r hr.2)
  have r := intervalIntegral.integral_mono_on (μ:=volume) (show 1-ε≤1 by linarith)
    mono.intervalIntegrable (intervalIntegrable_const (c:=(1:ℝ))) (fun t _ => all t)
  rw [intervalIntegral.integral_const,smul_eq_mul] at l r
  have add : J m 0 (1-ε)+J m (1-ε) 1=J m 0 1 :=
    intervalIntegral.integral_add_adjacent_intervals mono.intervalIntegrable mono.intervalIntegrable
  change J m 0 1≤_
  change J m 0 (1-ε)≤_ at l
  change J m (1-ε) 1≤_ at r
  nlinarith only [l,r,add,mul_nonneg en (one_div_nonneg.mpr rp.le)]

/-- A coarse p-star of error ε has deficit at most (p²+1)ε.
The upper bound is uniform over the shape of the piece. -/
theorem PackedStar.deficit_le {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (P : PackedStar G n) (np : 0<n) (long : 2*n≤P.graph.edgeFinset.card) (e1 : P.error≤1) :
    P.deficit≤((((P.extra:ℝ)+1)^2)+1)*P.error := by
  let v := vertex (scaledSegments P.tree P.base n)
  letI : Nonempty (Space (scaledSegments P.tree P.base n)) := ⟨v P.base⟩
  let p : ℝ := (P.extra:ℝ)+1
  let c := coefficient v
  let a : ℝ := (P.graph.edgeFinset.card:ℝ)/n
  have pos : 0<p := by dsimp [p]; positivity
  have en : 0≤P.error := (show (0:ℝ)≤1/n by positivity).trans P.mesh
  have sep (x) (hx : x∈P.first) (y) (hy : y∈P.first) (ne : x≠y) :
      2*(1-P.error)≤dist (v x) (v y) := by rw [scaled_vertex_dist]; exact P.separation x hx y hy ne
  obtain ⟨w,hw,test⟩ := packing_profile v P.first P.count (by omega) en e1 sep
  rw [Nat.cast_add,Nat.cast_one] at test
  obtain ⟨cn,_,valid⟩ := coefficient_of_normalized_tree P.tree P.base np long
  let m := metricConcentration v w
  change J m 0 1≤1/p+P.error at test
  have h := (valid w hw).trans (mul_le_mul_of_nonneg_left test cn)
  change 1≤c*(1/p+P.error) at h
  have amax : a-p≤P.error := (abs_le.mp P.length).2
  change a-c≤(p^2+1)*P.error
  have nn := mul_nonneg (sq_nonneg p) en
  by_cases small : c≤p
  · have h' := mul_le_mul_of_nonneg_right h pos.le
    have eq : c*(1/p+P.error)*p=c+c*p*P.error := by field_simp
    rw [eq,one_mul] at h'
    have upper := mul_le_mul_of_nonneg_right small (mul_nonneg pos.le en)
    nlinarith only [h',amax,upper]
  · nlinarith only [small,amax,nn]


/-- A single coarse packing tolerance enforces the row-wise error bound
required by the integer arm schedule whenever the star count is linear. -/
theorem packed_error_threshold (B s : ℕ) {θ : ℝ} (tp : 0<θ) :
    ∃ ε : ℝ,0<ε ∧ ε≤1 ∧ ∃ N : ℕ,∀ n≥N,∀ (q : ℕ),θ*(n:ℝ)≤q →
      ∀ (δ : ℝ),δ≤((B:ℝ)^2+1)*ε →
      6*(errorSlope B n*δ+errorOffset B s)≤q := by
  let A : ℝ := 100*((B:ℝ)+1)^2*(1000*(B:ℝ))
  let L : ℝ := (B:ℝ)^2+1
  let E := errorOffset B s
  have an : 0≤A := by dsimp [A]; positivity
  have lp : 0<L := by dsimp [L]; positivity
  let F := 12*(A+1)*L
  have fp : 0<F := by dsimp [F]; positivity
  let ε := min 1 (θ/F)
  have ep : 0<ε := lt_min zero_lt_one (div_pos tp fp)
  have tiny : ε*F≤θ := (le_div_iff₀ fp).mp (min_le_right ..)
  obtain ⟨N,big⟩ := exists_nat_gt (12*E/θ)
  refine ⟨ε,ep,min_le_left ..,N,?_⟩
  intro n hn q many δ small
  have slope : errorSlope B n=A*n := by dsimp [errorSlope,A]; ring
  have en : 12*E ≤ θ*(n:ℝ) := by
    have h : 12*E/θ ≤ n := big.le.trans (by exact_mod_cast hn)
    simpa only [mul_comm] using (div_le_iff₀ tp).mp h
  change δ≤L*ε at small
  have h := mul_le_mul_of_nonneg_left small (show 0≤12*A by positivity)
  have extra := mul_nonneg lp.le ep.le
  have bound : 12*A*δ≤θ := by dsimp only [F] at tiny; nlinarith only [h,tiny,extra]
  have j := mul_le_mul_of_nonneg_right bound (Nat.cast_nonneg (α:=ℝ) n)
  rw [slope]
  change 6*(A*n*δ+E)≤(q:ℝ)
  nlinarith only [many,en,j]

end GraphBurning.StarExtraction
#print axioms GraphBurning.StarExtraction.PackedStar.deficit_le

#print axioms GraphBurning.StarExtraction.packed_error_threshold
