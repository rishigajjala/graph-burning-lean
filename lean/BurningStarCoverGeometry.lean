import BurningFiniteTreeDemand
import BurningStarMassBounds
import BurningTerminalSubgraphs
import Mathlib.Tactic

open GraphBurning.StarOverlap GraphBurning.BudgetDiscretization GraphBurning.FiniteTreeDemand

namespace GraphBurning.StarCoverGeometry

variable {I X Y : Type*} [PseudoMetricSpace Y]

/-- Near-star data needed at the finite demand sites. The final inequality
says that every atom is within Δ of its branch's root-to-tip segment. -/
structure ArmData (branch : X → I) (point : X → Y) (root tip : I → Y) (Δ : ℝ) : Prop where
  error_nonneg : 0 ≤ Δ
  core : ∀ i j, dist (root i) (root j) ≤ Δ
  length : ∀ i, dist (root i) (tip i) ≤ 1+Δ
  maximal : ∀ x, dist (root (branch x)) (point x) ≤ dist (root (branch x)) (tip (branch x))
  tube : ∀ x, dist (root (branch x)) (point x)+dist (point x) (tip (branch x)) ≤
    dist (root (branch x)) (tip (branch x))+2*Δ

variable {branch : X → I} {point : X → Y} {root tip : I → Y} {Δ : ℝ}
variable (T : TreeGeometry Y) (H : ArmData branch point root tip Δ)

include T H

private theorem same_arm (x y : X) (same : branch x = branch y) :
    dist (point x) (point y) ≤
      max (dist (point x) (tip (branch x))) (dist (point y) (tip (branch y))) := by
  have four := T.four_point (point x) (point y) (root (branch x)) (tip (branch x))
  rw [dist_comm (point x) (root (branch x)),dist_comm (point y) (root (branch x))] at four
  have mx := H.maximal x
  have my := H.maximal y
  rw [← same] at my ⊢
  rcases max_cases (dist (root (branch x)) (point x)+dist (point y) (tip (branch x)))
    (dist (point x) (tip (branch x))+dist (root (branch x)) (point y)) with c|c
  · rw [c.1] at four; exact le_max_of_le_right (by linarith)
  · rw [c.1] at four; exact le_max_of_le_left (by linarith)

omit T in
private theorem root_bound (x y : X) : dist (point x) (point y) ≤
    dist (root (branch x)) (point x)+Δ+dist (root (branch y)) (point y) := by
  have h := dist_triangle (point x) (root (branch x)) (point y)
  rw [dist_comm (point x) (root (branch x))] at h
  linarith [dist_triangle (root (branch x)) (root (branch y)) (point y),H.core (branch x) (branch y)]

private theorem single_diam (x y : X) (same : branch x = branch y) :
    dist (point x) (point y) ≤ 1+3*Δ := by
  have cap (x : X) : dist (point x) (tip (branch x)) ≤ 1+3*Δ := by
    linarith [H.tube x,H.length (branch x),dist_nonneg (x := root (branch x)) (y := point x)]
  exact (same_arm T H x y same).trans (max_le (cap x) (cap y))

/-- If all exceptional atoms are farther than t from their tips, a single
radius-(1−t/4) ball can capture one branch and every exceptional atom. -/
theorem capture_balls [Fintype X] [Nonempty Y] {t : ℝ} (small : 10*Δ ≤ t) (cap : t ≤ 1/5) :
    ∃ c : I → Y, ∀ i x, branch x=i ∨ t < dist (point x) (tip (branch x)) →
      dist (c i) (point x) ≤ 1-t/4 := by
  classical
  let S (i : I) := Finset.univ.filter (fun x => branch x=i ∨ t < dist (point x) (tip (branch x)))
  have fit (i : I) : Fits point (1-t/4) (S i) := by
    intro x hx y hy
    by_cases same : branch x = branch y
    · linarith [single_diam T H x y same,H.error_nonneg]
    have bound (x : X) : dist (root (branch x)) (point x) ≤ 1+Δ :=
      (H.maximal x).trans (H.length _)
    have short (x : X) (far : t < dist (point x) (tip (branch x))) :
        dist (root (branch x)) (point x) ≤ 1-t+3*Δ := by linarith [H.tube x,H.length (branch x)]
    obtain hx|hx := (Finset.mem_filter.mp hx).2
    · have hy := ((Finset.mem_filter.mp hy).2).resolve_left (fun h => same (hx.trans h.symm))
      linarith [root_bound H x y,bound x,short y hy]
    · linarith [root_bound H x y,short x hx,bound y]
  choose c hc using fun i => (fits_iff_exists_ball T point (by linarith : 0 ≤ 1-t/4) (S i)).mp (fit i)
  exact ⟨c,fun i x hx => hc i x (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩)⟩

open Classical in
/-- A designated large branch and all shallow atoms fit in the large ball.
The deep atoms of each remaining branch fit in one small ball. -/
theorem shifted_balls [Fintype X] [Nonempty Y] (j : I) {r : ℝ} (r0 : 0 ≤ r) (rh : r ≤ 1/2) :
    ∃ c : I → Y, ∃ index : X → I, ∀ x,
      dist (c (index x)) (point x) ≤ (if index x=j then 1-r+4*Δ else r+4*Δ) := by
  classical
  let ix (x : X) := if dist (root (branch x)) (point x) ≤ 1-2*r then j else branch x
  let rad (i : I) := if i=j then 1-r+4*Δ else r+4*Δ
  let S (i : I) := Finset.univ.filter (fun x => ix x=i)
  have size (x : X) : dist (root (branch x)) (point x) ≤ 1+Δ := (H.maximal x).trans (H.length _)
  have fit (i : I) : Fits point (rad i) (S i) := by
    intro x hx y hy
    have ix0 := (Finset.mem_filter.mp hx).2
    have iy0 := (Finset.mem_filter.mp hy).2
    by_cases large : i=j
    · simp only [rad,if_pos large]
      by_cases same : branch x=branch y
      · linarith [single_diam T H x y same,H.error_nonneg]
      have shallow : dist (root (branch x)) (point x) ≤ 1-2*r ∨
          dist (root (branch y)) (point y) ≤ 1-2*r := by
        by_contra! h
        simp only [ix,if_neg (not_le.mpr h.1)] at ix0
        simp only [ix,if_neg (not_le.mpr h.2)] at iy0
        exact same (ix0.trans iy0.symm)
      rcases shallow with h|h <;> linarith [root_bound H x y,size x,size y,H.error_nonneg]
    · simp only [rad,if_neg large]
      have deep (z : X) (hz : ix z=i) :
          branch z=i ∧ 1-2*r < dist (root (branch z)) (point z) := by
        by_cases h : dist (root (branch z)) (point z) ≤ 1-2*r
        · exact (large (by simpa [ix,h] using hz.symm)).elim
        · exact ⟨by simpa [ix,h] using hz,lt_of_not_ge h⟩
      have ax := deep x ix0
      have ay := deep y iy0
      apply (same_arm T H x y (ax.1.trans ay.1.symm)).trans
      apply max_le <;> linarith [H.tube x,H.tube y,H.length (branch x),H.length (branch y),H.error_nonneg,ax.2,ay.2]
  have nonneg (i : I) : 0 ≤ rad i := by dsimp only [rad]; split <;> linarith [H.error_nonneg]
  choose c hc using fun i => (fits_iff_exists_ball T point (nonneg i) (S i)).mp (fit i)
  exact ⟨c,ix,fun x => hc (ix x) x (Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩)⟩

#print axioms capture_balls
#print axioms shifted_balls
/-- The actual concentration profile satisfies the perturbed star inequality
at every radius up to one half. -/
theorem shifted_profile [Fintype I] [Nonempty I] [Fintype X] [Nonempty Y] (w : X → ℝ)
    (hw : ∀ x,0 ≤ w x) (unit : ∑ x,w x=1) {r : ℝ} (r0 : 0 ≤ r) (rh : r ≤ 1/2) :
    1 ≤ metricConcentration point w (1-r+4*Δ) +
      ((Fintype.card I : ℝ)-1)*metricConcentration point w (r+4*Δ) := by
  classical
  let j : I := Classical.choice inferInstance
  obtain ⟨c,ix,covered⟩ := shifted_balls T H j r0 rh
  let rad (i : I) := if i=j then 1-r+4*Δ else r+4*Δ
  let S (i : I) := Finset.univ.filter (fun x => ix x=i)
  let m := metricConcentration point w
  have cap (i : I) : ∑ x ∈ S i,w x ≤ m (rad i) := by
    apply (concentration_is_max T point w hw (show 0 ≤ rad i by dsimp only [rad]; split <;> linarith [H.error_nonneg])).2
    refine ⟨S i,fits_of_ball point (c i) (fun x hx => ?_),rfl⟩
    obtain h := (Finset.mem_filter.mp hx).2
    exact h ▸ covered x
  have total := Finset.sum_le_sum (s := Finset.univ) (fun i _ => cap i)
  have sums : (∑ i,∑ x ∈ S i,w x) = 1 := by
    simp only [S,Finset.sum_filter]
    rw [Finset.sum_comm]
    simpa using unit
  rw [sums] at total
  have one (i : I) : m (rad i) = m (r+4*Δ) +
      (if i=j then m (1-r+4*Δ)-m (r+4*Δ) else 0) := by by_cases h : i=j <;> simp [rad,h]
  simp_rw [one] at total
  rw [Finset.sum_add_distrib] at total
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true] at total
  change 1 ≤ m (1-r+4*Δ)+_ * m (r+4*Δ)
  linarith

open GraphBurning.TerminalSubgraphs GraphBurning.MetricRealization GraphBurning.TerminalTour

omit T H in
/-- On an actual weighted branch the root-to-tip tube bound follows from
the length outside that path, for every point on its continuous edges. -/
theorem weighted_tube {V : Type*} {G : SimpleGraph V} [Fintype G.edgeSet] (tree : G.IsTree)
    (o v : V) (w : Sym2 V → ℝ) (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e)
    (x : Space (weightedSegments tree o w hw)) :
    let A := weightedSegments tree o w hw
    let L := GraphBurning.TreeFourPoint.weightedPathDist G w v o
    dist (vertex A o) x + dist x (vertex A v) ≤ L+2*((∑ e ∈ G.edgeFinset,w e)-L) := by
  obtain ⟨f,lip,first,_,visits⟩ := metric_terminal_first_visits tree v o w hw
  obtain ⟨s,least,cap⟩ := visits x
  have hs := least.1.1
  have travel := lip.dist_le_mul s 0
  simp only [least.1.2,first 0 le_rfl,NNReal.coe_one,one_mul,Real.dist_eq,sub_zero,abs_of_nonneg hs] at travel
  rw [dist_comm x (vertex _ o)] at cap
  linarith

#print axioms shifted_profile
#print axioms weighted_tube

open GraphBurning.StarStability GraphBurning.StarMassBounds MeasureTheory

/-- A putative violating demand is already coarsely close to the flat
profile. The shifted star cover gives the explicit errors 52Δ and 105Δ
before the shortest-pair argument improves the latter to 7G. -/
theorem coarse_profile [Fintype I] [Nonempty I] [Fintype X] [Nonempty Y]
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (unit : ∑ x,w x=1) {a d : ℝ}
    (p3 : 3 ≤ (Fintype.card I : ℝ)) (dmax : d ≤ 1/12) (small : 4*Δ ≤ 1/2)
    (lengthError : 1/a ≤ 1/(Fintype.card I : ℝ)+Δ)
    (violation : J (metricConcentration point w) 0 1 - 1/a ≤ d*skew (metricConcentration point w)) :
    let m := metricConcentration point w
    skew m ≤ 52*Δ ∧ m (3/5) ≤ 1/(Fintype.card I : ℝ)+105*Δ := by
  let p : ℝ := Fintype.card I
  let m := metricConcentration point w
  let ε := 4*Δ
  have e0 : 0 ≤ ε := by dsimp [ε]; linarith [H.error_nonneg]
  have hm : Monotone m := metricConcentration_mono point w hw
  have bounded (r : ℝ) : 0 ≤ m r ∧ m r ≤ 1 := by
    obtain ⟨c,eq⟩ := metricConcentration_attained point w r
    dsimp only [m]; rw [← eq,← unit]
    exact ⟨Finset.sum_nonneg (fun i _ => hw i), Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset ..) (fun i _ _ => hw i)⟩
  have gain := shifted_middle hm p3 e0 (le_refl ε) small (show p*(1/3) ≤ p-2 by dsimp [p]; linarith)
    (fun r hr => shifted_profile T H w hw unit (e0.trans hr.1) hr.2)
  have low := intervalIntegral.integral_add_adjacent_intervals
    (hm.intervalIntegrable (μ := volume) (a := 0) (b := ε)) (hm.intervalIntegrable (b := 1/2))
  have high := intervalIntegral.integral_add_adjacent_intervals
    (hm.intervalIntegrable (μ := volume) (a := 1/2) (b := 1-ε)) (hm.intervalIntegrable (b := 1))
  have all := intervalIntegral.integral_add_adjacent_intervals
    (hm.intervalIntegrable (μ := volume) (a := 0) (b := 1/2)) (hm.intervalIntegrable (b := 1))
  have l0 : 0 ≤ J m 0 ε := intervalIntegral.integral_nonneg e0 (fun r _ => (bounded r).1)
  have h0 : 0 ≤ J m (1-ε) 1 := intervalIntegral.integral_nonneg (by linarith) (fun r _ => (bounded r).1)
  change J m 0 ε + J m ε (1/2) = J m 0 (1/2) at low
  change J m (1/2) (1-ε) + J m (1-ε) 1 = J m (1/2) 1 at high
  change J m 0 (1/2)+J m (1/2) 1 = J m 0 1 at all
  have G0 : 0 ≤ skew m := by
    simpa [skew] using oscillation_le_skew hm (by norm_num : (0:ℝ)≤0) (le_rfl : (0:ℝ)≤0) (by norm_num)
  have inv : 2*(1/p) ≤ 1 := by
    have z : 0 < p := by dsimp [p]; linarith
    rw [show 2*(1/p)=2/p by ring,div_le_iff₀ z]; dsimp [p]; linarith
  change (1-2*ε)/p - 2*ε*(m (1-ε+ε)-m ε) ≤ score m (1/3) ε (1/2) at gain
  rw [score,show (1:ℝ)-1/2=1/2 by norm_num] at gain
  have os : m (1-ε+ε)-m ε ≤ 1 := by linarith [(bounded (1-ε+ε)).2,(bounded ε).1]
  have main : 1/p-3*ε ≤ J m 0 1-(1/3)*skew m := by
    unfold skew
    rw [div_eq_mul_inv] at gain
    rw [one_div] at inv ⊢
    nlinarith [mul_le_mul_of_nonneg_left inv e0,mul_le_mul_of_nonneg_left os e0]
  have v : J m 0 1-1/a ≤ d*skew m := violation
  have len : 1/a ≤ 1/p+Δ := lengthError
  have g : skew m ≤ 52*Δ := by
    dsimp only [ε] at main
    linarith [mul_le_mul_of_nonneg_right dmax G0]
  exact ⟨g,by linarith [three_fifths_le hm,mul_le_mul_of_nonneg_right dmax G0,H.error_nonneg]⟩

#print axioms coarse_profile

omit T H in
/-- Actual weighted branch subgraphs supply all finite arm data. Atoms in the
central subtree may be assigned to any branch whose root is within Δ. -/
theorem armData_of_regions {V I X : Type*} {G : SimpleGraph V} [Fintype G.edgeSet]
    (tree : G.IsTree) (base : V) (w : Sym2 V → ℝ) (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e)
    (R : I → Region G) (branch : X → I) (point : X → Space (Region.ambient tree base w hw))
    {Δ : ℝ} (Δ0 : 0 ≤ Δ)
    (core : ∀ i j, GraphBurning.TreeFourPoint.weightedPathDist G w (R i).root.val (R j).root.val ≤ Δ)
    (lo : ∀ i, Δ ≤ GraphBurning.TreeFourPoint.weightedPathDist G w (R i).root.val (R i).tip.val)
    (hi : ∀ i, GraphBurning.TreeFourPoint.weightedPathDist G w (R i).root.val (R i).tip.val ≤ 1+Δ)
    (farthest : ∀ i (x : (R i).subgraph.verts),
      GraphBurning.TreeFourPoint.weightedPathDist G w x.val (R i).root.val ≤
        GraphBurning.TreeFourPoint.weightedPathDist G w (R i).tip.val (R i).root.val)
    (off : ∀ i, ((R i).piece tree base w hw).offPath ≤ Δ)
    (membership : ∀ x, (∃ z, (R (branch x)).inclusion tree base w hw z = point x) ∨
      dist (vertex (Region.ambient tree base w hw) (R (branch x)).root.val) (point x) ≤ Δ) :
    ArmData branch point (fun i => vertex (Region.ambient tree base w hw) (R i).root.val)
      (fun i => vertex (Region.ambient tree base w hw) (R i).tip.val) Δ := by
  let A := Region.ambient tree base w hw
  let o := fun i => vertex A (R i).root.val
  let y := fun i => vertex A (R i).tip.val
  have length (i : I) : ((R i).piece tree base w hw).height = dist (o i) (y i) := by
    rw [Region.piece_height]
    change _ = dist (vertex A _) (vertex A _)
    rw [dist_comm,weighted_vertex_dist]
  refine ⟨Δ0,fun i j => ?_,fun i => ?_,fun x => ?_,fun x => ?_⟩
  · rw [weighted_vertex_dist]; exact core i j
  · rw [weighted_vertex_dist]; exact hi i
  · rcases membership x with ⟨z,hz⟩|close
    · rw [← hz]
      have h := (R (branch x)).height_bound tree base w hw (farthest _) z
      rw [Region.piece_attachment,length] at h
      exact h
    · exact close.trans (by rw [weighted_vertex_dist]; exact lo _)
  · let i := branch x
    rcases membership x with ⟨z,hz⟩|close
    · have h := weighted_tube ((R i).treeOf tree) (R i).root (R i).tip ((R i).weight w)
        ((R i).weight_nonneg w hw) z
      let f := (R i).inclusion tree base w hw
      have if0 : Isometry f := (R i).inclusion_isometry tree base w hw
      have ho : f (vertex ((R i).model tree w hw) (R i).root) = o i := (R i).inclusion_vertex _ _ _ _ _
      have hy : f (vertex ((R i).model tree w hw) (R i).tip) = y i := (R i).inclusion_vertex _ _ _ _ _
      change dist (o i) (point x)+dist (point x) (y i) ≤ dist (o i) (y i)+2*Δ
      rw [← hz,← length,← ho,← hy]
      change dist (f _) (f z)+dist (f z) (f _) ≤ _
      rw [if0.dist_eq,if0.dist_eq]
      change _ ≤ ((R i).piece tree base w hw).height + 2*((R i).piece tree base w hw).offPath at h
      linarith [off i]
    · change dist (o i) (point x)+dist (point x) (y i) ≤ dist (o i) (y i)+2*Δ
      change dist (o i) (point x) ≤ Δ at close
      linarith [dist_triangle (point x) (o i) (y i),dist_comm (point x) (o i)]

#print axioms armData_of_regions

open Classical in
noncomputable def branchMass [Fintype X] (label : X → I) (w : X → ℝ) (i : I) :=
  ∑ x ∈ Finset.univ.filter (fun x => label x=i),w x

omit T H in
theorem branchMass_sum [Fintype I] [Fintype X] (label : X → I) (w : X → ℝ) :
    ∑ i, branchMass label w i = ∑ x,w x := by
  classical
  simp only [branchMass,Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

/-- The union of branches i and j has diameter at most the maximum of the
one-branch diameter bound and the length of their root-routed tip path. -/
theorem pair_mass [Fintype X] [Nonempty Y] (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (i j : I) (different : i ≠ j) {r : ℝ} (size : 1+3*Δ ≤ 2*r)
    (route : dist (root i) (tip i)+dist (root i) (root j)+dist (root j) (tip j) ≤ 2*r) :
    branchMass branch w i + branchMass branch w j ≤ metricConcentration point w r := by
  classical
  let A (i : I) := Finset.univ.filter (fun x => branch x=i)
  have disj : Disjoint (A i) (A j) := Finset.disjoint_left.mpr (fun x hi hj =>
    different ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2))
  change (∑ x ∈ A i,w x)+(∑ x ∈ A j,w x) ≤ _
  rw [← Finset.sum_union disj]
  apply (concentration_is_max T point w hw (by linarith [H.error_nonneg] : 0 ≤ r)).2
  refine ⟨A i ∪ A j,?_,rfl⟩
  intro x hx y hy
  have cross (x y : X) (hx : branch x=i) (hy : branch y=j) : dist (point x) (point y) ≤ 2*r := by
    have left := H.maximal x
    have right := H.maximal y
    rw [hx] at left
    rw [hy] at right
    linarith [dist_triangle (point x) (root i) (point y),dist_triangle (root i) (root j) (point y),
      dist_comm (point x) (root i)]
  obtain a|a := Finset.mem_union.mp hx <;> obtain b|b := Finset.mem_union.mp hy
  · exact (single_diam T H x y ((Finset.mem_filter.mp a).2.trans (Finset.mem_filter.mp b).2.symm)).trans size
  · exact cross x y (Finset.mem_filter.mp a).2 (Finset.mem_filter.mp b).2
  · rw [dist_comm]; exact cross y x (Finset.mem_filter.mp b).2 (Finset.mem_filter.mp a).2
  · exact (single_diam T H x y ((Finset.mem_filter.mp a).2.trans (Finset.mem_filter.mp b).2.symm)).trans size

/-- In the nontrivial branch of the stability proof, the finite tail area
and total branch-mass imbalance are both bounded by constants times G. -/
theorem relative_bounds [Fintype I] [Nonempty I] [Fintype X] [Nonempty Y]
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (unit : ∑ x,w x=1) {a d : ℝ} (p3 : 3 ≤ (Fintype.card I : ℝ))
    (dmax : d ≤ 1/12) (small : 4*Δ ≤ 1/2) (size : 1+3*Δ ≤ 2*(3/5))
    (close : 105*Δ ≤ 1/(4*(Fintype.card I : ℝ)^2)) (near : 3/5 ≤ a/(Fintype.card I : ℝ))
    (lengthError : 1/a ≤ 1/(Fintype.card I : ℝ)+Δ)
    (next : Equiv.Perm I) (distinct : ∀ i, i ≠ next i) (L : I → ℝ) (cycle : ∑ i,L i ≤ 2*a)
    (pairBound : ∀ i, max (1+3*Δ) (dist (root i) (tip i)+dist (root i) (root (next i))+
      dist (root (next i)) (tip (next i))) ≤ L i)
    (violation : J (metricConcentration point w) 0 1 - 1/a ≤ d*skew (metricConcentration point w))
    {s u : ℝ} (s0 : 10*Δ ≤ s) (su : s ≤ u) (u1 : u ≤ 1/5) :
    let G := skew (metricConcentration point w)
    let p := (Fintype.card I : ℝ)
    (∑ i, |1/p-branchMass branch w i|) ≤ (14*p)*G ∧
      J (tailMass (fun x => dist (point x) (tip (branch x))) w) s u ≤ 9*G := by
  classical
  let m := metricConcentration point w
  let p : ℝ := Fintype.card I
  have p0 : 0 < p := Nat.cast_pos.mpr Fintype.card_pos
  have hm : Monotone m := metricConcentration_mono point w hw
  have G0 : 0 ≤ skew m := by
    simpa [skew] using oscillation_le_skew hm (by norm_num : (0:ℝ)≤0) (le_rfl : (0:ℝ)≤0) (by norm_num)
  have upper (i : I) : branchMass branch w i ≤ m (3/5) := by
    apply (concentration_is_max T point w hw (by norm_num : (0:ℝ)≤3/5)).2
    refine ⟨Finset.univ.filter (fun x => branch x=i),?_,rfl⟩
    intro x hx y hy
    exact (single_diam T H x y ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)).trans size
  have sum : ∑ i, branchMass branch w i = 1 := (branchMass_sum _ _).trans unit
  have coarse := (coarse_profile T H w hw unit p3 dmax small lengthError violation).2
  have pair := gain_from_shortest_pair m (branchMass branch w) L next sum a cycle upper
    (by dsimp only [m,p]; linarith) (fun i r h => pair_mass T H w hw i (next i) (distinct i)
      ((le_max_left _ _).trans ((pairBound i).trans h)) ((le_max_right _ _).trans ((pairBound i).trans h)))
  have rel := relative_profile hm p0 near (by linarith : d ≤ 1) violation (fun _ => pair)
  refine ⟨(branch_imbalance _ sum upper).trans ?_,?_⟩
  · change 2*p*(m (3/5)-1/p) ≤ 14*p*skew m
    nlinarith [mul_le_mul_of_nonneg_left rel p0.le]
  · have h := tail_area_of_balls branch point (fun x => dist (point x) (tip (branch x))) w hw unit
      (show 1 < (Fintype.card I : ℝ) by linarith) (by linarith [H.error_nonneg] : 0 ≤ s) su
      (by linarith : u ≤ 2) (W := 7) (by linarith [hm (by norm_num : (1/2:ℝ)≤3/5)])
      (fun t ht => capture_balls T H (s0.trans ht.1) (ht.2.trans u1))
    apply h.trans
    change (p/(p-1))*(4+(u-s)*7)*skew m ≤ 9*skew m
    apply mul_le_mul_of_nonneg_right _ G0
    have pr : 3 ≤ p := p3
    have ratio : p/(p-1) ≤ 3/2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    have dur : u-s ≤ 1/5 := by linarith [H.error_nonneg]
    nlinarith [mul_le_mul_of_nonneg_right ratio (by linarith : 0 ≤ 4+(u-s)*7)]

#print axioms pair_mass
#print axioms relative_bounds

end GraphBurning.StarCoverGeometry
