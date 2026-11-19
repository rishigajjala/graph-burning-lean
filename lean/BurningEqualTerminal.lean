import BurningStarTerminal
import BurningStarOverlap
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Logic.Equiv.Fin.Rotate
import BurningTerminalTour
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

open MeasureTheory GraphBurning.BudgetDiscretization GraphBurning.StarTerminal GraphBurning.StarOverlap
open scoped BigOperators

namespace GraphBurning.TourOrder

private theorem rotate_distinct {n : ℕ} (hn : 3 ≤ n+1) (i : Fin (n+1)) :
    finRotate _ i ≠ i ∧ (finRotate _).symm i ≠ finRotate _ i := by
  have one : (1 : Fin (n+1)) ≠ 0 := by
    intro h
    have hx : 1 % (n+1) = 0 := congrArg Fin.val h
    rw [Nat.mod_eq_of_lt (by omega)] at hx
    omega
  have two : (1 : Fin (n+1)) + 1 ≠ 0 := by
    intro h
    have h' : (1 % (n+1) + 1 % (n+1)) % (n+1) = 0 := congrArg Fin.val h
    have hx : 1 % (n+1) = 1 := Nat.mod_eq_of_lt (by omega)
    rw [hx,Nat.mod_eq_of_lt (by omega)] at h'
    omega
  constructor
  · simpa [finRotate_apply] using one
  · intro eq
    have twice := congrArg (finRotate (n+1)) eq
    rw [Equiv.apply_symm_apply,finRotate_apply,finRotate_apply, add_assoc] at twice
    exact two (add_left_cancel (show i+(1+1) = i+0 by simpa using twice.symm))

private theorem sorted_cost {Y : Type*} [PseudoMetricSpace Y] {n : ℕ}
    (u : Fin (n+1) → ℝ) (mono : Monotone u) (L : ℝ) (range : ∀ k, u k ∈ Set.Icc 0 L)
    (f : ℝ → Y) (lip : LipschitzWith 1 f) (closed : f L = f 0) :
    ∑ k, dist (f (u k)) (f (u (finRotate _ k))) ≤ L := by
  classical
  have step (k : Fin (n+1)) : dist (f (u k)) (f (u (finRotate _ k))) ≤
      (u (finRotate _ k)-u k) + (if k = Fin.last n then L else 0) := by
    by_cases h : k = Fin.last n
    · subst k
      simp only [finRotate_last, ite_true]
      have a := lip.dist_le_mul (u (Fin.last n)) L
      have b := lip.dist_le_mul 0 (u 0)
      simp only [NNReal.coe_one,one_mul,Real.dist_eq] at a b
      rw [abs_of_nonpos (sub_nonpos.mpr (range _).2),closed] at a
      rw [abs_of_nonpos (sub_nonpos.mpr (range _).1)] at b
      exact (dist_triangle _ (f 0) _).trans (by linarith)
    · have lt : k.val < n := by
        have := k.isLt
        have kn : k.val ≠ n := fun e => h (Fin.ext e)
        omega
      have rot : finRotate _ k = ⟨k.val+1,Nat.succ_lt_succ lt⟩ := finRotate_of_lt lt
      have order : k ≤ finRotate _ k := by rw [rot]; exact Nat.le_succ _
      have a := lip.dist_le_mul (u k) (u (finRotate _ k))
      simpa only [NNReal.coe_one,one_mul,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (mono order)),
        if_neg h,add_zero, neg_sub] using a
  have allsteps := Finset.sum_le_sum (s := Finset.univ) (fun k _ => step k)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Equiv.sum_comp (finRotate (n+1)) u] at allsteps
  simpa using allsteps

/-- Any finite family of at least three marked points on a closed unit-speed
tour has a cyclic order with distinct neighbors and total cost at most its length. -/
theorem cycle_of_closed_tour {I Y : Type*} [Fintype I] [PseudoMetricSpace Y]
    (count : 3 ≤ Fintype.card I) (z : I → Y) (L : ℝ) (f : ℝ → Y) (lip : LipschitzWith 1 f)
    (closed : f L = f 0) (hit : ∀ i, ∃ t ∈ Set.Icc 0 L, f t = z i) :
    ∃ next : Equiv.Perm I, (∀ i, next i ≠ i) ∧ (∀ i, next.symm i ≠ next i) ∧
      ∑ i, dist (z i) (z (next i)) ≤ L := by
  classical
  obtain ⟨n,card⟩ := Nat.exists_eq_succ_of_ne_zero (show Fintype.card I ≠ 0 by omega)
  choose t range hits using hit
  let e := (Fintype.equivFinOfCardEq card).symm
  let σ := Tuple.sort (t ∘ e)
  let enum := σ.trans e
  let next := (enum.symm.trans (finRotate (n+1))).trans enum
  have mono : Monotone (t ∘ enum) := Tuple.monotone_sort (t ∘ e)
  have good := rotate_distinct (show 3 ≤ n+1 by omega)
  refine ⟨next,?_,?_,?_⟩
  · intro i eq
    apply (good (enum.symm i)).1
    simpa [next] using congrArg enum.symm eq
  · intro i eq
    apply (good (enum.symm i)).2
    simpa [next] using congrArg enum.symm eq
  · have bound := sorted_cost (t ∘ enum) mono L (fun k => range (enum k)) f lip closed
    rw [← enum.sum_comp (fun i => dist (z i) (z (next i)))]
    simpa [Function.comp_def,hits,next] using bound

#print axioms cycle_of_closed_tour
open GraphBurning.MetricRealization GraphBurning.TerminalTour GraphBurning.TreeFourPoint

/-- The doubled-edge contour of the weighted hull orders its marked points
with total distance at most twice the hull length. -/
theorem cycle_of_weighted_hull {I V : Type*} [Fintype I] (count : 3 ≤ Fintype.card I)
    {G : SimpleGraph V} [Fintype G.edgeSet] (tree : G.IsTree) (root : V) (w : Sym2 V → ℝ)
    (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) (z : I → Space (weightedSegments tree root w hw)) :
    ∃ next : Equiv.Perm I, (∀ i, next i ≠ i) ∧ (∀ i, next.symm i ≠ next i) ∧
      ∑ i, dist (z i) (z (next i)) ≤ 2*(∑ e ∈ G.edgeFinset, w e) := by
  obtain ⟨f,lip,first,last,visits⟩ := metric_terminal_first_visits tree root root w hw
  have zero : weightedPathDist G w root root = 0 := by
    rw [← weighted_vertex_dist tree root w hw root root,dist_self]
  rw [zero,sub_zero,zero_add] at last
  refine cycle_of_closed_tour count z _ f lip ((last _ le_rfl).trans (first _ le_rfl).symm) ?_
  intro i
  obtain ⟨t,least,bound⟩ := visits (z i)
  rw [zero,sub_zero] at bound
  refine ⟨t,⟨least.1.1,?_⟩,least.1.2⟩
  linarith [dist_nonneg (x := z i) (y := vertex (weightedSegments tree root w hw) root)]

#print axioms cycle_of_weighted_hull
end GraphBurning.TourOrder

namespace GraphBurning.EqualTerminal

private abbrev low := Set.Icc (0:ℝ) (1/2)
private abbrev high := Set.Icc (1/2:ℝ) 1

private theorem monotone_integrable {g : ℝ → ℝ} (hg : Monotone g) {a b : ℝ} (_hab : a ≤ b) :
    IntegrableOn g (Set.Icc a b) := by
  rw [integrableOn_Icc_iff_integrableOn_Ioc]
  exact (hg.intervalIntegrable (μ := volume) (a := a) (b := b)).1

private noncomputable def step (t w : ℝ) (r : ℝ) : ℝ :=
  (Set.Ici (t/2)).indicator (fun _ => w) r

private theorem step_integrable (t w : ℝ) : IntegrableOn (step t w) high :=
  (integrable_const w).indicator measurableSet_Ici

private theorem step_integral {t : ℝ} (ht : 1 ≤ t) (w : ℝ) :
    (∫ r in high, step t w r) = w * max (2-t) 0 / 2 := by
  unfold step
  rw [integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici, setIntegral_const]
  have inter : Set.Ici (t/2) ∩ high = Set.Icc (t/2) 1 := by
    ext r
    simp only [Set.mem_inter_iff,Set.mem_Ici,Set.mem_Icc,high]
    constructor
    · rintro ⟨a,_,b⟩; exact ⟨a,b⟩
    · rintro ⟨a,b⟩; exact ⟨a,by linarith,b⟩
  rw [inter,Real.volume_real_Icc,smul_eq_mul]
  by_cases c : t ≤ 2
  · rw [max_eq_left (by linarith), max_eq_left (by linarith)]; ring
  · rw [max_eq_right (by linarith),max_eq_right (by linarith)]; ring

variable {I Y : Type*} [Fintype I] [Nonempty I] [PseudoMetricSpace Y] [Nonempty Y]
variable {X : I → Type*} [∀ i, Fintype (X i)]

/-- Radius-independent tip distance, expressed through the terminal roots. -/
def pairLength (o : I → Y) (H : I → ℝ) (i j : I) := H i + dist (o i) (o j) + H j

/-- Difference between the full terminal height and the depth of a demand point. -/
def shortfall (o : I → Y) (H : I → ℝ) (point : (Σ i, X i) → Y) (i : I) (x : X i) :=
  H i - dist (o i) (point ⟨i,x⟩)

/-- Twice the integrated eligible mass in the direction from i to j. -/
noncomputable def excess (o : I → Y) (H : I → ℝ) (point : (Σ i, X i) → Y)
    (w : ∀ i, X i → ℝ) (i j : I) : ℝ :=
  ∑ x, w i x * max (shortfall o H point i x - (pairLength o H i j-2)) 0

omit [Fintype I] [Nonempty I] [Nonempty Y] in
private theorem active_eq (o : I → Y) (H : I → ℝ) (point : (Σ i, X i) → Y)
    (w : ∀ i, X i → ℝ) (i j : I) (r : ℝ) :
    activeMass o H point w r i j = ∑ x, step (dist (o i) (o j)+H j+dist (o i) (point ⟨i,x⟩)) (w i x) r := by
  classical
  apply Finset.sum_congr rfl
  intro x _
  unfold Eligible step Set.indicator
  change (if _ ≤ 2*r then _ else _) = (if _/2 ≤ r then _ else _)
  split_ifs <;> first | rfl | linarith

omit [Fintype I] [Nonempty I] [Nonempty Y] in
/-- Finite-demand layer-cake identity for the actual eligible mass in the
directed-overlap theorem. The lower bound on root separation makes all
thresholds occur in or above the integration interval. -/
theorem active_integral (o : I → Y) (H : I → ℝ) (point : (Σ i, X i) → Y)
    (w : ∀ i, X i → ℝ) (i j : I) (separation : 1 ≤ dist (o i) (o j)) (hj : 0 ≤ H j) :
    (∫ r in high, activeMass o H point w r i j) = excess o H point w i j / 2 := by
  simp_rw [active_eq]
  rw [integral_finsetSum _ (fun _ _ => step_integrable _ _)]
  unfold excess
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  rw [step_integral (by linarith [dist_nonneg (x := o i) (y := point ⟨i,x⟩)])]
  congr 3
  unfold shortfall pairLength
  ring

omit [Fintype I] [Nonempty I] [Nonempty Y] in
private theorem active_integrable (o : I → Y) (H : I → ℝ) (point : (Σ i, X i) → Y)
    (w : ∀ i, X i → ℝ) (i j : I) : IntegrableOn (fun r => activeMass o H point w r i j) high := by
  simp_rw [active_eq]
  exact integrable_finsetSum _ fun _ _ => step_integrable _ _

noncomputable def profile (point : (Σ i, X i) → Y) (w : ∀ i, X i → ℝ) (r : ℝ) : ℝ :=
  metricConcentration point (fun v => w v.1 v.2/(Fintype.card I : ℝ)) r

omit [Nonempty I] in
private theorem profile_mono (point : (Σ i, X i) → Y) (w : ∀ i, X i → ℝ) (hw : ∀ i x, 0 ≤ w i x) :
    Monotone (profile point w) :=
  metricConcentration_mono _ _ fun _ => div_nonneg (hw _ _) (Nat.cast_nonneg _)

noncomputable def upperGain (point : (Σ i, X i) → Y) (w : ∀ i, X i → ℝ) : ℝ :=
  ∫ r in high, profile point w r - 1/(Fintype.card I : ℝ)

noncomputable def lowerLoss (point : (Σ i, X i) → Y) (w : ∀ i, X i → ℝ) : ℝ :=
  ∫ r in low, 1/(Fintype.card I : ℝ) - profile point w r

omit [Nonempty Y] in
private theorem int_upper_excess (point : (Σ i, X i) → Y) (w : ∀ i, X i → ℝ) :
    (∫ r in high, (Fintype.card I : ℝ)*profile point w r - 1) =
      (Fintype.card I : ℝ)*upperGain point w := by
  have hp : (Fintype.card I : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  rw [upperGain, ← integral_const_mul]
  congr 1
  funext r
  field_simp

/-- Sum the two oriented excesses around each marked terminal. -/
theorem integrated_overlap (tree : TreeGeometry Y) (base : Y) (o : I → Y) (H : I → ℝ)
    (point : (Σ i, X i) → Y) (w : ∀ i, X i → ℝ) (hw : ∀ i x, 0 ≤ w i x)
    (unit : ∀ i, ∑ x, w i x = 1) (height : ∀ i x, dist (o i) (point ⟨i,x⟩) ≤ H i)
    (small : ∀ i, H i ≤ 1/2) (hn : ∀ i, 0 ≤ H i)
    (sep : ∀ i j, i ≠ j → 1 ≤ dist (o i) (o j))
    (prev next : I → I) (hp : ∀ j, prev j ≠ j) (hne : ∀ j, next j ≠ j)
    (hd : ∀ j, prev j ≠ next j) :
    let p : ℝ := Fintype.card I
    ∑ j, (excess o H point w (prev j) j + excess o H point w (next j) j)
      ≤ 2*(2*p-1)*p*upperGain point w := by
  classical
  let p : ℝ := Fintype.card I
  let α := activeMass o H point w
  let m := profile point w
  have mInt : IntegrableOn m high := monotone_integrable (profile_mono point w hw) (by norm_num)
  have h := setIntegral_mono_on (μ := volume) (s := high)
    (integrable_finsetSum _ fun j _ => (active_integrable o H point w (prev j) j).add
      (active_integrable o H point w (next j) j))
    (((mInt.const_mul p).sub (integrable_const (1:ℝ))).const_mul (2*p-1))
    measurableSet_Icc (fun r hr => directed_terminal_overlap tree base o H point w hw unit
      (fun i => (small i).trans hr.1) height prev next hp hne hd)
  have per (j : I) : (∫ r in high, activeMass o H point w r (prev j) j + activeMass o H point w r (next j) j) =
      excess o H point w (prev j) j/2+excess o H point w (next j) j/2 := by
    rw [integral_add (active_integrable o H point w (prev j) j) (active_integrable o H point w (next j) j),
      active_integral o H point w _ _ (sep _ _ (hp j)) (hn j),active_integral o H point w _ _ (sep _ _ (hne j)) (hn j)]
  simp only [integral_finsetSum _ (fun j _ => (active_integrable o H point w (prev j) j).add
    (active_integrable o H point w (next j) j)), integral_const_mul] at h
  simp only [Pi.add_apply,per] at h
  change _ ≤ (2*p-1)*(∫ r in high, p*m r-1) at h
  rw [int_upper_excess] at h
  change _ ≤ 2*(2*p-1)*p*upperGain point w
  have half : ∑ j, (excess o H point w (prev j) j/2+excess o H point w (next j) j/2) =
      (∑ j, (excess o H point w (prev j) j+excess o H point w (next j) j))/2 := by
    rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro j _; ring
  rw [half] at h
  change _ ≤ (2*p-1)*(p*upperGain point w) at h
  linarith

#print axioms active_integral
#print axioms integrated_overlap
private theorem concentration_le_one {Z A : Type*} [PseudoMetricSpace Z] [Nonempty Z] [Fintype A]
    (t : A → Z) (w : A → ℝ) (hw : ∀ x, 0 ≤ w x) (unit : ∑ x, w x = 1) (r : ℝ) :
    metricConcentration t w r ≤ 1 := by
  classical
  obtain ⟨c,hc⟩ := metricConcentration_attained t w r
  rw [← hc,← unit]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun x _ _ => hw x)

private theorem trace_integrable {A : Type*} [Fintype A] (τ w : A → ℝ)
    (nonneg : ∀ x, 0 ≤ τ x) (hw : ∀ x, 0 ≤ w x) (unit : ∑ x, w x = 1) :
    IntegrableOn (fun r => 1-metricConcentration τ w r) (Set.Ioi 0) := by
  classical
  let L := ∑ x, τ x
  have ln : 0 ≤ L := Finset.sum_nonneg fun x _ => nonneg x
  have td (x : A) : τ x ≤ L := Finset.single_le_sum (fun i _ => nonneg i) (Finset.mem_univ x)
  have sat (r : ℝ) (large : L ≤ r) : metricConcentration τ w r = 1 := by
    have full : metricBallMass τ w r 0 = 1 := by
      have all (x : A) : dist (0:ℝ) (τ x) ≤ r := by simpa [Real.dist_eq, abs_of_nonneg (nonneg x)] using (td x).trans large
      simp only [metricBallMass,Finset.sum_filter,all,ite_true,unit]
    apply le_antisymm (concentration_le_one τ w hw unit r)
    rw [← full]
    apply le_csSup _ (Set.mem_range_self 0)
    use 1
    rintro _ ⟨c,rfl⟩
    rw [← unit]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun x _ _ => hw x)
  have h : IntegrableOn (fun r => 1-metricConcentration τ w r) (Set.Icc 0 L) :=
    (integrable_const (1:ℝ)).sub (monotone_integrable (metricConcentration_mono τ w hw) ln)
  apply (h.integrable_indicator measurableSet_Icc).integrableOn.congr_fun _ measurableSet_Ioi
  intro r hr
  by_cases mem : r ∈ Set.Icc 0 L
  · exact Set.indicator_of_mem mem _
  · have large : L ≤ r := le_of_not_ge (fun le => mem ⟨le_of_lt hr,le⟩)
    simp [Set.indicator_of_notMem mem,sat r large]

/-- Integrating the pointwise walk comparison bounds the small-radius loss
by the full integrated deficits on the individual lines. -/
theorem integrated_trace (point : (Σ i, X i) → Y) (w τ : ∀ i, X i → ℝ)
    (hw : ∀ i x, 0 ≤ w i x) (hn : ∀ i x, 0 ≤ τ i x) (unit : ∀ i, ∑ x, w i x = 1)
    (walk : I → ℝ → Y) (trace : ∀ i t x, dist (walk i t) (point ⟨i,x⟩) ≤ |t-τ i x|) :
    (Fintype.card I : ℝ)^2*lowerLoss point w ≤
      ∑ i, ∫ r in Set.Ioi 0, 1-metricConcentration (τ i) (w i) r := by
  classical
  let p : ℝ := Fintype.card I
  have hp : p ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  have localInt (i : I) : IntegrableOn (fun r => 1-metricConcentration (τ i) (w i) r) low :=
    (integrable_const (1:ℝ)).sub (monotone_integrable (metricConcentration_mono _ _ (hw i)) (by norm_num))
  have eachRadius (r : ℝ) :
      p^2*(1/p-profile point w r) ≤ ∑ i, (1-metricConcentration (τ i) (w i) r) := by
    have h := terminal_trace_sum X τ w hw point walk trace r
    change _ ≤ p^2*profile point w r at h
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
    change _ ≤ p - _
    rw [mul_sub, show p^2*(1/p) = p by field_simp]
    linarith
  have lhs : IntegrableOn (fun r => p^2*(1/p-profile point w r)) low :=
    ((integrable_const (1/p)).sub (monotone_integrable (profile_mono point w hw) (by norm_num))).const_mul _
  have h := setIntegral_mono_on (μ := volume) lhs (integrable_finsetSum _ (fun i _ => localInt i))
    measurableSet_Icc (fun r _ => eachRadius r)
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => localInt i)] at h
  apply h.trans
  apply Finset.sum_le_sum
  intro i _
  rw [show low = Set.Icc (0:ℝ) (1/2) from rfl, integral_Icc_eq_integral_Ioc]
  exact setIntegral_mono_set (trace_integrable _ _ (hn i) (hw i) (unit i))
    (ae_of_all _ fun r => sub_nonneg.mpr (concentration_le_one _ _ (hw i) (unit i) r))
    (ae_of_all _ (fun r (hr : r ∈ Set.Ioc (0:ℝ) (1/2)) => hr.1))

#print axioms integrated_trace
/-- At radius one half, every terminal fits inside a ball and every ball
meets at most one terminal's demands. Equal terminal masses force m=1/p. -/
theorem midpoint_profile (o : I → Y) (point : (Σ i, X i) → Y) (w : ∀ i, X i → ℝ)
    (hw : ∀ i x, 0 ≤ w i x) (unit : ∀ i, ∑ x, w i x = 1)
    (height : ∀ i x, dist (o i) (point ⟨i,x⟩) ≤ 1/2)
    (separated : ∀ i j, i ≠ j → ∀ x y, 1 < dist (point ⟨i,x⟩) (point ⟨j,y⟩)) :
    profile point w (1/2) = 1/(Fintype.card I : ℝ) := by
  classical
  let p : ℝ := Fintype.card I
  have pos : 0 < p := Nat.cast_pos.mpr Fintype.card_pos
  let weight (v : Σ i, X i) := w v.1 v.2
  let part (c : Y) (i : I) := ∑ x, if dist c (point ⟨i,x⟩) ≤ 1/2 then w i x else 0
  have decomposition (c : Y) : metricBallMass point weight (1/2) c = ∑ i, part c i := by
    simp [metricBallMass,part,weight,Finset.sum_filter,Fintype.sum_sigma]
  have pn (c : Y) (i : I) : 0 ≤ part c i := Finset.sum_nonneg fun x _ => by
    split <;> first | exact hw _ _ | exact le_rfl
  have upper (c : Y) : metricBallMass point weight (1/2) c ≤ 1 := by
    rw [decomposition]
    by_cases hits : ∃ i x, dist c (point ⟨i,x⟩) ≤ 1/2
    · obtain ⟨i,x,hx⟩ := hits
      rw [Finset.sum_eq_single i]
      · rw [← unit i]
        exact Finset.sum_le_sum fun y _ => by split <;> first | rfl | exact hw _ _
      · intro j _ hji
        have miss (y : X j) : ¬dist c (point ⟨j,y⟩) ≤ 1/2 := by
          intro hy
          have tri := dist_triangle (point ⟨j,y⟩) c (point ⟨i,x⟩)
          rw [dist_comm (point ⟨j,y⟩) c] at tri
          linarith [separated j i hji y x]
        simp only [part,if_neg (miss _),Finset.sum_const_zero]
      · simp
    · push Not at hits
      have miss (i : I) (x : X i) : ¬dist c (point ⟨i,x⟩) ≤ 1/2 := not_le.mpr (hits i x)
      simp only [part,if_neg (miss _ _),Finset.sum_const_zero,zero_le_one]
  have exactMass : metricConcentration point weight (1/2) = 1 := by
    obtain ⟨c,hc⟩ := metricConcentration_attained point weight (1/2)
    refine le_antisymm (hc.ge.trans (upper c)) ?_
    let i := Classical.choice (inferInstance : Nonempty I)
    have one : part (o i) i = 1 := by simp only [part,height i,ite_true,unit]
    apply one.symm.le.trans
    apply (Finset.single_le_sum (fun j _ => pn (o i) j) (Finset.mem_univ i)).trans
    rw [← decomposition]
    exact le_csSup ⟨1,Set.forall_mem_range.mpr upper⟩ (Set.mem_range_self (o i))
  have scale := metricConcentration_mul point weight (1/2) (1/p) (by positivity)
  have normalize : (fun x => (1/p)*weight x) = (fun v : Σ i, X i => w v.1 v.2/p) := by
    funext x; dsimp [weight]; ring
  rw [normalize,exactMass,mul_one] at scale
  exact scale

/-- From a cyclic order of the terminal tips, an off-path length bound, and
parametrized terminal walks, deduce the equal-mass skew. All probability
inequalities follow from these geometric data. -/
theorem skew_of_terminal_geometry (tree : TreeGeometry Y) (base : Y) (o : I → Y) (H : I → ℝ)
    (point : (Σ i, X i) → Y) (w τ : ∀ i, X i → ℝ) (hw : ∀ i x, 0 ≤ w i x)
    (unit : ∀ i, ∑ x, w i x = 1) (height : ∀ i x, dist (o i) (point ⟨i,x⟩) ≤ H i)
    (small : ∀ i, H i ≤ 1/2) (hn : ∀ i, 0 ≤ H i)
    (sep : ∀ i j, i ≠ j → 1 ≤ dist (o i) (o j))
    (midpoint : profile point w (1/2) = 1/(Fintype.card I : ℝ))
    (next : Equiv.Perm I) (hne : ∀ j, next j ≠ j) (hd : ∀ j, next.symm j ≠ next j)
    (a hull : ℝ) (E : I → ℝ) (en : ∀ i, 0 ≤ E i) (outside : ∑ i, E i ≤ a-hull)
    (cycle : ∑ i, pairLength o H i (next i) ≤ 2*hull)
    (walk : I → ℝ → Y) (trace : ∀ i t x, dist (walk i t) (point ⟨i,x⟩) ≤ |t-τ i x|)
    (tn : ∀ i x, 0 ≤ τ i x) (time : ∀ i x, τ i x ≤ shortfall o H point i x+2*E i)
    (pc : 3 ≤ (Fintype.card I : ℝ)) (close : |a-(Fintype.card I : ℝ)| ≤ 1/1000) :
    let p : ℝ := Fintype.card I
    let b := lowerLoss point w
    let g := upperGain point w
    (b+g)/(30*p) ≤ (1/p+g-b)-1/a := by
  classical
  let p : ℝ := Fintype.card I
  let b := lowerLoss point w
  let g := upperGain point w
  let s := shortfall o H point
  let d := pairLength o H
  let A := excess o H point w
  let S (i : I) := ∑ x, w i x*s i x
  have sn (i : I) (x : X i) : 0 ≤ s i x := sub_nonneg.mpr (height i x)
  have b₀ : 0 ≤ b := setIntegral_nonneg measurableSet_Icc (fun r hr =>
    sub_nonneg.mpr ((profile_mono point w hw hr.2).trans_eq midpoint))
  have g₀ : 0 ≤ g := setIntegral_nonneg measurableSet_Icc (fun r hr =>
    sub_nonneg.mpr (midpoint.ge.trans (profile_mono point w hw hr.1)))
  have invne (j : I) : next.symm j ≠ j := by
    intro eq
    exact hne j (by simpa using (congrArg next eq).symm)
  have overlap := integrated_overlap tree base o H point w hw unit height small hn sep
    next.symm next invne hne hd
  have forward (f : I → I → ℝ) (e : Equiv.Perm I) :
      (∑ i, f (e.symm i) i) = ∑ i, f i (e i) := by
    simpa using (Equiv.sum_comp e (fun i => f (e.symm i) i)).symm
  have total : (∑ i, A i (next i))+(∑ i, A i (next.symm i)) ≤ 2*(2*p-1)*p*g := by
    change ∑ i, (A (next.symm i) i+A (next i) i) ≤ _ at overlap
    rw [Finset.sum_add_distrib,forward A next] at overlap
    simpa using ((forward A next.symm) ▸ overlap : _)
  have revcyc : (∑ i, d i (next.symm i)) ≤ 2*hull := by
    have symd (i j : I) : d i j = d j i := by dsimp [d,pairLength]; rw [dist_comm (o i) (o j)]; ring
    rw [← forward d next.symm]
    simpa [Equiv.symm_symm, symd (next _) _] using cycle
  have expect (i j : I) : S i + 2 - d i j ≤ A i j := by
    calc
      _ = ∑ x, w i x*(s i x - (d i j-2)) := by
        simp [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,unit,S]
        ring
      _ ≤ _ := Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (le_max_left _ _) (hw i x)
  have dir (f : I → I) (cyc : (∑ i, d i (f i)) ≤ 2*hull) :
      (∑ i, S i)+2*(p-hull) ≤ ∑ i, A i (f i) := by
    have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => expect i (f i)
    simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
    change (∑ i, S i)+p*2 - _ ≤ _ at h
    linarith
  have gain : 2*(p-hull)+(∑ i, S i) ≤ p*(2*p-1/2)*g := by
    nlinarith [dir next cycle,dir next.symm revcyc,mul_nonneg (show 0 ≤ p by dsimp [p]; positivity) g₀]
  obtain ⟨f,cyc,cheap⟩ : ∃ f : I → I, (∑ i,d i (f i)) ≤ 2*hull ∧
      (∑ i,A i (f i)) ≤ 2*p^2*g := by
    rcases le_total (∑ i,A i (next i)) (∑ i,A i (next.symm i)) with h|h
    · exact ⟨next,cycle,by nlinarith [mul_nonneg (show 0 ≤ p by dsimp [p]; positivity) g₀]⟩
    · exact ⟨next.symm,revcyc,by nlinarith [mul_nonneg (show 0 ≤ p by dsimp [p]; positivity) g₀]⟩
  let B (i : I) := max (d i (f i)-2+2*E i) 0
  let U (i : I) := ∑ x, w i x*max (τ i x-B i) 0
  have boundU (i : I) : U i ≤ A i (f i) := by
    apply Finset.sum_le_sum
    intro x _
    apply mul_le_mul_of_nonneg_left _ (hw i x)
    apply max_le_max_right
    have h := le_max_left (d i (f i)-2+2*E i) 0
    change τ i x-B i ≤ s i x - (d i (f i)-2)
    change _ ≤ B i at h
    linarith [time i x]
  have boundB (i : I) : B i ≤ d i (f i)-2+2*E i + A i (f i) := by
    have an : 0 ≤ A i (f i) := Finset.sum_nonneg fun x _ => mul_nonneg (hw i x) (le_max_right _ _)
    have sn' : 0 ≤ S i := Finset.sum_nonneg fun x _ => mul_nonneg (hw i x) (sn i x)
    apply max_le <;> linarith [expect i (f i),en i]
  have limits : (∑ i, B i) ≤ 2*(a-p)+2*p^2*g := by
    have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => boundB i
    simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      ← Finset.mul_sum] at h
    change (∑ i,B i) ≤ _-p*2+2*(∑ i,E i)+_ at h
    linarith
  have basic (i : I) : (∫ r in Set.Ioi 0, 1-metricConcentration (τ i) (w i) r) ≤ S i/2+E i := by
    apply (trace_deficit_half_mean _ _ (tn i) (hw i) (unit i)).trans
    have h := Finset.sum_le_sum (s := Finset.univ) fun x _ =>
      mul_le_mul_of_nonneg_left (time i x) (hw i x)
    simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,unit,one_mul] at h
    change _ ≤ S i+2*E i at h
    linarith
  have lowTrace := integrated_trace point w τ hw tn unit walk trace
  change p^2*b ≤ _ at lowTrace
  have bl := lowTrace.trans (Finset.sum_le_sum (fun i _ => basic i))
  rw [Finset.sum_add_distrib,← Finset.sum_div] at bl
  have sharp (i : I) : (∫ r in Set.Ioi 0, 1-metricConcentration (τ i) (w i) r) ≤
      3*B i/8+(5/8)*U i := trace_deficit _ _ (tn i) (hw i) (unit i) (le_max_right _ _)
  have sl := lowTrace.trans (Finset.sum_le_sum (fun i _ => sharp i))
  rw [Finset.sum_add_distrib,← Finset.sum_div,← Finset.mul_sum,← Finset.mul_sum] at sl
  apply terminal_skew_of_tour pc close b₀ g₀ outside gain bl limits
    ((Finset.sum_le_sum fun i _ => boundU i).trans cheap)
  linarith

#print axioms skew_of_terminal_geometry
omit [Nonempty I] in
/-- The concentration expressions F and G in the metric covering criterion,
written using the terminal loss and gain. -/
theorem profile_integrals (point : (Σ i, X i) → Y) (w : ∀ i, X i → ℝ) (hw : ∀ i x, 0 ≤ w i x) :
    let p := (Fintype.card I : ℝ)
    let m := profile point w
    (∫ r in Set.Icc (0:ℝ) 1, m r) = 1/p+upperGain point w-lowerLoss point w ∧
    (∫ r in high, m r)-(∫ r in low, m r) = lowerLoss point w+upperGain point w := by
  let m := profile point w
  have mono := profile_mono point w hw
  have hi : IntegrableOn m high := monotone_integrable mono (by norm_num)
  have lo : IntegrableOn m low := monotone_integrable mono (by norm_num)
  have split : (∫ r in Set.Icc (0:ℝ) 1, m r) = (∫ r in low,m r)+(∫ r in high,m r) := by
    have h := intervalIntegral.integral_add_adjacent_intervals
      (mono.intervalIntegrable (μ := volume) (a := 0) (b := 1/2))
      (mono.intervalIntegrable (μ := volume) (a := 1/2) (b := 1))
    simpa only [low,high, integral_Icc_eq_integral_Ioc,
      intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1/2),
      intervalIntegral.integral_of_le (by norm_num : (1/2:ℝ)≤1),
      intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1), m] using h.symm
  change (∫ r in Set.Icc (0:ℝ) 1,m r) = _ ∧ _ = _
  rw [split]
  let c := 1/(Fintype.card I : ℝ)
  have g : upperGain point w = (∫ r in high,m r)-(1/2)*c := by
    change (∫ r in high,m r-c) = _
    rw [integral_sub hi (integrable_const c),setIntegral_const,smul_eq_mul]
    norm_num [high,Real.volume_real_Icc]
  have b : lowerLoss point w = (1/2)*c-(∫ r in low,m r) := by
    change (∫ r in low,c-m r) = _
    rw [integral_sub (integrable_const c) lo,setIntegral_const,smul_eq_mul]
    norm_num [low,Real.volume_real_Icc]
  rw [g,b]
  change (_ = c+_-_ ∧ (∫ r in high,m r)-(∫ r in low,m r) = _)
  constructor <;> ring

open GraphBurning.MetricRealization GraphBurning.TerminalTour GraphBurning.TreeFourPoint

omit [Nonempty Y] in
/-- Checked weighted terminal tours supply all time and midpoint-comparison
hypotheses after isometric inclusion of the terminal into the ambient tree. -/
theorem realized_terminal_trace {W : Type*} {G : SimpleGraph W} [Fintype G.edgeSet]
    (tree : G.IsTree) (root tip : W) (len : Sym2 W → ℝ) (nonneg : ∀ e ∈ G.edgeSet, 0 ≤ len e)
    (embed : Space (weightedSegments tree root len nonneg) → Y) (iso : Isometry embed)
    {A : Type*} (demand : A → Space (weightedSegments tree root len nonneg)) :
    let T := weightedSegments tree root len nonneg
    let H := weightedPathDist G len tip root
    let E := (∑ e ∈ G.edgeFinset, len e)-H
    ∃ walk : ℝ → Y, ∃ τ : A → ℝ,
      (∀ x, 0 ≤ τ x) ∧ (∀ t x, dist (walk t) (embed (demand x)) ≤ |t-τ x|) ∧
      ∀ x, τ x ≤ (H-dist (embed (vertex T root)) (embed (demand x)))+2*E := by
  classical
  obtain ⟨f,lip,_,_,visits⟩ := metric_terminal_first_visits tree tip root len nonneg
  choose τ least bound using fun x => visits (demand x)
  refine ⟨embed ∘ f,τ,fun x => (least x).1.1,?_,?_⟩
  · intro t x
    change dist (embed (f t)) (embed (demand x)) ≤ _
    rw [iso.dist_eq,← (least x).1.2]
    simpa [Real.dist_eq] using lip.dist_le_mul t (τ x)
  · intro x
    rw [iso.dist_eq,dist_comm]
    exact bound x

#print axioms midpoint_profile
#print axioms profile_integrals
#print axioms realized_terminal_trace

/-- One terminal as an isometrically included finite weighted tree, rooted
at its attachment and with a chosen tip attaining its height. -/
structure TerminalPiece (Y : Type*) [PseudoMetricSpace Y] where
  V : Type*
  graph : SimpleGraph V
  [finiteEdges : Fintype graph.edgeSet]
  tree : graph.IsTree
  root : V
  tip : V
  len : Sym2 V → ℝ
  nonneg : ∀ e ∈ graph.edgeSet, 0 ≤ len e
  embed : Space (weightedSegments tree root len nonneg) → Y
  isometry : Isometry embed

attribute [instance] TerminalPiece.finiteEdges

namespace TerminalPiece
variable (P : TerminalPiece Y)
noncomputable abbrev model := weightedSegments P.tree P.root P.len P.nonneg
noncomputable abbrev attachment : Y := P.embed (vertex P.model P.root)
noncomputable abbrev height : ℝ := weightedPathDist P.graph P.len P.tip P.root
noncomputable abbrev offPath : ℝ := (∑ e ∈ P.graph.edgeFinset, P.len e)-P.height

omit [Nonempty Y] in
theorem height_nonneg : 0 ≤ P.height := by
  rw [height, ← weighted_vertex_dist P.tree P.root P.len P.nonneg P.tip P.root]
  exact dist_nonneg

omit [Nonempty Y] in
theorem offPath_nonneg : 0 ≤ P.offPath := by
  classical
  obtain ⟨q,hq⟩ := P.tree.connected.exists_isPath P.tip P.root
  apply sub_nonneg.mpr
  rw [height,weightedPathDist_eq_sum P.tree P.len q hq]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun e he =>
    P.graph.mem_edgeFinset.mpr (q.edges_subset_edgeSet (List.mem_toFinset.mp he)))
    (fun e he _ => P.nonneg e (P.graph.mem_edgeFinset.mp he))
end TerminalPiece

/-- Equal terminal masses give a uniform skew in the ambient concentration
integral. The inputs are geometric: the terminal inclusions, their separation
and heights, the cyclic tip-length bound, and the off-path edge budget. -/
theorem equal_terminal_skew (tree : TreeGeometry Y) (base : Y) (P : I → TerminalPiece Y)
    (demand : ∀ i, X i → Space (P i).model) (w : ∀ i, X i → ℝ)
    (hw : ∀ i x, 0 ≤ w i x) (unit : ∀ i, ∑ x, w i x = 1)
    (height : ∀ i x, dist (P i).attachment ((P i).embed (demand i x)) ≤ (P i).height)
    (small : ∀ i, (P i).height ≤ 1/2)
    (separation : ∀ i j, i ≠ j → 1 ≤ dist (P i).attachment (P j).attachment)
    (separated : ∀ i j, i ≠ j → ∀ x y, 1 < dist ((P i).embed (demand i x)) ((P j).embed (demand j y)))
    (next : Equiv.Perm I) (hne : ∀ j, next j ≠ j) (hd : ∀ j, next.symm j ≠ next j)
    (a hull : ℝ) (outside : ∑ i, (P i).offPath ≤ a-hull)
    (cycle : ∑ i, pairLength (fun j => (P j).attachment) (fun j => (P j).height) i (next i) ≤ 2*hull)
    (pc : 3 ≤ (Fintype.card I : ℝ)) (close : |a-(Fintype.card I : ℝ)| ≤ 1/1000) :
    let m := profile (fun v : Σ i, X i => (P v.1).embed (demand v.1 v.2)) w
    ((∫ r in Set.Icc (1/2:ℝ) 1,m r)-(∫ r in Set.Icc (0:ℝ) (1/2),m r))/(30*(Fintype.card I : ℝ)) ≤
      (∫ r in Set.Icc (0:ℝ) 1, m r)-1/a := by
  let point := fun v : Σ i, X i => (P v.1).embed (demand v.1 v.2)
  let o := fun i => (P i).attachment
  let H := fun i => (P i).height
  choose walk τ hn trace time using fun i => realized_terminal_trace
    (P i).tree (P i).root (P i).tip (P i).len (P i).nonneg (P i).embed (P i).isometry (demand i)
  have mid := midpoint_profile o point w hw unit (fun i x => (height i x).trans (small i)) separated
  have skew := skew_of_terminal_geometry tree base o H point w τ hw unit height small
    (fun i => (P i).height_nonneg) separation mid next hne hd a hull _ (fun i => (P i).offPath_nonneg)
    outside cycle walk trace hn time pc close
  have eqs := profile_integrals point w hw
  change ((∫ r in high, profile point w r)-(∫ r in low, profile point w r))/_ ≤
    (∫ r in Set.Icc (0:ℝ) 1, profile point w r)-1/a
  rw [eqs.1,eqs.2]
  exact skew

#print axioms equal_terminal_skew
/-- The terminal-subtree inequality, with the cyclic order produced by the
closed contour of a concrete weighted hull. The inclusion data give the
root-to-root tip distances and the edge budget outside that hull. -/
theorem equal_terminal_skew_of_hull {V : Type*} {G : SimpleGraph V} [Fintype G.edgeSet]
    (tree : TreeGeometry Y) (base : Y) (P : I → TerminalPiece Y)
    (demand : ∀ i, X i → Space (P i).model) (w : ∀ i, X i → ℝ)
    (hw : ∀ i x, 0 ≤ w i x) (unit : ∀ i, ∑ x, w i x = 1)
    (height : ∀ i x, dist (P i).attachment ((P i).embed (demand i x)) ≤ (P i).height)
    (η a : ℝ) (small : ∀ i, (P i).height ≤ η) (scale : η ≤ 1/(16*(Fintype.card I : ℝ)))
    (apart : ∀ i j, i ≠ j → ∀ x y, 2-2*η ≤ dist ((P i).embed x) ((P j).embed y))
    (hull : G.IsTree) (root : V) (len : Sym2 V → ℝ) (nonneg : ∀ e ∈ G.edgeSet, 0 ≤ len e)
    (tip : I → Space (weightedSegments hull root len nonneg))
    (routes : ∀ i j, i ≠ j →
      pairLength (fun k => (P k).attachment) (fun k => (P k).height) i j ≤ dist (tip i) (tip j))
    (outside : ∑ i, (P i).offPath ≤ a-(∑ e ∈ G.edgeFinset, len e))
    (pc : 3 ≤ Fintype.card I) (close : |a-(Fintype.card I : ℝ)| ≤ 1/1000) :
    let m := profile (fun v : Σ i, X i => (P v.1).embed (demand v.1 v.2)) w
    ((∫ r in Set.Icc (1/2:ℝ) 1,m r)-(∫ r in Set.Icc (0:ℝ) (1/2),m r))/(30*(Fintype.card I : ℝ)) ≤
      (∫ r in Set.Icc (0:ℝ) 1, m r)-1/a := by
  obtain ⟨next,ne,distinct,cycle⟩ :=
    GraphBurning.TourOrder.cycle_of_weighted_hull pc hull root len nonneg tip
  have pr : (3 : ℝ) ≤ Fintype.card I := by exact_mod_cast pc
  have bound : 1/(16*(Fintype.card I : ℝ)) < 1/2 := by
    apply (div_lt_iff₀ (by linarith : (0:ℝ)<16*(Fintype.card I : ℝ))).2
    linarith
  have gap : 1 < 2-2*η := by linarith
  apply equal_terminal_skew tree base P demand w hw unit height (fun i => by linarith [small i])
    (fun i j hij => gap.le.trans (apart i j hij _ _))
    (fun i j hij x y => gap.trans_le (apart i j hij _ _))
    next ne distinct a _ outside _ pr close
  exact (Finset.sum_le_sum (fun i _ => routes i (next i) (ne i).symm)).trans cycle

#print axioms equal_terminal_skew_of_hull

end GraphBurning.EqualTerminal
