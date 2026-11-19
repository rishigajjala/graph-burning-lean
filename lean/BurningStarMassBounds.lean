import BurningStarStability

open MeasureTheory
open GraphBurning.StarStability
namespace GraphBurning.StarMassBounds

private theorem addJ {m : ℝ → ℝ} (hm : Monotone m) (a b c : ℝ) :
    J m a b + J m b c = J m a c :=
  intervalIntegral.integral_add_adjacent_intervals hm.intervalIntegrable hm.intervalIntegrable

private theorem upperJ {m : ℝ → ℝ} (hm : Monotone m) {a b : ℝ} (ab : a ≤ b) :
    J m a b ≤ (b-a)*m b := by
  simpa [J,intervalIntegral.integral_const,smul_eq_mul] using
    intervalIntegral.integral_mono_on (g := fun _ => m b) (μ := volume) ab hm.intervalIntegrable
      intervalIntegrable_const (fun _ hx => hm hx.2)

private theorem lowerJ {m : ℝ → ℝ} (hm : Monotone m) {a b : ℝ} (ab : a ≤ b) :
    (b-a)*m a ≤ J m a b := by
  simpa [J,intervalIntegral.integral_const,smul_eq_mul] using
    intervalIntegral.integral_mono_on (f := fun _ => m a) (μ := volume) ab intervalIntegrable_const
      hm.intervalIntegrable (fun _ hx => hm hx.1)

/-- The profile at radius 3/5 is bounded in terms of its mean and skew,
with the sharp factor 3/2. -/
theorem three_fifths_le {m : ℝ → ℝ} (hm : Monotone m) : m (3/5) ≤ J m 0 1 + (3/2)*skew m := by
  unfold skew
  have low := upperJ hm (by norm_num : (0:ℝ) ≤ 1/2)
  have mid := lowerJ hm (by norm_num : (1/2:ℝ) ≤ 3/5)
  have high := lowerJ hm (by norm_num : (3/5:ℝ) ≤ 1)
  linarith [addJ hm 0 (1/2) 1,addJ hm (1/2) (3/5) 1]

/-- Bounding each branch by the mass of a common-radius ball bounds the
total variation error incurred by equalizing all branches. -/
theorem branch_imbalance {I : Type*} [Fintype I] [Nonempty I] (α : I → ℝ)
    (unit : ∑ i, α i = 1) {x : ℝ} (upper : ∀ i, α i ≤ x) :
    ∑ i, |1/(Fintype.card I : ℝ)-α i| ≤ 2*(Fintype.card I : ℝ)*(x-1/(Fintype.card I : ℝ)) := by
  let p : ℝ := Fintype.card I
  have p0 : 0 < p := Nat.cast_pos.mpr Fintype.card_pos
  have eq : p*(1/p) = 1 := by field_simp
  have all := Finset.sum_le_sum (s := Finset.univ) (fun i _ => upper i)
  rw [unit, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at all
  have cx : 1/p ≤ x := (div_le_iff₀ p0).mpr (by dsimp [p] at *; linarith)
  have item (i : I) : |1/p-α i| ≤ (x-α i)+(x-1/p) := by
    exact abs_le.mpr ⟨by linarith [upper i],by linarith [upper i]⟩
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => item i)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,unit] at sum
  change _ ≤ 2*p*(x-1/p)
  change _ ≤ p*x-1+(p*x-p*(1/p)) at sum
  nlinarith

private theorem upper_slice {m : ℝ → ℝ} (hm : Monotone m) {a b : ℝ}
    (lo : 1/2 ≤ a) (ab : a ≤ b) (hi : b ≤ 1) :
    J m a b -(b-a)*m (1/2) ≤ skew m := by
  have l := upperJ hm (by norm_num : (0:ℝ)≤1/2)
  have u := lowerJ hm lo
  have v := lowerJ hm hi
  have less := mul_le_mul_of_nonneg_left (hm (lo.trans ab)) (sub_nonneg.mpr hi)
  unfold skew
  nlinarith [addJ hm (1/2) a b,addJ hm (1/2) b 1]

/-- Averaging the balls that cover one branch and the far-from-tip atoms
on every other branch gives an integrated tail bound at the exact scale
required by the finite dyadic argument. -/
theorem tail_area {m D : ℝ → ℝ} (hm : Monotone m) (anti : Antitone D)
    {p s T W : ℝ} (p1 : 1 < p) (s0 : 0 ≤ s) (sT : s ≤ T) (T2 : T ≤ 2)
    (massError : m (1/2)-1/p ≤ W*skew m)
    (captured : ∀ t ∈ Set.Icc s T, 1/p + ((p-1)/p)*D t ≤ m (1-t/4)) :
    J D s T ≤ (p/(p-1))*(4+(T-s)*W)*skew m := by
  have p0 : 0 < p := by linarith
  have ub : Antitone (fun r : ℝ => m (1-r/4)) := fun _ _ h => hm (by linarith)
  have integral := intervalIntegral.integral_mono_on (μ := volume) sT
    (intervalIntegrable_const.add (anti.intervalIntegrable.const_mul ((p-1)/p))) ub.intervalIntegrable captured
  rw [intervalIntegral.integral_add intervalIntegrable_const (anti.intervalIntegrable.const_mul _),
    intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_div m (by norm_num : (4:ℝ)≠0),smul_eq_mul] at integral
  have slice := upper_slice hm (a := 1-T/4) (b := 1-s/4) (by linarith) (by linarith) (by linarith)
  change (T-s)*(1/p)+((p-1)/p)*J D s T ≤ 4*J m (1-T/4) (1-s/4) at integral
  have prod : ((p-1)/p)*J D s T ≤ (4+(T-s)*W)*skew m := by
    nlinarith [mul_le_mul_of_nonneg_left massError (sub_nonneg.mpr sT)]
  have inv : (p/(p-1))*((p-1)/p) = 1 := by field_simp [ne_of_gt (show 0 < p-1 by linarith)]
  calc J D s T = (p/(p-1))*(((p-1)/p)*J D s T) := by rw [← mul_assoc,inv,one_mul]
       _ ≤ _ := by rw [mul_assoc _ _ (skew m)]; gcongr

#print axioms three_fifths_le
#print axioms branch_imbalance
#print axioms tail_area
/-- A single short pair in the cyclic ordering controls the sign a<p.
The pair fits at every radius from a/p to 1; no summation over pair
thresholds is needed. -/
theorem short_pair_deficit {m : ℝ → ℝ} (hm : Monotone m) {p a : ℝ} (p0 : 0 < p)
    (near : 3/5 ≤ a/p) (short : a < p)
    (pair : 1/(2*p) ≤ m (a/p)-m (3/5)) : p-a ≤ 2*p^2*skew m := by
  have r1 : a/p ≤ 1 := (div_le_one p0).mpr short.le
  have r0 : 1/2 ≤ a/p := by linarith
  have hi := lowerJ hm r1
  have slice := upper_slice hm r0 r1 (by norm_num : (1:ℝ) ≤ 1)
  have mid := hm (by norm_num : (1/2:ℝ) ≤ 3/5)
  have prod := mul_le_mul_of_nonneg_left pair (sub_nonneg.mpr r1)
  have gain : (1-a/p)*(1/(2*p)) ≤ skew m := by
    nlinarith [mul_le_mul_of_nonneg_left mid (sub_nonneg.mpr r1)]
  have id : (2*p^2)*((1-a/p)*(1/(2*p))) = p-a := by field_simp
  exact id ▸ mul_le_mul_of_nonneg_left gain (by positivity : 0 ≤ 2*p^2)

/-- Under a putative violation, one close pair bounds the imbalance of
branch masses at a scale proportional to the original skew. -/
theorem relative_profile {m : ℝ → ℝ} (hm : Monotone m) {p a d : ℝ}
    (p0 : 0 < p) (near : 3/5 ≤ a/p) (d1 : d ≤ 1)
    (violation : J m 0 1-1/a ≤ d*skew m)
    (pair : a < p → 1/(2*p) ≤ m (a/p)-m (3/5)) :
    m (3/5)-1/p ≤ 7*skew m := by
  have a0 : 0 < a := by
    have l := (le_div_iff₀ p0).mp near
    linarith
  have G0 : 0 ≤ skew m := by
    have v := upper_slice hm (by norm_num : (1/2:ℝ)≤1/2) (by norm_num : (1/2:ℝ)≤1/2) (by norm_num)
    simpa [J] using v
  have inv : 1/a-1/p ≤ 4*skew m := by
    by_cases short : a < p
    · have deficit := short_pair_deficit hm p0 near short (pair short)
      have pa : p ≤ 2*a := by linarith [(le_div_iff₀ p0).mp near]
      have gain : p-a ≤ 4*skew m*(a*p) := by
        nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right pa p0.le) G0]
      rw [show 1/a-1/p = (p-a)/(a*p) by field_simp] 
      exact (div_le_iff₀ (mul_pos a0 p0)).mpr gain
    · have inv := one_div_le_one_div_of_le p0 (le_of_not_gt short)
      linarith
  linarith [three_fifths_le hm,mul_le_mul_of_nonneg_right d1 G0]

#print axioms short_pair_deficit
#print axioms relative_profile

open GraphBurning.BudgetDiscretization

/-- The actual mass of finite atoms whose assigned-tip distance exceeds t. -/
noncomputable def tailMass {X : Type*} [Fintype X] (offset w : X → ℝ) (t : ℝ) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x => t < offset x), w x

theorem tailMass_antitone {X : Type*} [Fintype X] (offset w : X → ℝ) (hw : ∀ x, 0 ≤ w x) :
    Antitone (tailMass offset w) := by
  intro s t st
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun x _ _ => hw x)
  intro x hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,st.trans_lt (Finset.mem_filter.mp hx).2⟩

/-- If the ball for branch i contains that branch and every exceptional
atom, averaging these p balls recovers the precise finite-demand capture
inequality for their total exceptional mass. -/
theorem average_capture {I X Y : Type*} [Fintype I] [Nonempty I] [Fintype X]
    [PseudoMetricSpace Y] (branch : X → I) (point : X → Y) (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (unit : ∑ x,w x=1) (B : Finset X) (r : ℝ) (c : I → Y)
    (contains : ∀ i x, branch x = i ∨ x ∈ B → dist (c i) (point x) ≤ r) :
    let p := (Fintype.card I : ℝ)
    1/p+((p-1)/p)*(∑ x ∈ B,w x) ≤ metricConcentration point w r := by
  classical
  let p : ℝ := Fintype.card I
  have p0 : 0 < p := Nat.cast_pos.mpr Fintype.card_pos
  let f (i : I) (x : X) := if branch x = i ∨ x ∈ B then w x else 0
  have bound (i : I) : ∑ x, f i x ≤ metricConcentration point w r := by
    have cap : metricBallMass point w r (c i) ≤ metricConcentration point w r := by
      apply le_csSup _ (Set.mem_range_self (c i))
      refine ⟨∑ x,w x,Set.forall_mem_range.mpr (fun a => ?_)⟩
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) (fun x _ _ => hw x)
    apply le_trans _ cap
    simp only [metricBallMass,Finset.sum_filter]
    apply Finset.sum_le_sum
    intro x _
    by_cases hit : branch x=i ∨ x∈B
    · simp [f,hit,contains i x hit]
    · simp only [f,if_neg hit]; split <;> first | exact hw _ | exact le_rfl
  have count (x : X) : ∑ i, f i x = w x+(p-1)*(if x ∈ B then w x else 0) := by
    by_cases h : x ∈ B
    · simp [f,h,p]; ring
    · simp [f,h,eq_comm]
  have all := Finset.sum_le_sum (s := Finset.univ) (fun i _ => bound i)
  rw [Finset.sum_comm] at all
  simp_rw [count] at all
  rw [Finset.sum_add_distrib,← Finset.mul_sum,unit,← Finset.sum_filter] at all
  simp only [Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at all
  change 1+(p-1)*(∑ x ∈ B,w x) ≤ p*metricConcentration point w r at all
  change 1/p+((p-1)/p)*(∑ x ∈ B,w x) ≤ _
  rw [show 1/p+((p-1)/p)*(∑ x ∈ B,w x) = (1+(p-1)*(∑ x ∈ B,w x))/p by ring]
  exact (div_le_iff₀ p0).mpr (by linarith)

/-- The integrated exceptional mass estimate from actual capture balls and
the relative bound on the original profile at radius one half. -/
theorem tail_area_of_balls {I X Y : Type*} [Fintype I] [Nonempty I] [Fintype X]
    [PseudoMetricSpace Y] [Nonempty Y] (branch : X → I) (point : X → Y)
    (offset w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (unit : ∑ x,w x=1) (p1 : 1 < (Fintype.card I : ℝ))
    {s T W : ℝ} (s0 : 0 ≤ s) (sT : s ≤ T) (T2 : T ≤ 2)
    (massError : metricConcentration point w (1/2)-1/(Fintype.card I : ℝ) ≤ W*skew (metricConcentration point w))
    (balls : ∀ t ∈ Set.Icc s T, ∃ c : I → Y,
      ∀ i x, branch x=i ∨ t < offset x → dist (c i) (point x) ≤ 1-t/4) :
    let p := (Fintype.card I : ℝ)
    J (tailMass offset w) s T ≤ (p/(p-1))*(4+(T-s)*W)*skew (metricConcentration point w) := by
  apply tail_area (metricConcentration_mono point w hw) (tailMass_antitone offset w hw) p1 s0 sT T2 massError
  intro t ht
  obtain ⟨c,hc⟩ := balls t ht
  apply average_capture branch point w hw unit (Finset.univ.filter (fun x => t < offset x)) _ c
  intro i x h
  apply hc i x
  simpa using h

#print axioms average_capture
#print axioms tail_area_of_balls

/-- Select the shortest cyclic edge. If the two corresponding branches fit
in a ball at half their tip distance, a coarse O(1/p²) control on branch
masses already supplies the gain required by the relative profile estimate. -/
theorem gain_from_shortest_pair {I : Type*} [Fintype I] [Nonempty I] (m : ℝ → ℝ)
    (α L : I → ℝ) (next : I → I) (unit : ∑ i,α i = 1) (a : ℝ)
    (cycle : ∑ i,L i ≤ 2*a) (upper : ∀ i,α i ≤ m (3/5))
    (coarse : m (3/5) ≤ 1/(Fintype.card I : ℝ)+1/(4*(Fintype.card I : ℝ)^2))
    (cover : ∀ i r, L i ≤ 2*r → α i+α (next i) ≤ m r) :
    let p := (Fintype.card I : ℝ)
    1/(2*p) ≤ m (a/p)-m (3/5) := by
  let p : ℝ := Fintype.card I
  let x := m (3/5)
  have p0 : 0 < p := Nat.cast_pos.mpr Fintype.card_pos
  have sumC : ∑ _i : I, 2*(a/p) = 2*a := by
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    change p*(2*(a/p))=2*a
    field_simp
  obtain ⟨i,_,cheap⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty (cycle.trans_eq sumC.symm)
  have total (k : I) : x-α k ≤ p*x-1 := by
    have h := Finset.single_le_sum (s := Finset.univ) (f := fun i => x-α i)
      (fun l _ => sub_nonneg.mpr (upper l)) (Finset.mem_univ k)
    simpa only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,unit,p] using h
  have hi : (2*p-1)*x ≤ (2*p-1)*(1/p+1/(4*p^2)) := by
    have pn : 1 ≤ p := by
      change (1:ℝ) ≤ Fintype.card I
      exact_mod_cast (show 1 ≤ Fintype.card I from Fintype.card_pos)
    exact mul_le_mul_of_nonneg_left coarse (by linarith)
  have numerical : (2*p-1)*(1/p+1/(4*p^2)) ≤ 2-1/(2*p) := by
    field_simp
    nlinarith [sq_nonneg p]
  change 1/(2*p) ≤ m (a/p)-x
  linarith [total i,total (next i),cover i (a/p) cheap]

#print axioms gain_from_shortest_pair

/-- Pick all dyadic scales and a positive admissible perturbation before
seeing the demand. The upper scale can obey any extra geometric cap. -/
theorem exists_fixed_scales {d K W cap : ℝ} (d0 : 0 < d) (k0 : 0 ≤ K) (w0 : 0 ≤ W) (cap0 : 0 < cap) :
    ∃ T : ℝ, 0 < T ∧ T ≤ cap ∧ 10*T ≤ 1/2 ∧ ∃ N : ℕ, 0 < N ∧
      40*(2*K/(N:ℝ)+T*W) ≤ d ∧ ∃ εmax > 0, ∀ ε : ℝ, ε ≤ εmax →
      ε ≤ 10*dyadic T N ∧ 4*ε ≤ d*(10*dyadic T N-ε) := by
  let T := min (min cap (1/20)) (d/(80*(W+1)))
  have t0 : 0 < T := lt_min (lt_min cap0 (by norm_num)) (div_pos d0 (by linarith))
  have tc : T ≤ cap := (min_le_left _ _).trans (min_le_left _ _)
  have th : T ≤ 1/20 := (min_le_left _ _).trans (min_le_right _ _)
  have tw : T*(80*(W+1)) ≤ d := (le_div_iff₀ (by linarith)).mp (min_le_right _ _)
  obtain ⟨N,hN⟩ := exists_nat_gt (160*K/d)
  have n0 : (0:ℝ) < N := lt_of_le_of_lt (by positivity) hN
  have nk : 2*K/(N:ℝ) ≤ d/80 := (div_le_iff₀ n0).mpr (by nlinarith [(div_lt_iff₀ d0).mp hN])
  have C : 40*(2*K/(N:ℝ)+T*W) ≤ d := by linarith
  let s := dyadic T N
  have s0 : 0 < s := by dsimp only [s,dyadic]; positivity
  let e := min (10*s) (d*10*s/(4+d))
  have e0 : 0 < e := lt_min (by positivity) (div_pos (by positivity) (by linarith))
  refine ⟨T,t0,tc,by linarith,N,by exact_mod_cast n0,C,e,e0,fun ε h => ⟨h.trans (min_le_left _ _),?_⟩⟩
  have h' := (le_div_iff₀ (by linarith : 0 < 4+d)).mp (h.trans (min_le_right _ _))
  change 4*ε ≤ d*(10*s-ε)
  linarith

#print axioms exists_fixed_scales

end GraphBurning.StarMassBounds
