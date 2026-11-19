import BurningStarStability

open MeasureTheory GraphBurning.StarStability GraphBurning.BudgetDiscretization

namespace GraphBurning.CheapCoverGain

private theorem lower {m : ℝ → ℝ} (hm : Monotone m) {a b : ℝ} (ab : a ≤ b) :
    (b-a)*m a ≤ J m a b := by
  simpa [J,intervalIntegral.integral_const,smul_eq_mul] using
    intervalIntegral.integral_mono_on (f := fun _ => m a) (μ := volume) ab intervalIntegrable_const
      hm.intervalIntegrable (fun _ hx => hm hx.1)

private theorem upper {m : ℝ → ℝ} (hm : Monotone m) {a b : ℝ} (ab : a ≤ b) :
    J m a b ≤ (b-a)*m b := by
  simpa [J,intervalIntegral.integral_const,smul_eq_mul] using
    intervalIntegral.integral_mono_on (g := fun _ => m b) (μ := volume) ab hm.intervalIntegrable
      intervalIntegrable_const (fun _ hx => hm hx.2)

private theorem splitJ {m : ℝ → ℝ} (hm : Monotone m) (a b c : ℝ) :
    J m a b+J m b c=J m a c :=
  intervalIntegral.integral_add_adjacent_intervals hm.intervalIntegrable hm.intervalIntegrable

/-- An upper value of a monotone profile is controlled by its mean and
its skew. The factor on the right improves the factor two in the manuscript. -/
theorem radius_gap {m : ℝ → ℝ} (hm : Monotone m) {R : ℝ} (r0 : 0 ≤ R) (r1 : R ≤ 1) :
    (1-R)*(m R-J m 0 1) ≤ skew m := by
  have mid := lower hm (by norm_num : (1/2:ℝ) ≤ 1)
  have first := upper hm (by norm_num : (0:ℝ) ≤ 1/2)
  have total := splitJ hm 0 (1/2) 1
  have sk0 : 0 ≤ skew m := by unfold skew; linarith
  rcases le_total R (1/2) with low|high
  · have gap : m R-J m 0 1 ≤ skew m := by unfold skew; linarith [hm low]
    exact (mul_le_mul_of_nonneg_left gap (sub_nonneg.mpr r1)).trans
      (by nlinarith [mul_nonneg r0 sk0])
  · have weightedFirst := mul_le_mul_of_nonneg_left first (show 0 ≤ 2*R-1 by linarith)
    have excess : (1-R)*(m R-J m 0 1) ≤ R*skew m := by
      unfold skew
      nlinarith [lower hm high,lower hm r1,splitJ hm (1/2) R 1,
        congrArg (fun x => R*x) total]
    exact excess.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr r1) sk0])

/-- A profile with a positive skew test and a common-radius cover admits
a uniform coefficient smaller than a. The saving is a*c*(a-k)/(k+a*c).
Any c up to d*(1-R) works, including the manuscript choice d*(1-R)/2. -/
theorem uniform_saving {m : ℝ → ℝ} (hm : Monotone m) {a k R d c : ℝ}
    (k0 : 0 < k) (ka : k < a) (r0 : 0 ≤ R) (r1 : R < 1)
    (d0 : 0 ≤ d) (c0 : 0 ≤ c) (small : c ≤ d*(1-R))
    (test : d*skew m ≤ J m 0 1-1/a) (ball : 1/k ≤ m R) :
    1 ≤ (a-a*c*(a-k)/(k+a*c))*J m 0 1 := by
  let F := J m 0 1
  have a0 := k0.trans ka
  have sk0 : 0 ≤ skew m := by
    unfold skew; linarith [lower hm (by norm_num : (1/2:ℝ) ≤ 1),upper hm (by norm_num : (0:ℝ)≤1/2)]
  have basic : 1/a ≤ F := by change 1/a ≤ J m 0 1; linarith [mul_nonneg d0 sk0]
  have help : c*(1/k-F) ≤ F-1/a := by
    by_cases far : F ≤ 1/k
    · have step := mul_le_mul_of_nonneg_right small (sub_nonneg.mpr far)
      have q := mul_le_mul_of_nonneg_left (sub_le_sub_right ball F) (sub_nonneg.mpr r1.le)
      have q' := mul_le_mul_of_nonneg_left (q.trans (radius_gap hm r0 r1.le)) d0
      change d*skew m ≤ F-1/a at test
      linarith
    · linarith [mul_nonpos_of_nonneg_of_nonpos c0 (sub_nonpos.mpr (le_of_not_ge far))]
  have den : 0 < k+a*c := by positivity
  have ak : 0 < a*k := mul_pos a0 k0
  have scaled := mul_le_mul_of_nonneg_left help ak.le
  field_simp [ne_of_gt a0,ne_of_gt k0] at scaled
  change 1 ≤ (a-a*c*(a-k)/(k+a*c))*F
  rw [sub_mul,div_mul_eq_mul_div,le_sub_iff_add_le,add_comm,div_add',div_le_iff₀ den]
  · nlinarith
  · exact den.ne'

/-- A finite deterministic cover forces the reciprocal count lower bound
for every positive-mass demand. The real number k may overestimate the
number of available centers. -/
theorem common_mass {X Y : Type*} [Fintype X] [PseudoMetricSpace Y] (site : X → Y)
    (w : X → ℝ) (wn : ∀ x,0 ≤ w x) (unit : ∑ x,w x=1) (C : Finset Y) {R k : ℝ}
    (k0 : 0 < k) (count : (C.card : ℝ) ≤ k)
    (cover : ∀ x,0 < w x → ∃ c ∈ C,dist c (site x) ≤ R) : 1/k ≤ metricConcentration site w R := by
  classical
  let m := metricConcentration site w R
  have has : C.Nonempty := by
    by_contra h
    have zero (x : X) : w x=0 := le_antisymm (le_of_not_gt (fun hx => by
      obtain ⟨c,cc,_⟩ := cover x hx
      exact h ⟨c,cc⟩)) (wn x)
    simp [zero] at unit
  have ball (c : Y) : metricBallMass site w R c ≤ m := by
    apply le_csSup _ (Set.mem_range_self c)
    use ∑ x,w x
    rintro _ ⟨v,rfl⟩
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) (fun x _ _ => wn x)
  obtain ⟨c,_⟩ := has
  have m0 : 0 ≤ m := (Finset.sum_nonneg (fun x _ => wn x)).trans (ball c)
  have paid (x : X) : w x ≤ ∑ c ∈ C,if dist c (site x) ≤ R then w x else 0 := by
    by_cases pos : 0 < w x
    · obtain ⟨c,cc,hit⟩ := cover x pos
      have single := Finset.single_le_sum (f := fun c => if dist c (site x) ≤ R then w x else 0)
        (fun c _ => by split <;> first | exact wn x | rfl) cc
      simpa only [if_pos hit] using single
    · have z := le_antisymm (le_of_not_gt pos) (wn x)
      simp [z]
  have bound := Finset.sum_le_sum (s := Finset.univ) (fun x _ => paid x)
  rw [unit,Finset.sum_comm] at bound
  have tot := Finset.sum_le_sum (s := C) (fun c _ => ball c)
  simp only [metricBallMass,Finset.sum_filter] at tot
  rw [Finset.sum_const,nsmul_eq_mul] at tot
  exact (div_le_iff₀ k0).mpr (by nlinarith [bound.trans tot,mul_le_mul_of_nonneg_right count m0])

theorem cheap_cover {X Y : Type*} [Fintype X] [PseudoMetricSpace Y] [Nonempty Y] (site : X → Y)
    (w : X → ℝ) (wn : ∀ x,0 ≤ w x) (unit : ∑ x,w x=1) (C : Finset Y) {R k a d : ℝ}
    (k0 : 0 < k) (ka : k < a) (count : (C.card : ℝ) ≤ k) (r0 : 0 ≤ R) (r1 : R < 1)
    (cover : ∀ x,0 < w x → ∃ c ∈ C,dist c (site x) ≤ R) (d0 : 0 ≤ d)
    (test : d*skew (metricConcentration site w) ≤ J (metricConcentration site w) 0 1-1/a) :
    let c := d*(1-R)/2
    1 ≤ (a-a*c*(a-k)/(k+a*c))*J (metricConcentration site w) 0 1 := by
  intro c
  have h := mul_nonneg d0 (sub_nonneg.mpr r1.le)
  apply uniform_saving (metricConcentration_mono site w wn) k0 ka r0 r1 d0 (by dsimp [c]; linarith)
    (by dsimp [c]; linarith) test (common_mass site w wn unit C k0 count cover)

#print axioms radius_gap
#print axioms uniform_saving
#print axioms common_mass
#print axioms cheap_cover
end GraphBurning.CheapCoverGain
