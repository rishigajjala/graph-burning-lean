import BurningStarStability

open MeasureTheory Set
open GraphBurning.StarStability

namespace GraphBurning.TwoBandBudget

noncomputable def lower (b g : ℝ) : Measure ℝ :=
  ENNReal.ofReal (b+g) • volume.restrict (Icc 0 (1/2))

noncomputable def upper (b g : ℝ) : Measure ℝ :=
  ENNReal.ofReal (b-g) • volume.restrict (Ioc (1/2) 1)

noncomputable def measure (b g : ℝ) : Measure ℝ := lower b g + upper b g

noncomputable instance (b g : ℝ) : IsFiniteMeasure (lower b g) :=
  ⟨by
    simp only [lower,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ,Real.volume_Icc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩

noncomputable instance (b g : ℝ) : IsFiniteMeasure (upper b g) :=
  ⟨by
    simp only [upper,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ,Real.volume_Ioc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩

noncomputable instance (b g : ℝ) : IsFiniteMeasure (measure b g) := by
  unfold measure
  infer_instance

private theorem real_measure (b g : ℝ) (S : Set ℝ) (ms : MeasurableSet S)
    (gn : 0 ≤ g) (gb : g ≤ b) :
    (measure b g).real S = (b+g)*volume.real (S∩Icc 0 (1/2))+
      (b-g)*volume.real (S∩Ioc (1/2) 1) := by
  unfold measure Measure.real
  rw [Measure.add_apply, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  simp only [lower,upper,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply ms,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by linarith : 0 ≤ b+g),ENNReal.toReal_ofReal (sub_nonneg.mpr gb)]

theorem total_mass {b g : ℝ} (gn : 0 ≤ g) (gb : g ≤ b) :
    (measure b g).real univ = b := by
  rw [real_measure b g univ MeasurableSet.univ gn gb,univ_inter,univ_inter,
    Real.volume_real_Ioc_of_le (by norm_num : (1/2 : ℝ) ≤ 1)]
  simp only [Measure.real,Real.volume_Icc]
  rw [ENNReal.toReal_ofReal (by norm_num : 0 ≤ (1/2:ℝ)-0)]
  ring

/-- The radius budget biases the uniform density toward the smaller half.
The upper-tail saving is a multiple of the distance to the nearer endpoint. -/
theorem tail_mass {b g t : ℝ} (gn : 0 ≤ g) (gb : g ≤ b) (ht : 0 ≤ t) (hT : t ≤ 1) :
    (measure b g).real {z | t < min z 1} = b*(1-t)-g*min t (1-t) := by
  have ms : MeasurableSet {z : ℝ | t < min z 1} :=
    measurableSet_lt measurable_const (measurable_id.min measurable_const)
  have lo : {z : ℝ | t < min z 1} ∩ Icc 0 (1/2) = Ioc t (1/2) := by
    ext z
    change ((t < min z 1) ∧ 0 ≤ z ∧ z ≤ 1/2) ↔ t < z ∧ z ≤ 1/2
    rw [lt_min_iff]
    exact ⟨fun h => ⟨h.1.1,h.2.2⟩,fun h =>
      ⟨⟨h.1,h.1.trans_le (h.2.trans (by norm_num))⟩,ht.trans h.1.le,h.2⟩⟩
  have hi : {z : ℝ | t < min z 1} ∩ Ioc (1/2) 1 = Ioc (max t (1/2)) 1 := by
    ext z
    change ((t < min z 1) ∧ 1/2 < z ∧ z ≤ 1) ↔ max t (1/2) < z ∧ z ≤ 1
    rw [lt_min_iff,max_lt_iff]
    exact ⟨fun h => ⟨⟨h.1.1,h.2.1⟩,h.2.2⟩, fun h =>
      ⟨⟨h.1.1,h.1.1.trans_le h.2⟩,h.1.2,h.2⟩⟩
  rw [real_measure b g _ ms gn gb,lo,hi,Real.volume_real_Ioc,
    Real.volume_real_Ioc_of_le (max_le hT (by norm_num))]
  rcases le_total t (1/2) with h | h
  · rw [max_eq_right h,max_eq_left (by linarith),min_eq_left (by linarith)]
    ring
  · rw [max_eq_left h,max_eq_right (by linarith),min_eq_right (by linarith)]
    ring

/-- The two-band budget implements the skew test for concentration. -/
theorem integrate {m : ℝ → ℝ} (mono : Monotone m) {b g : ℝ}
    (gn : 0 ≤ g) (gb : g ≤ b) :
    (∫ z, m z ∂measure b g) = b*J m 0 1-g*skew m := by
  have lo : Integrable m (volume.restrict (Icc 0 (1/2))) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num) (by simp)).mp mono.intervalIntegrable
  have hi : Integrable m (volume.restrict (Ioc (1/2) 1)) := mono.intervalIntegrable.1
  have lo' : Integrable m (lower b g) :=
    lo.smul_measure ENNReal.ofReal_ne_top
  have hi' : Integrable m (upper b g) :=
    hi.smul_measure ENNReal.ofReal_ne_top
  rw [measure, integral_add_measure lo' hi']
  rw [lower,upper,integral_smul_measure,integral_smul_measure,smul_eq_mul,smul_eq_mul,
    ENNReal.toReal_ofReal (by linarith : 0 ≤ b+g),ENNReal.toReal_ofReal (sub_nonneg.mpr gb)]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1/2),
    ← intervalIntegral.integral_of_le (by norm_num : (1/2:ℝ) ≤ 1)]
  unfold skew
  have add : J m 0 (1/2) + J m (1/2) 1 = J m 0 1 :=
    intervalIntegral.integral_add_adjacent_intervals mono.intervalIntegrable mono.intervalIntegrable
  rw [← add]
  ring

theorem radius_ae (b g : ℝ) : ∀ᵐ z ∂measure b g, z ∈ Icc (0 : ℝ) 1 := by
  rw [ae_iff]
  change measure b g (Icc (0 : ℝ) 1)ᶜ = 0
  have lo : (Icc (0 : ℝ) 1)ᶜ ∩ Icc 0 (1/2) = (∅ : Set ℝ) := by
    ext z
    simp only [mem_inter_iff, mem_compl_iff, mem_Icc, mem_empty_iff_false, iff_false]
    intro ⟨h,l,r⟩
    exact h ⟨l,r.trans (by norm_num)⟩
  have hi : (Icc (0 : ℝ) 1)ᶜ ∩ Ioc (1/2) 1 = (∅ : Set ℝ) := by
    ext z
    simp only [mem_inter_iff, mem_compl_iff, mem_Icc, mem_Ioc, mem_empty_iff_false, iff_false]
    intro ⟨h,l,r⟩
    exact h ⟨by linarith,r⟩
  simp only [measure,lower,upper,Measure.add_apply,Measure.smul_apply,smul_eq_mul,
    Measure.restrict_apply measurableSet_Icc.compl,lo,hi,measure_empty,mul_zero,add_zero]

end GraphBurning.TwoBandBudget

#print axioms GraphBurning.TwoBandBudget.total_mass
#print axioms GraphBurning.TwoBandBudget.tail_mass
#print axioms GraphBurning.TwoBandBudget.integrate
