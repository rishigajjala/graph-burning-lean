import BurningNestedRounding
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ConditionalProbability

open MeasureTheory ProbabilityTheory Finset
open GraphBurningProbe.FiniteCoverExchange
open scoped Classical

namespace GraphBurning.CoverLawMeasure

variable {B : Type*} [Fintype B]

noncomputable def mass (ν : Weights B) (law : IsLaw ν) : PMF (Finset B) :=
  PMF.ofFintype (fun S => ENNReal.ofReal (ν S)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun S _ => law.1 S)]
    have one : ∑ S, ν S = 1 := by simpa [expectation] using law.2
    rw [one,ENNReal.ofReal_one])

variable [MeasurableSpace (Finset B)] [MeasurableSingletonClass (Finset B)]

theorem integral_mass (ν : Weights B) (law : IsLaw ν) (f : Finset B → ℝ) :
    (∫ S, f S ∂(mass ν law).toMeasure) = expectation ν f := by
  rw [PMF.integral_eq_sum]
  simp [mass,expectation,ENNReal.toReal_ofReal,law.1,smul_eq_mul]

theorem mass_positive_of_cond {ν : Weights B} (law : IsLaw ν)
    {A : Set (Finset B)} {S : Finset B} (h : cond (mass ν law).toMeasure A {S} ≠ 0) :
    0 < ν S := by
  by_contra! notpos
  have hz : (mass ν law).toMeasure {S} = 0 := by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    simp [mass,ENNReal.ofReal_eq_zero.mpr notpos]
  have zero : (mass ν law).toMeasure ({S} ∩ A) = 0 :=
    measure_mono_null Set.inter_subset_left hz
  apply h
  rw [ProbabilityTheory.cond,Measure.smul_apply,Measure.restrict_apply (measurableSet_singleton _),zero,smul_zero]

omit [Fintype B] [MeasurableSpace (Finset B)] [MeasurableSingletonClass (Finset B)] in
theorem attached_filter_card (S : Finset B) (p : B → Prop) [DecidablePred p] :
    ((univ : Finset S).filter (fun x => p x.val)).card = (S.filter p).card := by
  let f : S ↪ B := ⟨Subtype.val,Subtype.val_injective⟩
  rw [← card_map f]
  congr 1
  ext v
  simp only [mem_map,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x.property,hx⟩
  · rintro ⟨hv,pv⟩
    exact ⟨⟨v,hv⟩,pv,rfl⟩

end GraphBurning.CoverLawMeasure

#print axioms GraphBurning.CoverLawMeasure.integral_mass
#print axioms GraphBurning.CoverLawMeasure.mass_positive_of_cond
