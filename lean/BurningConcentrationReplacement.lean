import Mathlib.Tactic
import Mathlib.Data.Real.Basic

open scoped BigOperators

namespace GraphBurning.ConcentrationReplacement

/-- Turn a mixed cover by larger radii into a comparison of the scalar
concentration defects at the old and new scales. The coefficients here
are the densities on the intervals from each lower scale to the cap. -/
theorem weighted_defect {I : Type*} [Fintype I] {L mass r : ℝ}
    (length : 0 ≤ L) (weight : 0 ≤ mass) (a c : I → ℝ) (Q : ℝ → ℝ)
    (coverage : mass ≤ ∑ i, c i * (Q r - Q (a i)))
    (budget : (∑ i, c i * (r^2 - (a i)^2)) ≤ L) :
    (∑ i, c i * (L*Q (a i) - mass*(a i)^2)) ≤
      (∑ i, c i) * (L*Q r - mass*r^2) := by
  have h : mass * (∑ i, c i * (r^2 - (a i)^2)) ≤
      L * (∑ i, c i * (Q r - Q (a i))) := calc
    _ ≤ mass * L := mul_le_mul_of_nonneg_left budget weight
    _ = L * mass := mul_comm _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left coverage length
  rw [Finset.mul_sum, Finset.mul_sum] at h
  rw [Finset.sum_mul]
  have identity (i : I) : c i * (L*Q r - mass*r^2) -
      c i * (L*Q (a i) - mass*(a i)^2) =
      L * (c i * (Q r - Q (a i))) - mass * (c i * (r^2 - (a i)^2)) := by ring
  apply sub_nonneg.mp
  rw [← Finset.sum_sub_distrib]
  simp_rw [identity]
  rw [Finset.sum_sub_distrib]
  exact sub_nonneg.mpr h

/-- If the smaller scales succeed, their parent succeeds. A strictly
improved smaller scale of positive density improves the parent. -/
theorem replacement {I : Type*} [Fintype I] {L mass r : ℝ}
    (length : 0 ≤ L) (weight : 0 ≤ mass) (a c : I → ℝ) (Q : ℝ → ℝ)
    (cn : ∀ i, 0 ≤ c i) (cp : 0 < ∑ i, c i)
    (coverage : mass ≤ ∑ i, c i * (Q r - Q (a i)))
    (budget : (∑ i, c i * (r^2 - (a i)^2)) ≤ L)
    (child : ∀ i, mass*(a i)^2 ≤ L*Q (a i)) :
    mass*r^2 ≤ L*Q r ∧
      ((∃ i, 0 < c i ∧ mass*(a i)^2 < L*Q (a i)) → mass*r^2 < L*Q r) := by
  have h := weighted_defect length weight a c Q coverage budget
  have nonneg (i : I) : 0 ≤ c i * (L*Q (a i) - mass*(a i)^2) :=
    mul_nonneg (cn i) (sub_nonneg.mpr (child i))
  constructor
  · exact sub_nonneg.mp (nonneg_of_mul_nonneg_right
      ((Finset.sum_nonneg fun i _ => nonneg i).trans h) cp)
  · rintro ⟨i, hi, improve⟩
    have term := mul_pos hi (sub_pos.mpr improve)
    have all : 0 < ∑ i, c i * (L*Q (a i) - mass*(a i)^2) :=
      term.trans_le (Finset.single_le_sum (fun j _ => nonneg j) (Finset.mem_univ i))
    exact sub_pos.mp (pos_of_mul_pos_right (all.trans_le h) cp.le)

/-- In the one-ball range, covering at every radius from S to r transfers
the bound at S. The algebra holds for any cumulative concentration Q. -/
theorem one_band {L mass S r : ℝ} (length : 0 ≤ L) (weight : 0 ≤ mass)
    (rs : S < r) (cost : r+S ≤ L) (Q : ℝ → ℝ)
    (coverage : mass*(r-S) ≤ Q r - Q S)
    (child : mass*S^2 ≤ L*Q S) :
    mass*r^2 ≤ L*Q r ∧ (mass*S^2 < L*Q S → mass*r^2 < L*Q r) := by
  have hc := mul_le_mul_of_nonneg_left coverage length
  have hb := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cost weight)
    (sub_nonneg.mpr rs.le)
  refine ⟨by nlinarith only [hc, hb, child], ?_⟩
  intro strict
  nlinarith only [hc, hb, strict]

/-- The two-ball interval averages yield the sharp bound at r, provided
the bounds hold at the two lower scales C and A. -/
theorem two_bands {L mass A C r : ℝ} (length : 0 ≤ L) (weight : 0 ≤ mass)
    (ca : C < A) (ar : A < r) (gap : r-A ≤ A-C) (cost : 2*A+C+r ≤ L)
    (Q : ℝ → ℝ)
    (coverage : mass ≤ (Q A-Q C)/(A-C) + (Q r-Q A)/(r-A))
    (childC : mass*C^2 ≤ L*Q C) (childA : mass*A^2 ≤ L*Q A) :
    mass*r^2 ≤ L*Q r ∧
      ((mass*C^2 < L*Q C ∨
        (r-A < A-C ∧ mass*A^2 < L*Q A)) → mass*r^2 < L*Q r) := by
  let a : Bool → ℝ := fun i => if i then A else C
  let c : Bool → ℝ := fun i => if i then 1/(r-A) - 1/(A-C) else 1/(A-C)
  have hc : 0 < A-C := sub_pos.mpr ca
  have hr : 0 < r-A := sub_pos.mpr ar
  have ht : 0 ≤ 1/(r-A) - 1/(A-C) :=
    sub_nonneg.mpr (one_div_le_one_div_of_le hr gap)
  have cpos : 0 < (1 : ℝ)/(A-C) := by positivity
  have h : mass*r^2 ≤ L*Q r ∧
      ((∃ i, 0 < c i ∧ mass*(a i)^2 < L*Q (a i)) → mass*r^2 < L*Q r) :=
    replacement length weight a c Q
      (by
        intro i
        cases i
        · exact cpos.le
        · exact ht)
      (by
        rw [Fintype.sum_bool]
        exact add_pos_of_nonneg_of_pos ht cpos)
      (by
        simp only [a,c,Fintype.sum_bool, Bool.false_eq_true, if_false, if_true]
        convert coverage using 1
        ring)
      (by
        simp only [a,c,Fintype.sum_bool, Bool.false_eq_true, if_false, if_true]
        have hEq :
            1/(A-C)*(r^2-C^2) + (1/(r-A)-1/(A-C))*(r^2-A^2) = 2*A+C+r := by
          field_simp [hc.ne',hr.ne']
          ring
        rw [add_comm, hEq]
        exact cost)
      (by
        intro i
        cases i
        · exact childC
        · exact childA)
  refine ⟨h.1, ?_⟩
  rintro (strict | ⟨strictGap,strict⟩)
  · exact h.2 ⟨false,cpos,strict⟩
  · exact h.2 ⟨true,sub_pos.mpr (one_div_lt_one_div_of_lt hr strictGap),strict⟩

end GraphBurning.ConcentrationReplacement

#print axioms GraphBurning.ConcentrationReplacement.weighted_defect
#print axioms GraphBurning.ConcentrationReplacement.replacement
#print axioms GraphBurning.ConcentrationReplacement.one_band
#print axioms GraphBurning.ConcentrationReplacement.two_bands
