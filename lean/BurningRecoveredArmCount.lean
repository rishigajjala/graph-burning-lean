import BurningPackedStarModels

namespace GraphBurning.StarExtraction

open SimpleGraph Finset GraphBurningProbe GraphBurning.IntegerStar
open GraphBurning.MetricRealization GraphBurning.LinearStarBudget
open scoped Classical
universe u
variable {V : Type u} {G : SimpleGraph V}

def lengthConstant (B : ℕ) : ℝ := (10+8*(B:ℝ))*(1000*B)

/-- The sum of the normalized length errors is controlled by the
sum of the ordinary deficits. This estimate has no additive loss per
piece. -/
theorem packed_length_error {I : Type*} [Fintype I] {n B : ℕ} (positive : 0<n)
    (A : I→PackedStar G n) (arms : ∀ i,(A i).extra+1≤B) :
    (∑ i,|(((A i).graph.edgeSet.ncard:ℕ):ℝ)-(n:ℝ)*((A i).extra+1:ℕ)|)
      ≤ n*lengthConstant B*(∑ i,(A i).deficit) := by
  classical
  have each (i : I) : |(((A i).graph.edgeSet.ncard:ℕ):ℝ)-(n:ℝ)*((A i).extra+1:ℕ)|
      ≤ n*lengthConstant B*(A i).deficit := by
    let S := A i
    have h := recover_integer_regions S.tree S.base S.tree Hom.id (fun _ _ eq => eq)
      n S.extra positive S.many S.scales S.first S.count S.mesh S.tiny S.length S.separation
    let p := (S.extra:ℝ)+1
    have d0 : 0≤S.deficit := h.1
    have close := h.2.1
    change |(S.graph.edgeFinset.card:ℝ)/n-p| ≤ (10+8*p)*(S.deficit/(1/(1000*p))) at close
    have np : 0<(n:ℝ) := by exact_mod_cast positive
    have width : p≤(B:ℝ) := by dsimp [p]; exact_mod_cast arms i
    have p0 : 0≤p := by dsimp [p]; positivity
    rw [one_div,div_inv_eq_mul] at close
    have upper : (10+8*p)*(S.deficit*(1000*p)) ≤ (10+8*(B:ℝ))*(S.deficit*(1000*B)) := by gcongr
    have h' := mul_le_mul_of_nonneg_left (close.trans upper) np.le
    rw [←abs_of_nonneg np.le,←abs_mul] at h'
    have equal : (n:ℝ)*((S.graph.edgeFinset.card:ℝ)/n-p)=(S.graph.edgeFinset.card:ℝ)-n*p := by
      field_simp
    rw [abs_of_nonneg np.le,equal] at h'
    change |((S.graph.edgeSet.ncard:ℕ):ℝ)-(n:ℝ)*(S.extra+1:ℕ)|≤n*lengthConstant B*S.deficit
    have edges : S.graph.edgeSet.ncard=S.graph.edgeFinset.card := by rw [←S.graph.coe_edgeFinset,Set.ncard_coe_finset]
    rw [edges,Nat.cast_add,Nat.cast_one]
    change |(S.graph.edgeFinset.card:ℝ)-(n:ℝ)*p|≤_
    dsimp [lengthConstant]
    linarith only [h']
  exact (sum_le_sum (fun i (_ : i∈univ) => each i)).trans_eq (mul_sum ..).symm

/-- The square-order budget bounds any excess of the number of arms
above the number of rounds. Nonstar length also has an explicit bound
in terms of the missing arms, the scale shift and ordinary deficits. -/
theorem upper_arm_count {I : Type*} [Fintype I] {n M B : ℕ} (pos : 0<n)
    (leM : n≤M) (large : M≤2*n) (A : I→PackedStar G n) (arms : ∀ i,(A i).extra+1≤B)
    (outside : ℕ) (length : (∑ i,(A i).graph.edgeSet.ncard)+outside≤M*M) :
    let p : ℝ := ∑ i,((A i).extra+1:ℕ)
    let δ := ∑ i,(A i).deficit
    p≤M+2*(M-n:ℕ)+lengthConstant B*δ ∧
      (outside:ℝ)≤n*((M:ℝ)-p+lengthConstant B*δ)+(M:ℝ)*(M-n:ℕ) := by
  intro p δ
  let E : ℝ := ∑ i,(((A i).graph.edgeSet.ncard:ℕ):ℝ)
  have mass := packed_length_error pos A arms
  have use : (n:ℝ)*p-E≤n*lengthConstant B*δ := by
    dsimp only [p,E]
    rw [mul_sum,←sum_sub_distrib]
    apply le_trans _ mass
    apply sum_le_sum
    intro i _
    rw [←neg_sub]
    exact neg_le_abs _
  have count : E+outside≤(M:ℝ)*M := by
    dsimp [E]; exact_mod_cast length
  have nr : 0<(n:ℝ) := by exact_mod_cast pos
  have l : (M:ℝ)≤2*n := by exact_mod_cast large
  have nm : (n:ℝ)≤M := by exact_mod_cast leM
  have offset : 0≤(M:ℝ)-n := by linarith
  have shift : (M:ℝ)*((M:ℝ)-n)≤2*n*((M:ℝ)-n) := mul_le_mul_of_nonneg_right l offset
  rw [Nat.cast_sub leM]
  constructor
  · apply (le_of_mul_le_mul_left _ nr)
    nlinarith [show 0≤(outside:ℝ) by positivity]
  · nlinarith

end GraphBurning.StarExtraction
