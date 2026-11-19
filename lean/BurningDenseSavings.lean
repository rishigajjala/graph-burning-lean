import BurningDenseMatch

open SimpleGraph Finset
open GraphBurning.BudgetDiscretization GraphBurning.MetricRealization
open GraphBurning.StarStability GraphBurningProbe
open scoped Classical

namespace GraphBurning.DenseMatch

/-- The number of radii kept above the local cutoff for the matching step. -/
def reserve (B K : ℕ) : ℕ := 4*B+2*K+1

/-- A positive local tail margin determines constants independent of the
size of the graph and of the eventual family of pieces. -/
theorem constants_exist {A η : ℝ} (An : 0 ≤ A) (ηpos : 0 < η) :
    ∃ B K : ℕ, 0 < B ∧ 2 ≤ K ∧ A < B ∧ 2*A/(B-A) ≤ η/4 ∧
      2*((12*(B : ℝ)^2+2*(B : ℝ)^3)/(η/4)^4)/((K : ℝ)-1) < 1/32 := by
  obtain ⟨B,big⟩ := exists_nat_gt (A+8*A/η+1)
  have extra : 0 ≤ 8*A/η := by positivity
  have bpos : 0 < B := Nat.cast_pos.mp (show (0:ℝ) < (B:ℝ) by linarith)
  have AB : A < (B : ℝ) := by linarith
  have corr : 2*A/(B-A) ≤ η/4 := by
    apply (div_le_iff₀ (sub_pos.mpr AB)).2
    have cap : 8*A/η ≤ (B:ℝ)-A := by linarith
    have mult := mul_le_mul_of_nonneg_left cap ηpos.le
    have eq : η*(8*A/η) = 8*A := by field_simp
    rw [eq] at mult
    nlinarith only [mult]
  let C : ℝ := (12*(B : ℝ)^2+2*(B : ℝ)^3)/(η/4)^4
  have Cn : 0 ≤ C := by positivity
  obtain ⟨K,large⟩ := exists_nat_gt (64*C+2)
  have kbound : (2:ℝ) ≤ K := by linarith
  refine ⟨B,K,bpos,Nat.cast_le.mp kbound,AB,corr,?_⟩
  change 2*C/((K:ℝ)-1) < 1/32
  apply (div_lt_iff₀ (by linarith)).2
  linarith

/-- A counterexample limits the sum of the per-piece uniform savings.
The local skew bounds only have to have a positive aggregate margin. -/
theorem uniform_savings_bounded {I V : Type*} [Fintype I] {G : SimpleGraph V}
    (connected : G.Connected) {X : I → Type*} [∀ i, Fintype (X i)]
    (T : ∀ i, SimpleGraph (X i)) (tree : ∀ i, (T i).IsTree) (base : ∀ i, X i)
    (embed : ∀ i, T i →g G) (pieces_cover : ∀ x : V, ∃ i y, embed i y = x)
    {P B K : ℕ} (Ppos : 0 < P) (Bpos : 0 < B) (Kmin : 2 ≤ K)
    {A η : ℝ} (An : 0 ≤ A) (AB : A < B) (ηpos : 0 < η) (ηcap : η ≤ 1)
    (correction : 2*A/(B-A) ≤ η/4)
    (cutoff : 2*((12*(B : ℝ)^2+2*(B : ℝ)^3)/(η/4)^4)/((K : ℝ)-1) < 1/32)
    (a u d : I → ℝ) (aA : ∀ i, a i ≤ A)
    (un : ∀ i, 0 ≤ u i) (ua : ∀ i, u i ≤ a i)
    (dn : ∀ i, 0 ≤ d i) (d1 : ∀ i, d i ≤ 1)
    (uniform : ∀ i, ∀ w ∈ stdSimplex ℝ (X i),
      let m := metricConcentration (vertex (scaledSegments (tree i) (base i) P)) w
      1 ≤ (a i-u i)*J m 0 1)
    (skews : ∀ i, ∀ w ∈ stdSimplex ℝ (X i),
      let m := metricConcentration (vertex (scaledSegments (tree i) (base i) P)) w
      1 ≤ a i*(J m 0 1 - d i*skew m))
    (lengthBudget : (∑ i, a i) ≤ ((P:ℝ)+reserve B K)^2/(P:ℝ))
    (room : ((reserve B K:ℕ):ℝ)^2 ≤ (P:ℝ))
    (gain : η*(P:ℝ) ≤ ∑ i, a i*d i)
    (bad : ¬ BurnsWithin G (P+reserve B K)) :
    (∑ i, u i) ≤ 4*(reserve B K:ℝ)+2 := by
  classical
  let s : ℝ := reserve B K
  let b (i : I) := a i-u i/2
  let g (i : I) := a i*d i/2
  have an (i : I) : 0 ≤ a i := (un i).trans (ua i)
  have gn (i : I) : 0 ≤ g i := div_nonneg (mul_nonneg (an i) (dn i)) (by norm_num)
  have gb (i : I) : g i ≤ b i := by
    have m := mul_le_mul_of_nonneg_left (d1 i) (an i)
    dsimp [b,g]
    nlinarith [ua i]
  have bA (i : I) : b i ≤ A := by dsimp [b]; linarith [un i,aA i]
  have existLaw (i : I) : Nonempty (LocalLaw (T i) P (b i) (g i)) := by
    obtain ⟨w,prob,cover,count,tail⟩ := skew_integer_cover (tree i) (base i) P Ppos (gn i) (gb i)
      (fun w hw => mixed_test (uniform i w hw) (skews i w hw))
    exact ⟨⟨w,prob,cover,count,tail⟩⟩
  let L (i : I) := Classical.choice (existLaw i)
  by_contra! too_much
  have pp : 0 < (P:ℝ) := Nat.cast_pos.mpr Ppos
  have total : (∑ i, b i) ≤ P := by
    have quotient : s^2/(P:ℝ) ≤ 1 := (div_le_iff₀ pp).2 (by simpa [s] using room)
    have exp : ((P:ℝ)+s)^2/(P:ℝ) = (P:ℝ)+2*s+s^2/(P:ℝ) := by
      field_simp
      ring
    change (∑ i, a i) ≤ ((P:ℝ)+s)^2/(P:ℝ) at lengthBudget
    rw [exp] at lengthBudget
    change 4*s+2 < ∑ i, u i at too_much
    simp only [b,sum_sub_distrib, ← sum_div]
    linarith
  have totalGain : (η/4+2*A/(B-A))*(P:ℝ) ≤ ∑ i, g i := by
    dsimp [g]
    rw [← sum_div]
    have h := mul_le_mul_of_nonneg_right correction pp.le
    nlinarith only [h,gain]
  apply bad
  simpa [reserve,Nat.add_assoc] using burns_of_local_laws connected T tree embed pieces_cover Ppos Bpos
    Kmin An AB (div_pos ηpos (by norm_num)) (by linarith) cutoff b g gn gb bA L total totalGain

end GraphBurning.DenseMatch

#print axioms GraphBurning.DenseMatch.constants_exist
#print axioms GraphBurning.DenseMatch.uniform_savings_bounded
