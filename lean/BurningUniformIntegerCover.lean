import BurningWeightedSharp

open SimpleGraph Set MeasureTheory
open GraphBurning.BudgetDiscretization GraphBurning.MetricRealization
open GraphBurning.ConcentrationReplacement GraphBurning.SharpConcentration
open GraphBurningProbe.FiniteCoverExchange
open scoped Classical

namespace GraphBurning

/-- The sharp finite-demand estimate gives a distribution of
integer-radius covers of a unit-edge tree with the uniform tail budget. -/
theorem uniform_integer_cover {V : Type*} [Fintype V] {G : SimpleGraph V}
    (tree : G.IsTree) (root : V) (M : ℕ) (positive : 0 < M) (size : 2*M ≤ G.edgeFinset.card) :
    let rate : ℝ := (G.edgeFinset.card : ℝ)/(M : ℝ)^2
    ∃ ν : Weights (Σ _ : Fin (M+1), V), IsLaw ν ∧
      (∀ S, 0 < ν S → ∀ x, ∃ b ∈ S, G.dist b.2 x ≤ b.1.val) ∧
      expectation ν (fun S => (S.card : ℝ)) ≤ rate*M ∧
      ∀ j : ℕ, expectation ν (fun S => ((S.filter (fun b => j < b.1.val)).card : ℝ)) ≤
        rate*max ((M : ℝ)-j) 0 := by
  let R : ℝ := M
  let L : ℝ := G.edgeFinset.card
  let k := L/R^2
  have rpos : 0 < R := Nat.cast_pos.mpr positive
  have bound : 2*R ≤ L := by
    dsimp only [R,L]
    exact_mod_cast size
  have kn : 0 ≤ k := div_nonneg (by linarith) (sq_nonneg R)
  let K := Set.Icc (0 : ℝ) R
  let μ : Measure ℝ := ENNReal.ofReal k • volume.restrict K
  let radius (x : ℝ) := min x R
  have rcap (x : ℝ) : radius x ≤ M := min_le_right _ _
  have rmeas : Measurable radius := measurable_id.min measurable_const
  letI : IsFiniteMeasure μ := ⟨by
    dsimp [μ,K]
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩
  letI : Nonempty V := ⟨root⟩
  have nt : G.edgeSet.Nonempty := by
    obtain ⟨e,he⟩ : G.edgeFinset.Nonempty := Finset.card_pos.mp (by omega)
    exact ⟨e,G.mem_edgeFinset.mp he⟩
  let J := vertex (unitSegments tree root)
  have test : ∀ p ∈ stdSimplex ℝ V, 1 ≤ ∫ z, metricConcentration J p (radius z) ∂μ := by
    intro p hp
    have sharpen := sharp_weighted_tree tree root (fun _ => 1) (fun _ _ => zero_lt_one)
      nt rpos (by simpa [L] using bound) J p hp.1
    have hmass : demandMass p = 1 := hp.2
    rw [hmass,one_mul] at sharpen
    have tested : 1 ≤ k*primitive (metricConcentration J p) R := calc
      _ ≤ (L*primitive (metricConcentration J p) R)/R^2 :=
        (le_div_iff₀ (sq_pos_of_pos rpos)).2 (by simpa [L] using sharpen)
      _ = _ := by dsimp [k]; ring
    have same : (fun z => metricConcentration J p (radius z)) =ᵐ[volume.restrict K]
        metricConcentration J p := by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with z hz
      exact congrArg (metricConcentration J p) (min_eq_left hz.2)
    change 1 ≤ ∫ z, metricConcentration J p (radius z) ∂(ENNReal.ofReal k • volume.restrict K)
    rw [integral_smul_measure, ENNReal.toReal_ofReal kn, smul_eq_mul, integral_congr_ae same]
    rw [primitive, intervalIntegral.integral_of_le rpos.le] at tested
    rw [integral_Icc_eq_integral_Ioc]
    exact tested
  obtain ⟨ν,law,cover,count,tail⟩ := tree_cover_of_unit_probability_test tree root id μ M radius rcap rmeas test
  refine ⟨ν,law,fun S h x => cover S h x,?_,?_⟩
  · have total : μ.real univ = k*R := by
      unfold Measure.real
      dsimp [μ,K]
      rw [Measure.restrict_apply_univ, Real.volume_Icc,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal kn, sub_zero, ENNReal.toReal_ofReal rpos.le]
    exact count.trans_eq total
  · intro j
    have measurable_tail : MeasurableSet {z | (j : ℝ) < radius z} :=
      measurableSet_lt measurable_const rmeas
    have eq : {z | (j : ℝ) < radius z} ∩ K = Set.Ioc (j : ℝ) R := by
      ext z
      change ((j : ℝ) < min z R ∧ 0 ≤ z ∧ z ≤ R) ↔ ((j : ℝ) < z ∧ z ≤ R)
      rw [lt_min_iff]
      constructor
      · exact fun h => ⟨h.1.1,h.2.2⟩
      · exact fun h => ⟨⟨h.1,h.1.trans_le h.2⟩,(Nat.cast_nonneg j).trans h.1.le,h.2⟩
    have budget : μ.real {z | (j : ℝ) < radius z} = k*max (R-j) 0 := by
      unfold Measure.real
      dsimp [μ]
      rw [Measure.restrict_apply measurable_tail,eq,
        ENNReal.toReal_mul,ENNReal.toReal_ofReal kn]
      exact congrArg (k * ·) Real.volume_real_Ioc
    exact (tail j).trans_eq budget

end GraphBurning

#print axioms GraphBurning.uniform_integer_cover
