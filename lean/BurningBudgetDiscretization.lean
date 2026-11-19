import BurningFiniteBudget
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Finite radius budgets obtained by rounding a finite measure on real radii upward. -/

open MeasureTheory

namespace GraphBurning.BudgetDiscretization

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]

/-- The points of the measure space assigned to one group. -/
def cell (group : Ω → I) (i : I) : Set Ω := {z | group z = i}

omit [MeasurableSpace Ω] in
private theorem cell_sum (group : Ω → I) (v : I → ℝ) (z : Ω) :
    (∑ i, (cell group i).indicator (fun _ => v i) z) = v (group z) := by
  classical
  simp [cell, Set.indicator]

theorem integrable_by_cells (μ : Measure Ω) [IsFiniteMeasure μ]
    (group : Ω → I) (meas : ∀ i, MeasurableSet (cell group i)) (v : I → ℝ) :
    Integrable (fun z => v (group z)) μ := by
  simp_rw [← cell_sum group v]
  exact integrable_finsetSum _ fun i _ => (integrable_const _).indicator (meas i)

/-- Integration of a finite-valued function is summation against the masses of its cells. -/
theorem integral_by_cells (μ : Measure Ω) [IsFiniteMeasure μ]
    (group : Ω → I) (meas : ∀ i, MeasurableSet (cell group i)) (v : I → ℝ) :
    (∫ z, v (group z) ∂μ) = ∑ i, μ.real (cell group i) * v i := by
  simp_rw [← cell_sum group v]
  rw [integral_finsetSum _ (fun i _ => (integrable_const _).indicator (meas i))]
  exact Finset.sum_congr rfl fun i _ => integral_indicator_const _ (meas i)

/-- Radius zero has its own bin, and every other bin is open on the left. -/
noncomputable def ceilBin (M : ℕ) (radius : Ω → ℝ) (cap : ∀ z, radius z ≤ M) (z : Ω) : Fin (M+1) :=
  ⟨⌈radius z⌉₊, Nat.lt_succ_of_le (Nat.ceil_le.mpr (cap z))⟩

theorem measurable_ceil_cell (M : ℕ) (radius : Ω → ℝ) (cap : ∀ z, radius z ≤ M)
    (meas : Measurable radius) (i : Fin (M+1)) :
    MeasurableSet (cell (ceilBin M radius cap) i) := by
  have hs := meas.nat_ceil (measurableSet_singleton i.val)
  simpa [cell, ceilBin, Set.preimage, Fin.ext_iff] using hs

/-- Rounding upward preserves the mass strictly above every integer threshold. -/
theorem strict_tail_of_ceil_cells (μ : Measure Ω) [IsFiniteMeasure μ] (M : ℕ)
    (radius : Ω → ℝ) (cap : ∀ z, radius z ≤ M) (meas : Measurable radius) (j : ℕ) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin (M+1) => j < i.val),
      μ.real (cell (ceilBin M radius cap) i)) = μ.real {z | (j : ℝ) < radius z} := by
  classical
  let v (i : Fin (M+1)) : ℝ := if j < i.val then 1 else 0
  calc
    _ = ∑ i, μ.real (cell (ceilBin M radius cap) i) * v i := by
      simp [v, Finset.sum_filter, mul_ite]
    _ = ∫ z, v (ceilBin M radius cap z) ∂μ :=
      (integral_by_cells μ _ (measurable_ceil_cell M radius cap meas) v).symm
    _ = _ := by
      rw [← integral_indicator_one (μ := μ) (measurableSet_lt measurable_const meas)]
      apply integral_congr_ae
      filter_upwards with z
      simp [v, ceilBin, Set.indicator, Nat.lt_ceil]

open Classical in
/-- A finite set of demands of diameter at most twice the radius has mass
    no larger than the heaviest vertex-centered ball of that radius. -/
theorem trace_mass_le_best {V X : Type*} [Fintype V] [Fintype X] {G : SimpleGraph V}
    (hT : G.IsTree) (site : X → V) (p : X → ℝ) (hp : ∀ x, 0 ≤ p x)
    (U : Finset X) (k : ℕ)
    (diam : ∀ a ∈ U, ∀ b ∈ U, G.dist (site a) (site b) ≤ 2*k) :
    (∑ x ∈ U, p x) ≤ FiniteBudget.bestOrZero (fun c : V =>
      ∑ x ∈ Finset.univ.filter (fun x => G.dist c (site x) ≤ k), p x) := by
  classical
  obtain ⟨c, hc⟩ := (center_iff_pair_distance (U := U.image site) hT k).mpr (by
    intro u hu v hv
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
    exact diam a ha b hb)
  let m (v : V) := ∑ x ∈ Finset.univ.filter (fun x => G.dist v (site x) ≤ k), p x
  have bounded : (∑ x ∈ U, p x) ≤ m c := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact fun x hx => Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hc _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩)⟩
    · exact fun x _ _ => hp x
  exact bounded.trans (Finset.le_sup' (fun oc : Option V => oc.elim 0 m)
    (Finset.mem_univ (some c)))

open Classical in
/-- A real-radius trace satisfying the diameter bound fits in the rounded graph ball.
    The metric comparison is needed only between the finitely many demand sites. -/
theorem real_trace_mass_le_best {V X : Type*} [Fintype V] [Fintype X] {G : SimpleGraph V}
    (hT : G.IsTree) (site : X → V) (p : X → ℝ) (hp : ∀ x, 0 ≤ p x)
    (U : Finset X) (r : ℝ)
    (diam : ∀ a ∈ U, ∀ b ∈ U, (G.dist (site a) (site b) : ℝ) ≤ 2*r) :
    (∑ x ∈ U, p x) ≤ FiniteBudget.bestOrZero (fun c : V =>
      ∑ x ∈ Finset.univ.filter (fun x => G.dist c (site x) ≤ ⌈r⌉₊), p x) := by
  apply trace_mass_le_best hT site p hp U
  intro a ha b hb
  have h := (diam a ha b hb).trans (mul_le_mul_of_nonneg_left (Nat.le_ceil r) (by norm_num : (0:ℝ) ≤ 2))
  exact_mod_cast h

/-- The continuous concentration estimate and the finite-site metric comparison
    required to pass from the integral criterion to graph balls. -/
structure ConcentrationInput {X V : Type*} [Fintype X] (G : SimpleGraph V) (site : X → V)
    (μ : Measure Ω) (radius : Ω → ℝ) (profile : (X → ℝ) → Ω → ℝ) : Prop where
  integrable : ∀ p, (∀ x, 0 ≤ p x) → Integrable (profile p) μ
  lower : ∀ p, (∀ x, 0 ≤ p x) → (∑ x, p x) ≤ ∫ z, profile p z ∂μ
  trace : ∀ p, (∀ x, 0 ≤ p x) → ∀ᵐ z ∂μ, ∃ U : Finset X,
    profile p z ≤ ∑ x ∈ U, p x ∧
    ∀ a ∈ U, ∀ b ∈ U, (G.dist (site a) (site b) : ℝ) ≤ 2 * radius z

open Classical in
/-- Passing the integral concentration test implies passing the finite budget test
    for the exact masses of the ceiling bins. -/
theorem ceil_bin_budget_test {V X : Type*} [Fintype V] [Fintype X] {G : SimpleGraph V}
    (hT : G.IsTree) (site : X → V) (μ : Measure Ω) [IsFiniteMeasure μ]
    (M : ℕ) (radius : Ω → ℝ) (cap : ∀ z, radius z ≤ M) (meas : Measurable radius)
    (profile : (X → ℝ) → Ω → ℝ) (input : ConcentrationInput G site μ radius profile)
    (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) :
    (∑ x, p x) ≤ ∑ i : Fin (M+1), μ.real (cell (ceilBin M radius cap) i) *
      FiniteBudget.bestOrZero (fun c : V =>
        ∑ x ∈ Finset.univ.filter (fun x => G.dist c (site x) ≤ i.val), p x) := by
  classical
  let v (i : Fin (M+1)) := FiniteBudget.bestOrZero (fun c : V =>
    ∑ x ∈ Finset.univ.filter (fun x => G.dist c (site x) ≤ i.val), p x)
  have hle : ∀ᵐ z ∂μ, profile p z ≤ v (ceilBin M radius cap z) := by
    filter_upwards [input.trace p hp] with z hz
    obtain ⟨U, bound, diam⟩ := hz
    exact bound.trans (real_trace_mass_le_best hT site p hp U (radius z) diam)
  exact (input.lower p hp).trans ((integral_mono_ae (input.integrable p hp)
    (integrable_by_cells μ _ (measurable_ceil_cell M radius cap meas) v) hle).trans_eq
    (integral_by_cells μ _ (measurable_ceil_cell M radius cap meas) v))

open Classical in
/-- A radius budget measure passing the concentration test gives a random cover
    by vertex-centered integer-radius balls, with expected counts controlled bin by bin. -/
theorem tree_cover_of_concentration {V X : Type*} [Fintype V] [Fintype X] [Nonempty X]
    {G : SimpleGraph V} (hT : G.IsTree) (site : X → V) (μ : Measure Ω) [IsFiniteMeasure μ]
    (M : ℕ) (radius : Ω → ℝ) (cap : ∀ z, radius z ≤ M) (meas : Measurable radius)
    (profile : (X → ℝ) → Ω → ℝ) (input : ConcentrationInput G site μ radius profile) :
    ∃ ν : GraphBurningProbe.FiniteCoverExchange.Weights (Σ _ : Fin (M+1), V),
      GraphBurningProbe.FiniteCoverExchange.IsLaw ν ∧
      (∀ i, GraphBurningProbe.FiniteCoverExchange.expectation ν
        (fun S => ((S.filter (fun b => b.1 = i)).card : ℝ)) ≤ μ.real (cell (ceilBin M radius cap) i)) ∧
      ∀ S, 0 < ν S → ∀ x, ∃ b ∈ S, G.dist b.2 (site x) ≤ b.1.val := by
  obtain ⟨ν, law, bins, sure⟩ := FiniteBudget.tree_random_cover_of_budget_test hT site
    (fun (_ : Fin (M+1)) (c : V) => c) (fun i _ => i.val)
    (fun i => μ.real (cell (ceilBin M radius cap) i)) (fun _ => ENNReal.toReal_nonneg)
    (ceil_bin_budget_test hT site μ M radius cap meas profile input)
  refine ⟨ν, law, ?_, sure⟩
  intro i
  convert! bins i using 1
  apply congrArg (GraphBurningProbe.FiniteCoverExchange.expectation ν)
  funext S
  apply congrArg (fun A : Finset (Σ _ : Fin (M+1), V) => (A.card : ℝ))
  ext b
  simp only [Finset.mem_filter]

omit [Fintype I] in
open Classical in
/-- Bounds for individual groups add up to the same bound for any collection of groups. -/
theorem expected_count_groups {B : Type*} [Fintype B] [DecidableEq B] [DecidableEq I]
    (ν : GraphBurningProbe.FiniteCoverExchange.Weights B) (group : B → I) (budget : I → ℝ)
    (hb : ∀ i, GraphBurningProbe.FiniteCoverExchange.expectation ν
      (fun S => ((S.filter (fun b => group b = i)).card : ℝ)) ≤ budget i) (J : Finset I) :
    GraphBurningProbe.FiniteCoverExchange.expectation ν
      (fun S => ((S.filter (fun b => group b ∈ J)).card : ℝ)) ≤ ∑ i ∈ J, budget i := by
  classical
  have parts (S : Finset B) : ((S.filter (fun b => group b ∈ J)).card : ℝ) =
      ∑ i ∈ J, ((S.filter (fun b => group b = i)).card : ℝ) := by
    simp only [Finset.natCast_card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    simp
  calc
    _ = ∑ i ∈ J, GraphBurningProbe.FiniteCoverExchange.expectation ν
        (fun S => ((S.filter (fun b => group b = i)).card : ℝ)) := by
      simp only [GraphBurningProbe.FiniteCoverExchange.expectation, parts, Finset.mul_sum]
      rw [Finset.sum_comm]
    _ ≤ _ := Finset.sum_le_sum fun i _ => hb i

/-- Total bin mass equals the whole budget measure, including an atom at zero. -/
theorem total_ceil_cells (μ : Measure Ω) [IsFiniteMeasure μ] (M : ℕ) (radius : Ω → ℝ)
    (cap : ∀ z, radius z ≤ M) (meas : Measurable radius) :
    (∑ i, μ.real (cell (ceilBin M radius cap) i)) = μ.real Set.univ := by
  simpa using (integral_by_cells μ _ (measurable_ceil_cell M radius cap meas)
    (fun _ => (1 : ℝ))).symm

open Classical in
/-- The same random covers satisfy the total bound and every integer strict-tail
    bound for the original real-radius budget measure. -/
theorem tree_cover_with_strict_tails {V X : Type*} [Fintype V] [Fintype X] [Nonempty X]
    {G : SimpleGraph V} (hT : G.IsTree) (site : X → V) (μ : Measure Ω) [IsFiniteMeasure μ]
    (M : ℕ) (radius : Ω → ℝ) (cap : ∀ z, radius z ≤ M) (meas : Measurable radius)
    (profile : (X → ℝ) → Ω → ℝ) (input : ConcentrationInput G site μ radius profile) :
    ∃ ν : GraphBurningProbe.FiniteCoverExchange.Weights (Σ _ : Fin (M+1), V),
      GraphBurningProbe.FiniteCoverExchange.IsLaw ν ∧
      (∀ S, 0 < ν S → ∀ x, ∃ b ∈ S, G.dist b.2 (site x) ≤ b.1.val) ∧
      GraphBurningProbe.FiniteCoverExchange.expectation ν (fun S => (S.card : ℝ)) ≤ μ.real Set.univ ∧
      ∀ j : ℕ, GraphBurningProbe.FiniteCoverExchange.expectation ν
        (fun S => ((S.filter (fun b => j < b.1.val)).card : ℝ)) ≤ μ.real {z | (j : ℝ) < radius z} := by
  classical
  obtain ⟨ν, hν, bins, sure⟩ := tree_cover_of_concentration hT site μ M radius cap meas profile input
  have grouped := expected_count_groups ν (fun b => b.1) _ bins
  refine ⟨ν, hν, sure, ?_, ?_⟩
  · simpa using (grouped Finset.univ).trans_eq (total_ceil_cells μ M radius cap meas)
  · intro j
    let J := Finset.univ.filter (fun i : Fin (M+1) => j < i.val)
    simpa [J] using (grouped J).trans_eq (strict_tail_of_ceil_cells μ M radius cap meas j)

open Classical in
/-- The mass of the finite demand sites in a closed ball in an ambient metric space. -/
noncomputable def metricBallMass {X Y : Type*} [Fintype X] [PseudoMetricSpace Y]
    (point : X → Y) (p : X → ℝ) (r : ℝ) (c : Y) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x => dist c (point x) ≤ r), p x

/-- The largest mass of a closed ball, with its center free in the ambient space. -/
noncomputable def metricConcentration {X Y : Type*} [Fintype X] [PseudoMetricSpace Y]
    (point : X → Y) (p : X → ℝ) (r : ℝ) : ℝ :=
  sSup (Set.range (metricBallMass point p r))

private theorem finite_masses {X Y : Type*} [Fintype X] [PseudoMetricSpace Y]
    (point : X → Y) (p : X → ℝ) (r : ℝ) : (Set.range (metricBallMass point p r)).Finite := by
  classical
  apply (Set.finite_range (fun U : Finset X => ∑ x ∈ U, p x)).subset
  rintro _ ⟨c, rfl⟩
  exact ⟨_, rfl⟩

theorem metricConcentration_attained {X Y : Type*} [Fintype X] [PseudoMetricSpace Y] [Nonempty Y]
    (point : X → Y) (p : X → ℝ) (r : ℝ) :
    ∃ c, metricBallMass point p r c = metricConcentration point p r :=
  (Set.range_nonempty _).csSup_mem (finite_masses point p r)

theorem metricConcentration_mono {X Y : Type*} [Fintype X] [PseudoMetricSpace Y] [Nonempty Y]
    (point : X → Y) (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) :
    Monotone (metricConcentration point p) := by
  classical
  intro r s hrs
  obtain ⟨c, hc⟩ := metricConcentration_attained point p r
  rw [← hc]
  apply le_trans _ (le_csSup (finite_masses point p s).bddAbove (Set.mem_range_self c))
  unfold metricBallMass
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.trans hrs⟩
  · exact fun x _ _ => hp x

/-- For the actual concentration function on an ambient metric space, integrability
    and the required trace comparison follow from a single pairwise distance comparison. -/
theorem metric_concentration_input {V X Y : Type*} [Fintype X] [PseudoMetricSpace Y] [Nonempty Y]
    {G : SimpleGraph V} (site : X → V) (point : X → Y)
    (compare : ∀ a b, (G.dist (site a) (site b) : ℝ) ≤ dist (point a) (point b))
    (μ : Measure Ω) [IsFiniteMeasure μ] (radius : Ω → ℝ) (meas : Measurable radius)
    (test : ∀ p : X → ℝ, (∀ x, 0 ≤ p x) → (∑ x, p x) ≤
      ∫ z, metricConcentration point p (radius z) ∂μ) :
    ConcentrationInput G site μ radius (fun p z => metricConcentration point p (radius z)) := by
  classical
  refine ⟨?_, test, ?_⟩
  · intro p hp
    have hmeas := (metricConcentration_mono point p hp).measurable.comp meas
    apply Integrable.of_bound hmeas.aestronglyMeasurable (∑ x, p x)
    filter_upwards with z
    obtain ⟨c, hc⟩ := metricConcentration_attained point p (radius z)
    change ‖metricConcentration point p (radius z)‖ ≤ ∑ x, p x
    rw [← hc, metricBallMass, Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun x _ => hp x)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) (fun x _ _ => hp x)
  · intro p hp
    filter_upwards with z
    obtain ⟨c, hc⟩ := metricConcentration_attained point p (radius z)
    refine ⟨Finset.univ.filter fun x => dist c (point x) ≤ radius z, hc.ge, ?_⟩
    intro a ha b hb
    have h₁ := (Finset.mem_filter.mp ha).2
    have h₂ := (Finset.mem_filter.mp hb).2
    calc
      _ ≤ dist (point a) (point b) := compare a b
      _ ≤ dist (point a) c + dist c (point b) := dist_triangle _ _ _
      _ ≤ radius z + radius z := add_le_add ((dist_comm _ _).trans_le h₁) h₂
      _ = _ := (two_mul _).symm

theorem metricConcentration_mul {X Y : Type*} [Fintype X] [PseudoMetricSpace Y] [Nonempty Y]
    (point : X → Y) (p : X → ℝ) (r a : ℝ) (ha : 0 ≤ a) :
    metricConcentration point (fun x => a * p x) r = a * metricConcentration point p r := by
  classical
  have scale (c : Y) : metricBallMass point (fun x => a*p x) r c =
      a * metricBallMass point p r c := by simp [metricBallMass, Finset.mul_sum]
  obtain ⟨c, hc⟩ := metricConcentration_attained point p r
  obtain ⟨d, hd⟩ := metricConcentration_attained point (fun x => a*p x) r
  apply le_antisymm
  · rw [← hd, scale]
    exact mul_le_mul_of_nonneg_left
      (le_csSup (finite_masses point p r).bddAbove (Set.mem_range_self d)) ha
  · rw [← hc, ← scale]
    exact le_csSup (finite_masses point (fun x => a*p x) r).bddAbove (Set.mem_range_self c)

/-- It suffices to test probability distributions on the finite demand set. -/
theorem metric_test_of_probability_test {X Y : Type*} [Fintype X] [PseudoMetricSpace Y]
    [Nonempty Y] (point : X → Y) (μ : Measure Ω) (radius : Ω → ℝ)
    (test : ∀ p ∈ stdSimplex ℝ X, 1 ≤ ∫ z, metricConcentration point p (radius z) ∂μ)
    (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) :
    (∑ x, p x) ≤ ∫ z, metricConcentration point p (radius z) ∂μ := by
  classical
  let a := ∑ x, p x
  have ha : 0 ≤ a := Finset.sum_nonneg fun x _ => hp x
  by_cases haz : a = 0
  · change a ≤ _
    rw [haz]
    apply integral_nonneg
    intro z
    change 0 ≤ metricConcentration point p (radius z)
    obtain ⟨c, hc⟩ := metricConcentration_attained point p (radius z)
    rw [← hc]
    exact Finset.sum_nonneg fun x _ => hp x
  let q (x : X) := p x / a
  have hq : q ∈ stdSimplex ℝ X := by
    refine ⟨fun x => div_nonneg (hp x) ha, ?_⟩
    change (∑ x, p x / a) = 1
    rw [← Finset.sum_div, show (∑ x, p x) = a from rfl, div_self haz]
  have scale (z : Ω) : metricConcentration point p (radius z) =
      a * metricConcentration point q (radius z) := by
    rw [← metricConcentration_mul point q (radius z) a ha]
    congr 1
    funext x
    dsimp [q]
    field_simp [haz]
  simp_rw [scale]
  rw [integral_const_mul]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (test q hq) ha

open Classical in
/-- A metric-space concentration test for probability masses produces a finite
    tree-ball cover law with the same upper bounds on the total and strict tails. -/
theorem tree_cover_of_metric_probability_test {V X Y : Type*} [Fintype V] [Fintype X]
    [Nonempty X] [PseudoMetricSpace Y] [Nonempty Y]
    {G : SimpleGraph V} (hT : G.IsTree) (site : X → V) (point : X → Y)
    (compare : ∀ a b, (G.dist (site a) (site b) : ℝ) ≤ dist (point a) (point b))
    (μ : Measure Ω) [IsFiniteMeasure μ] (M : ℕ) (radius : Ω → ℝ)
    (cap : ∀ z, radius z ≤ M) (meas : Measurable radius)
    (test : ∀ p ∈ stdSimplex ℝ X, 1 ≤ ∫ z, metricConcentration point p (radius z) ∂μ) :
    ∃ ν : GraphBurningProbe.FiniteCoverExchange.Weights (Σ _ : Fin (M+1), V),
      GraphBurningProbe.FiniteCoverExchange.IsLaw ν ∧
      (∀ S, 0 < ν S → ∀ x, ∃ b ∈ S, G.dist b.2 (site x) ≤ b.1.val) ∧
      GraphBurningProbe.FiniteCoverExchange.expectation ν (fun S => (S.card : ℝ)) ≤ μ.real Set.univ ∧
      ∀ j : ℕ, GraphBurningProbe.FiniteCoverExchange.expectation ν
        (fun S => ((S.filter (fun b => j < b.1.val)).card : ℝ)) ≤ μ.real {z | (j : ℝ) < radius z} :=
  tree_cover_with_strict_tails hT site μ M radius cap meas _
    (metric_concentration_input site point compare μ radius meas (metric_test_of_probability_test point μ radius test))

end GraphBurning.BudgetDiscretization
