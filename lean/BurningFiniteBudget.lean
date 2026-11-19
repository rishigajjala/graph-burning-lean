import BurningNestedRounding
import Mathlib.Topology.Sion
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! A finite criterion for distributing a prescribed budget among covering sets. -/

namespace GraphBurning.FiniteBudget

variable {X A : Type*} [Fintype X] [Fintype A]

private def weightedSum {I : Type*} [Fintype I] (u : I → ℝ) : (I → ℝ) →ₗ[ℝ] ℝ where
  toFun v := ∑ i, v i * u i
  map_add' v w := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' a v := by simp [mul_assoc, ← Finset.mul_sum]

private def payoff (gain : X → A → ℝ) (p : X → ℝ) (q : A → ℝ) : ℝ :=
  ∑ x, p x * ∑ a, q a * gain x a

private theorem payoff_swap (gain : X → A → ℝ) (p : X → ℝ) (q : A → ℝ) :
    payoff gain p q = ∑ a, q a * ∑ x, p x * gain x a := by
  simp only [payoff, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_left_comm]

private theorem simplex_nonempty (I : Type*) [Fintype I] [Nonempty I] :
    (stdSimplex ℝ I).Nonempty := by
  classical
  exact ⟨_, single_mem_stdSimplex ℝ (Classical.arbitrary I)⟩

/-- If every distribution on the demands has a column of mean gain at least one,
    a single distribution on columns gives mean gain at least one at every demand. -/
theorem finite_game_cover [Nonempty X] [Nonempty A] (gain : X → A → ℝ)
    (test : ∀ p ∈ stdSimplex ℝ X, ∃ a, 1 ≤ ∑ x, p x * gain x a) :
    ∃ q ∈ stdSimplex ℝ A, ∀ x, 1 ≤ ∑ a, q a * gain x a := by
  classical
  have left (q : A → ℝ) : QuasiconvexOn ℝ (stdSimplex ℝ X) (fun p => payoff gain p q) :=
    ((weightedSum (fun x => ∑ a, q a * gain x a)).convexOn (convex_stdSimplex _ _)).quasiconvexOn
  have right (p : X → ℝ) : QuasiconcaveOn ℝ (stdSimplex ℝ A) (fun q => payoff gain p q) := by
    simp_rw [payoff_swap]
    exact ((weightedSum (fun a => ∑ x, p x * gain x a)).concaveOn
      (convex_stdSimplex _ _)).quasiconcaveOn
  have contL (q : A → ℝ) : Continuous (fun p : X → ℝ => payoff gain p q) := by
    unfold payoff; fun_prop
  have contR (p : X → ℝ) : Continuous (fun q : A → ℝ => payoff gain p q) := by
    unfold payoff; fun_prop
  obtain ⟨p, hp, q, hq, saddle⟩ := Sion.exists_isSaddlePointOn (f := payoff gain)
    (simplex_nonempty X) (convex_stdSimplex _ _) (isCompact_stdSimplex _ _)
    (fun y _ => (contL y).continuousOn.lowerSemicontinuousOn) (fun y _ => left y)
    (convex_stdSimplex _ _) (simplex_nonempty A) (isCompact_stdSimplex _ _)
    (fun x _ => (contR x).continuousOn.upperSemicontinuousOn) (fun x _ => right x)
  obtain ⟨a, ha⟩ := test p hp
  refine ⟨q, hq, fun x => ?_⟩
  have h := saddle _ (ite_eq_mem_stdSimplex ℝ x) _ (ite_eq_mem_stdSimplex ℝ a)
  simpa [payoff, ite_mul] using ha.trans (by simpa [payoff, ite_mul] using h)

/-- The largest one-column mass in a finite nonempty class. -/
noncomputable def best {C : Type*} [Fintype C] [Nonempty C] (v : C → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty v

private theorem best_attained {C : Type*} [Fintype C] [Nonempty C] (v : C → ℝ) :
    ∃ c, best v = v c := by
  obtain ⟨c, _, hc⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty v
  exact ⟨c, hc⟩

private def marginal {P C : Type*} [Fintype P] [DecidableEq C]
    (q : P → ℝ) (f : P → C) (c : C) : ℝ :=
  ∑ a, if f a = c then q a else 0

private theorem marginal_sum_mul {P C : Type*} [Fintype P] [Fintype C] [DecidableEq C]
    (q : P → ℝ) (f : P → C) (u : C → ℝ) :
    ∑ c, marginal q f c * u c = ∑ a, q a * u (f a) := by
  simp only [marginal, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul]

/-- The dual mass test is sufficient for a fractional allocation within the grouped
    budgets. All of each budget can be spent when every group has a column. -/
theorem finite_group_budget {I : Type*} [Fintype I] {C : I → Type*}
    [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)] [Nonempty X]
    (budget : I → ℝ) (hbudget : ∀ i, 0 ≤ budget i)
    (value : ∀ i, C i → X → ℝ)
    (test : ∀ p ∈ stdSimplex ℝ X, 1 ≤ ∑ i, budget i *
      best (fun c => ∑ x, p x * value i c x)) :
    ∃ w : ∀ i, C i → ℝ, (∀ i c, 0 ≤ w i c) ∧ (∀ i, ∑ c, w i c = budget i) ∧
      ∀ x, 1 ≤ ∑ i, ∑ c, w i c * value i c x := by
  classical
  let gain (x : X) (a : ∀ i, C i) := ∑ i, budget i * value i (a i) x
  have dual (p : X → ℝ) (hp : p ∈ stdSimplex ℝ X) :
      ∃ a, 1 ≤ ∑ x, p x * gain x a := by
    choose a ha using fun i => best_attained (fun c => ∑ x, p x * value i c x)
    refine ⟨a, (test p hp).trans_eq ?_⟩
    simp only [ha, gain, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_left_comm]
  obtain ⟨q, hq, cover⟩ := finite_game_cover gain dual
  let w (i : I) (c : C i) := budget i * marginal q (fun a => a i) c
  have hw (i : I) (c : C i) : 0 ≤ w i c := by
    apply mul_nonneg (hbudget i)
    apply Finset.sum_nonneg
    intro a _
    split
    · exact hq.1 a
    · rfl
  have used (i : I) : ∑ c, w i c = budget i := by
    have marg := marginal_sum_mul q (fun a => a i) (fun _ => (1 : ℝ))
    simp only [mul_one] at marg
    simp only [w, ← Finset.mul_sum, marg, hq.2, mul_one]
  refine ⟨w, hw, used, fun x => (cover x).trans_eq ?_⟩
  calc
    ∑ a, q a * gain x a = ∑ i, budget i * ∑ a, q a * value i (a i) x := by
      simp only [gain, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [mul_left_comm]
    _ = ∑ i, ∑ c, w i c * value i c x := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← marginal_sum_mul q (fun a => a i) (fun c => value i c x)]
      simp only [w, Finset.mul_sum, mul_assoc]

/-- The best mass a group can cover; choosing no column collects zero mass. -/
noncomputable def bestOrZero {C : Type*} [Fintype C] (v : C → ℝ) : ℝ :=
  best (fun c : Option C => c.elim 0 v)

open Classical in
/-- If every nonnegative demand weighting passes the group-budget mass test,
    columns admit a fractional cover respecting every budget. Groups may be empty. -/
theorem finite_cover_budget {I : Type*} [Fintype I] {C : I → Type*}
    [∀ i, Fintype (C i)] [Nonempty X]
    (budget : I → ℝ) (hbudget : ∀ i, 0 ≤ budget i) (covers : ∀ i, C i → X → Prop)
    (test : ∀ p : X → ℝ, (∀ x, 0 ≤ p x) → (∑ x, p x) ≤ ∑ i, budget i *
      bestOrZero (fun c => ∑ x ∈ Finset.univ.filter (covers i c), p x)) :
    ∃ w : ∀ i, C i → ℝ, (∀ i c, 0 ≤ w i c) ∧ (∀ i, ∑ c, w i c ≤ budget i) ∧
      ∀ x, 1 ≤ ∑ i, ∑ c ∈ Finset.univ.filter (fun c => covers i c x), w i c := by
  classical
  let v (i : I) (c : Option (C i)) (x : X) : ℝ :=
    c.elim 0 (fun b => if covers i b x then 1 else 0)
  have dual (p : X → ℝ) (hp : p ∈ stdSimplex ℝ X) :
      1 ≤ ∑ i, budget i * best (fun c => ∑ x, p x * v i c x) := by
    have h := test p hp.1
    rw [hp.2] at h
    refine h.trans_eq (Finset.sum_congr rfl ?_)
    intro i _
    congr 1
    unfold bestOrZero
    congr 1
    funext c
    cases c <;> simp [v, Finset.sum_filter, mul_ite]
  obtain ⟨w, hw, hgroup, hcover⟩ := finite_group_budget budget hbudget v dual
  refine ⟨fun i c => w i (some c), fun i c => hw i (some c), ?_, ?_⟩
  · intro i
    have h := hgroup i
    rw [Fintype.sum_option] at h
    linarith [hw i none]
  · intro x
    simpa [v, Fintype.sum_option, Finset.sum_filter, mul_ite] using hcover x

private theorem le_bestOrZero {C : Type*} [Fintype C] (v : C → ℝ) (c : C) :
    v c ≤ bestOrZero v :=
  Finset.le_sup' (fun oc : Option C => oc.elim 0 v) (Finset.mem_univ (some c))

private theorem bestOrZero_nonneg {C : Type*} [Fintype C] (v : C → ℝ) :
    0 ≤ bestOrZero v :=
  Finset.le_sup' (fun oc : Option C => oc.elim 0 v) (Finset.mem_univ none)

open Classical in
/-- Counting the covered mass proves the converse direction of the finite budget test. -/
theorem mass_test_of_cover_budget {I : Type*} [Fintype I] {C : I → Type*}
    [∀ i, Fintype (C i)] (budget : I → ℝ) (covers : ∀ i, C i → X → Prop)
    (w : ∀ i, C i → ℝ) (hw : ∀ i c, 0 ≤ w i c) (bounded : ∀ i, ∑ c, w i c ≤ budget i)
    (covered : ∀ x, 1 ≤ ∑ i, ∑ c ∈ Finset.univ.filter (fun c => covers i c x), w i c)
    (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) :
    (∑ x, p x) ≤ ∑ i, budget i *
      bestOrZero (fun c => ∑ x ∈ Finset.univ.filter (covers i c), p x) := by
  classical
  let mass (i : I) (c : C i) := ∑ x ∈ Finset.univ.filter (covers i c), p x
  calc
    (∑ x, p x) ≤ ∑ x, p x * ∑ i, ∑ c ∈ Finset.univ.filter (fun c => covers i c x), w i c := by
      apply Finset.sum_le_sum
      intro x _
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (covered x) (hp x)
    _ = ∑ i, ∑ c, w i c * mass i c := by
      simp only [Finset.mul_sum, Finset.sum_filter, mass]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro c _
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : covers i c x <;> simp [h, mul_comm]
    _ ≤ ∑ i, budget i * bestOrZero (mass i) := by
      apply Finset.sum_le_sum
      intro i _
      calc
        (∑ c, w i c * mass i c) ≤ ∑ c, w i c * bestOrZero (mass i) :=
          Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left
            (le_bestOrZero (mass i) c) (hw i c)
        _ = (∑ c, w i c) * bestOrZero (mass i) := (Finset.sum_mul ..).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right (bounded i) (bestOrZero_nonneg _)

open Classical in
/-- The finite grouped fractional-cover criterion in both directions. -/
theorem finite_budget_iff {I : Type*} [Fintype I] {C : I → Type*}
    [∀ i, Fintype (C i)] [Nonempty X] (budget : I → ℝ) (hbudget : ∀ i, 0 ≤ budget i)
    (covers : ∀ i, C i → X → Prop) :
    (∀ p : X → ℝ, (∀ x, 0 ≤ p x) → (∑ x, p x) ≤ ∑ i, budget i *
      bestOrZero (fun c => ∑ x ∈ Finset.univ.filter (covers i c), p x)) ↔
    ∃ w : ∀ i, C i → ℝ, (∀ i c, 0 ≤ w i c) ∧ (∀ i, ∑ c, w i c ≤ budget i) ∧
      ∀ x, 1 ≤ ∑ i, ∑ c ∈ Finset.univ.filter (fun c => covers i c x), w i c := by
  refine ⟨finite_cover_budget budget hbudget covers, ?_⟩
  rintro ⟨w, hw, hb, hc⟩
  exact mass_test_of_cover_budget budget covers w hw hb hc

open Classical in
/-- On a tree, the grouped mass tests give a random cover of all specified sites.
    For each group the expected number of its selected balls is at most its budget. -/
theorem tree_random_cover_of_budget_test {V I : Type*} {G : SimpleGraph V}
    (hT : G.IsTree) [Fintype I] {C : I → Type*} [∀ i, Fintype (C i)] [Nonempty X]
    (site : X → V) (center : ∀ i, C i → V) (radius : ∀ i, C i → ℕ)
    (budget : I → ℝ) (hbudget : ∀ i, 0 ≤ budget i)
    (test : ∀ p : X → ℝ, (∀ x, 0 ≤ p x) → (∑ x, p x) ≤ ∑ i, budget i *
      bestOrZero (fun c => ∑ x ∈ Finset.univ.filter
        (fun x => G.dist (center i c) (site x) ≤ radius i c), p x)) :
    ∃ ν : GraphBurningProbe.FiniteCoverExchange.Weights (Σ i, C i),
      GraphBurningProbe.FiniteCoverExchange.IsLaw ν ∧
      (∀ i, GraphBurningProbe.FiniteCoverExchange.expectation ν
        (fun S => ((S.filter (fun b => b.1 = i)).card : ℝ)) ≤ budget i) ∧
      ∀ S, 0 < ν S → ∀ x, ∃ b ∈ S, G.dist (center b.1 b.2) (site x) ≤ radius b.1 b.2 := by
  classical
  let hits (i : I) (c : C i) (x : X) := G.dist (center i c) (site x) ≤ radius i c
  obtain ⟨w, hw, bounded, covered⟩ := finite_cover_budget budget hbudget hits (by
    intro p hp
    exact (test p hp).trans_eq (Finset.sum_congr rfl fun i _ => by
      congr 1; congr 1; funext c; apply Finset.sum_congr _ fun _ _ => rfl
      ext x; simp [hits]))
  let wc (b : Σ i, C i) := w b.1 b.2
  let bc (b : Σ i, C i) := center b.1 b.2
  let br (b : Σ i, C i) := radius b.1 b.2
  have cover' (y : V) (hy : y ∈ Finset.univ.image site) :
      1 ≤ ∑ b ∈ Finset.univ.filter (fun b => G.dist (bc b) y ≤ br b), wc b := by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
    simpa [hits, wc, bc, br, Finset.sum_filter, Fintype.sum_sigma] using covered x
  obtain ⟨ν, law, dom, sure⟩ :=
    GraphBurningProbe.FiniteCoverExchange.tree_ball_fractional_cover_dominated hT
      (Finset.univ.image site) bc br wc (fun b => hw b.1 b.2) cover'
  refine ⟨ν, law, ?_, fun S hS x => sure S hS _ (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩)⟩
  intro i
  let group := Finset.univ.filter (fun b : Σ j, C j => b.1 = i)
  have sumGroup : ∑ b ∈ group, wc b = ∑ c, w i c := by
    simp [group, wc, Finset.sum_filter, Fintype.sum_sigma, Finset.sum_ite_irrel]
  have h := GraphBurningProbe.FiniteCoverExchange.expected_count_le dom group
  simpa [group] using h.trans (sumGroup.le.trans (bounded i))

end GraphBurning.FiniteBudget
