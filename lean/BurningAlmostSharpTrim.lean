import BurningBoundedLeafCore
import BurningProfileTransport

open SimpleGraph Finset
open GraphBurning.BudgetDiscretization GraphBurning.MetricRealization
open GraphBurning.SharpConcentration GraphBurning.StarStability
open GraphBurning.OptimalSplit
open scoped Classical

namespace GraphBurning

universe u

/-- The finite-demand near-equality estimate controls the length
deleted by the leaf pruning. No limiting argument is needed here. -/
theorem trimming_loss_of_near_sharp {a l k z F ε : ℝ}
    (apos : 4 ≤ a) (ln : 0 ≤ l) (zn : 0 ≤ z) (en : 0 ≤ ε) (es : ε ≤ 1/16)
    (many : 4*a ≤ k) (cost : l+k*z ≤ a)
    (floor : (1-z)^2/max l (2*(1-z)) ≤ F) (sharp : F ≤ 1/a+ε) :
    a-l ≤ 2*a^2*ε := by
  have a0 : 0 < a := by linarith
  have ratio := mul_le_mul_of_nonneg_right many zn
  have zmax : z ≤ 1/4 := by
    have f : (4*z)*a ≤ 1*a := by nlinarith only [ratio,cost,ln]
    have raw := le_of_mul_le_mul_right f a0
    linarith only [raw]
  have zr : 0 < 1-z := by linarith only [zmax]
  by_cases short : l ≤ 2*(1-z)
  · rw [max_eq_right short] at floor
    have eq : (1-z)^2/(2*(1-z)) = (1-z)/2 := by
      field_simp [zr.ne']
    rw [eq] at floor
    have ar : 1/a ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) apos
    linarith only [floor,zmax,es,sharp,ar]
  · have longer : 2*(1-z) ≤ l := (lt_of_not_ge short).le
    have lpos : 0 < l := by linarith only [longer,zr]
    rw [max_eq_left longer] at floor
    have bound : a*(1-z)^2 ≤ a*l*F := by
      have f := mul_le_mul_of_nonneg_left ((div_le_iff₀ lpos).1 floor) a0.le
      nlinarith only [f]
    have expanded : a*l*(1/a+ε) = l+ε*a*l := by
      field_simp
    have fin : a*(1-z)^2 ≤ l+ε*a*l :=
      bound.trans ((mul_le_mul_of_nonneg_left sharp (mul_nonneg a0.le ln)).trans_eq expanded)
    have small : l ≤ a := by
      have kn : 0 ≤ k := by linarith only [many,apos]
      linarith only [cost,mul_nonneg kn zn]
    have end_le := mul_le_mul_of_nonneg_left small (mul_nonneg en a0.le)
    have positiveSq := mul_nonneg a0.le (sq_nonneg z)
    nlinarith only [ratio,cost,fin,end_le,positiveSq]

/-- Nearly sharp normalized unit-edge trees have a bounded-leaf core
with quantitative control of its deleted length. -/
theorem bounded_leaf_core_of_near_sharp {V : Type u} [Fintype V] {G : SimpleGraph V}
    (tree : G.IsTree) (base : V) {P N : ℕ} (Ppos : 0 < P) (Nmin : 2 ≤ N)
    (long : 4 ≤ (G.edgeFinset.card : ℝ)/P)
    (many : 4*((G.edgeFinset.card : ℝ)/P) ≤ (N:ℝ)) :
    ∃ C : LeafCore G N, ∀ (w : V → ℝ), (∀ x, 0 ≤ w x) → demandMass w = 1 →
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/16 →
      let a := (G.edgeFinset.card : ℝ)/P
      let m := metricConcentration (vertex (scaledSegments tree base P)) w
      J m 0 1 ≤ 1/a+ε →
      a-(C.T.edgeFinset.card:ℝ)/P ≤ 2*a^2*ε := by
  obtain ⟨C⟩ := leaf_core tree Nmin
  refine ⟨C,?_⟩
  intro w wn unit ε en es a m sharp
  let l : ℝ := (C.T.edgeFinset.card:ℝ)/P
  let z : ℝ := (C.rounds:ℝ)/P
  have pp : 0 < (P:ℝ) := Nat.cast_pos.mpr Ppos
  have losses (W : Type u) [Fintype W] (H : SimpleGraph W) :
      H.edgeSet.ncard = H.edgeFinset.card := by
    rw [← H.coe_edgeFinset,Set.ncard_coe_finset]
  have loss := C.loss
  rw [losses C.W C.T,losses V G] at loss
  have realLoss : (C.T.edgeFinset.card:ℝ)+(N:ℝ)*C.rounds ≤ (G.edgeFinset.card:ℝ) := by
    exact_mod_cast loss
  have cost : l+(N:ℝ)*z ≤ a := by
    have eq : l+(N:ℝ)*z = ((C.T.edgeFinset.card:ℝ)+(N:ℝ)*C.rounds)/(P:ℝ) := by
      dsimp [l,z]
      ring
    rw [eq]
    exact div_le_div_of_nonneg_right realLoss pp.le
  have zn : 0 ≤ z := by positivity
  have ln : 0 ≤ l := by positivity
  have small : z ≤ 1/4 := by
    have h1 := mul_le_mul_of_nonneg_right many zn
    have h2 : (4*z)*a ≤ 1*a := by nlinarith only [h1,cost,ln]
    have h3 := le_of_mul_le_mul_right h2 (show 0 < a by linarith)
    linarith only [h3]
  have remain : 0 < 1-z := by linarith only [small]
  let base' : C.W := Classical.choice C.tree.connected.nonempty
  let Y := scaledSegments tree base P
  let Z := scaledSegments C.tree base' P
  letI : Nonempty (Space Y) := ⟨vertex Y base⟩
  letI : Nonempty (Space Z) := ⟨vertex Z base'⟩
  let target (x : V) := vertex Z (C.near x)
  have comp (x y : V) : dist (vertex Y x) (vertex Y y) ≤ dist (target x) (target y)+2*z := by
    have h : (G.dist x y:ℝ) ≤ (C.T.dist (C.near x) (C.near y):ℝ)+2*C.rounds := by
      exact_mod_cast C.pair_distance tree.connected x y
    dsimp only [target,Y,Z]
    rw [scaled_vertex_dist,scaled_vertex_dist]
    apply (div_le_iff₀ pp).2
    have eq : ((C.T.dist (C.near x) (C.near y):ℝ)/P+2*z)*(P:ℝ) =
        (C.T.dist (C.near x) (C.near y):ℝ)+2*C.rounds := by
      dsimp [z]
      field_simp
    exact h.trans_eq eq.symm
  have transport := profile_after_shift (space_geometry Y) (vertex Y) target w wn
    zn (by linarith only [small] : z ≤ 1) comp
  have len : (∑ e ∈ C.T.edgeFinset, (1:ℝ)/P) = l := by
    simp [l,div_eq_mul_inv]
  have test := profile_floor C.tree base' (fun _ => (1:ℝ)/P) (fun _ _ => by positivity)
    remain target w wn unit
  change (1-z)^2/max (∑ e ∈ C.T.edgeFinset, (1:ℝ)/P) (2*(1-z)) ≤
    J (metricConcentration target w) 0 (1-z) at test
  rw [len] at test
  exact trimming_loss_of_near_sharp long ln zn en es many cost (test.trans transport) sharp

end GraphBurning

#print axioms GraphBurning.trimming_loss_of_near_sharp
#print axioms GraphBurning.bounded_leaf_core_of_near_sharp
