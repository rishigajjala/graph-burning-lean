import BurningPathPacking
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace GraphBurningProbe

open SimpleGraph Finset
open scoped BigOperators

/-- The internal cuts that can prevent a tile from covering a branch with
    the given root coordinate and height. A cut is the first vertex of the
    next interval. -/
def branchRiskCuts (root height : ℕ) : Finset ℕ :=
  Icc (root+1-height) (root+height)

theorem branchRiskCuts_card_le (root height : ℕ) : (branchRiskCuts root height).card ≤ 2*height := by
  rw [branchRiskCuts, Nat.card_Icc]
  omega

/-- The right boundary of an interval is either the end of the path
    or the start of another interval. -/
theorem pathBlock_end_eq_total_or_start (radii : List ℕ) (i : Fin radii.length) :
    pathBlockStart radii i + 2*radii.get i+1 = pathCapacity radii ∨
      ∃ j : Fin radii.length, pathBlockStart radii i + 2*radii.get i+1 = pathBlockStart radii j := by
  induction radii with
  | nil => exact Fin.elim0 i
  | cons r rs ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · left
      change pathCapacity rs + 2*r+1 = 2*r+1+pathCapacity rs
      omega
    · rcases ih j with h | ⟨k,h⟩
      · exact Or.inr ⟨0,h⟩
      · exact Or.inr ⟨k.succ,h⟩

/-- If no internal cut falls within its risk interval, a branch whose root
    and height fit in the path has that margin inside a single tile. -/
theorem exists_pathBlock_with_branch_margin (radii : List ℕ) {root height : ℕ}
    (left : height ≤ root) (right : root+height < pathCapacity radii)
    (safe : ∀ i : Fin radii.length, 0 < pathBlockStart radii i →
      pathBlockStart radii i ∉ branchRiskCuts root height) :
    ∃ i : Fin radii.length, pathBlockStart radii i+height ≤ root ∧
      root+height < pathBlockStart radii i+2*radii.get i+1 := by
  obtain ⟨i, ⟨lo,hi⟩, _⟩ :=
    existsUnique_pathBlock radii (show root < pathCapacity radii by omega)
  refine ⟨i, ?_, ?_⟩
  · by_contra! tooNear
    apply safe i (by omega)
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  · rcases pathBlock_end_eq_total_or_start radii i with total | ⟨j, next⟩
    · exact total ▸ right
    · by_contra! tooNear
      apply safe j (by omega)
      exact mem_Icc.mpr ⟨by omega,by omega⟩

/-- A midpoint ball covers all vertices within the given branch height when
    its tile has that margin on both sides of the root. Vertices in an
    artificial extension may share the same image under the path map. -/
theorem pathBlock_midpoint_covers_branch {V : Type*} {G : SimpleGraph V}
    (conn : G.Connected) (radii : List ℕ)
    (vertex : Fin (pathCapacity radii) → V)
    (distBound : ∀ i j, G.dist (vertex i) (vertex j) ≤ (i.val-j.val)+(j.val-i.val))
    (root : Fin (pathCapacity radii)) (height : ℕ) (i : Fin radii.length)
    (left : pathBlockStart radii i+height ≤ root.val)
    (right : root.val+height < pathBlockStart radii i+2*radii.get i+1) :
    ∃ c : Fin (pathCapacity radii), c.val = pathBlockStart radii i+radii.get i ∧
      ∀ x, G.dist (vertex root) x ≤ height → G.dist (vertex c) x ≤ radii.get i := by
  have end_le := pathBlock_end_le_capacity radii i
  let c : Fin (pathCapacity radii) := ⟨pathBlockStart radii i+radii.get i,by omega⟩
  refine ⟨c,rfl,fun x hx => ?_⟩
  have midDist := distBound c root
  have d := (conn.dist_triangle (u := vertex c) (v := vertex root) (w := x)).trans
    (Nat.add_le_add midDist hx)
  have coord : c.val = pathBlockStart radii i + radii.get i := rfl
  exact d.trans (by rw [coord]; omega)

/-- A finite uniform experiment with small pointwise cut counts has an
    outcome using at most the reserved number of branch repairs. -/
theorem exists_outcome_with_few_branch_repairs {Ω I J : Type*} [Fintype Ω] [Nonempty Ω]
    [Fintype I] (cut : Ω → J → ℕ → Prop) [∀ w j x, Decidable (cut w j x)]
    (spine : I → J) (root height : I → ℕ) (M X : ℕ) (Mpos : 0 < M)
    (lengthBound : (∑ i, height i) ≤ X)
    (bound : ∀ j x, M*(univ.filter fun w => cut w j x).card ≤ 100000*Fintype.card Ω) :
    ∃ w, (univ.filter fun i => ∃ x ∈ branchRiskCuts (root i) (height i), cut w (spine i) x).card
      ≤ 300000*X/M := by
  classical
  let risk (i : I) := branchRiskCuts (root i) (height i)
  let bad (w : Ω) (i : I) : Prop := ∃ x ∈ risk i, cut w (spine i) x
  let badOutcomes (i : I) := (univ : Finset Ω).filter fun w => bad w i
  let badBranches (w : Ω) := (univ : Finset I).filter fun i => bad w i
  have oneBranch (i : I) : M*(badOutcomes i).card ≤ 200000*Fintype.card Ω*height i := by
    have eq : badOutcomes i = (risk i).biUnion (fun x => univ.filter fun w => cut w (spine i) x) := by
      ext w
      simp [badOutcomes,bad,risk]
    calc
      M*(badOutcomes i).card ≤ M*(∑ x ∈ risk i, (univ.filter fun w => cut w (spine i) x).card) := by
        rw [eq]
        exact Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ x ∈ risk i, M*(univ.filter fun w => cut w (spine i) x).card := by rw [mul_sum]
      _ ≤ ∑ _ ∈ risk i, 100000*Fintype.card Ω := sum_le_sum fun x _ => bound _ x
      _ = (100000*Fintype.card Ω)*(risk i).card := by simp [mul_comm]
      _ ≤ (100000*Fintype.card Ω)*(2*height i) :=
        Nat.mul_le_mul_left _ (branchRiskCuts_card_le _ _)
      _ = _ := by ring
  have sumEq : (∑ w, (badBranches w).card) = ∑ i, (badOutcomes i).card := by
    calc
      _ = ∑ w : Ω, ∑ i : I, if bad w i then (1 : ℕ) else 0 := by
        apply sum_congr rfl
        intro w _
        exact (sum_boole (R := ℕ) (bad w) univ).symm
      _ = ∑ i : I, ∑ w : Ω, if bad w i then (1 : ℕ) else 0 := sum_comm
      _ = _ := by
        apply sum_congr rfl
        intro i _
        exact sum_boole (fun w => bad w i) univ
  obtain ⟨w, _, hMin⟩ := (univ : Finset Ω).exists_min_image
    (fun w => (badBranches w).card) univ_nonempty
  have total : Fintype.card Ω * (M*(badBranches w).card) ≤
      Fintype.card Ω * (300000*X) := by
    calc
      Fintype.card Ω * (M*(badBranches w).card) = M*(∑ _ : Ω, (badBranches w).card) := by
        simp [mul_left_comm]
      _ ≤ M*(∑ v, (badBranches v).card) :=
        Nat.mul_le_mul_left _ (sum_le_sum fun v hv => hMin v hv)
      _ = ∑ i, M*(badOutcomes i).card := by rw [sumEq, mul_sum]
      _ ≤ ∑ i, 200000*Fintype.card Ω*height i := sum_le_sum fun i _ => oneBranch i
      _ = Fintype.card Ω * (200000*(∑ i, height i)) := by rw [← mul_sum]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by
        exact (Nat.mul_le_mul_left 200000 lengthBound).trans (Nat.mul_le_mul_right X (by decide)))
  have estimate : M*(badBranches w).card ≤ 300000*X :=
    Nat.le_of_mul_le_mul_left total Fintype.card_pos
  exact ⟨w, (Nat.le_div_iff_mul_le Mpos).mpr (mul_comm M _ ▸ estimate)⟩

#print axioms exists_pathBlock_with_branch_margin
#print axioms pathBlock_midpoint_covers_branch
#print axioms exists_outcome_with_few_branch_repairs

end GraphBurningProbe
