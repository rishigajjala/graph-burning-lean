import BurningSpineCoverTools
import BurningBranchRepair

namespace GraphBurningProbe

open SimpleGraph Finset
open scoped BigOperators Classical

/-- An internal cut of an odd-interval tiling. -/
def IsRowCut (row : List ℕ) (x : ℕ) : Prop :=
  0 < x ∧ ∃ k : Fin row.length, pathBlockStart row k = x

private theorem sum_label_injective {I J : Type*} {a : I → ℕ} {b : J → ℕ}
    (ai : Function.Injective a) (bi : Function.Injective b)
    (separate : ∀ i j, a i ≠ b j) : Function.Injective (Sum.elim a b) := by
  intro x y eq
  rcases x with x | x <;> rcases y with y | y
  · exact congrArg Sum.inl (ai eq)
  · exact (separate x y eq).elim
  · exact (separate y x eq.symm).elim
  · exact congrArg Sum.inr (bi eq)

/-- Cover the tree by one sampled tiling, the existing remainder cover,
    and one distinct reserved label per exceptional branch. The root
    coordinate and its image do not depend on the sampled outcome. -/
theorem burnsWithin_of_sampled_spine_rows {V Ω B : Type*}
    [Fintype Ω] [Nonempty Ω] [Fintype B] {G : SimpleGraph V}
    (conn : G.Connected) (M h X q : ℕ) (Mpos : 0 < M)
    (A R : Finset ℕ) (rem : Set V) (centerR : R → V)
    (row : Ω → Fin q → List ℕ) (vertex : Fin q → ℕ → V)
    (branch : B → Set V) (interior : Finset B) (spine : B → Fin q) (root height : B → ℕ)
    (repair : Fin (300000*X/M) → ℕ)
    (validA : A ⊆ range M) (validR : R ⊆ range M) (separate : Disjoint R A)
    (validRepair : ∀ r, h ≤ repair r ∧ repair r < M ∧ repair r ∉ A ∧ repair r ∉ R)
    (injectiveRepair : Function.Injective repair)
    (accounted : ∀ (w : Ω) (f : ℕ → ℕ), (∑ i, ((row w i).map f).sum) = ∑ r ∈ A, f r)
    (freq : ∀ i x, M*((univ : Finset Ω).filter fun w => IsRowCut (row w i) x).card ≤
      100000*Fintype.card Ω)
    (distBound : ∀ i x y, G.dist (vertex i x) (vertex i y) ≤ (x-y)+(y-x))
    (rootBound : ∀ b x, x ∈ branch b → G.dist (vertex (spine b) (root b)) x ≤ height b)
    (heightBound : ∀ b, height b ≤ h) (heightSum : (∑ b ∈ interior, height b) ≤ X)
    (fit : ∀ w b, b ∈ interior → height b ≤ root b ∧ root b+height b < pathCapacity (row w (spine b)))
    (ends : ∀ w b, b ∉ interior → ∃ k : Fin (row w (spine b)).length,
      pathBlockStart (row w (spine b)) k+height b ≤ root b ∧
      root b+height b < pathBlockStart (row w (spine b)) k+2*(row w (spine b)).get k+1)
    (remCovered : ∀ x ∈ rem, ∃ r : R, G.dist (centerR r) x ≤ r.val)
    (every : ∀ x, x ∈ rem ∨ ∃ b, x ∈ branch b) : BurnsWithin G M := by
  classical
  let cut (w : Ω) (i : Fin q) (x : ℕ) := IsRowCut (row w i) x
  have totalHeight : (∑ b : ↥interior, height b.val) ≤ X := by
    rw [univ_eq_attach]
    exact (sum_attach interior height).trans_le heightSum
  obtain ⟨ω, few⟩ := exists_outcome_with_few_branch_repairs cut
    (fun b : ↥interior => spine b.val) (fun b => root b.val) (fun b => height b.val) M X Mpos totalHeight freq
  let bad := (univ : Finset ↥interior).filter
    fun b => ∃ x ∈ branchRiskCuts (root b.val) (height b.val), cut ω (spine b.val) x
  have fewBad : bad.card ≤ 300000*X/M := by
    first
    | exact few
    | convert few using 2
      ext t
      simp [bad]
  let e : ↥bad ≃ Fin bad.card := Fintype.equivFinOfCardEq (Fintype.card_coe bad)
  let enter (b : ↥bad) : Fin (300000*X/M) := Fin.castLE fewBad (e b)
  have enterInj : Function.Injective enter := by
    intro x y hxy
    apply e.injective
    exact Fin.ext (congrArg (fun t : Fin (300000*X/M) => t.val) hxy)
  let T := Σ i : Fin q, Fin (row ω i).length
  let labelRow (t : T) := (row ω t.1).get t.2
  let centerRow (t : T) := vertex t.1 (pathBlockStart (row ω t.1) t.2 + labelRow t)
  let labelRepair (b : ↥bad) := repair (enter b)
  let centerRepair (b : ↥bad) := vertex (spine b.val.val) (root b.val.val)
  let label := Sum.elim (Subtype.val : R → ℕ) (Sum.elim labelRow labelRepair)
  let center := Sum.elim centerR (Sum.elim centerRow centerRepair)
  obtain ⟨rowInj, assigned⟩ := row_labels_injective_of_accounted A (row ω) (accounted ω)
  have allInj : Function.Injective label := by
    apply sum_label_injective Subtype.val_injective
    · apply sum_label_injective rowInj (injectiveRepair.comp enterInj)
      intro t b eq
      change labelRow t = repair (enter b) at eq
      have hit : labelRow t ∈ A := assigned t
      rw [eq] at hit
      exact (validRepair (enter b)).2.2.1 hit
    · intro r u eq
      rcases u with t | b
      · exact disjoint_left.mp separate r.property (eq.symm ▸ assigned t)
      · change r.val = repair (enter b) at eq
        exact (validRepair (enter b)).2.2.2 (by rw [← eq]; exact r.property)
  have allValid (k : R ⊕ (T ⊕ ↥bad)) : label k < M := by
    rcases k with r | t | b
    · exact mem_range.mp (validR r.property)
    · exact mem_range.mp (validA (assigned t))
    · exact (validRepair (enter b)).2.1

  have withinTile (b : B) (x : V) (hx : x ∈ branch b)
      (t : Fin (row ω (spine b)).length)
      (lo : pathBlockStart (row ω (spine b)) t+height b ≤ root b)
      (hi : root b+height b < pathBlockStart (row ω (spine b)) t+2*(row ω (spine b)).get t+1) :
      G.dist (centerRow ⟨spine b,t⟩) x ≤ labelRow ⟨spine b,t⟩ := by
    let middle := pathBlockStart (row ω (spine b)) t+(row ω (spine b)).get t
    have d := (conn.dist_triangle (u := vertex (spine b) middle)
      (v := vertex (spine b) (root b)) (w := x)).trans
      (Nat.add_le_add (distBound (spine b) middle (root b)) (rootBound b x hx))
    change G.dist (vertex (spine b) middle) x ≤ (row ω (spine b)).get t
    have coord : middle = pathBlockStart (row ω (spine b)) t+(row ω (spine b)).get t := rfl
    exact d.trans (by rw [coord]; omega)
  apply burnsWithin_of_injective_ball_cover conn M label center allInj allValid
  intro x
  rcases every x with remIn | ⟨b,hx⟩
  · obtain ⟨r,hr⟩ := remCovered x remIn
    exact ⟨Sum.inl r,hr⟩
  · by_cases interiorB : b ∈ interior
    · let b' : ↥interior := ⟨b,interiorB⟩
      by_cases hit : b' ∈ bad
      · let b'' : ↥bad := ⟨b',hit⟩
        refine ⟨Sum.inr (Sum.inr b''),?_⟩
        exact (rootBound b x hx).trans ((heightBound b).trans (validRepair (enter b'')).1)
      · have noCut : ∀ t : Fin (row ω (spine b)).length, 0 < pathBlockStart (row ω (spine b)) t →
            pathBlockStart (row ω (spine b)) t ∉ branchRiskCuts (root b) (height b) := by
          intro t positive risk
          apply hit
          simp only [bad, mem_filter, mem_univ, true_and]
          exact ⟨_,risk,positive,t,rfl⟩
        obtain ⟨l,r⟩ := fit ω b interiorB
        obtain ⟨t,htl,htr⟩ :=
          exists_pathBlock_with_branch_margin (row ω (spine b)) l r noCut
        exact ⟨Sum.inr (Sum.inl ⟨spine b,t⟩),withinTile b x hx t htl htr⟩
    · obtain ⟨t,htl,htr⟩ := ends ω b interiorB
      exact ⟨Sum.inr (Sum.inl ⟨spine b,t⟩),withinTile b x hx t htl htr⟩

#print axioms burnsWithin_of_sampled_spine_rows

end GraphBurningProbe
