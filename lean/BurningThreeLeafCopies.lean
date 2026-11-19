import BurningThreeSubtrees

namespace GraphBurning.OptimalSplit.Tree

open SimpleGraph Finset GraphBurningProbe
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {v : V} {L b : ℝ}
variable (ht : G.IsTree) (w : Sym2 V → ℝ) (pos : ∀ e ∈ G.edgeSet, 0<w e)
variable (nt : G.edgeSet.Nonempty) (g : (model ht w pos nt).ThreeGroups v L b)

/-- Every ambient leaf appears as a leaf in at least two of the pairwise
unions of the three groups. -/
theorem leaf_copies {x : V} (leaf : G.degree x = 1) :
    ∃ i : Fin 3, ∀ j : Fin 3, i ≠ j →
      ∃ z : childVertices ht w pos nt g j,
        z.val = x ∧ (G.induce (childVertices ht w pos nt g j)).degree z = 1 := by
  have hub : 1 < G.degree v :=
    (g.kept_two 0).trans_le (card_le_card (sdiff_subset : g.kept 0 ⊆ G.neighborFinset v))
  have xv : x ≠ v := by
    intro eq
    rw [eq] at leaf
    omega
  obtain ⟨u,⟨vu,closer⟩,_⟩ := first_neighbor ht v x xv.symm
  obtain ⟨i,part⟩ := g.some_part ((G.mem_neighborFinset _ _).mpr vu)
  refine ⟨i,fun j ne => ?_⟩
  let z : childVertices ht w pos nt g j := ⟨x,Or.inr ⟨u,g.keeps_others ne part,closer⟩⟩
  exact ⟨z,rfl,(degree_away ht sdiff_subset z xv).trans leaf⟩

/-- The three children together have at least two copies of each
original leaf. -/
theorem two_mul_leafCount_le_children :
    2*leafCount G ≤ ∑ i : Fin 3, leafCount (G.induce (childVertices ht w pos nt g i)) := by
  let A := (univ : Finset V).filter fun x => G.degree x = 1
  let B (i : Fin 3) := (univ : Finset (childVertices ht w pos nt g i)).filter fun x =>
    (G.induce (childVertices ht w pos nt g i)).degree x = 1
  have found (x : ↥A) := leaf_copies ht w pos nt g (mem_filter.mp x.prop).2
  let excluded (x : ↥A) := (found x).choose
  let idx (x : ↥A) (dir : Bool) : Fin 3 := excluded x + (if dir then 1 else 2)
  have idx_inj (x : ↥A) : Function.Injective (idx x) := by
    intro a b eq
    cases a <;> cases b
    · rfl
    · exfalso
      have ne : excluded x + (2 : Fin 3) ≠ excluded x + 1 := by
        generalize excluded x = q
        fin_cases q <;> decide
      exact ne eq
    · exfalso
      have ne : excluded x + (1 : Fin 3) ≠ excluded x + 2 := by
        generalize excluded x = q
        fin_cases q <;> decide
      exact ne eq
    · rfl
  have idx_ne (x : ↥A) (dir : Bool) : excluded x ≠ idx x dir := by
    dsimp only [idx]
    generalize excluded x = q
    cases dir <;> fin_cases q <;> decide
  have good (x : ↥A) (d : Bool) := (found x).choose_spec (idx x d) (idx_ne x d)
  let f (p : ↥A × Bool) : Σ i : Fin 3, ↥(B i) :=
    ⟨idx p.1 p.2,⟨(good p.1 p.2).choose,mem_filter.mpr
      ⟨mem_univ _,(good p.1 p.2).choose_spec.2⟩⟩⟩
  have vert (p : ↥A × Bool) : (f p).2.val.val = p.1.val := (good p.1 p.2).choose_spec.1
  have inject : Function.Injective f := by
    rintro ⟨x,d⟩ ⟨y,e⟩ eq
    have vx := congrArg (fun q : Σ i : Fin 3, ↥(B i) => q.2.val.val) eq
    have xy : x = y := Subtype.ext ((vert (x,d)).symm.trans (vx.trans (vert (y,e))))
    subst y
    have de : d = e := idx_inj x (congrArg Sigma.fst eq)
    rw [de]
  have count := Fintype.card_le_of_injective f inject
  rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_sigma,Fintype.card_coe] at count
  simp only [Fintype.card_coe] at count
  change 2*A.card ≤ ∑ i, (B i).card
  simpa only [Nat.mul_comm 2 A.card] using count

/-- Four or more original leaves force at least one child that is not a
path. -/
theorem some_child_three_leaves (many : 4 ≤ leafCount G) :
    ∃ i : Fin 3, 3 ≤ leafCount (G.induce (childVertices ht w pos nt g i)) := by
  by_contra! each
  have cut : (∑ i : Fin 3, leafCount (G.induce (childVertices ht w pos nt g i))) ≤
      ∑ _ : Fin 3, (2:ℕ) := sum_le_sum fun i _ => by have := each i; omega
  have h := (two_mul_leafCount_le_children ht w pos nt g).trans cut
  norm_num at h
  omega

end GraphBurning.OptimalSplit.Tree

#print axioms GraphBurning.OptimalSplit.Tree.some_child_three_leaves
