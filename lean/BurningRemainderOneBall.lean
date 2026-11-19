import BurningRemainderLabels
import Mathlib.Tactic

namespace GraphBurning

open SimpleGraph Finset

/-- A tree with E edges has a vertex at distance at most ceil(E/2) from every vertex. -/
theorem center_half_edges {V : Type*} [Fintype V] {T : SimpleGraph V} (tree : T.IsTree) :
    ∃ c : V, ∀ x, T.dist c x ≤ (T.edgeSet.ncard+1)/2 := by
  classical
  letI := Fintype.ofFinite T.edgeSet
  apply (show (∃ c : V, ∀ x ∈ (univ : Finset V), T.dist c x ≤ (T.edgeSet.ncard+1)/2) → _
    from fun ⟨c,h⟩ => ⟨c,fun x => h x (mem_univ _)⟩)
  apply exists_center_of_pair_distance tree
  intro x _ y _
  obtain ⟨p,hp,h⟩ := tree.connected.exists_path_of_dist x y
  have bound := hp.isTrail.length_le_card_edgeFinset
  have eq : T.edgeFinset.card = T.edgeSet.ncard := by rw [← T.coe_edgeFinset,Set.ncard_coe_finset]
  omega

/-- For a small pruned tree, a single ball can use a label that has not been assigned
and is not divisible by eight. Reducing this label by one still covers the tree. -/
theorem one_ball_avoiding_labels {V : Type*} [Fintype V] {T : SimpleGraph V}
    (tree : T.IsTree) {M : ℕ} (hM : 1024 ≤ M) (small : T.edgeSet.ncard < M/2)
    (used : Finset ℕ) (few : 512*used.card < M) :
    ∃ k : ℕ, ∃ c : V, 1 ≤ k ∧ k ≤ M/2 ∧ k%8 ≠ 0 ∧ k ∉ used ∧
      2*k+1 ≤ T.edgeSet.ncard+M/8+2 ∧ ∀ x, T.dist c x + 1 ≤ k := by
  classical
  let base := (T.edgeSet.ncard+1)/2+1
  let candidate (i : Fin (M/32)) := if (base+2*i.val)%8 = 0 then base+2*i.val+1 else base+2*i.val
  have spec (i : Fin (M/32)) :
      base+2*i.val ≤ candidate i ∧ candidate i ≤ base+2*i.val+1 ∧ candidate i%8 ≠ 0 := by
    dsimp [candidate]
    split <;> omega
  have inj : Function.Injective candidate := by
    intro i j same
    have := spec i
    have := spec j
    apply Fin.ext
    omega
  have many : (univ.image candidate).card = M/32 := by simp [card_image_of_injective _ inj]
  have pick : ¬ univ.image candidate ⊆ used := by
    intro h
    have := card_le_card h
    omega
  obtain ⟨k,hk,unused⟩ := not_subset.mp pick
  obtain ⟨i,_,rfl⟩ := mem_image.mp hk
  obtain ⟨c,hc⟩ := center_half_edges tree
  have h := spec i
  have hi := i.isLt
  dsimp only [base] at h
  exact ⟨_,c,by omega,by omega,h.2.2,unused,by omega,fun x => by have := hc x; omega⟩

end GraphBurning
