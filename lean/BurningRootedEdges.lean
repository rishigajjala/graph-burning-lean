import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fintype.EquivFin

namespace GraphBurningProbe

open SimpleGraph

private theorem exists_adj_closer_to_root {V : Type*} {G : SimpleGraph V}
    (conn : G.Connected) {v root : V} (ne : v ≠ root) :
    ∃ u, G.Adj v u ∧ G.dist u root < G.dist v root := by
  obtain ⟨p,len⟩ := conn.exists_walk_length_eq_dist v root
  cases p with
  | nil => exact (ne rfl).elim
  | cons edge tail =>
    exact ⟨_,edge, by have h := SimpleGraph.dist_le tail; simp [Walk.length_cons] at len; omega⟩

/-- Every vertex other than the root receives one incident edge of the
    tree, and every edge is received once. -/
theorem rooted_tree_vertex_edge_equiv {V : Type*} [Fintype V] {G : SimpleGraph V}
    (tree : G.IsTree) (root : V) :
    ∃ f : {v : V // v ≠ root} ≃ G.edgeSet, ∀ v, v.val ∈ (f v).val := by
  classical
  letI : Fintype G.edgeSet := Fintype.ofFinite _
  have nearer (v : {v : V // v ≠ root}) :=
    exists_adj_closer_to_root tree.connected v.property
  let parent (v : {v : V // v ≠ root}) := Classical.choose (nearer v)
  have adj (v : {v : V // v ≠ root}) : G.Adj v.val (parent v) :=
    (Classical.choose_spec (nearer v)).1
  have dec (v : {v : V // v ≠ root}) : G.dist (parent v) root < G.dist v.val root :=
    (Classical.choose_spec (nearer v)).2
  let assign (v : {v : V // v ≠ root}) : G.edgeSet :=
    ⟨s(v.val,parent v), adj v⟩
  have inj : Function.Injective assign := by
    intro x y eq
    have e := Sym2.eq_iff.mp (congrArg Subtype.val eq)
    rcases e with direct | reversed
    · exact Subtype.ext direct.1
    · have decreasing := dec x
      have decreasing' := dec y
      have h₁ : G.dist y.val root < G.dist x.val root := by simpa [reversed.2] using decreasing
      have h₂ : G.dist x.val root < G.dist y.val root := by simpa [reversed.1] using decreasing'
      omega
  have c₁ : Fintype.card {v : V // v ≠ root} = Fintype.card V - 1 := by
    simp
  have c₂ : Fintype.card G.edgeSet = Fintype.card V - 1 := by
    have h := tree.card_edgeFinset
    simp only [SimpleGraph.edgeFinset_card] at h
    omega
  have bij := (Fintype.bijective_iff_injective_and_card assign).mpr ⟨inj,c₁.trans c₂.symm⟩
  refine ⟨Equiv.ofBijective assign bij, fun v => ?_⟩
  change v.val ∈ s(v.val,parent v)
  exact Sym2.mem_iff.mpr (Or.inl rfl)

/-- Any distinguished incident edge of the root is assigned to its other
    endpoint. This lets that edge be split between the two endpoints. -/
theorem rooted_tree_edge_recipient {V : Type*} {G : SimpleGraph V} {root other : V}
    (f : {v : V // v ≠ root} ≃ G.edgeSet) (incident : ∀ v, v.val ∈ (f v).val)
    (edge : G.Adj root other) :
    (f.symm ⟨s(root,other),edge⟩).val = other := by
  have belong := incident (f.symm ⟨s(root,other),edge⟩)
  rw [f.apply_symm_apply] at belong
  exact (Sym2.mem_iff.mp belong).resolve_left (f.symm ⟨s(root,other),edge⟩).property

#print axioms rooted_tree_vertex_edge_equiv
#print axioms rooted_tree_edge_recipient

end GraphBurningProbe
