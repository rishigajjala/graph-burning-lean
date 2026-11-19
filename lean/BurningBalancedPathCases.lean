import BurningBalancedBranchTriple

open Set SimpleGraph Finset GraphBurningProbe GraphBurning.MetricRealization
open scoped Classical

namespace GraphBurning.OptimalSplit.Tree

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- Distinct directions at a vertex lead to distinct leaves. -/
theorem degree_le_leaves (ht : G.IsTree) (v : V) : G.degree v ≤ leafCount G := by
  classical
  let N := G.neighborFinset v
  let F := Finset.univ.filter (fun x => G.degree x=1)
  have exists_ (u : N) := exists_branch_leaf ht ((G.mem_neighborFinset _ _).mp u.property)
  choose f less leaf using exists_
  let send (u : N) : F := ⟨f u,mem_filter.mpr ⟨mem_univ _,leaf u⟩⟩
  have inject : Function.Injective send := by
    intro u t eq
    have same : f u=f t := congrArg (fun x : F => x.val) eq
    have ne : v≠f t := by intro eq; have bad := less t; simp [←eq] at bad
    obtain ⟨z,_,unique⟩ := first_neighbor ht v (f t) ne
    apply Subtype.ext
    exact (unique u.val ⟨(G.mem_neighborFinset _ _).mp u.property,same ▸ less u⟩).trans
      (unique t.val ⟨(G.mem_neighborFinset _ _).mp t.property,less t⟩).symm
  have bound := Fintype.card_le_of_injective send inject
  have h : N.card ≤ F.card := by simpa only [Fintype.card_coe] using bound
  change G.degree v ≤ F.card
  rw [←G.card_neighborFinset_eq_degree v]
  exact h

/-- A tree with at least three leaves has a vertex of degree at least three. -/
theorem branch_of_three_leaves (ht : G.IsTree) (many : 3≤leafCount G) : ∃ v,3≤G.degree v := by
  classical
  have size := leafCount_le_card G
  letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  by_contra! no
  have local_ (v : V) : G.degree v+(if G.degree v=1 then 1 else 0)=2 := by
    have n := no v
    have p := ht.preconnected.degree_pos_of_nontrivial v
    split <;> omega
  have sum := Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _ => local_ x)
  rw [Finset.sum_add_distrib,G.sum_degrees_eq_twice_card_edges,Finset.sum_const,Finset.card_univ,
    smul_eq_mul] at sum
  have leaf : (∑ v,if G.degree v=1 then 1 else 0)=leafCount G := by simp [leafCount,sum_boole]
  rw [leaf] at sum
  have edge := ht.card_edgeFinset
  omega

/-- If both sides of a vertex cut have at most two leaves, the branch
vertex of the original tree must have been the common cut point. -/
theorem paths_force_branch_anchor (ht : G.IsTree) {v : V} (U : Finset V) (sub : U ⊆ G.neighborFinset v)
    (many : 3≤leafCount G)
    (paths : ∀ i : Bool, leafCount (G.induce (VertexSplit.vertices (G:=G) (v:=v) U i))≤2) :
    3≤G.degree v := by
  classical
  obtain ⟨x,hx⟩ := branch_of_three_leaves ht many
  by_cases eq : v=x
  · rw [eq]; exact hx
  obtain ⟨u,⟨vu,closer⟩,_⟩ := first_neighbor ht v x eq
  have adj := (G.mem_neighborFinset _ _).mpr vu
  obtain ⟨i,isin⟩ : ∃ i : Bool, u∈VertexSplit.side G v U i := by
    by_cases mem : u∈U
    · exact ⟨true,mem⟩
    · exact ⟨false,Finset.mem_sdiff.mpr ⟨adj,mem⟩⟩
  let y : VertexSplit.vertices (G:=G) (v:=v) U i := ⟨x,Or.inr ⟨u,isin,closer⟩⟩
  have deg := degree_away ht (VertexSplit.side_sub U sub i) y (Ne.symm eq)
  have le := degree_le_leaves (VertexSplit.tree ht U sub i) y
  have transfer : G.degree x ≤ leafCount (G.induce (VertexSplit.vertices (G:=G) (v:=v) U i)) := deg.ge.trans le
  exact (Nat.not_succ_le_self 2 (hx.trans (transfer.trans (paths i)))).elim

/-- Cutting through the interior of an edge keeps every existing branch
vertex intact in one child; both children cannot be paths. Only edge
weights change in these two induced subgraphs. -/
theorem interior_cut_has_branch_child (ht : G.IsTree) {a b : V} (ab : G.Adj a b)
    (many : 3≤leafCount G) :
    3 ≤ leafCount (G.induce (EdgeSplit.side G a b)) ∨
      3 ≤ leafCount (G.induce (EdgeSplit.side G b a)) := by
  classical
  obtain ⟨x,degree⟩ := branch_of_three_leaves ht many
  have direction {a b : V} (ab : G.Adj a b) (closer : G.dist b x<G.dist a x) :
      3≤leafCount (G.induce (EdgeSplit.side G a b)) := by
    let y : EdgeSplit.side G a b := ⟨x,Or.inr ⟨b,Finset.mem_singleton_self _,closer⟩⟩
    have ne : x≠a := by intro eq; simp [eq] at closer
    have h := degree_away ht (EdgeSplit.sub ab) y ne
    have c := degree_le_leaves (EdgeSplit.tree ht ab) y
    exact degree.trans (h.ge.trans c)
  have split := adjacent_levels ht ab x
  rw [G.dist_comm (u:=x) (v:=a),G.dist_comm (u:=x) (v:=b)] at split
  rcases split with h|h
  · exact Or.inr (direction ab.symm (by omega))
  · exact Or.inl (direction ab (by omega))

/-- The balanced two-path case passes directly to three overlapping
children meeting the leaf-induction hypotheses. -/
theorem balanced_path_children (ht : G.IsTree) (w : Sym2 V → ℝ)
    (pos : ∀ e ∈ G.edgeSet,0<w e) (nt : G.edgeSet.Nonempty)
    {v : V} (U : Finset V) (sub : U ⊆ G.neighborFinset v)
    (half : (model ht w pos nt).mass v U=(model ht w pos nt).length/2)
    (many : 4≤leafCount G) (base : V)
    (paths : ∀ i : Bool, leafCount (G.induce (VertexSplit.vertices (G:=G) (v:=v) U i)) ≤ 2) :
    ∃ C : Fin 3 → WeightedChild (ambientSpace ht w pos base),
      (∀ i, (model ht w pos nt).length/2 ≤ (C i).length ∧ (C i).leaves < leafCount G) ∧
      (∑ i, (C i).length) = 2*(model ht w pos nt).length ∧
      (∀ z, ∃ i : Fin 3, ∀ j, i≠j → z∈(C j).carrier) ∧ (∃ i, 3≤(C i).leaves) :=
  balanced_branch_children ht w pos nt U sub half (paths_force_branch_anchor ht U sub (by omega) paths) many base

end GraphBurning.OptimalSplit.Tree
#print axioms GraphBurning.OptimalSplit.Tree.balanced_path_children
#print axioms GraphBurning.OptimalSplit.Tree.interior_cut_has_branch_child
