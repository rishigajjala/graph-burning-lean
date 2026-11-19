import BurningNegativeStarExtraction

namespace GraphBurning.ReplacementPaths

open SimpleGraph Finset

universe u
variable {W : Type u} [Fintype W] {T : SimpleGraph W}

omit [Fintype W] in
theorem simple_length {x y : W} (tree : T.IsTree) (p : T.Walk x y) (hp : p.IsPath) :
    p.length = T.dist x y := by
  obtain ⟨q,hq,len⟩ := tree.connected.exists_path_of_dist x y
  exact ((tree.existsUnique_path x y).unique hp hq) ▸ len

/-- Adding a new leaf at x increases the length to every old vertex by
one and preserves distances between all the old vertices. -/
theorem extend_leaf (tree : T.IsTree) (x : W) :
    ∃ H : SimpleGraph (Option W), H.IsTree ∧ H.edgeSet.ncard=T.edgeSet.ncard+1 ∧
      (∀ y z,T.Adj y z → H.Adj (some y) (some z)) ∧
      (∀ y z,H.dist (some y) (some z)=T.dist y z) ∧
      ∀ y,H.dist none (some y)=T.dist x y+1 := by
  classical
  let inc : W ↪ Option W := ⟨some,Option.some_injective W⟩
  let E : SimpleGraph (Option W) := edge none (some x)
  let H := T.map inc ⊔ E
  let f : T →g H := ⟨some,fun {a b} ab => Or.inl ((map_adj_apply (f := inc)).mpr ab)⟩
  have single : H.Adj none (some x) := Or.inr ((edge_adj ..).mpr (by simp))
  have conn : H.Connected := by
    apply (connected_iff_exists_forall_reachable H).mpr
    refine ⟨some x,fun y => ?_⟩
    cases y with
    | none => exact single.reachable.symm
    | some z => exact (tree.connected x z).map f
  have ub : H.edgeSet.ncard ≤ T.edgeSet.ncard+1 := by
    rw [show H.edgeSet=(T.map inc).edgeSet ∪ E.edgeSet from edgeSet_sup ..]
    apply (Set.ncard_union_le _ _).trans
    rw [edgeSet_map,Set.ncard_map]
    apply Nat.add_le_add_left
    change (edge none (some x)).edgeSet.ncard≤1
    rw [edgeSet_edge]
    exact (Set.ncard_le_ncard Set.sdiff_subset).trans_eq (Set.ncard_singleton _)
  have old : T.edgeSet.ncard+1=Fintype.card W := by
    rw [←Nat.card_eq_fintype_card]
    exact (isTree_iff_connected_and_card.mp tree).2
  have oc : Nat.card (Option W)=Fintype.card W+1 := by rw [Nat.card_eq_fintype_card]; simp
  have lower := conn.card_vert_le_card_edgeSet_add_one
  change Nat.card (Option W)≤H.edgeSet.ncard+1 at lower
  have eqn : H.edgeSet.ncard=T.edgeSet.ncard+1 := by omega
  have ht : H.IsTree := isTree_iff_connected_and_card.mpr ⟨conn,by change H.edgeSet.ncard+1=_; omega⟩
  refine ⟨H,ht,eqn,fun _ _ h => f.map_adj h,?_,?_⟩
  · intro y z
    obtain ⟨p,hp,len⟩ := tree.connected.exists_path_of_dist y z
    exact (simple_length ht (p.map f) (hp.map (Option.some_injective W))).symm.trans
      ((p.length_map f).trans len)
  · intro y
    obtain ⟨p,hp,len⟩ := tree.connected.exists_path_of_dist x y
    let q : H.Walk none (some y) := .cons single (p.map f)
    have path : q.IsPath := by
      have pm := hp.map (f := f) (Option.some_injective W)
      rw [Walk.isPath_def, Walk.support_cons,List.nodup_cons]
      exact ⟨by simp [Walk.support_map,f],pm.support_nodup⟩
    rw [←simple_length ht q path]
    simp [q,len]

/-- A copy of a central tree with one path of prescribed length at each
specified vertex. The ends of the new paths are the marked tips. -/
structure Family {I : Type*} [Fintype I] (T : SimpleGraph W) (root : I→W) (L : I→ℕ) where
  Vertex : Type u
  finite : Fintype Vertex
  graph : SimpleGraph Vertex
  tree : graph.IsTree
  core : T →g graph
  tip : I → Vertex
  edges : graph.edgeSet.ncard=T.edgeSet.ncard+∑ i,L i
  coreDist : ∀ x y,graph.dist (core x) (core y)=T.dist x y
  rootDist : ∀ i x,graph.dist (tip i) (core x)=L i+T.dist (root i) x
  tipDist : ∀ i j,i≠j → graph.dist (tip i) (tip j)=L i+T.dist (root i) (root j)+L j

/-- Pendant paths can be attached at repeated roots, and lengths may be
zero. The construction extends one path at a time with a fresh leaf. -/
theorem exists_family {I : Type*} [Fintype I] (tree : T.IsTree) (root : I→W) (L : I→ℕ) :
    Nonempty (Family T root L) := by
  classical
  suffices all : ∀ n,∀ l : I→ℕ,(∑ j,l j)=n → Nonempty (Family T root l) by exact all _ L rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro l size
    by_cases pos : ∃ i,0<l i
    · obtain ⟨i,hi⟩ := pos
      let k := fun j => if j=i then l j-1 else l j
      have one (j : I) : l j=k j+(if j=i then 1 else 0) := by
        by_cases e : j=i
        · subst j; simp [k]; omega
        · simp [k,e]
      have diff : (∑ j,l j)=(∑ j,k j)+1 := calc
        _ = ∑ j,(k j+(if j=i then 1 else 0)) := sum_congr rfl (fun j _ => one j)
        _ = _ := by simp [sum_add_distrib]
      obtain ⟨R⟩ := ih (∑ j,k j) (by omega) k rfl
      letI := R.finite
      obtain ⟨H,ht,he,adj,old,add⟩ := extend_leaf R.tree (R.tip i)
      let f : R.graph →g H := ⟨some,fun {a b} => adj a b⟩
      let tip (j : I) : Option R.Vertex := if j=i then none else some (R.tip j)
      refine ⟨⟨Option R.Vertex,inferInstance,H,ht,f.comp R.core,tip,?_,?_,?_,?_⟩⟩
      · rw [he,R.edges,diff]; omega
      · intro x y; exact (old _ _).trans (R.coreDist x y)
      · intro j x
        by_cases e : j=i
        · subst j
          change H.dist (if i=i then none else some (R.tip i)) (some (R.core x))=_
          rw [if_pos rfl,add,R.rootDist]
          have eqn := one i; simp at eqn; omega
        · change H.dist (if j=i then none else some (R.tip j)) (some (R.core x))=_
          rw [if_neg e,old,R.rootDist]; simp [k,e]
      · intro a b ne
        by_cases aeq : a=i
        · subst a
          have neq := Ne.symm ne
          simp only [tip,if_pos rfl,if_neg neq,add,R.tipDist _ _ ne]
          have vi := one i; simp at vi
          have vb : k b=l b := by simp [k,neq]
          omega
        · by_cases beq : b=i
          · subst b
            rw [H.dist_comm]
            simp only [tip,if_pos rfl,if_neg aeq,add,R.tipDist _ _ (Ne.symm aeq)]
            rw [T.dist_comm (u := root i)]
            have vi := one i; simp at vi
            have va : k a=l a := by simp [k,aeq]
            omega
          · simp only [tip,if_neg aeq,if_neg beq,old,R.tipDist _ _ ne]
            simp [k,aeq,beq]
    · push Not at pos
      have z (j : I) : l j=0 := by have := pos j; omega
      exact ⟨⟨W,inferInstance,T,tree,Hom.id,root,by simp [z],fun _ _ => rfl,
        fun i x => by simp [z],fun i j _ => by simp [z]⟩⟩

end GraphBurning.ReplacementPaths
