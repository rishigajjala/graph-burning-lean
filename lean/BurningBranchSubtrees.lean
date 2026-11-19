import BurningWeightedBranches
import BurningAssembly

namespace GraphBurning.OptimalSplit.Tree
open SimpleGraph Finset GraphBurningProbe
open scoped Classical

variable {V : Type*} {G : SimpleGraph V}

/-- The vertex set of the union of the branches from v towards the selected neighbors. -/
def cone (G : SimpleGraph V) (v : V) (U : Finset V) : Set V :=
  {z | z=v ∨ ∃ u ∈ U, G.dist u z < G.dist v z}

theorem anchor_mem (v : V) (U : Finset V) : v ∈ cone G v U := Or.inl rfl

theorem neighbor_mem {v u : V} {U : Finset V} (vu : G.Adj v u) (hu : u ∈ U) : u ∈ cone G v U :=
  Or.inr ⟨u,hu,by simp [dist_eq_one_iff_adj.mpr vu]⟩

theorem neighbor_closed [Fintype V] (ht : G.IsTree) {v x y : V} {U : Finset V}
    (sub : U ⊆ G.neighborFinset v) (hx : x ∈ cone G v U) (hne : x ≠ v) (adj : G.Adj x y) :
    y ∈ cone G v U := by
  by_cases eq : y=v
  · exact Or.inl eq
  obtain ⟨u,hu,lower⟩ := hx.resolve_left hne
  have vu := (G.mem_neighborFinset _ _).mp (sub hu)
  apply Or.inr
  refine ⟨u,hu,?_⟩
  by_contra! hh
  have levels := adjacent_levels ht vu y
  rw [G.dist_comm (u := y) (v := v),G.dist_comm (u := y) (v := u)] at levels
  have opp : G.dist v y < G.dist u y := by omega
  have both := (edge_both ht vu (f := s(x,y)) adj).mp
    ⟨⟨x,Sym2.mem_mk_left _ _,lower⟩,⟨y,Sym2.mem_mk_right _ _,opp⟩⟩
  rcases Sym2.eq_iff.mp both with h|h
  · exact hne h.1
  · exact eq h.2

theorem cone_tree [Fintype V] (ht : G.IsTree) {v : V} {U : Finset V}
    (sub : U ⊆ G.neighborFinset v) : (G.induce (cone G v U)).IsTree := by
  let S := cone G v U
  let a : S := ⟨v,anchor_mem _ _⟩
  refine ⟨(connected_iff_exists_forall_reachable _).mpr ⟨a,?_⟩,ht.isAcyclic.induce _⟩
  suffices all : ∀ (n : ℕ) (x : S), G.dist x.val v=n → (G.induce S).Reachable a x by
    exact fun x => all _ x rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x hx
    by_cases eq : x.val=v
    · exact (show x=a from Subtype.ext eq) ▸ .rfl
    obtain ⟨u,⟨xu,lt⟩,_⟩ := first_neighbor ht x.val v eq
    let y : S := ⟨u,neighbor_closed ht sub x.prop eq xu⟩
    have h := ih (G.dist u v) (lt.trans_eq hx) y rfl
    exact h.trans (show (G.induce S).Adj y x from xu.symm).reachable

theorem cone_union (v : V) (U W : Finset V) : cone G v (U ∪ W) = cone G v U ∪ cone G v W := by
  ext z
  simp only [cone,Set.mem_setOf_eq,Set.mem_union,mem_union]
  grind

theorem cone_inter [Fintype V] (ht : G.IsTree) {v : V} {U W : Finset V}
    (subU : U ⊆ G.neighborFinset v) (subW : W ⊆ G.neighborFinset v) (dj : Disjoint U W) :
    cone G v U ∩ cone G v W = {v} := by
  ext z
  constructor
  · rintro ⟨hz,hw⟩
    by_contra ne
    have neq : z ≠ v := ne
    obtain ⟨u,hu,du⟩ := hz.resolve_left neq
    obtain ⟨w,hw,dw⟩ := hw.resolve_left neq
    obtain ⟨t,_,unique⟩ := first_neighbor ht v z neq.symm
    have eq := (unique u ⟨(G.mem_neighborFinset _ _).mp (subU hu),du⟩).trans
      (unique w ⟨(G.mem_neighborFinset _ _).mp (subW hw),dw⟩).symm
    exact disjoint_left.mp dj hu (eq ▸ hw)
  · rintro rfl
    exact ⟨anchor_mem _ _,anchor_mem _ _⟩

theorem full_cone [Fintype V] (ht : G.IsTree) (v : V) : cone G v (G.neighborFinset v) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro z
  by_cases eq : z=v
  · exact Or.inl eq
  obtain ⟨u,⟨vu,lower⟩,_⟩ := first_neighbor ht v z (Ne.symm eq)
  exact Or.inr ⟨u,(G.mem_neighborFinset _ _).mpr vu,lower⟩

/-- Each outgoing branch contains an ambient leaf. -/
theorem exists_branch_leaf [Fintype V] (ht : G.IsTree) {v u : V} (vu : G.Adj v u) :
    ∃ z, G.dist u z < G.dist v z ∧ G.degree z=1 := by
  let S := univ.filter fun z => G.dist u z < G.dist v z
  have hu : u∈S := mem_filter.mpr ⟨mem_univ _,by simp [dist_eq_one_iff_adj.mpr vu]⟩
  obtain ⟨z,hz,maximal⟩ := S.exists_max_image (G.dist v) ⟨u,hu⟩
  have lower := (mem_filter.mp hz).2
  have hzv : z ≠ v := fun eq => by simp [eq] at lower
  obtain ⟨back,⟨zb,closer⟩,unique⟩ := first_neighbor ht z v hzv
  have only {y : V} (zy : G.Adj z y) : y=back := by
    apply unique y
    refine ⟨zy,?_⟩
    rw [G.dist_comm (u := y) (v := v),G.dist_comm (u := z) (v := v)]
    rcases adjacent_levels ht zy v with far|near
    · have tri := ht.connected.dist_triangle (u := u) (v := z) (w := y)
      rw [dist_eq_one_iff_adj.mpr zy] at tri
      have hy : y∈S := mem_filter.mpr ⟨mem_univ _,by omega⟩
      have := maximal y hy
      omega
    · omega
  have he : G.neighborFinset z = {back} := by
    ext y
    simp only [mem_neighborFinset,mem_singleton]
    exact ⟨only,fun eq => eq ▸ zb⟩
  exact ⟨z,lower,by change (G.neighborFinset z).card=1; rw [he,card_singleton]⟩

theorem degree_away [Fintype V] (ht : G.IsTree) {v : V} {U : Finset V}
    (sub : U ⊆ G.neighborFinset v) (x : cone G v U) (ne : x.val ≠ v) :
    (G.induce (cone G v U)).degree x = G.degree x.val := by
  let e : (G.induce (cone G v U)).neighborSet x ≃ G.neighborSet x.val :=
    { toFun := fun y => ⟨y.val.val,y.prop⟩
      invFun := fun y => ⟨⟨y.val,neighbor_closed ht sub x.prop ne y.prop⟩,y.prop⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa only [card_neighborSet_eq_degree] using Fintype.card_congr e

theorem branch_leaf_outside [Fintype V] (ht : G.IsTree) {v u : V} {U : Finset V}
    (sub : U ⊆ G.neighborFinset v) (vu : G.Adj v u) (missing : u ∉ U) :
    ∃ z, G.degree z=1 ∧ z ∉ cone G v U := by
  obtain ⟨z,closer,leaf⟩ := exists_branch_leaf ht vu
  have ne : v ≠ z := fun same => by simp [← same] at closer
  refine ⟨z,leaf,?_⟩
  rintro (eq|⟨t,ht',down⟩)
  · exact ne eq.symm
  · obtain ⟨_,_,unique⟩ := first_neighbor ht v z ne
    have eq := (unique u ⟨vu,closer⟩).trans (unique t ⟨(G.mem_neighborFinset _ _).mp (sub ht'),down⟩).symm
    exact missing (eq ▸ ht')

/-- Keeping at least two branches and omitting another strictly decreases the number of
leaves in the induced subtree. -/
theorem fewer_leaves [Fintype V] (ht : G.IsTree) {v : V} {U : Finset V}
    (sub : U ⊆ G.neighborFinset v) (two : 1 < U.card) {u : V} (vu : G.Adj v u) (omitted : u ∉ U) :
    leafCount (G.induce (cone G v U)) < leafCount G := by
  let S := cone G v U
  let H := G.induce S
  let anchor : S := ⟨v,anchor_mem _ _⟩
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp two
  have va := (G.mem_neighborFinset _ _).mp (sub ha)
  have vb := (G.mem_neighborFinset _ _).mp (sub hb)
  let a' : S := ⟨a,neighbor_mem va ha⟩
  let b' : S := ⟨b,neighbor_mem vb hb⟩
  have big : 1 < H.degree anchor := by
    apply one_lt_card.mpr
    exact ⟨a',(H.mem_neighborFinset _ _).mpr va,b',(H.mem_neighborFinset _ _).mpr vb,
      fun eq => ab (congrArg Subtype.val eq)⟩
  let K := univ.filter fun x : S => H.degree x=1
  let J := univ.filter fun x : V => G.degree x=1
  have global (x : ↥K) : G.degree x.val.val=1 := by
    have h := (mem_filter.mp x.prop).2
    have ne : x.val.val ≠ v := by
      intro eq
      have he : x.val=anchor := Subtype.ext eq
      rw [he] at h
      omega
    exact (degree_away ht sub x.val ne).symm.trans h
  let f (x : ↥K) : ↥J := ⟨x.val.val,mem_filter.mpr ⟨mem_univ _,global x⟩⟩
  obtain ⟨z,ambient,out⟩ := branch_leaf_outside ht sub vu omitted
  let miss : ↥J := ⟨z,mem_filter.mpr ⟨mem_univ _,ambient⟩⟩
  have fewer := Fintype.card_lt_of_injective_of_notMem f
    (fun x y eq => Subtype.ext (Subtype.ext (congrArg (fun x : ↥J => x.val) eq))) (b := miss)
    (by rintro ⟨x,eq⟩; exact out ((show x.val.val=z from congrArg Subtype.val eq) ▸ x.val.prop))
  rw [Fintype.card_coe,Fintype.card_coe] at fewer
  unfold leafCount
  dsimp only [K,J,H,S] at fewer
  convert fewer using 1
  congr! 8

end GraphBurning.OptimalSplit.Tree
