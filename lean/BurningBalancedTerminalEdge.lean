import BurningOptimalChildren

open SimpleGraph Finset GraphBurningProbe
open GraphBurning.OptimalSplit
open scoped Classical

namespace GraphBurning.OptimalSplit.Tree
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

private theorem leaf_in_missing_direction (ht : G.IsTree) {v u : V} {U : Finset V}
    (sub : U ⊆ G.neighborFinset v) (vu : G.Adj v u) (miss : u ∉ U) :
    ∃ z,G.degree z=1 ∧ z∉cone G v U ∧ G.dist u z < G.dist v z := by
  obtain ⟨z,lower,one⟩ := exists_branch_leaf ht vu
  have ne : v ≠ z := fun same => by simp [←same] at lower
  refine ⟨z,one,?_,lower⟩
  rintro (eq|⟨a,ha,closer⟩)
  · exact ne eq.symm
  · obtain ⟨_,_,only⟩ := first_neighbor ht v z ne
    exact miss (((only u ⟨vu,lower⟩).trans (only a ⟨(G.mem_neighborFinset _ _).mp (sub ha),closer⟩).symm) ▸ ha)

/-- Omitting two or more directions strictly decreases the leaf count,
even when the retained anchor is a new leaf. -/
theorem fewer_leaves_of_two_omitted (ht : G.IsTree) {v : V} {U : Finset V}
    (sub : U ⊆ G.neighborFinset v) (two : 1 < (G.neighborFinset v \ U).card) :
    leafCount (G.induce (cone G v U)) < leafCount G := by
  classical
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp two
  have va := (G.mem_neighborFinset _ _).mp (mem_sdiff.mp ha).1
  have vb := (G.mem_neighborFinset _ _).mp (mem_sdiff.mp hb).1
  obtain ⟨z,one,outside,lower⟩ := leaf_in_missing_direction ht sub va (mem_sdiff.mp ha).2
  obtain ⟨t,one',outside',lower'⟩ := leaf_in_missing_direction ht sub vb (mem_sdiff.mp hb).2
  have dif : z ≠ t := by
    rintro rfl
    obtain ⟨_,_,only⟩ := first_neighbor ht v z (fun same => by simp [←same] at lower)
    exact ne ((only _ ⟨va,lower⟩).trans (only _ ⟨vb,lower'⟩).symm)
  let S := cone G v U
  let H := G.induce S
  let K := univ.filter fun x : S => H.degree x=1
  let J := univ.filter fun x : V => G.degree x=1
  let f (x : ↥K) : ↥J := if e : x.val.val=v then ⟨z,mem_filter.mpr ⟨mem_univ _,one⟩⟩ else
    ⟨x.val.val,mem_filter.mpr ⟨mem_univ _,(degree_away ht sub x.val e).symm.trans (mem_filter.mp x.prop).2⟩⟩
  have inj : Function.Injective f := by
    intro x y eq
    have h := congrArg Subtype.val eq
    by_cases xv : x.val.val=v <;> by_cases yv : y.val.val=v
    · exact Subtype.ext (Subtype.ext (xv.trans yv.symm))
    · simp [f,xv,yv] at h
      exact (outside (h ▸ y.val.prop)).elim
    · simp [f,xv,yv] at h
      exact (outside (h ▸ x.val.prop)).elim
    · simp [f,xv,yv] at h
      exact Subtype.ext (Subtype.ext h)
  let absent : ↥J := ⟨t,mem_filter.mpr ⟨mem_univ _,one'⟩⟩
  have notin : absent ∉ Set.range f := by
    rintro ⟨x,eq⟩
    have h := congrArg Subtype.val eq
    by_cases xv : x.val.val=v
    · exact dif (by simpa [f,xv,absent] using h)
    · exact outside' ((show x.val.val=t by simpa [f,xv,absent] using h) ▸ x.val.prop)
  have lt := Fintype.card_lt_of_injective_of_notMem f inj notin
  rw [Fintype.card_coe,Fintype.card_coe] at lt
  unfold leafCount
  dsimp only [K,J,H,S] at lt
  convert lt using 1
  congr! 8

/-- In a tree with no degree-two vertices, every vertex cut having two
nonempty sides strictly decreases the leaf count on each side. -/
theorem reduced_vertex_fewer (ht : G.IsTree) (reduced : ∀ x,G.degree x ≠ 2)
    {v : V} {U : Finset V} (sub : U ⊆ G.neighborFinset v)
    (kept : U.Nonempty) (omitted : (G.neighborFinset v \ U).Nonempty) :
    leafCount (G.induce (cone G v U)) < leafCount G := by
  obtain ⟨u,hu⟩ := omitted
  obtain ⟨mem,miss⟩ := mem_sdiff.mp hu
  by_cases k : 1<U.card
  · exact fewer_leaves ht sub k ((G.mem_neighborFinset _ _).mp mem) miss
  · apply fewer_leaves_of_two_omitted ht sub
    have a := card_pos.mpr kept
    have b := card_pos.mpr (show (G.neighborFinset v \ U).Nonempty from ⟨u,hu⟩)
    have deg : (G.neighborFinset v).card ≠ 2 := reduced v
    rw [card_sdiff_of_subset sub] at b ⊢
    omega

/-- At an interior edge cut in a reduced tree the only endpoint for which
the retained child can have all the leaves is an original leaf. -/
theorem reduced_edge_leaf (ht : G.IsTree) (reduced : ∀ x,G.degree x ≠ 2)
    {a b : V} (adj : G.Adj a b) (same : leafCount G ≤ leafCount (G.induce (EdgeSplit.side G a b))) :
    G.degree a=1 := by
  have sub := EdgeSplit.sub adj
  have om : (G.neighborFinset a \ {b}).card ≤ 1 := by
    by_contra! two
    exact (not_lt_of_ge same) (fewer_leaves_of_two_omitted ht sub two)
  have d : (G.neighborFinset a).card ≠ 2 := reduced a
  have non : 0 < (G.neighborFinset a).card := card_pos.mpr ⟨b,(G.mem_neighborFinset _ _).mpr adj⟩
  rw [card_sdiff_of_subset sub,card_singleton] at om
  change (G.neighborFinset a).card=1
  omega

/-- At a leaf, the one outgoing direction contains the entire edge budget. -/
theorem leaf_branch_weight (ht : G.IsTree) (w : Sym2 V → ℝ) {a b : V}
    (adj : G.Adj a b) (leaf : G.degree a=1) : branchWeight G w a b = ∑ e∈G.edgeFinset,w e := by
  have singleton : G.neighborFinset a={b} := by
    obtain ⟨u,eq⟩ := card_eq_one.mp leaf
    have bmem := (G.mem_neighborFinset _ _).mpr adj
    rw [eq,mem_singleton] at bmem
    rwa [bmem]
  have all := sum_branch_weight ht w a
  simpa only [singleton,sum_singleton] using all

/-- The full pendant edge is strictly longer than half the tree whenever
the cut lies in its interior and the other side keeps every leaf. -/
theorem balanced_pendant (ht : G.IsTree) (reduced : ∀ x,G.degree x ≠ 2) (w : Sym2 V → ℝ)
    {a b : V} (adj : G.Adj a b) {k : ℝ} (hk : 0<k)
    (balance : branchWeight G w a b-w s(a,b)+k=(∑ e∈G.edgeFinset,w e)/2)
    (same : leafCount G ≤ leafCount (G.induce (EdgeSplit.side G a b))) :
    G.degree a=1 ∧ (∑ e∈G.edgeFinset,w e)/2 < w s(a,b) := by
  have leaf := reduced_edge_leaf ht reduced adj same
  rw [leaf_branch_weight ht w adj leaf] at balance
  exact ⟨leaf,by linarith⟩

#print axioms fewer_leaves_of_two_omitted
#print axioms reduced_vertex_fewer
#print axioms balanced_pendant
end GraphBurning.OptimalSplit.Tree
