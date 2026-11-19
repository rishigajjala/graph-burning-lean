import BurningLongPendantSplit

open SimpleGraph Finset GraphBurningProbe GraphBurning.MetricRealization
open scoped Classical

namespace GraphBurning.OptimalSplit.Tree
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

namespace EdgeSplit

private theorem side_count (ht : G.IsTree) {a b : V} (ab : G.Adj a b) :
    leafCount (G.induce (side G a b))=
      ((univ.filter fun z => G.degree z=1).filter fun z => G.dist b z < G.dist a z).card+1 := by
  classical
  let S := side G a b
  let J := G.induce S
  let A := univ.filter fun z => G.degree z=1
  let K := univ.filter fun z : S => J.degree z=1
  let x := endpoint G a b
  have anchor : x∈K := mem_filter.mpr ⟨mem_univ _,one ht ab⟩
  have count : (K.erase x).card=(A.filter fun z => G.dist b z < G.dist a z).card := by
    apply card_bij fun (z : S) _ => z.val
    · intro z hz
      obtain ⟨zx,inside⟩ := mem_erase.mp hz
      have za : z.val≠a := fun e => zx (Subtype.ext e)
      obtain ⟨u,member,closer⟩ := z.prop.resolve_left za
      have eq := mem_singleton.mp member
      rw [eq] at closer
      have deg := degree_away ht (sub ab) z za
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,deg.symm.trans (mem_filter.mp inside).2⟩,closer⟩
    · exact fun _ _ _ _ eq => Subtype.ext eq
    · intro u hu
      obtain ⟨memA,closer⟩ := mem_filter.mp hu
      have ua : u≠a := fun e => by simp [e] at closer
      let z : S := ⟨u,Or.inr ⟨b,mem_singleton_self _,closer⟩⟩
      refine ⟨z,mem_erase.mpr ⟨fun e => ua (congrArg Subtype.val e),mem_filter.mpr ⟨mem_univ _,?_⟩⟩,rfl⟩
      exact (degree_away ht (sub ab) z ua).trans (mem_filter.mp memA).2
  have sz : K.card = leafCount J := by unfold leafCount; rfl
  exact sz ▸ (card_erase_add_one anchor).symm.trans (congrArg (·+1) count)

/-- Each original leaf belongs to precisely one open edge side. The new
cut point supplies one extra leaf in both children. -/
theorem leaf_sum (ht : G.IsTree) {a b : V} (ab : G.Adj a b) :
    leafCount (G.induce (side G a b))+leafCount (G.induce (side G b a))=leafCount G+2 := by
  classical
  let A := univ.filter fun z => G.degree z=1
  have complement : (A.filter fun z => G.dist a z < G.dist b z)=
      A.filter fun z => ¬G.dist b z < G.dist a z := by
    ext z
    have levels := adjacent_levels ht ab z
    rw [G.dist_comm (u:=z) (v:=a),G.dist_comm (u:=z) (v:=b)] at levels
    simp only [mem_filter]
    apply and_congr_right
    intro _
    rcases levels with h | h <;> omega
  have split := A.card_filter_add_card_filter_not (fun z => G.dist b z<G.dist a z)
  rw [← complement] at split
  have size : A.card=leafCount G := by unfold leafCount; rfl
  rw [side_count ht ab,side_count ht ab.symm]
  change (A.filter _).card+1+((A.filter _).card+1)=leafCount G+2
  omega

private theorem balanced_pair_counts (ht : G.IsTree) {a b : V} (ab : G.Adj a b)
    (w : Sym2 V → ℝ) (pos : ∀ e∈G.edgeSet,0<w e) {k : ℝ} (hk : 0<k) (kw : k<w s(a,b))
    (balance : branchWeight G w a b-w s(a,b)+k=(∑ e∈G.edgeFinset,w e)/2) (base : V) :
    ∃ C P : WeightedChild (ambientSpace ht w pos base),
      C.length=(∑ e∈G.edgeFinset,w e)/2 ∧ P.length=(∑ e∈G.edgeFinset,w e)/2 ∧
      C.leaves=leafCount (G.induce (side G a b)) ∧ P.leaves=leafCount (G.induce (side G b a)) ∧
      ∀ z,z∈C.carrier ∨ z∈P.carrier := by
  obtain ⟨f,g,fi,gi,cover⟩ := pair_embeddings ht ab w pos k hk kw base
  let D {x y : V} (xy : G.Adj x y) (s : ℝ) (hs : 0<s)
      (φ : Space (child ht xy w pos s hs) → ambientSpace ht w pos base) (ic : Isometry φ) :
      WeightedChild (ambientSpace ht w pos base) :=
    { V := side G x y
      G := G.induce _
      tree := tree ht xy
      root := endpoint G x y
      weight := weight xy w s
      positive := weight_pos xy pos hs
      toParent := φ
      iso := ic }
  obtain ⟨l1,l2⟩ := balanced_lengths ht ab w k balance
  exact ⟨D ab k hk f fi,D ab.symm _ (sub_pos.mpr kw) g gi,l1,l2,rfl,rfl,cover⟩

/-- The full geometric alternative for balanced interior cuts, including
the cases where one side has just as many leaves as the original tree. -/
theorem classification_split (ht : G.IsTree) (reduced : ∀ x,G.degree x ≠ 2)
    {a b : V} (ab : G.Adj a b) (w : Sym2 V → ℝ) (pos : ∀ e∈G.edgeSet,0<w e)
    {k : ℝ} (hk : 0<k) (kw : k<w s(a,b))
    (balance : branchWeight G w a b-w s(a,b)+k=(∑ e∈G.edgeFinset,w e)/2)
    (many : 4≤leafCount G) (base : V) {r : ℝ} (hr : 0<r) (big : 4*r≤∑ e∈G.edgeFinset,w e) :
    ∃ C P : WeightedChild (ambientSpace ht w pos base),
      C.length+P.length=(∑ e∈G.edgeFinset,w e) ∧ 2*r≤C.length ∧ 2*r≤P.length ∧
      (∀ z,z∈C.carrier ∨ z∈P.carrier) ∧
      ((3≤C.leaves ∧ C.leaves<leafCount G) ∨
        (C.length=2*r ∧ ∃ (c : Space (weightedSegments C.tree C.root C.weight (fun e he => (C.positive e he).le)))
          (ρ : ℝ),0≤ρ ∧ ρ<r ∧ ∀ x,dist c x ≤ ρ)) := by
  by_cases la : leafCount G ≤ leafCount (G.induce (side G a b))
  · obtain ⟨leaf,long⟩ := balanced_pendant ht reduced w ab hk balance la
    exact long_pendant_split ht reduced w pos ab leaf many base hr big long.le
  by_cases lb : leafCount G ≤ leafCount (G.induce (side G b a))
  · have back : branchWeight G w b a-w s(b,a)+(w s(a,b)-k)=(∑ e∈G.edgeFinset,w e)/2 := by
      rw [Sym2.eq_swap (a:=b) (b:=a)]
      linarith [opposite_weight ht w ab]
    obtain ⟨leaf,long⟩ := balanced_pendant ht reduced w ab.symm (sub_pos.mpr kw) back lb
    exact long_pendant_split ht reduced w pos ab.symm leaf many base hr big long.le
  obtain ⟨C,P,hc,hp,lc,lp,cover⟩ := balanced_pair_counts ht ab w pos hk kw balance base
  have all := leaf_sum ht ab
  by_cases nonpath : 3≤C.leaves
  · exact ⟨C,P,by linarith,by linarith,by linarith,cover,Or.inl ⟨nonpath,by omega⟩⟩
  · exact ⟨P,C,by linarith,by linarith,by linarith,fun z => (cover z).symm,Or.inl ⟨by omega,by omega⟩⟩

#print axioms leaf_sum
#print axioms classification_split
end EdgeSplit
end GraphBurning.OptimalSplit.Tree
