import BurningBalancedTerminalEdge
import BurningStrictWeightedRadius

open SimpleGraph Finset GraphBurningProbe GraphBurning.MetricRealization
open scoped Classical

namespace GraphBurning.OptimalSplit.Tree
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

private theorem towards_neighbor (ht : G.IsTree) {a b : V} (ab : G.Adj a b)
    (leaf : G.degree a=1) {z : V} (away : z≠a) : G.dist b z < G.dist a z := by
  obtain ⟨u,⟨au,closer⟩,_⟩ := first_neighbor ht a z away.symm
  obtain ⟨v,_,only⟩ := degree_eq_one_iff_existsUnique_adj.mp leaf
  exact (show u=b from (only _ au).trans (only _ ab).symm) ▸ closer

private theorem core_mem (ht : G.IsTree) {a b : V} (ab : G.Adj a b) (leaf : G.degree a=1)
    (z : V) : z ∈ cone G b (G.neighborFinset b \ {a}) ↔ z≠a := by
  constructor
  · rintro h rfl
    have h' := (neighbor_in_cone_iff ht sdiff_subset ab.symm).mp h
    simp at h'
  · intro away
    by_cases atB : z=b
    · exact Or.inl atB
    obtain ⟨y,⟨by',closer⟩,_⟩ := first_neighbor ht b z (Ne.symm atB)
    refine Or.inr ⟨y,mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr by',?_⟩,closer⟩
    intro member
    have eq := mem_singleton.mp member
    rw [eq] at closer
    exact (not_lt_of_ge (towards_neighbor ht ab leaf away).le) closer

/-- Removing a full terminal edge at a branch vertex removes exactly its one leaf. -/
theorem core_leaf_count (ht : G.IsTree) {a b : V} (ab : G.Adj a b)
    (leaf : G.degree a=1) (branch : 3 ≤ G.degree b) :
    leafCount (G.induce (cone G b (G.neighborFinset b \ {a})))+1=leafCount G := by
  classical
  let U := G.neighborFinset b \ {a}
  let S := cone G b U
  let H := G.induce S
  let A := univ.filter fun x : V => G.degree x=1
  let C := univ.filter fun x : S => H.degree x=1
  have leafA : a∈A := mem_filter.mpr ⟨mem_univ _,leaf⟩
  have cardA : A.card=leafCount G := by unfold leafCount; rfl
  have cardC : C.card=leafCount H := by unfold leafCount; rfl
  have same (x : S) : H.degree x=1 ↔ G.degree x.val=1 := by
    by_cases xb : x.val=b
    · have eq : x=(⟨b,anchor_mem _ _⟩ : S) := Subtype.ext xb
      have num : U.card=G.degree b-1 := by
        change (G.neighborFinset b \ {a}).card=_
        rw [card_sdiff_of_subset (EdgeSplit.sub ab.symm),card_singleton]
        rfl
      have cut := anchor_degree ht (U := U) sdiff_subset
      change H.degree ⟨b,anchor_mem _ _⟩=U.card at cut
      rw [eq,cut,num]
      change _ ↔ G.degree b=1
      omega
    · rw [show H.degree x=G.degree x.val from degree_away ht (U:=U) sdiff_subset x xb]
  have bij : C.card=(A.erase a).card := by
    apply card_bij fun (x : S) _ => x.val
    · intro x hx
      exact mem_erase.mpr ⟨(core_mem ht ab leaf _).mp x.property,
        mem_filter.mpr ⟨mem_univ _,(same x).mp (mem_filter.mp hx).2⟩⟩
    · exact fun _ _ _ _ eq => Subtype.ext eq
    · intro z hz
      obtain ⟨za,zA⟩ := mem_erase.mp hz
      let x : S := ⟨z,(core_mem ht ab leaf z).mpr za⟩
      exact ⟨x,mem_filter.mpr ⟨mem_univ _,(same x).mpr (mem_filter.mp zA).2⟩,rfl⟩
  exact cardC ▸ (bij ▸ (card_erase_add_one leafA).trans cardA)

private theorem kept_leaf_count (ht : G.IsTree) {a b : V} (ab : G.Adj a b) (leaf : G.degree a=1) :
    leafCount (G.induce (EdgeSplit.side G a b))=leafCount G := by
  classical
  let S := EdgeSplit.side G a b
  let H := G.induce S
  let C := univ.filter fun z : S => H.degree z=1
  let A := univ.filter fun z : V => G.degree z=1
  have all (z : V) : z∈S := by
    by_cases e : z=a
    · exact Or.inl e
    · exact Or.inr ⟨b,mem_singleton_self _,towards_neighbor ht ab leaf e⟩
  have same (x : S) : H.degree x=G.degree x.val := by
    by_cases xa : x.val=a
    · have eq : x=EdgeSplit.endpoint G a b := Subtype.ext xa
      rw [eq]
      exact (EdgeSplit.one ht ab).trans leaf.symm
    · exact degree_away ht (EdgeSplit.sub ab) x xa
  have bij : C.card=A.card := by
    apply card_bij fun (x : S) _ => x.val
    · intro x hx
      exact mem_filter.mpr ⟨mem_univ _,(same x).symm.trans (mem_filter.mp hx).2⟩
    · exact fun _ _ _ _ eq => Subtype.ext eq
    · intro z hz
      let x : S := ⟨z,all z⟩
      exact ⟨x,mem_filter.mpr ⟨mem_univ _,(same x).trans (mem_filter.mp hz).2⟩,rfl⟩
  unfold leafCount
  exact bij

private theorem pendant_branch (ht : G.IsTree) {a b : V} (ab : G.Adj a b) (w : Sym2 V → ℝ)
    (leaf : G.degree a=1) : branchWeight G w b a=w s(a,b) := by
  have op := opposite_weight ht w ab
  rw [leaf_branch_weight ht w ab leaf] at op
  linarith

/-- Cutting at the far endpoint of the pendant edge leaves a smaller nonpath core. -/
private theorem cut_at_branch (ht : G.IsTree) {a b : V} (ab : G.Adj a b) (w : Sym2 V → ℝ)
    (pos : ∀ e∈G.edgeSet,0<w e) (leaf : G.degree a=1) (branch : 3 ≤ G.degree b) (base : V) :
    ∃ C P : WeightedChild (ambientSpace ht w pos base),
      C.length=(∑ e∈G.edgeFinset,w e)-w s(a,b) ∧ P.length=w s(a,b) ∧
      C.leaves+1=leafCount G ∧ ∀ z,z∈C.carrier ∨ z∈P.carrier := by
  let U : Finset V := {a}
  have sub : U ⊆ G.neighborFinset b := EdgeSplit.sub ab.symm
  let D (i : Bool) : WeightedChild (ambientSpace ht w pos base) :=
    { V := VertexSplit.vertices (G:=G) (v:=b) U i
      G := G.induce _
      tree := VertexSplit.tree ht U sub i
      root := ⟨b,anchor_mem _ _⟩
      weight := restrictedWeight _ w
      positive := EdgeSplit.restricted_positive pos _
      toParent := VertexSplit.sideMap ht w pos U sub base i
      iso := VertexSplit.map_iso ht w pos U sub base i }
  let nt : G.edgeSet.Nonempty := ⟨s(a,b),ab⟩
  have len (i : Bool) : (D i).length=(model ht w pos nt).mass b (VertexSplit.side G b U i) :=
    VertexSplit.length_eq_mass ht w pos nt U sub i
  have lenP : (D true).length=w s(a,b) := by
    rw [len]
    change (∑ x∈({a} : Finset V),branchWeight G w b x)=_
    rw [sum_singleton,pendant_branch ht ab w leaf]
  have sum := sum_sdiff sub (f := branchWeight G w b)
  change (model ht w pos nt).mass b (VertexSplit.side G b U false) +
    (model ht w pos nt).mass b (VertexSplit.side G b U true) = _ at sum
  rw [←len,←len,sum_branch_weight ht] at sum
  refine ⟨D false,D true,by linarith,lenP,core_leaf_count ht ab leaf branch,?_⟩
  intro z
  obtain ⟨i,inside⟩ := VertexSplit.covered ht w pos U sub base z
  cases i
  · exact Or.inl inside
  · exact Or.inr inside

/-- Cutting a positive distance k from the branch vertex leaves the whole
original branching pattern on one side, with length core+k. -/
private theorem cut_inside_terminal (ht : G.IsTree) {a b : V} (ab : G.Adj a b) (w : Sym2 V → ℝ)
    (pos : ∀ e∈G.edgeSet,0<w e) (leaf : G.degree a=1) {k : ℝ} (hk : 0<k) (kw : k<w s(a,b)) (base : V) :
    ∃ C P : WeightedChild (ambientSpace ht w pos base),
      C.length=(∑ e∈G.edgeFinset,w e)-w s(a,b)+k ∧ P.length=w s(a,b)-k ∧
      C.leaves=leafCount G ∧ ∀ z,z∈C.carrier ∨ z∈P.carrier := by
  obtain ⟨f,g,fi,gi,cover⟩ := EdgeSplit.pair_embeddings ht ab w pos k hk kw base
  let D {x y : V} (xy : G.Adj x y) (s : ℝ) (hs : 0<s)
      (φ : Space (EdgeSplit.child ht xy w pos s hs) → ambientSpace ht w pos base) (ic : Isometry φ) :
      WeightedChild (ambientSpace ht w pos base) :=
    { V := EdgeSplit.side G x y
      G := G.induce _
      tree := EdgeSplit.tree ht xy
      root := EdgeSplit.endpoint G x y
      weight := EdgeSplit.weight xy w s
      positive := EdgeSplit.weight_pos xy pos hs
      toParent := φ
      iso := ic }
  refine ⟨D ab k hk f fi,D ab.symm _ (sub_pos.mpr kw) g gi,?_,?_,kept_leaf_count ht ab leaf,cover⟩
  · exact (EdgeSplit.length ht ab w k).trans (by rw [leaf_branch_weight ht w ab leaf])
  · exact (EdgeSplit.length ht ab.symm w _).trans (by rw [pendant_branch ht ab w leaf,Sym2.eq_swap (a:=b) (b:=a)]; ring)

/-- Resolve the balanced same-leaf case on a reduced tree. The ordinary
piece P and the distinguished piece C both have length at least 2r. Either
C is nonpath with fewer leaves, or C has length 2r and lies in a ball of
strictly smaller radius than r in its own realization. -/
theorem long_pendant_split (ht : G.IsTree) (reduced : ∀ x,G.degree x ≠ 2)
    (w : Sym2 V → ℝ) (pos : ∀ e∈G.edgeSet,0<w e) {a b : V} (ab : G.Adj a b)
    (leaf : G.degree a=1) (many : 4≤leafCount G) (base : V) {r : ℝ} (hr : 0<r)
    (big : 4*r ≤ ∑ e∈G.edgeFinset,w e) (long : (∑ e∈G.edgeFinset,w e)/2 ≤ w s(a,b)) :
    ∃ C P : WeightedChild (ambientSpace ht w pos base),
      C.length+P.length=(∑ e∈G.edgeFinset,w e) ∧ 2*r≤C.length ∧ 2*r≤P.length ∧
      (∀ z,z∈C.carrier ∨ z∈P.carrier) ∧
      ((3≤C.leaves ∧ C.leaves<leafCount G) ∨
        (C.length=2*r ∧ ∃ (c : Space (weightedSegments C.tree C.root C.weight (fun e he => (C.positive e he).le)))
          (ρ : ℝ),0≤ρ ∧ ρ<r ∧ ∀ x,dist c x ≤ ρ)) := by
  let L := ∑ e∈G.edgeFinset,w e
  let B := L-w s(a,b)
  by_cases enough : 2*r ≤ B
  · have nb : G.degree b≠1 := by
      intro lb
      have eq := (leaf_branch_weight ht w ab.symm lb).symm.trans (pendant_branch ht ab w leaf)
      change L=w s(a,b) at eq
      dsimp only [B] at enough
      linarith
    have non : 0<G.degree b := card_pos.mpr ⟨a,(G.mem_neighborFinset _ _).mpr ab.symm⟩
    obtain ⟨C,P,hc,hp,leaves,cover⟩ := cut_at_branch ht ab w pos leaf (by have := reduced b; omega) base
    change C.length=B at hc
    refine ⟨C,P,?_,hc ▸ enough,by rw [hp]; linarith,cover,Or.inl ⟨by omega,by omega⟩⟩
    dsimp only [B,L] at hc
    linarith
  · let k := 2*r-B
    have hk : 0<k := sub_pos.mpr (lt_of_not_ge enough)
    have kw : k<w s(a,b) := by dsimp [k,B,L]; linarith
    obtain ⟨C,P,hc,hp,leaves,cover⟩ := cut_inside_terminal ht ab w pos leaf hk kw base
    have exactly : C.length=2*r := by change C.length=B+(2*r-B) at hc; linarith
    obtain ⟨c,ρ,nn,lt,application⟩ := C.strict_half_radius (by omega)
    have sum : C.length+P.length=L := by dsimp [L]; linarith
    exact ⟨C,P,sum,exactly.ge,by change 4*r ≤ L at big; linarith,cover,
      Or.inr ⟨exactly,c,ρ,nn,by linarith,application⟩⟩

#print axioms core_leaf_count
#print axioms long_pendant_split
end GraphBurning.OptimalSplit.Tree
