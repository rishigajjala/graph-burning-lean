import BurningMarkedCutData
import BurningTripodRestrict

namespace GraphBurning.TripodPartition
open SimpleGraph Finset OptimalSplit.Tree
open scoped Classical
universe u v

structure Piece {W : Type u} (H : SimpleGraph W) (I : Type v) (L : ℕ) (allowed : I → Set (Sym2 W)) where
  V : Type u
  [vertices : Fintype V]
  G : SimpleGraph V
  tree : G.IsTree
  embed : G →g H
  injective : Function.Injective embed
  K : Type v
  [indices : Fintype K]
  id : K → I
  id_inj : Function.Injective id
  mark : K → Tripod G L
  separate : ∀ i j, i ≠ j → Disjoint (mark i).edgeSet (mark j).edgeSet
  original : ∀ i e, e∈(mark i).edgeSet → Sym2.map embed e∈allowed (id i)

attribute [instance] Piece.vertices Piece.indices
namespace Piece
variable {W : Type u} {H : SimpleGraph W} {I : Type v} {L : ℕ} {allowed : I → Set (Sym2 W)}
noncomputable def size (P : Piece H I L allowed) := P.G.edgeFinset.card
noncomputable def marks (P : Piece H I L allowed) := Fintype.card P.K
noncomputable def edges (P : Piece H I L allowed) := transportedEdges P.G P.embed
theorem edge_card (P : Piece H I L allowed) : P.edges.card = P.size :=
  card_image_of_injective _ (Sym2.map.injective P.injective)

theorem mark_capacity (P : Piece H I L allowed) : P.marks*(3*L) ≤ P.size := by
  let S (i : P.K) := (P.mark i).edgeSet.toFinset
  have sub : univ.biUnion S ⊆ P.G.edgeFinset := by
    intro e he
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp he
    exact P.G.mem_edgeFinset.mpr ((P.mark i).edgeSet_subset (Set.mem_toFinset.mp hi))
  have disj : (↑(univ : Finset P.K) : Set P.K).PairwiseDisjoint S := by
    intro i _ j _ ne
    exact disjoint_left.mpr (fun e l r => Set.disjoint_left.mp (P.separate i j ne)
      (Set.mem_toFinset.mp l) (Set.mem_toFinset.mp r))
  have h := card_le_card sub
  rw [card_biUnion disj] at h
  have sz (i : P.K) : (S i).card = 3*L := by
    rw [←(P.mark i).edgeSet_ncard]
    exact (Set.ncard_eq_toFinset_card' _).symm
  change Fintype.card P.K * (3*L) ≤ P.G.edgeFinset.card
  simpa only [sz,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id] using h
end Piece

private theorem mark_split_count {K : Type v} [Fintype K] (P Q : K → Prop) (lost :
    ∀ i j, ¬P i → ¬Q i → ¬P j → ¬Q j → i=j) :
    Fintype.card K ≤ Fintype.card {i // P i} + Fintype.card {i // ¬ P i ∧ Q i} + 1 := by
  let left := univ.filter P
  let right := univ.filter (fun i => ¬ P i ∧ Q i)
  let gone := univ.filter (fun i => ¬ P i ∧ ¬ Q i)
  have cover : left∪right∪gone=univ := by ext; simp [left,right,gone]; tauto
  have one : gone.card ≤ 1 := card_le_one.mpr fun i hi j hj => lost i j
    (mem_filter.mp hi).2.1 (mem_filter.mp hi).2.2 (mem_filter.mp hj).2.1 (mem_filter.mp hj).2.2
  have n := card_union_le (left∪right) gone
  rw [cover,card_univ] at n
  have m := card_union_le left right
  simp only [Fintype.card_subtype]
  change Fintype.card K ≤ left.card+right.card+1
  omega

variable {W : Type u} {H : SimpleGraph W} {I : Type v} {L : ℕ} {allowed : I → Set (Sym2 W)}

structure Partition (a n k : ℕ) (E : Finset (Sym2 W)) (ps : List (Piece H I L allowed)) : Prop where
  bounds : ∀ P∈ps, a ≤ P.size ∧ P.size ≤ 5*a
  totals : (ps.map Piece.size).sum = n
  covered : ∀ e∈E, ∃ P∈ps,e∈P.edges
  retained : k ≤ (ps.map Piece.marks).sum + ps.length

private theorem recurse (a : ℕ) (ha : 0<a) (pos : 0<L) (n : ℕ) :
    ∀ P : Piece H I L allowed, P.size=n → a≤n →
      ∃ ps : List (Piece H I L allowed), Partition a n P.marks P.edges ps := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro P eqn low
    by_cases small : n ≤ 5*a
    · refine ⟨[P],⟨?_,?_,?_,?_⟩⟩
      · intro T h
        obtain rfl := List.mem_singleton.mp h
        exact ⟨eqn ▸ low,eqn ▸ small⟩
      · simpa using eqn
      · exact fun e he => ⟨P,List.mem_singleton_self _,he⟩
      · simp
    let root := Classical.choice P.tree.connected.nonempty
    obtain ⟨v,U,sub,lo,hi,cross⟩ := peel P.tree root P.mark P.separate a ha (show a≤P.size by omega)
    let S₁ := cone P.G v U
    let S₂ := cone P.G v (P.G.neighborFinset v \ U)
    let inside (i : P.K) := InRegion (P.mark i) S₁
    let rest (i : P.K) := InRegion (P.mark i) S₂
    let split (S : Set P.V) (st : (P.G.induce S).IsTree) (pass : P.K → Prop)
        (valid : ∀ i, pass i → InRegion (P.mark i) S) : Piece H I L allowed :=
      { V := S
        G := P.G.induce S
        tree := st
        embed := P.embed.comp (Embedding.induce S).toHom
        injective := P.injective.comp Subtype.val_injective
        K := {i // pass i}
        id := fun i => P.id i.val
        id_inj := P.id_inj.comp Subtype.val_injective
        mark := fun i => (P.mark i.val).restrict pos S (valid i.val i.prop)
        separate := by
          intro i j ne
          refine Set.disjoint_left.mpr (fun e ei ej => ?_)
          exact Set.disjoint_left.mp (P.separate i.val j.val (fun h => ne (Subtype.ext h)))
            ((P.mark _).map_restricted_edge pos S _ ei) ((P.mark _).map_restricted_edge pos S _ ej)
        original := by
          intro i e he
          have h := P.original i.val _ ((P.mark _).map_restricted_edge pos S _ he)
          have eq : Sym2.map (P.embed.comp (Embedding.induce S).toHom) e = Sym2.map P.embed (Sym2.map Subtype.val e) := by
            induction e using Sym2.inductionOn with | _ x y => rfl
          exact eq ▸ h }
    let A := split S₁ (cone_tree P.tree sub) inside (fun _ hi => hi)
    let B := split S₂ (cone_tree P.tree sdiff_subset) (fun i => ¬ inside i ∧ rest i) (fun _ hi => hi.2)
    have eqA : A.size = ∑ u∈U, size P.G v u := cone_count P.tree sub
    have sumAB : A.size+B.size=n := (cone_counts_add P.tree sub).trans eqn
    have count : P.marks ≤ A.marks+B.marks+1 := by
      dsimp only [Piece.marks,A,B,split]
      convert mark_split_count inside rest cross using 1
      congr! 8
    have partitioned : A.edges ∪ B.edges = P.edges := by
      change transportedEdges (P.G.induce S₁) (P.embed ∘ Subtype.val) ∪
        transportedEdges (P.G.induce S₂) (P.embed ∘ Subtype.val) = transportedEdges P.G P.embed
      rw [transported_comp,transported_comp,←image_union,(partition_cone_edges P.tree sub).1]
      rfl
    obtain ⟨tail,done⟩ := ih B.size (by omega) B rfl (by omega)
    refine ⟨A::tail,⟨?_,?_,?_,?_⟩⟩
    · intro T h
      rcases List.mem_cons.mp h with eq|t
      · subst T; omega
      · exact done.bounds T t
    · simpa only [List.map_cons,List.sum_cons,done.totals] using sumAB
    · intro e he
      rw [← partitioned] at he
      rcases mem_union.mp he with left|right
      · exact ⟨A,List.mem_cons_self,left⟩
      · obtain ⟨P,hp,has⟩ := done.covered e right
        exact ⟨P,List.mem_cons_of_mem _ hp,has⟩
    · simp only [List.map_cons,List.sum_cons,List.length_cons]
      have fresh := done.retained
      omega

/-- Partition a marked finite tree into connected edge pieces of size a through 5a.
Every recorded tripod is carried into its original set of edges. At most one original
mark is lost per piece. -/
theorem partition (G : SimpleGraph W) [Fintype W] (ht : G.IsTree) {I : Type v} [Fintype I]
    (mark : I → Tripod G L) (disjoint : ∀ i j, i≠j → Disjoint (mark i).edgeSet (mark j).edgeSet)
    (a : ℕ) (ha : 0<a) (pos : 0<L) (enough : a≤G.edgeFinset.card) :
    ∃ ps : List (Piece G I L fun i => (mark i).edgeSet),
      Partition a G.edgeFinset.card (Fintype.card I) G.edgeFinset ps := by
  let P : Piece G I L (fun i => (mark i).edgeSet) :=
    { V := W
      G := G
      tree := ht
      embed := Hom.id
      injective := Function.injective_id
      K := I
      id := id
      id_inj := Function.injective_id
      mark := mark
      separate := disjoint
      original := by intro i e he; simpa using he }
  have pe : P.edges=G.edgeFinset := by
    change G.edgeFinset.image (Sym2.map (id : W→W))=G.edgeFinset
    simp
  obtain ⟨ps,h⟩ := recurse a ha pos P.size P rfl enough
  rw [pe] at h
  exact ⟨ps,h⟩

end GraphBurning.TripodPartition
