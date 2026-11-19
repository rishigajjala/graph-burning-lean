import BurningMarkedPeel

namespace GraphBurning.TripodPartition
open SimpleGraph Finset OptimalSplit.Tree
open scoped Classical
variable {V W : Type*} [Fintype V] {G : SimpleGraph V} {H : SimpleGraph W} {L : ℕ}

noncomputable def transportedEdges (G : SimpleGraph V) (f : V → W) : Finset (Sym2 W) :=
  G.edgeFinset.image (Sym2.map f)

theorem included_edges (S : Set V) :
    transportedEdges (G.induce S) Subtype.val = G.edgeFinset.filter (fun e => ∀ z∈e,z∈S) := by
  ext f
  constructor
  · intro h
    obtain ⟨e,he,rfl⟩ := mem_image.mp h
    induction e using Sym2.inductionOn with
    | _ x y =>
      have xy : G.Adj x.val y.val := (G.induce S).mem_edgeFinset.mp he
      refine mem_filter.mpr ⟨G.mem_edgeFinset.mpr xy,?_⟩
      intro z hz
      rcases Sym2.mem_iff.mp hz with eq|eq
      · exact eq ▸ x.prop
      · exact eq ▸ y.prop
  · intro h
    obtain ⟨he,all⟩ := mem_filter.mp h
    induction f using Sym2.inductionOn with
    | _ x y =>
      let a : S := ⟨x,all _ (Sym2.mem_mk_left _ _)⟩
      let b : S := ⟨y,all _ (Sym2.mem_mk_right _ _)⟩
      exact mem_image.mpr ⟨s(a,b),(G.induce S).mem_edgeFinset.mpr (G.mem_edgeFinset.mp he),rfl⟩

theorem partition_cone_edges (ht : G.IsTree) {v : V} {U : Finset V} (sub : U ⊆ G.neighborFinset v) :
    let x := transportedEdges (G.induce (cone G v U)) Subtype.val
    let y := transportedEdges (G.induce (cone G v (G.neighborFinset v \ U))) Subtype.val
    x ∪ y = G.edgeFinset ∧ Disjoint x y := by
  dsimp only
  rw [included_edges,included_edges]
  let W := G.neighborFinset v \ U
  constructor
  · ext e
    simp only [mem_union,mem_filter]
    refine ⟨fun h => h.elim And.left And.left,?_⟩
    intro h
    obtain ⟨u,⟨vu,hit⟩,_⟩ := edge_unique_neighbor ht v (G.mem_edgeFinset.mp h)
    by_cases left : u∈U
    · exact Or.inl ⟨h,(cone_contains_edge ht sub (G.mem_edgeFinset.mp h)).mpr ⟨u,left,hit⟩⟩
    · exact Or.inr ⟨h,(cone_contains_edge ht (U:=W) sdiff_subset (G.mem_edgeFinset.mp h)).mpr
        ⟨u,mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr vu,left⟩,hit⟩⟩
  · refine disjoint_left.mpr ?_
    intro e l r
    obtain ⟨edge,left⟩ := mem_filter.mp l
    obtain ⟨_,right⟩ := mem_filter.mp r
    have he := G.mem_edgeFinset.mp edge
    obtain ⟨u,hu,hit⟩ := (cone_contains_edge ht sub he).mp left
    obtain ⟨t,ht',hit'⟩ := (cone_contains_edge ht (U:=W) sdiff_subset he).mp right
    obtain ⟨k,_,unique⟩ := edge_unique_neighbor ht v he
    have eq := (unique u ⟨(G.mem_neighborFinset _ _).mp (sub hu),hit⟩).trans
      (unique t ⟨(G.mem_neighborFinset _ _).mp (mem_sdiff.mp ht').1,hit'⟩).symm
    exact (mem_sdiff.mp ht').2 (eq ▸ hu)

theorem transported_comp (S : Set V) (f : V → W) :
    transportedEdges (G.induce S) (f ∘ Subtype.val) =
    (transportedEdges (G.induce S) Subtype.val).image (Sym2.map f) := by
  unfold transportedEdges
  rw [image_image]
  congr 1
  funext e
  induction e using Sym2.inductionOn with | _ x y => rfl

theorem cone_count (ht : G.IsTree) {v : V} {U : Finset V} (sub : U ⊆ G.neighborFinset v) :
    (G.induce (cone G v U)).edgeFinset.card= ∑ u∈U,size G v u := by
  have mass := (inducedLength_eq_sum (G:=G) (cone G v U) (fun _ => 1)).symm.trans
    (cone_weight ht (fun _ => 1) sub)
  have sizes (u : V) : branchWeight G (fun _=>1) v u = (size G v u : ℝ) := by
    unfold branchWeight size
    rw [←sum_filter]
    simp
  simp_rw [sizes] at mass
  simp only [sum_const,nsmul_eq_mul,mul_one] at mass
  exact_mod_cast mass

theorem cone_counts_add (ht : G.IsTree) {v : V} {U : Finset V} (sub : U ⊆ G.neighborFinset v) :
    (G.induce (cone G v U)).edgeFinset.card + (G.induce (cone G v (G.neighborFinset v \ U))).edgeFinset.card =
      G.edgeFinset.card := by
  rw [cone_count ht sub,cone_count ht (U:=G.neighborFinset v \ U) sdiff_subset,add_comm,
    sum_sdiff sub,sizes_total ht]

end GraphBurning.TripodPartition
