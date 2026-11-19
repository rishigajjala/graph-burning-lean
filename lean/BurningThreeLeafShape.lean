import BurningSuppressedRealization
import BurningUnitStarSkew

open Set SimpleGraph GraphBurningProbe GraphBurningProbe.TerminalPath
open GraphBurning.SuppressedTree
open scoped Classical

namespace GraphBurning.TripodGain

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- At an original leaf every suppressed edge starts with the same
original edge, so there is at most one neighbor after suppression. -/
theorem suppressed_leaf_unique (tree : G.IsTree) {x y z : Terminal G} (one : G.degree x.val=1)
    (a : (graph G).Adj x y) (b : (graph G).Adj x z) : y=z := by
  classical
  obtain ⟨v,hv,uniq⟩ := degree_eq_one_iff_existsUnique_adj.mp one
  have first {t : Terminal G} (e : (graph G).Adj x t) : s(x.val,v) ∈ (piece e).walk.edges := by
    let P := (piece e).walk
    have hn : ¬P.Nil := Walk.not_nil_of_ne (piece e).distinct
    have step := P.toSubgraph_adj_snd hn
    have eq : P.snd=v := uniq _ (P.toSubgraph.adj_sub step)
    rw [←eq]
    exact Walk.adj_toSubgraph_iff_mem_edges.mp step
  have edges := (piece a).common_edge_same_edges (piece b) (first a) (first b)
  have hit : y.val ∈ (piece b).walk.support := by
    have end' : y.val ∈ (piece a).walk.support := (piece a).walk.end_mem_support
    rcases (piece a).same_support_or_reverse tree (piece b) edges with eq|eq
    · rwa [eq] at end'
    · simpa [eq] using end'
  by_contra ne
  exact y.property ((piece b).bare y.val ⟨hit,fun eq => a.1 (Subtype.ext eq).symm,
    fun eq => ne (Subtype.ext eq)⟩)

private theorem not_two_leaves {W : Type*} [Fintype W] {H : SimpleGraph W} (conn : H.Connected)
    (size : 2<Fintype.card W) {a b : W} (ab : H.Adj a b)
    (ua : ∀ x, H.Adj a x → x=b) (ub : ∀ x, H.Adj b x → x=a) : False := by
  have walk {x y : W} (p : H.Walk x y) (in_ : x=a ∨ x=b) : y=a ∨ y=b := by
    induction p with
    | nil => exact in_
    | @cons x z y edge q ih =>
      rcases in_ with rfl|rfl
      · exact ih (Or.inr (ua z edge))
      · exact ih (Or.inl (ub z edge))
  have onto : Function.Surjective (fun i : Bool => if i then a else b) := by
    intro y
    obtain ⟨p⟩ := conn a y
    obtain rfl|rfl := walk p (Or.inl rfl)
    · exact ⟨true,rfl⟩
    · exact ⟨false,rfl⟩
  have h := Fintype.card_le_of_surjective _ onto
  simp only [Fintype.card_bool] at h
  omega

/-- With three leaves suppression produces a center and exactly three
distinct tips, each adjacent only to the center. -/
theorem three_leaf_shape (tree : G.IsTree) (three : leafCount G=3) :
    ∃ o : Terminal G, ∃ tip : Fin 3 → Terminal G, Function.Injective tip ∧
      (∀ i, o ≠ tip i) ∧ (∀ z, z=o ∨ ∃ i, tip i=z) ∧
      (∀ i, (graph G).Adj o (tip i)) ∧
      (∀ i z, (graph G).Adj (tip i) z → z=o) := by
  classical
  let leaves := Finset.univ.filter (fun v => G.degree v=1)
  have lc : Fintype.card leaves=3 := by rw [Fintype.card_coe]; exact three
  let enum := (Fintype.equivFinOfCardEq lc).symm
  have one (i : Fin 3) : G.degree (enum i).val=1 := (Finset.mem_filter.mp (enum i).property).2
  let tip (i : Fin 3) : Terminal G := ⟨(enum i).val,by
    change Nat.card (G.neighborSet _)≠2
    rw [Nat.card_eq_fintype_card,card_neighborSet_eq_degree,one]; decide⟩
  have inj : Function.Injective tip := fun i j eq => enum.injective (Subtype.ext (congrArg (fun z : Terminal G => z.val) eq))
  have threeT := Fintype.card_le_of_injective tip inj
  simp only [Fintype.card_fin] at threeT
  have nt : 3≤Fintype.card V := (Fintype.card_le_of_injective Subtype.val (Subtype.val_injective (p := fun v => v∈leaves))) |>.trans' lc.ge
  letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  letI : Nontrivial (Terminal G) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have bound := SuppressedTree.size tree
  rw [three,Nat.card_eq_fintype_card] at bound
  let H := graph G
  have connected := SuppressedTree.connected tree
  have hit (i : Fin 3) : ∃ z, H.Adj (tip i) z := (H.degree_pos_iff_exists_adj _).mp
    (connected.preconnected.degree_pos_of_nontrivial _)
  have uniq (i : Fin 3) {u v : Terminal G} (hu : H.Adj (tip i) u) (hv : H.Adj (tip i) v) : u=v :=
    suppressed_leaf_unique tree (one i) hu hv
  have noedge (i j : Fin 3) (ij : H.Adj (tip i) (tip j)) : False :=
    not_two_leaves connected (by omega) ij (fun _ h => uniq i h ij) (fun _ h => uniq j h ij.symm)
  obtain ⟨o,ho⟩ := hit 0
  have distinct (i : Fin 3) : o≠tip i := fun eq => noedge 0 i (eq ▸ ho)
  let tips := Finset.univ.image tip
  have cardTips : tips.card=3 := by simp [tips,Finset.card_image_of_injective _ inj]
  let rest := Finset.univ \ tips
  have rcard : rest.card≤1 := by
    rw [show rest.card=Fintype.card (Terminal G)-3 by
      change (Finset.univ \ tips).card=_
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,cardTips]]
    omega
  have om : o∈rest := by
    simp only [rest,Finset.mem_sdiff,Finset.mem_univ,true_and,tips,Finset.mem_image,Finset.mem_univ,true_and]
    rintro ⟨i,eq⟩; exact distinct i eq.symm
  have all (z : Terminal G) : z=o ∨ ∃ i, tip i=z := by
    by_cases hz : z∈tips
    · obtain ⟨i,_,eq⟩ := Finset.mem_image.mp hz
      exact Or.inr ⟨i,eq⟩
    · exact Or.inl (Finset.card_le_one.mp rcard _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hz⟩) _ om)
  have neighbor (i : Fin 3) (z : Terminal G) (h : H.Adj (tip i) z) : z=o := by
    rcases all z with eq|⟨j,rfl⟩
    · exact eq
    · exact (noedge i j h).elim
  refine ⟨o,tip,inj,distinct,all,?_,neighbor⟩
  intro i
  obtain ⟨z,h⟩ := hit i
  exact (neighbor i z h ▸ h).symm

end GraphBurning.TripodGain
#print axioms GraphBurning.TripodGain.three_leaf_shape
