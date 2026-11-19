import BurningSuppressedTree

open SimpleGraph GraphBurningProbe
open scoped Classical

namespace GraphBurning.SuppressedTree
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- The first original edge in a suppressed direction identifies the germs
at a retained vertex, counting every incident original edge exactly once. -/
theorem degree (ambient : G.IsTree) (x : Terminal G) : (graph G).degree x = G.degree x.val := by
  classical
  let f (z : (graph G).neighborSet x) : G.neighborSet x.val :=
    ⟨(piece z.property).walk.snd, (piece z.property).walk.toSubgraph.adj_sub
      ((piece z.property).walk.toSubgraph_adj_snd (Walk.not_nil_of_ne (piece z.property).distinct))⟩
  have mem (z : (graph G).neighborSet x) : s(x.val,(f z).val) ∈ (piece z.property).walk.edges :=
    Walk.adj_toSubgraph_iff_mem_edges.mp
      ((piece z.property).walk.toSubgraph_adj_snd (Walk.not_nil_of_ne (piece z.property).distinct))
  have inj : Function.Injective f := by
    intro a b same
    have h := mem a
    rw [same] at h
    have eq := (piece a.property).common_edge_same_edges (piece b.property) h (mem b)
    have end' : a.val.val ∈ (piece a.property).walk.support := (piece a.property).walk.end_mem_support
    have hit : a.val.val ∈ (piece b.property).walk.support := by
      rcases (piece a.property).same_support_or_reverse ambient (piece b.property) eq with e|e
      · rwa [e] at end'
      · simpa [e] using end'
    by_contra ne
    exact a.val.property ((piece b.property).bare _ ⟨hit,
      fun e => a.property.1 (Subtype.ext e).symm,fun e => ne (Subtype.ext (Subtype.ext e))⟩)
  have onto : Function.Surjective f := by
    intro u
    have xu : G.Adj x.val u.val := u.property
    obtain ⟨t,terminal,R,path,bare⟩ := exists_terminal_extension ambient xu.toWalk (Walk.IsPath.of_adj xu)
    let P := xu.toWalk.append R
    have diff : x.val ≠ t := by
      intro same
      have h := (path.getVert_eq_start_iff (i := P.length) (le_refl _)).mp (P.getVert_length.trans same.symm)
      simp [P] at h
    let z : Terminal G := ⟨t,terminal⟩
    have joined : (graph G).Adj x z := by
      refine ⟨fun e => diff (congrArg Subtype.val e),P,path,?_⟩
      intro a ha
      have inside : a∈x.val :: R.support := ha.1
      exact bare a ((List.mem_cons.mp inside).resolve_left ha.2.1) ha.2.2
    let y : (graph G).neighborSet x := ⟨z,joined⟩
    have eq : (piece joined).walk=P := (ambient.existsUnique_path x.val t).unique (piece joined).path path
    refine ⟨y,Subtype.ext ?_⟩
    change (piece joined).walk.snd=u.val
    rw [eq]
    change (Walk.cons xu R).snd=u.val
    exact Walk.snd_cons R xu
  simpa only [card_neighborSet_eq_degree] using Fintype.card_congr (Equiv.ofBijective f ⟨inj,onto⟩)

/-- Suppression removes every degree-two vertex. -/
theorem reduced (ambient : G.IsTree) (x : Terminal G) : (graph G).degree x ≠ 2 := by
  rw [degree ambient x]
  have h := x.property
  change Nat.card (G.neighborSet x.val) ≠ 2 at h
  simpa only [Nat.card_eq_fintype_card,card_neighborSet_eq_degree] using h

/-- Suppression keeps exactly the original leaves. -/
theorem leaf_count (ambient : G.IsTree) : leafCount (graph G)=leafCount G := by
  classical
  let S := Finset.univ.filter fun x : Terminal G => (graph G).degree x=1
  let A := Finset.univ.filter fun a : V => G.degree a=1
  have left : leafCount (graph G)=S.card := by unfold leafCount; rfl
  have right : leafCount G=A.card := by unfold leafCount; rfl
  rw [left,right]
  apply Finset.card_bij (fun (x : Terminal G) _ => x.val)
  · intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(degree ambient x).symm.trans (Finset.mem_filter.mp hx).2⟩
  · intro x hx y hy eq
    exact Subtype.ext eq
  · intro a ha
    have one := (Finset.mem_filter.mp ha).2
    have terminal : (G.neighborSet a).ncard ≠ 2 := by
      change Nat.card (G.neighborSet a) ≠ 2
      rw [Nat.card_eq_fintype_card,card_neighborSet_eq_degree,one]
      decide
    let x : Terminal G := ⟨a,terminal⟩
    exact ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(degree ambient x).trans one⟩,rfl⟩

#print axioms degree
#print axioms reduced
#print axioms leaf_count
end GraphBurning.SuppressedTree
