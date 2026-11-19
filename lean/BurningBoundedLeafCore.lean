import BurningLeafPruning

open SimpleGraph GraphBurningProbe
open scoped Classical

namespace GraphBurning

universe u

/-- A remaining core after simultaneous rounds of leaf deletion. The
recorded number of rounds controls the distance to the core and the
minimum number of deleted edges. -/
structure LeafCore {V : Type u} (G : SimpleGraph V) (N : ℕ) where
  W : Type u
  [finite : Fintype W]
  T : SimpleGraph W
  tree : T.IsTree
  embed : T →g G
  injective : Function.Injective embed
  near : V → W
  rounds : ℕ
  few : leafCount T ≤ N
  loss : T.edgeSet.ncard+N*rounds ≤ G.edgeSet.ncard
  close : ∀ x, G.dist x (embed (near x)) ≤ rounds

attribute [instance] LeafCore.finite

private theorem hom_distance_le {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (connected : H.Connected) (f : H →g G) (x y : W) :
    G.dist (f x) (f y) ≤ H.dist x y := by
  obtain ⟨p,_,len⟩ := connected.exists_path_of_dist x y
  simpa only [Walk.length_map,len] using G.dist_le (p.map f)

/-- Trim leaf layers down to any fixed limit of at least two leaves. -/
theorem leaf_core {V : Type u} [Fintype V] {G : SimpleGraph V} (tree : G.IsTree)
    {N : ℕ} (Nmin : 2 ≤ N) : Nonempty (LeafCore G N) := by
  classical
  let Claim (m : ℕ) := ∀ (W : Type u) [Fintype W] (H : SimpleGraph W),
    H.IsTree → H.edgeSet.ncard = m → Nonempty (LeafCore H N)
  suffices t : ∀ m, Claim m by exact t _ V G tree rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro W fin H ht hm
    by_cases few : leafCount H ≤ N
    · exact ⟨{ W := W, T := H, tree := ht, embed := Hom.id, injective := Function.injective_id, near := id, rounds := 0
               few := few, loss := by simp, close := by simp }⟩
    have big : 2 ≤ H.edgeSet.ncard := by
      by_contra! small
      have ec : H.edgeSet.ncard = H.edgeFinset.card := by
        rw [← H.coe_edgeFinset,Set.ncard_coe_finset]
      have card := ht.card_edgeFinset
      have leaf := leafCount_le_card H
      omega
    let U := nonLeafVertices H
    have count := prunedTree_edge_count ht big
    have smaller : (prunedTree H).edgeSet.ncard < m := by omega
    obtain ⟨C⟩ := ih _ smaller U (prunedTree H) (prunedTree_isTree ht big) rfl
    let incl : prunedTree H →g H := (Embedding.induce U).toHom
    let near (x : W) := Classical.choose (prunedTree_dominates ht big x)
    have one (x : W) : H.dist x (incl (near x)) ≤ 1 := by
      rcases Classical.choose_spec (prunedTree_dominates ht big x) with same | adj
      · change H.dist x (near x).val ≤ 1
        have d : H.dist x (near x).val = H.dist (near x).val (near x).val :=
          congrArg (fun y => H.dist y (near x).val) same
        rw [SimpleGraph.dist_self] at d
        exact d.le.trans zero_le_one
      · exact (SimpleGraph.dist_eq_one_iff_adj.mpr adj).le
    refine ⟨{ W := C.W, T := C.T, tree := C.tree, embed := incl.comp C.embed
              injective := Subtype.val_injective.comp C.injective
              near := C.near ∘ near, rounds := C.rounds+1, few := C.few, loss := ?_, close := ?_ }⟩
    · rw [Nat.mul_succ]
      have lower := C.loss
      omega
    · intro x
      have small := (hom_distance_le (prunedTree_isTree ht big).connected incl
        (near x) (C.embed (C.near (near x)))).trans (C.close (near x))
      have triangle := ht.connected.dist_triangle (u := x) (v := incl (near x))
        (w := incl (C.embed (C.near (near x))))
      change H.dist x (incl (C.embed (C.near (near x)))) ≤ C.rounds+1
      have step := one x
      omega

/-- Compressing the demand sites onto the core increases any pairwise
comparison by at most twice the number of trimming rounds. -/
theorem LeafCore.pair_distance {V : Type u} {G : SimpleGraph V} (conn : G.Connected)
    {N : ℕ} (C : LeafCore G N) (x y : V) :
    G.dist x y ≤ C.T.dist (C.near x) (C.near y)+2*C.rounds := by
  have hx := C.close x
  have hy := C.close y
  rw [G.dist_comm (u := y)] at hy
  have near := hom_distance_le C.tree.connected C.embed (C.near x) (C.near y)
  have p := conn.dist_triangle (u := x) (v := C.embed (C.near x)) (w := y)
  have q := conn.dist_triangle (u := C.embed (C.near x)) (v := C.embed (C.near y)) (w := y)
  omega

end GraphBurning

#print axioms GraphBurning.leaf_core
#print axioms GraphBurning.LeafCore.pair_distance
