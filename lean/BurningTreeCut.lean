import BurningChainInsertion

namespace GraphBurningProbe
open SimpleGraph

variable {V W : Type*} {T : SimpleGraph V} {a b : V}

/-- The forest made by removing the undirected edge `ab`. -/
abbrev cutForest (T : SimpleGraph V) (a b : V) := T.deleteEdges {s(a,b)}

/-- Each vertex of a tree is still connected to one endpoint of the cut. -/
theorem cut_reachable_endpoint (ht : T.IsTree) (hab : T.Adj a b) (x : V) :
    (cutForest T a b).Reachable a x ∨ (cutForest T a b).Reachable b x := by
  classical
  obtain ⟨P, hP⟩ := ht.connected.exists_isPath x a
  by_cases he : s(a,b) ∈ P.edges
  · have hb := P.snd_mem_support_of_mem_edges he
    let Q := P.takeUntil b hb
    have ha : a ∉ Q.support := SimpleGraph.Walk.endpoint_notMem_support_takeUntil hP hb hab.ne
    have hn : s(a,b) ∉ Q.edges := fun h => ha (Q.fst_mem_support_of_mem_edges h)
    exact Or.inr ⟨(Q.toDeleteEdges {s(a,b)} (by grind)).reverse⟩
  · exact Or.inl ⟨(P.toDeleteEdges {s(a,b)} (by grind)).reverse⟩

theorem cut_endpoints_disconnected (ht : T.IsTree) (hab : T.Adj a b) :
    ¬ (cutForest T a b).Reachable a b :=
  SimpleGraph.isBridge_iff.mp (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp ht.isAcyclic hab)

/-- Every edge directed from the component of `a` into its complement
is the original edge directed from `a` to `b`. -/
theorem cut_crossing_adj (ht : T.IsTree) (hab : T.Adj a b) {x y : V}
    (hxy : T.Adj x y) (hx : (cutForest T a b).Reachable a x)
    (hy : ¬ (cutForest T a b).Reachable a y) : x = a ∧ y = b := by
  have he : s(x,y) = s(a,b) := by
    by_contra hn
    exact hy (hx.trans ((SimpleGraph.deleteEdges_adj.mpr ⟨hxy, by simpa using hn⟩).reachable))
  rcases Sym2.eq_iff.mp he with h | h
  · exact h
  · exact False.elim (cut_endpoints_disconnected ht hab (h.1 ▸ hx))

/-- Every walk crossing the cut contains the edge in the prescribed
orientation. The two smaller walks describe what precedes and follows
that particular crossing. -/
theorem cut_walk_factor (ht : T.IsTree) (hab : T.Adj a b) {x y : V} (P : T.Walk x y) :
    (cutForest T a b).Reachable a x → ¬ (cutForest T a b).Reachable a y →
    ∃ (left : T.Walk x a) (right : T.Walk b y), P = left.append (.cons hab right) := by
  induction P with
  | nil => exact fun hx hy => (hy hx).elim
  | @cons x z y hxz Q ih =>
    intro hx hy
    by_cases hz : (cutForest T a b).Reachable a z
    · obtain ⟨l, r, hq⟩ := ih hz hy
      exact ⟨.cons hxz l, r, by rw [hq]; rfl⟩
    · obtain ⟨rfl, rfl⟩ := cut_crossing_adj ht hab hxz hx hz
      exact ⟨.nil, Q, rfl⟩

/-- The distance across the cut is the sum of the distances to its
endpoints, with one edge in between. -/
theorem cut_dist_across (ht : T.IsTree) (hab : T.Adj a b) {x y : V}
    (hx : (cutForest T a b).Reachable a x)
    (hy : ¬ (cutForest T a b).Reachable a y) :
    T.dist x y = T.dist x a + 1 + T.dist b y := by
  obtain ⟨P, hP⟩ := ht.connected.exists_walk_length_eq_dist x y
  obtain ⟨l, r, rfl⟩ := cut_walk_factor ht hab P hx hy
  simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons] at hP
  have hl := SimpleGraph.dist_le l
  have hr := SimpleGraph.dist_le r
  have hu : T.dist x y ≤ T.dist x a + T.dist a b + T.dist b y :=
    ht.connected.dist_triangle.trans (Nat.add_le_add_right ht.connected.dist_triangle _)
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr hab] at hu
  omega

/-- A connected part of any subgraph of a tree preserves distances. -/
theorem dist_subgraph_tree_of_reachable {S : SimpleGraph V} (ht : T.IsTree)
    (hST : S ≤ T) {x y : V} (h : S.Reachable x y) : S.dist x y = T.dist x y := by
  obtain ⟨P, hp, hlen⟩ := h.exists_path_of_dist
  obtain ⟨Q, hq, hQlen⟩ := ht.connected.exists_path_of_dist x y
  let f : S →g T := SimpleGraph.Hom.ofLE hST
  have hmap : (P.map f).IsPath := hp.map (f := f) Function.injective_id
  have heq : P.map f = Q := (ht.existsUnique_path x y).unique hmap hq
  calc
    S.dist x y = P.length := hlen.symm
    _ = (P.map f).length := by simp
    _ = Q.length := congrArg SimpleGraph.Walk.length heq
    _ = T.dist x y := hQlen

/-- The Boolean side of a vertex records whether it remains connected
to `a` after deletion of the edge `ab`. -/
noncomputable def cutSide (T : SimpleGraph V) (a b x : V) : Bool := by
  classical
  exact decide ((cutForest T a b).Reachable a x)

private theorem cutSide_true (x : V) : cutSide T a b x = true ↔
    (cutForest T a b).Reachable a x := by classical simp [cutSide]

theorem cut_reachable_sameSide (ht : T.IsTree) (hab : T.Adj a b) {x y : V}
    (h : cutSide T a b x = cutSide T a b y) : (cutForest T a b).Reachable x y := by
  by_cases hx : (cutForest T a b).Reachable a x
  · have hy := (cutSide_true _).mp (h ▸ (cutSide_true _).mpr hx)
    exact hx.symm.trans hy
  · have hy : ¬ (cutForest T a b).Reachable a y := fun h' =>
      hx ((cutSide_true _).mp (h.trans ((cutSide_true _).mpr h')))
    exact ((cut_reachable_endpoint ht hab x).resolve_left hx).symm.trans
      ((cut_reachable_endpoint ht hab y).resolve_left hy)

/-- Cutting an edge and inserting an actual walk between its two
endpoints extends a burning cover by one round. The homomorphism
includes the cut forest into the larger graph. Every vertex of that
graph must lie in its image or on the inserted walk. -/
theorem burnsWithin_insert_walk_at_tree_edge {H : SimpleGraph W} (ht : T.IsTree)
    (hab : T.Adj a b) (hH : H.Connected) (f : cutForest T a b →g H)
    (P : H.Walk (f a) (f b)) {M : ℕ} (hM : 2 ≤ M) (hLen : P.length = 2*M)
    (covers : ∀ w, (∃ v, f v = w) ∨ w ∈ P.support)
    (hcover : BurnsWithin T (M-1)) : BurnsWithin H M := by
  classical
  let s := cutSide T a b
  let endpoint (x : V) := if s x then a else b
  let depth (x : V) := T.dist x (endpoint x)
  have contraction (x y : V) (hxy : (cutForest T a b).Reachable x y) :
      H.dist (f x) (f y) ≤ T.dist x y := by
    obtain ⟨R, hR⟩ := hxy.exists_walk_length_eq_dist
    calc
      _ ≤ (R.map f).length := SimpleGraph.dist_le _
      _ = R.length := SimpleGraph.Walk.length_map f R
      _ = (cutForest T a b).dist x y := hR
      _ = T.dist x y := dist_subgraph_tree_of_reachable ht (T.deleteEdges_le _) hxy
  have same (x y : V) (h : s x = s y) := contraction x y (cut_reachable_sameSide ht hab h)
  have rootBound (x : V) :
      H.dist (f x) (if s x then f a else f b) ≤ depth x := by
    cases hs : s x with
    | true =>
      have h := contraction x a ((cutSide_true x).mp hs).symm
      simpa [depth, endpoint, hs] using h
    | false =>
      have hn : ¬ (cutForest T a b).Reachable a x := fun hr => by
        have hx : s x = true := (cutSide_true x).mpr hr
        simp [hs] at hx
      have h := contraction x b ((cut_reachable_endpoint ht hab x).resolve_left hn).symm
      simpa [depth, endpoint, hs] using h
  have cross (x y : V) (h : s x ≠ s y) :
      depth x + 1 + depth y ≤ T.dist x y := by
    cases hx : s x <;> cases hy : s y <;> simp_all only [ne_eq, not_true_eq_false,
      Bool.true_eq_false, Bool.false_eq_true, not_false_eq_true]
    · have hl := (cutSide_true y).mp hy
      have hr : ¬ (cutForest T a b).Reachable a x := fun ex => by
        have hx' : s x = true := (cutSide_true x).mpr ex
        simp [hx] at hx'
      have eqn := cut_dist_across ht hab hl hr
      rw [SimpleGraph.dist_comm (u := y) (v := x), SimpleGraph.dist_comm (u := b) (v := x)] at eqn
      simp [depth, endpoint, hx, hy]
      omega
    · have hl := (cutSide_true x).mp hx
      have hr : ¬ (cutForest T a b).Reachable a y := fun ex => by
        have hy' : s y = true := (cutSide_true y).mpr ex
        simp [hy] at hy'
      have eqn := cut_dist_across ht hab hl hr
      rw [SimpleGraph.dist_comm (u := b) (v := y)] at eqn
      simp [depth, endpoint, hx, hy]
      omega
  have X := EdgeReplacement.ofWalk hH f s depth a b P covers same cross rootBound
  rw [hLen] at X
  exact burnsWithin_edgeReplacement hM X hcover

end GraphBurningProbe
