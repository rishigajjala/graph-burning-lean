import BurningTwoBalls
import BurningTreeCut
import Mathlib.Tactic

open SimpleGraph

namespace GraphBurning.TreeFourPoint

variable {V : Type*} {G : SimpleGraph V}

private theorem geodesic_position {a b : V} (p : G.Walk a b)
    (hp : p.length = G.dist a b) (conn : G.Connected) (k : ℕ) (hk : k ≤ p.length) :
    G.dist a (p.getVert k) = k ∧ G.dist (p.getVert k) b = p.length-k := by
  have left := G.dist_le (p.take k)
  have right := G.dist_le (p.drop k)
  rw [Walk.take_length, min_eq_left hk] at left
  rw [Walk.drop_length] at right
  have tri : G.dist a b ≤ G.dist a (p.getVert k) + G.dist (p.getVert k) b := conn.dist_triangle
  omega

private theorem geodesic_between {a b : V} (p : G.Walk a b) {i j : ℕ} (ij : i ≤ j) :
    G.dist (p.getVert i) (p.getVert j) ≤ j-i := by
  let seg := (p.drop i).take (j-i)
  have toJ : (p.drop i).getVert (j-i) = p.getVert j := by rw [Walk.drop_getVert, Nat.add_sub_of_le ij]
  have h := G.dist_le (seg.copy rfl toJ)
  simpa [seg] using h.trans (by simp [seg, Walk.take_length])

/-- Every unweighted tree satisfies the four-point inequality, including infinite
trees. Project the second pair onto the geodesic between the first pair. -/
theorem tree_dist_four_point (hT : G.IsTree) (a b c d : V) :
    G.dist a b + G.dist c d ≤
      max (G.dist a c + G.dist b d) (G.dist a d + G.dist b c) := by
  obtain ⟨p, hp, len⟩ := hT.connected.exists_path_of_dist a b
  let C := pathProjection hT p c
  let D := pathProjection hT p d
  obtain ⟨i, ci, il⟩ := Walk.mem_support_iff_exists_getVert.mp C.onPath
  obtain ⟨j, dj, jl⟩ := Walk.mem_support_iff_exists_getVert.mp D.onPath
  have lc := geodesic_position p len hT.connected i il
  have ld := geodesic_position p len hT.connected j jl
  rw [ci] at lc
  rw [dj] at ld
  have ca := C.distance hT hp p.start_mem_support
  have cb := C.distance hT hp p.end_mem_support
  have da := D.distance hT hp p.start_mem_support
  have db := D.distance hT hp p.end_mem_support
  rw [G.dist_comm (u := c) (v := a), G.dist_comm (u := C.point) (v := a)] at ca
  rw [G.dist_comm (u := d) (v := a), G.dist_comm (u := D.point) (v := a)] at da
  rw [G.dist_comm (u := c) (v := b)] at cb
  rw [G.dist_comm (u := d) (v := b)] at db
  have cArm := C.distance hT hp C.onPath
  have dArm := D.distance hT hp D.onPath
  simp only [G.dist_self, add_zero] at cArm dArm
  rw [G.dist_comm (u := d) (v := D.point)] at dArm
  have tri₁ : G.dist c d ≤ G.dist c C.point + G.dist C.point d := hT.connected.dist_triangle
  have tri₂ : G.dist C.point d ≤ G.dist C.point D.point + G.dist D.point d := hT.connected.dist_triangle
  rcases le_total i j with h | h
  · have mid := geodesic_between p h
    rw [ci,dj] at mid
    omega
  · have mid := geodesic_between p h
    rw [ci,dj, G.dist_comm (u := D.point) (v := C.point)] at mid
    omega

/-- Every integral distance along a geodesic is attained by a vertex. -/
theorem vertex_split (conn : G.Connected) (a b : V) (k : ℕ) (hk : k ≤ G.dist a b) :
    ∃ z, G.dist a z = k ∧ G.dist z b = G.dist a b - k := by
  obtain ⟨p, _, len⟩ := conn.exists_path_of_dist a b
  exact ⟨p.getVert k, by simpa [len] using geodesic_position p len conn k (len.symm ▸ hk)⟩

/-- In particular, a pair at even distance in any subdivision has a vertex
midpoint, with both distances exactly half the length. -/
theorem vertex_midpoint (conn : G.Connected) (a b : V) {k : ℕ} (even : G.dist a b = 2*k) :
    ∃ z, G.dist a z = k ∧ G.dist z b = k := by
  obtain ⟨z,l,r⟩ := vertex_split conn a b k (by omega)
  exact ⟨z,l,by omega⟩

/-- Integer ball gates on a tree, stated with addition to avoid truncated
subtraction when the basepoint already belongs to the ball. -/
theorem vertex_ball_gate (hT : G.IsTree) (base a : V) (R : ℕ) :
    ∃ z : V, G.dist z a ≤ R ∧ ∀ b : V, ∀ S : ℕ,
      G.dist base b+R ≤ G.dist base a+S → G.dist a b ≤ R+S → G.dist z b ≤ S := by
  by_cases h : G.dist base a ≤ R
  · exact ⟨base,h,fun _ _ hs _ => by omega⟩
  · have cap : R ≤ G.dist a base := by rw [G.dist_comm]; omega
    obtain ⟨z,az,zb⟩ := vertex_split hT.connected a base R cap
    refine ⟨z, by simpa [G.dist_comm (u := z) (v := a)] using az.le, ?_⟩
    intro b S score meet
    have f := tree_dist_four_point hT z b a base
    rw [G.dist_comm (u := z) (v := a), G.dist_comm (u := b) (v := a),
      G.dist_comm (u := b) (v := base), G.dist_comm (u := a) (v := base)] at f
    rw [G.dist_comm (u := a) (v := base)] at zb
    omega

#print axioms tree_dist_four_point
#print axioms vertex_midpoint
#print axioms vertex_ball_gate

open GraphBurningProbe

open Classical in
private noncomputable def edgeCost (G : SimpleGraph V) (e : Sym2 V) (weight : ℝ) (a b : V) : ℝ :=
  if (G.deleteEdges {e}).Reachable a b then 0 else weight

/-- Sum of the lengths of the edges separating a from b. On a tree these
are exactly the edges of its unique path, as shown below. -/
noncomputable def weightedPathDist (G : SimpleGraph V) [Fintype G.edgeSet]
    (w : Sym2 V → ℝ) (a b : V) : ℝ :=
  ∑ e ∈ G.edgeFinset, edgeCost G e (w e) a b

open Classical in
/-- The cut formula agrees with summing the actual edge lengths along any
simple path between its two endpoints. -/
theorem weightedPathDist_eq_sum [Fintype G.edgeSet] (hT : G.IsTree) (w : Sym2 V → ℝ)
    {a b : V} (p : G.Walk a b) (hp : p.IsPath) :
    weightedPathDist G w a b = ∑ e ∈ p.edges.toFinset, w e := by
  classical
  unfold weightedPathDist
  have sep (e : Sym2 V) : (G.deleteEdges {e}).Reachable a b ↔ e ∉ p.edges := by
    induction e using Sym2.inductionOn with
    | _ x y =>
      rw [SimpleGraph.reachable_deleteEdges_iff_exists_walk]
      constructor
      · rintro ⟨q,hq⟩
        have same : p = q.toPath.val := (hT.existsUnique_path a b).unique hp q.toPath.property
        exact fun h => hq (q.edges_toPath_subset_edges (same ▸ h))
      · exact fun h => ⟨p,h⟩
  simp only [edgeCost, sep, ite_not]
  rw [← Finset.sum_filter]
  congr 1
  ext e
  simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, List.mem_toFinset]
  exact ⟨And.right, fun he => ⟨p.edges_subset_edgeSet he,he⟩⟩

private theorem separated_strict {u v : V} (hT : G.IsTree) (uv : G.Adj u v)
    {a b c d : V} (ha : (cutForest G u v).Reachable u a) (hc : (cutForest G u v).Reachable u c)
    (hb : ¬ (cutForest G u v).Reachable u b) (hd : ¬ (cutForest G u v).Reachable u d) :
    G.dist a c + G.dist b d < G.dist a d + G.dist b c := by
  have ad := cut_dist_across hT uv ha hd
  have cb := cut_dist_across hT uv hc hb
  have lac : G.dist a c ≤ G.dist a u + G.dist u c := hT.connected.dist_triangle
  have lbd : G.dist b d ≤ G.dist b v + G.dist v d := hT.connected.dist_triangle
  rw [G.dist_comm (u := u) (v := c)] at lac
  rw [G.dist_comm (u := b) (v := v)] at lbd
  rw [G.dist_comm (u := b) (v := c)]
  omega

private theorem edgeCost_compare (hT : G.IsTree) {e : Sym2 V} (he : e ∈ G.edgeSet)
    {w : ℝ} (hw : 0 ≤ w) (a b c d : V)
    (compare : G.dist a d + G.dist b c ≤ G.dist a c + G.dist b d) :
    edgeCost G e w a b + edgeCost G e w c d ≤ edgeCost G e w a c + edgeCost G e w b d := by
  classical
  induction e using Sym2.inductionOn with
  | _ u v =>
    have uv : G.Adj u v := he
    let near := fun x => (cutForest G u v).Reachable u x
    have side (x y : V) : (cutForest G u v).Reachable x y ↔ (near x ↔ near y) := by
      constructor
      · exact fun h => ⟨fun hx => hx.trans h, fun hy => hy.trans h.symm⟩
      · intro h
        by_cases hx : near x
        · exact hx.symm.trans (h.mp hx)
        · have hy := mt h.mpr hx
          exact ((cut_reachable_endpoint hT uv x).resolve_left hx).symm.trans
            ((cut_reachable_endpoint hT uv y).resolve_left hy)
    change ((if (cutForest G u v).Reachable a b then 0 else w) +
      (if (cutForest G u v).Reachable c d then 0 else w)) ≤
      ((if (cutForest G u v).Reachable a c then 0 else w) +
      (if (cutForest G u v).Reachable b d then 0 else w))
    simp only [side]
    by_cases ha : near a <;> by_cases hb : near b <;>
      by_cases hc : near c <;> by_cases hd : near d <;> simp [ha,hb,hc,hd] <;>
      first | linarith | exact (not_lt_of_ge compare (separated_strict hT uv ha hc hb hd)).elim
            | have h := separated_strict hT uv hb hd ha hc
              
              omega

/-- A weighted finite tree satisfies the same four-point inequality for
every nonnegative choice of real edge lengths. A single comparison pairing,
selected using the unweighted graph distances, works edge by edge. -/
theorem weighted_path_four_point [Fintype G.edgeSet] (hT : G.IsTree)
    (w : Sym2 V → ℝ) (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) (a b c d : V) :
    weightedPathDist G w a b + weightedPathDist G w c d ≤
      max (weightedPathDist G w a c + weightedPathDist G w b d)
        (weightedPathDist G w a d + weightedPathDist G w b c) := by
  classical
  have one (a b c d : V) (compare : G.dist a d + G.dist b c ≤ G.dist a c + G.dist b d) :
      weightedPathDist G w a b + weightedPathDist G w c d ≤
        weightedPathDist G w a c + weightedPathDist G w b d := by
    unfold weightedPathDist
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun e he => edgeCost_compare hT (G.mem_edgeFinset.mp he)
      (hw e (G.mem_edgeFinset.mp he)) _ _ _ _ compare
  rcases le_total (G.dist a d+G.dist b c) (G.dist a c+G.dist b d) with h | h
  · exact (one a b c d h).trans (le_max_left _ _)
  · have symm : weightedPathDist G w c d = weightedPathDist G w d c := by
      unfold weightedPathDist
      apply Finset.sum_congr rfl
      intro e _
      simp only [edgeCost, SimpleGraph.reachable_comm (u := c) (v := d)]
    rw [symm]
    exact (one a b d c h).trans (le_max_right _ _)

#print axioms weightedPathDist_eq_sum
#print axioms weighted_path_four_point

end GraphBurning.TreeFourPoint
