import BurningBranchHeight
import BurningTwoBalls

namespace GraphBurning
namespace RootedLimb

open SimpleGraph Finset GraphBurningProbe

variable {V : Type*} {T : SimpleGraph V}

/-- The intersection of a ball about each end of a tree path lies in the
ball at the specified coordinate along that path. -/
theorem ball_on_path {a b x : V} (tree : T.IsTree) {p : T.Walk a b}
    (hp : p.IsPath) {k r : ℕ} (hk : k ≤ p.length)
    (nearStart : T.dist a x ≤ k + r) (nearEnd : T.dist x b + k ≤ p.length + r) :
    T.dist (p.getVert k) x ≤ r := by
  let arm := pathProjection tree p x
  obtain ⟨j, hj, bound⟩ := Walk.mem_support_iff_exists_getVert.mp arm.onPath
  have front := arm.distance tree hp p.start_mem_support
  have back := arm.distance tree hp p.end_mem_support
  have middle := arm.distance tree hp (p.getVert_mem_support k)
  have left : T.dist a arm.point = j := by
    rw [← hj]
    simpa using distance_getVert_of_le tree hp (Nat.zero_le j) bound
  have right : T.dist arm.point b = p.length-j := by
    rw [← hj]
    simpa using distance_getVert_of_le tree hp bound (le_refl _)
  rw [T.dist_comm (u := x) (v := a), T.dist_comm (u := arm.point) (v := a),left] at front
  rw [right] at back
  rw [T.dist_comm (u := x) (v := p.getVert k), ← congrArg (fun v => T.dist v (p.getVert k)) hj] at middle
  rcases le_total j k with h | h
  · rw [distance_getVert_of_le tree hp h hk] at middle
    omega
  · rw [T.dist_comm (u := p.getVert j) (v := p.getVert k),
      distance_getVert_of_le tree hp h bound] at middle
    omega

private theorem distance_le_edges [Fintype V] (tree : T.IsTree) (x y : V) :
    T.dist x y ≤ T.edgeSet.ncard :=
  (dist_le_branchHeight T x y).trans (branchHeight_le_edges tree x)

/-- Centering on a deepest root path at depth (height − R) covers the
entire limb whenever it has at most twice R edges. -/
theorem main_center [Fintype V] (tree : T.IsTree) (root : V) (R : ℕ)
    (size : T.edgeSet.ncard ≤ 2*R) :
    ∃ c : V, T.dist root c = branchHeight T root - R ∧ ∀ x, T.dist c x ≤ R := by
  obtain ⟨tip, ht⟩ := exists_dist_eq_branchHeight T root
  obtain ⟨p, hp, len⟩ := tree.connected.exists_path_of_dist root tip
  have height := len.trans ht
  by_cases small : branchHeight T root ≤ R
  · exact ⟨root,by simp [Nat.sub_eq_zero_of_le small],fun x =>
      (dist_le_branchHeight T root x).trans small⟩
  let k := p.length-R
  have hk : k ≤ p.length := Nat.sub_le _ _
  refine ⟨p.getVert k,?_,fun x => ball_on_path tree hp hk ?_ ?_⟩
  · have rootCoord := distance_getVert_of_le tree hp (Nat.zero_le k) hk
    simpa [k,height] using rootCoord
  · have h := dist_le_branchHeight T root x
    dsimp [k]
    omega
  · have h := distance_le_edges tree x tip
    dsimp [k]
    omega

/-- If all vertices of a rooted limb are within radius R of a center
c, the same ball reaches this far through the hub into other limbs.
The metric may be any connected ambient graph, and mapping the limb
into it need only decrease distances. -/
theorem covered_through_hub {W : Type*} {G : SimpleGraph W} (conn : G.Connected)
    {c hub x : W} {R shift : ℕ} (reach : G.dist c hub ≤ shift)
    (shiftBound : shift ≤ R) (nearHub : G.dist hub x ≤ R-shift) :
    G.dist c x ≤ R := by
  have h : G.dist c x ≤ G.dist c hub + G.dist hub x := conn.dist_triangle
  omega


/-- The three pairwise distances of vertices in a tree have sum at most
twice the number of edges. Their three joining paths traverse each
edge of their common subtree twice. -/
theorem three_distances_le [Fintype V] (tree : T.IsTree) (a b x : V) :
    T.dist a b + T.dist a x + T.dist x b ≤ 2*T.edgeSet.ncard := by
  classical
  letI := Fintype.ofFinite T.edgeSet
  obtain ⟨p,hp,len⟩ := tree.connected.exists_path_of_dist a b
  let q := pathProjection tree p x
  have disj : List.Disjoint p.edges q.arm.edges := by
    apply List.disjoint_left.mpr
    intro e he he'
    induction e using Sym2.ind with
    | _ u v =>
      have hu := q.meet u (q.arm.fst_mem_support_of_mem_edges he') (p.fst_mem_support_of_mem_edges he)
      have hv := q.meet v (q.arm.snd_mem_support_of_mem_edges he') (p.snd_mem_support_of_mem_edges he)
      exact (p.adj_of_mem_edges he).ne (hu.trans hv.symm)
  have nodup := List.nodup_append'.mpr ⟨hp.edges_nodup,q.isPath.edges_nodup,disj⟩
  have subset : (p.edges ++ q.arm.edges).toFinset ⊆ T.edgeFinset := by
    intro e he
    exact mem_edgeFinset.mpr ((List.mem_append.mp (List.mem_toFinset.mp he)).elim
      (fun h => p.edges_subset_edgeSet h) (fun h => q.arm.edges_subset_edgeSet h))
  have count := Finset.card_le_card subset
  rw [List.toFinset_card_of_nodup nodup,List.length_append,Walk.length_edges,Walk.length_edges,
    ← Set.ncard_coe_finset,coe_edgeFinset] at count
  obtain ⟨j,hj,bound⟩ := Walk.mem_support_iff_exists_getVert.mp q.onPath
  have front := q.distance tree hp p.start_mem_support
  have back := q.distance tree hp p.end_mem_support
  have left : T.dist a q.point = j := by
    rw [← hj]
    simpa using distance_getVert_of_le tree hp (Nat.zero_le j) bound
  have right : T.dist q.point b = p.length-j := by
    rw [← hj]
    simpa using distance_getVert_of_le tree hp bound (le_refl _)
  rw [T.dist_comm (u := x) (v := a), T.dist_comm (u := q.point) (v := a),left] at front
  rw [right] at back
  omega

/-- A ball at depth (height − r) covers every vertex beyond depth t
when the height, the discarded depth, and the radius account for twice
the edge count. -/
theorem tail_center [Fintype V] (tree : T.IsTree) (root : V) (t r : ℕ)
    (budget : t < branchHeight T root →
      2*T.edgeSet.ncard ≤ branchHeight T root + t + 1 + 2*r) :
    ∃ c : V, ∀ x, t < T.dist root x → T.dist c x ≤ r := by
  obtain ⟨tip,ht⟩ := exists_dist_eq_branchHeight T root
  obtain ⟨p,hp,len⟩ := tree.connected.exists_path_of_dist root tip
  have height := len.trans ht
  by_cases small : branchHeight T root ≤ r
  · exact ⟨root,fun x _ => (dist_le_branchHeight T root x).trans small⟩
  let k := p.length-r
  have hk : k ≤ p.length := Nat.sub_le _ _
  refine ⟨p.getVert k,fun x off => ball_on_path tree hp hk ?_ ?_⟩
  · have h := dist_le_branchHeight T root x
    dsimp [k]
    omega
  · have hx := dist_le_branchHeight T root x
    have perimeter := three_distances_le tree root tip x
    have cap := budget (off.trans_le hx)
    dsimp [k]
    omega

/-- A radius E−R ball covers the part of any other limb that the main
ball need not reach. Here H is the minimum limb height, E counts the
edges of this particular limb, and R−(H−R) is the guaranteed depth
the main ball reaches through the hub. -/
theorem auxiliary_center [Fintype V] (tree : T.IsTree) (root : V) {H R : ℕ}
    (minimal : H ≤ branchHeight T root) :
    ∃ c : V, ∀ x, R-(H-R) < T.dist root x → T.dist c x ≤ T.edgeSet.ncard-R := by
  apply tail_center tree
  intro nonemptyTail
  omega

private theorem hom_dist_le {W : Type*} {G : SimpleGraph W} (tree : T.IsTree)
    (f : T →g G) (x y : V) : G.dist (f x) (f y) ≤ T.dist x y := by
  obtain ⟨p,_,len⟩ := tree.connected.exists_path_of_dist x y
  simpa only [Walk.length_map,len] using SimpleGraph.dist_le (p.map f)

/-- Cover a near-star with a radius-(M−i) main ball and one auxiliary
ball of radius i+3t on every limb other than the selected limb.  The
main ball covers the entire central subtree and the selected limb.
Each limb has at most M+t edges and height at least M−t.  Only the
distance bound t inside the central subtree is needed. -/
theorem near_star_cover {I W : Type*} {G : SimpleGraph W} (conn : G.Connected)
    {A : I → Type*} [∀ j, Fintype (A j)] (U : ∀ j, SimpleGraph (A j))
    (trees : ∀ j, (U j).IsTree) (root : ∀ j, A j) (attach : ∀ j, U j →g G)
    (first : I) (core : Set W) {M i t : ℕ} (rank : 2*i+2*t ≤ M)
    (rootCore : ∀ j, attach j (root j) ∈ core)
    (central : ∀ x ∈ core, G.dist (attach first (root first)) x ≤ t)
    (size : ∀ j, (U j).edgeSet.ncard ≤ M+t)
    (tall : ∀ j, M ≤ branchHeight (U j) (root j)+t) :
    ∃ c : W, ∃ aux : I → W,
      G.dist c (attach first (root first)) ≤ i+t ∧
      (∀ x ∈ core, G.dist c x ≤ M-i) ∧
      (∀ x, G.dist c (attach first x) ≤ M-i) ∧
      ∀ j, ∀ x, G.dist c (attach j x) ≤ M-i ∨ G.dist (aux j) (attach j x) ≤ i+3*t := by
  have firstSize := size first
  obtain ⟨z,depth,main⟩ := main_center (trees first) (root first) (M-i) (by omega)
  let c := attach first z
  have nearRoot : G.dist c (attach first (root first)) ≤ i+t := by
    have h := hom_dist_le (trees first) (attach first) z (root first)
    rw [(U first).dist_comm (u := z) (v := root first), depth] at h
    have ht := branchHeight_le_edges (trees first) (root first)
    exact h.trans (by omega)
  have toCore (x : W) (hx : x ∈ core) : G.dist c x ≤ i+2*t := by
    have h : G.dist c x ≤ G.dist c (attach first (root first)) +
        G.dist (attach first (root first)) x := conn.dist_triangle
    have hcore := central x hx
    omega
  let d := M-(2*i+2*t)
  have outer (j : I) := tail_center (trees j) (root j) d (i+3*t) (by
    intro _
    have a := tall j
    have b := size j
    dsimp [d]
    omega)
  choose aux outside using outer
  refine ⟨c,fun j => attach j (aux j),nearRoot,fun x hx => (toCore x hx).trans (by omega),
    fun x => (hom_dist_le (trees first) (attach first) z x).trans (main x),?_⟩
  intro j x
  by_cases deep : d < (U j).dist (root j) x
  · exact Or.inr ((hom_dist_le (trees j) (attach j) _ x).trans (outside j x deep))
  · apply Or.inl
    have through := toCore _ (rootCore j)
    have inner := hom_dist_le (trees j) (attach j) (root j) x
    have triangle : G.dist c (attach j x) ≤ G.dist c (attach j (root j)) +
        G.dist (attach j (root j)) (attach j x) := conn.dist_triangle
    dsimp [d] at deep
    omega

/-- The common-hub construction with the exact auxiliary radius for
each limb. Select a limb of minimum height. Its main ball covers it
completely, and an auxiliary radius E_j−R suffices on every other
limb. -/
theorem common_hub_cover {I W : Type*} {G : SimpleGraph W} (conn : G.Connected)
    {A : I → Type*} [∀ j, Fintype (A j)] (U : ∀ j, SimpleGraph (A j))
    (trees : ∀ j, (U j).IsTree) (root : ∀ j, A j) (attach : ∀ j, U j →g G)
    (hub : W) (sameRoot : ∀ j, attach j (root j) = hub) (first : I) (R : ℕ)
    (minimal : ∀ j, branchHeight (U first) (root first) ≤ branchHeight (U j) (root j))
    (size : (U first).edgeSet.ncard ≤ 2*R) :
    ∃ c : W, ∃ aux : I → W,
      G.dist c hub ≤ branchHeight (U first) (root first)-R ∧
      (∀ x, G.dist c (attach first x) ≤ R) ∧
      ∀ j, ∀ x, G.dist c (attach j x) ≤ R ∨
        G.dist (aux j) (attach j x) ≤ (U j).edgeSet.ncard-R := by
  obtain ⟨z,depth,main⟩ := main_center (trees first) (root first) R size
  let H := branchHeight (U first) (root first)
  let c := attach first z
  have shift : G.dist c hub ≤ H-R := by
    have h := hom_dist_le (trees first) (attach first) z (root first)
    rw [sameRoot, (U first).dist_comm (u := z) (v := root first),depth] at h
    exact h
  have outer (j : I) := auxiliary_center (trees j) (root j) (R := R) (minimal j)
  choose aux outside using outer
  refine ⟨c,fun j => attach j (aux j),shift,
    fun x => (hom_dist_le (trees first) (attach first) z x).trans (main x),?_⟩
  intro j x
  by_cases deep : R-(H-R) < (U j).dist (root j) x
  · exact Or.inr ((hom_dist_le (trees j) (attach j) _ x).trans (outside j x deep))
  · have small : H ≤ 2*R := (branchHeight_le_edges (trees first) (root first)).trans size
    have h := hom_dist_le (trees j) (attach j) (root j) x
    rw [sameRoot] at h
    exact Or.inl (covered_through_hub conn shift (by omega) (h.trans (by omega)))

/-- Once a residual subtree has at most 2F−1 edges, labels F−1 and 0
cover it. The zero-radius ball repairs at most one vertex. -/
theorem zero_repair [Fintype V] (tree : T.IsTree) {F : ℕ} (positive : 1 ≤ F)
    (small : T.edgeSet.ncard ≤ 2*F-1) :
    ∃ c z : V, ∀ x, T.dist c x ≤ F-1 ∨ x = z := by
  obtain ⟨c,z,h⟩ := two_balls_cover_tree tree (r := F-1) (s := 0) (Nat.zero_le _) (by omega) (by omega)
  refine ⟨c,z,fun x => (h x).imp_right fun hzx => ?_⟩
  exact (tree.connected.dist_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hzx)).symm

end RootedLimb
end GraphBurning
