import BurningForestSpines
import BurningTreePieces

namespace GraphBurningProbe.SparseSpineLayout

open SimpleGraph Finset
open scoped BigOperators

variable {V : Type*} {G : SimpleGraph V} {cut : Finset (Sym2 V)} {M h : ℕ}

private theorem component_tree (tree : G.IsTree) (C : CutComponent G cut) : C.toSimpleGraph.IsTree :=
  (tree.isAcyclic.comap (Hom.ofLE (G.deleteEdges_le _))
    Function.injective_id).isTree_connectedComponent C

theorem getVert_injective_on_path (L : SparseSpineLayout G cut M h) (tree : G.IsTree)
    {C : CutComponent G cut} {a b : ℕ} (ha : a ≤ (L.path C).length) (hb : b ≤ (L.path C).length)
    (eq : (L.path C).getVert a = (L.path C).getVert b) : a = b := by
  rcases le_total a b with hab | hba
  · have d := GraphBurning.distance_getVert_of_le (component_tree tree C) (L.isPath C) hab hb
    rw [eq, C.toSimpleGraph.dist_self] at d
    omega
  · have d := GraphBurning.distance_getVert_of_le (component_tree tree C) (L.isPath C) hba ha
    rw [← eq, C.toSimpleGraph.dist_self] at d
    omega

theorem projection_getVert (L : SparseSpineLayout G cut M h) (tree : G.IsTree)
    (C : CutComponent G cut) {j : ℕ} (hj : j ≤ (L.path C).length) :
    L.projection C ((L.path C).getVert j) = j := by
  let x := (L.path C).getVert j
  have d := L.projection_gate C x x ((L.path C).getVert_mem_support j)
  rw [C.toSimpleGraph.dist_self] at d
  have eq := (component_tree tree C).connected.dist_eq_zero_iff.mp
    (by omega : C.toSimpleGraph.dist x ((L.path C).getVert (L.projection C x)) = 0)
  exact L.getVert_injective_on_path tree (L.projection_le C x) hj eq.symm

private theorem actual_projection (L : SparseSpineLayout G cut M h) (tree : G.IsTree)
    (C : CutComponent G cut) (x : C) :
    (GraphBurning.pathProjection (component_tree tree C) (L.path C) x).point =
      (L.path C).getVert (L.projection C x) := by
  refine GraphBurning.PathProjection.point_eq_of_distance (component_tree tree C) (L.isPath C) _
    ((L.path C).getVert_mem_support _) ?_
  exact L.projection_gate C x

/-- An edge joining distinct fibers is a consecutive edge of the diameter path. -/
theorem edge_of_distinct_projections (L : SparseSpineLayout G cut M h) (tree : G.IsTree)
    {C : CutComponent G cut} {x y : C} (adj : C.toSimpleGraph.Adj x y)
    (different : L.projection C x ≠ L.projection C y) :
    x = (L.path C).getVert (L.projection C x) ∧ y = (L.path C).getVert (L.projection C y) ∧
      (L.projection C x+1 = L.projection C y ∨ L.projection C y+1 = L.projection C x) := by
  let px := GraphBurning.pathProjection (component_tree tree C) (L.path C) x
  let py := GraphBurning.pathProjection (component_tree tree C) (L.path C) y
  have ex : px.point = (L.path C).getVert (L.projection C x) := L.actual_projection tree C x
  have ey : py.point = (L.path C).getVert (L.projection C y) := L.actual_projection tree C y
  have ne : px.point ≠ py.point := by
    rw [ex, ey]
    exact fun eq => different (L.getVert_injective_on_path tree
      (L.projection_le C x) (L.projection_le C y) eq)
  have dist := GraphBurning.dist_of_distinct_projections (component_tree tree C) (L.isPath C) px py ne
  rw [dist_eq_one_iff_adj.mpr adj] at dist
  have pos : 0 < C.toSimpleGraph.dist px.point py.point :=
    (component_tree tree C).connected.pos_dist_of_ne ne
  have hx : x = px.point := (component_tree tree C).connected.dist_eq_zero_iff.mp (by omega)
  have hy : py.point = y := (component_tree tree C).connected.dist_eq_zero_iff.mp (by omega)
  refine ⟨hx.trans ex, hy.symm.trans ey, ?_⟩
  have one : C.toSimpleGraph.dist px.point py.point = 1 := by omega
  rw [ex,ey] at one
  rcases le_total (L.projection C x) (L.projection C y) with hab | hba
  · rw [GraphBurning.distance_getVert_of_le (component_tree tree C) (L.isPath C)
      hab (L.projection_le C y)] at one
    exact Or.inl (by omega)
  · rw [C.toSimpleGraph.dist_comm,
      GraphBurning.distance_getVert_of_le (component_tree tree C) (L.isPath C)
        hba (L.projection_le C x)] at one
    exact Or.inr (by omega)

/-- Every attachment is connected to its root through its own fiber, with
    the same height bound as in the forest after the tripod cut. -/
theorem fiber_path (L : SparseSpineLayout G cut M h) (tree : G.IsTree)
    (C : CutComponent G cut) (x : C) :
    ∃ p : C.toSimpleGraph.Walk x ((L.path C).getVert (L.projection C x)),
      p.IsPath ∧ p.length ≤ h ∧ ∀ y ∈ p.support, L.projection C y = L.projection C x := by
  let px := GraphBurning.pathProjection (component_tree tree C) (L.path C) x
  have eq : px.point = (L.path C).getVert (L.projection C x) := L.actual_projection tree C x
  have d := px.distance (component_tree tree C) (L.isPath C) px.onPath
  rw [C.toSimpleGraph.dist_self, Nat.add_zero] at d
  have len : px.arm.length ≤ h := by
    rw [← d, eq]
    exact L.projection_dist C x
  refine ⟨px.arm.copy rfl eq, by simpa using px.isPath,
    by simpa only [Walk.length_copy] using len, ?_⟩
  intro y hy
  have yOn : y ∈ px.arm.support := by simpa using hy
  let py := GraphBurning.pathProjection (component_tree tree C) (L.path C) y
  have same := GraphBurning.PathProjection.point_eq_on_arm
    (component_tree tree C) (L.isPath C) px py yOn
  rw [show py.point = (L.path C).getVert (L.projection C y) from L.actual_projection tree C y, eq] at same
  exact L.getVert_injective_on_path tree (L.projection_le C y) (L.projection_le C x) same

private theorem induced_walk_length {W : Type*} {H : SimpleGraph W} {s : Set W}
    {a b : W} (p : H.Walk a b) (hp : ∀ x ∈ p.support, x ∈ s) :
    (p.induce s hp).length = p.length := by
  calc
    _ = ((p.induce s hp).map (Embedding.induce s).toHom).length := (Walk.length_map _ _).symm
    _ = _ := congrArg (fun q : H.Walk a b => q.length) (Walk.map_induce p hp)

/-- The graph on a projection fiber, including its root. -/
def branchGraph (L : SparseSpineLayout G cut M h) (C : CutComponent G cut) (j : ℕ) :
    SimpleGraph {x : C // L.projection C x = j} :=
  C.toSimpleGraph.induce {x | L.projection C x = j}

/-- Each fiber that meets the diameter path is a tree of height at most h. -/
theorem branchGraph_isTree_and_height (L : SparseSpineLayout G cut M h) (tree : G.IsTree)
    (C : CutComponent G cut) {j : ℕ} (hj : j ≤ (L.path C).length) :
    (L.branchGraph C j).IsTree ∧
      ∃ root : {x : C // L.projection C x = j}, root.val = (L.path C).getVert j ∧
        ∀ x, (L.branchGraph C j).dist root x ≤ h := by
  let root : {x : C // L.projection C x = j} := ⟨(L.path C).getVert j,L.projection_getVert tree C hj⟩
  have cover (x : {x : C // L.projection C x = j}) :
      ∃ p : (L.branchGraph C j).Walk x root, p.length ≤ h := by
    obtain ⟨p, _, len, fiber⟩ := L.fiber_path tree C x.val
    have sub (y : C) (hy : y ∈ p.support) : y ∈ {x | L.projection C x = j} :=
      (fiber y hy).trans x.property
    have last : (⟨(L.path C).getVert (L.projection C x.val), sub _ p.end_mem_support⟩ :
        {x : C // L.projection C x = j}) = root :=
      Subtype.ext (congrArg (L.path C).getVert x.property)
    refine ⟨(p.induce _ sub).copy (Subtype.ext rfl) last, ?_⟩
    exact (Walk.length_copy _ _ _).trans_le ((induced_walk_length p sub).trans_le len)
  have conn : (L.branchGraph C j).Connected := by
    rw [connected_iff_exists_forall_reachable]
    exact ⟨root,fun x => by obtain ⟨p,_⟩ := cover x; exact ⟨p.reverse⟩⟩
  refine ⟨⟨conn,(component_tree tree C).isAcyclic.induce _⟩,root,rfl,fun x => ?_⟩
  obtain ⟨p,len⟩ := cover x
  exact ((L.branchGraph C j).dist_le p.reverse).trans (by simpa using len)

/-- Vertices whose projections lie strictly inside a retained spine are
    removed, leaving both path endpoints in the remainder. -/
def remainderVertices (L : SparseSpineLayout G cut M h) : Set V :=
  {v | let C := (G.deleteEdges (↑cut : Set (Sym2 V))).connectedComponentMk v
       let x : C := ⟨v,ConnectedComponent.connectedComponentMk_mem⟩
       ∀ i ∈ L.kept C, L.projection C x ≤ L.left C i ∨ L.right C i ≤ L.projection C x}

theorem mem_remainderVertices_iff (L : SparseSpineLayout G cut M h)
    (C : CutComponent G cut) (x : C) :
    (x.val ∈ L.remainderVertices) ↔
      ∀ i ∈ L.kept C, L.projection C x ≤ L.left C i ∨ L.right C i ≤ L.projection C x := by
  obtain ⟨v,hv⟩ := x
  have eq : (G.deleteEdges (↑cut : Set (Sym2 V))).connectedComponentMk v = C := hv
  cases eq
  rfl

theorem cut_endpoint_in_remainder (L : SparseSpineLayout G cut M h)
    {e : Sym2 V} (he : e ∈ cut) {v : V} (hv : v ∈ e) : v ∈ L.remainderVertices := by
  let C := (G.deleteEdges (↑cut : Set (Sym2 V))).connectedComponentMk v
  let x : C := ⟨v,ConnectedComponent.connectedComponentMk_mem⟩
  apply (L.mem_remainderVertices_iff C x).mpr
  intro i hi
  have ends := L.avoids C i hi e he x hv
  omega

#print axioms edge_of_distinct_projections
#print axioms fiber_path
#print axioms branchGraph_isTree_and_height


theorem padding_vertex_retained (L : SparseSpineLayout G cut M h) (tree : G.IsTree)
    (C : CutComponent G cut) {i : Fin (L.n C)} (hi : i ∈ L.kept C) {j : ℕ}
    (near : (L.left C i-2*M ≤ j ∧ j ≤ L.left C i) ∨
      (L.right C i ≤ j ∧ j ≤ L.right C i+2*M)) :
    ((L.path C).getVert j : V) ∈ L.remainderVertices := by
  have frame := L.within C i hi
  have left : L.left C i-2*M ≤ j := by rcases near with a | b <;> omega
  have right : j ≤ L.right C i+2*M := by rcases near with a | b <;> omega
  have inside : j ≤ (L.path C).length := right.trans frame.2.2
  apply (L.mem_remainderVertices_iff C ((L.path C).getVert j)).mpr
  rw [L.projection_getVert tree C inside]
  intro k hk
  rcases lt_trichotomy i k with hlt | heq | hgt
  · have gap := L.disjoint C i k hi hk hlt
    exact Or.inl (by omega)
  · subst k
    rcases near with a | b
    · exact Or.inl a.2
    · exact Or.inr b.1
  · have gap := L.disjoint C k i hk hi hgt
    exact Or.inr (by omega)

def remainderGraph (L : SparseSpineLayout G cut M h) : SimpleGraph L.remainderVertices :=
  G.induce L.remainderVertices

/-- An edge leaving the retained vertices starts at a spine endpoint. -/
theorem exits_at_endpoint (L : SparseSpineLayout G cut M h) (tree : G.IsTree)
    {u v : V} (out : u ∈ L.remainderVertices) (inside : v ∉ L.remainderVertices)
    (adj : G.Adj u v) :
    ∃ (C : CutComponent G cut) (i : Fin (L.n C)), i ∈ L.kept C ∧
      (u = ((L.path C).getVert (L.left C i) : V) ∨
        u = ((L.path C).getVert (L.right C i) : V)) := by
  classical
  let H := G.deleteEdges (↑cut : Set (Sym2 V))
  have hadj : H.Adj u v := deleteEdges_adj.mpr ⟨adj,
    fun he => inside (L.cut_endpoint_in_remainder he (Sym2.mem_mk_right u v))⟩
  let C := H.connectedComponentMk v
  let y : C := ⟨v,ConnectedComponent.connectedComponentMk_mem⟩
  let x : C := ⟨u,C.mem_supp_of_adj_mem_supp y.property hadj.symm⟩
  have existsInterval : ∃ i ∈ L.kept C, L.left C i < L.projection C y ∧
      L.projection C y < L.right C i := by
    have bad := mt (L.mem_remainderVertices_iff C y).mpr inside
    push Not at bad
    exact bad
  obtain ⟨i,hi,lo,high⟩ := existsInterval
  have hx := (L.mem_remainderVertices_iff C x).mp out i hi
  have edge : C.toSimpleGraph.Adj x y := hadj
  obtain ⟨uPos, _, step⟩ := L.edge_of_distinct_projections tree edge (by
    intro equal
    rcases hx with ha | hb <;> omega)
  refine ⟨C,i,hi,?_⟩
  rcases hx with hx | hx
  · have equal : L.projection C x = L.left C i := by omega
    exact Or.inl (congrArg Subtype.val (uPos.trans (by rw [equal])))
  · have equal : L.projection C x = L.right C i := by omega
    exact Or.inr (congrArg Subtype.val (uPos.trans (by rw [equal])))

private theorem retained_path_segment (L : SparseSpineLayout G cut M h)
    (C : CutComponent G cut) {s t : ℕ} (hs : s ≤ t) (ht : t ≤ (L.path C).length)
    (retained : ∀ j, s ≤ j → j ≤ t → ((L.path C).getVert j : V) ∈ L.remainderVertices) :
    ∃ p : L.remainderGraph.Walk
      ⟨((L.path C).getVert s : V),retained s le_rfl hs⟩
      ⟨((L.path C).getVert t : V),retained t hs le_rfl⟩,
      p.IsPath ∧ p.length = t-s := by
  let full := L.path C
  let w := (full.drop s).take (t-s)
  have hwlen : w.length = t-s := by
    have fullLen : t ≤ full.length := ht
    dsimp [w]
    rw [Walk.take_length, Walk.drop_length, min_eq_left (by omega)]
  have wlast : (full.drop s).getVert (t-s) = full.getVert t := by
    rw [Walk.drop_getVert, Nat.add_sub_of_le hs]
  have wpath := Walk.isPath_of_isSubwalk (((full.drop s).isSubwalk_take (t-s)).trans
    (full.isSubwalk_drop s)) (L.isPath C)
  let incl : C.toSimpleGraph →g G :=
    (Hom.ofLE (G.deleteEdges_le (↑cut : Set (Sym2 V)))).comp C.toSimpleGraph_hom
  let p := (w.copy rfl wlast).map incl
  have inside (x : V) (hx : x ∈ p.support) : x ∈ L.remainderVertices := by
    change x ∈ ((w.copy rfl wlast).map incl).support at hx
    rw [Walk.support_map, List.mem_map] at hx
    obtain ⟨z,hz,rfl⟩ := hx
    rw [Walk.support_copy] at hz
    obtain ⟨i,hi,ilen⟩ := Walk.mem_support_iff_exists_getVert.mp hz
    have ile : i ≤ t-s := hwlen ▸ ilen
    have coord : w.getVert i = full.getVert (s+i) := by
      dsimp only [w]
      rw [Walk.take_getVert, min_eq_right ile, Walk.drop_getVert]
    rw [coord] at hi
    exact hi ▸ retained (s+i) (by omega) (by omega)
  let q := p.induce L.remainderVertices inside
  have mapq := Walk.map_induce p inside
  have hp : p.IsPath := (by simpa using wpath : (w.copy rfl wlast).IsPath).map
    (show Function.Injective incl from Subtype.val_injective)
  have hq : q.IsPath := Walk.IsPath.of_map (by rwa [mapq])
  have length : q.length = t-s := by
    calc
      q.length = p.length := induced_walk_length p inside
      _ = t-s := by simp [p,hwlen]
  exact ⟨q,hq,length⟩

private theorem exists_retained_exit {S : Set V} {a b : V} (p : G.Walk a b)
    (ha : a ∈ S) (hb : b ∉ S) :
    ∃ (u : S) (v : V), v ∉ S ∧ G.Adj u.val v ∧ (G.induce S).Reachable ⟨a,ha⟩ u := by
  classical
  induction p with
  | nil => exact (hb ha).elim
  | @cons a c b adj tail ih =>
    by_cases hc : c ∈ S
    · obtain ⟨u,v,hv,edge,reach⟩ := ih hc hb
      have step : (G.induce S).Adj ⟨a,ha⟩ ⟨c,hc⟩ := adj
      exact ⟨u,v,hv,edge,step.reachable.trans reach⟩
    · exact ⟨⟨a,ha⟩,c,hc,adj,Reachable.refl _⟩

private theorem reachable_padding (L : SparseSpineLayout G cut M h) (tree : G.IsTree)
    {u v : V} (out : u ∈ L.remainderVertices) (inside : v ∉ L.remainderVertices)
    (adj : G.Adj u v) :
    ∃ w : L.remainderVertices, ∃ p : L.remainderGraph.Walk ⟨u,out⟩ w,
      p.IsPath ∧ p.length = 2*M := by
  obtain ⟨C,i,hi,side⟩ := L.exits_at_endpoint tree out inside adj
  have frame := L.within C i hi
  rcases side with left | right
  · have range : ∀ j, L.left C i-2*M ≤ j → j ≤ L.left C i →
        ((L.path C).getVert j : V) ∈ L.remainderVertices :=
      fun j hj₁ hj₂ => L.padding_vertex_retained tree C hi (Or.inl ⟨hj₁,hj₂⟩)
    obtain ⟨p,hp,plen⟩ := L.retained_path_segment C (Nat.sub_le _ _)
      (by omega : L.left C i ≤ (L.path C).length) range
    let eq : (⟨((L.path C).getVert (L.left C i) : V), range _ (Nat.sub_le _ _) le_rfl⟩ :
      L.remainderVertices) = ⟨u,out⟩ := Subtype.ext left.symm
    exact ⟨_,p.reverse.copy eq rfl,by simpa using hp.reverse,by
      rw [Walk.length_copy, Walk.length_reverse,plen]
      omega⟩
  · have range : ∀ j, L.right C i ≤ j → j ≤ L.right C i+2*M →
        ((L.path C).getVert j : V) ∈ L.remainderVertices :=
      fun j hj₁ hj₂ => L.padding_vertex_retained tree C hi (Or.inr ⟨hj₁,hj₂⟩)
    have sized : L.right C i ≤ L.right C i+2*M := Nat.le_add_right _ _
    obtain ⟨p,hp,plen⟩ := L.retained_path_segment C sized frame.2.2 range
    let eq : (⟨((L.path C).getVert (L.right C i) : V),range _ le_rfl sized⟩ :
      L.remainderVertices) = ⟨u,out⟩ := Subtype.ext right.symm
    exact ⟨_,p.copy eq rfl,by simpa using hp,by
      rw [Walk.length_copy, plen]
      omega⟩

/-- Every component left over after removing strict spine interiors
    contains a path of length 2M adjacent to a spine endpoint. -/
theorem remainder_component_contains_padding (L : SparseSpineLayout G cut M h)
    (tree : G.IsTree) (Mpos : 0 < M)
    (nonemptySpines : ∃ C : CutComponent G cut, (L.kept C).Nonempty)
    (R : L.remainderGraph.ConnectedComponent) :
    ∃ (a b : R) (p : R.toSimpleGraph.Walk a b), p.IsPath ∧ p.length = 2*M := by
  classical
  obtain ⟨C,i,hi⟩ := nonemptySpines
  have frame := L.within C i hi
  let j := L.left C i+1
  let z := (L.path C).getVert j
  have z_inside : (z : V) ∉ L.remainderVertices := by
    intro kept
    have out := (L.mem_remainderVertices_iff C z).mp kept i hi
    rw [show L.projection C z = j from L.projection_getVert tree C (by dsimp [j]; omega)] at out
    dsimp [j] at out
    omega
  let x : R := Classical.choice R.connected_toSimpleGraph.nonempty
  let walk := (tree.connected (x.val : V) (z : V)).some
  obtain ⟨u,v,hv,edge,reach⟩ := exists_retained_exit walk x.val.property z_inside
  obtain ⟨w,p,hp,plen⟩ := L.reachable_padding tree u.property hv edge
  have support (y : L.remainderVertices) (hy : y ∈ p.support) : y ∈ R.supp := by
    have rxy : L.remainderGraph.Reachable x.val y :=
      reach.trans ⟨p.takeUntil y hy⟩
    exact (ConnectedComponent.sound rxy).symm.trans x.property
  let q := p.induce R.supp support
  have qmap := Walk.map_induce p support
  have qpath : q.IsPath := Walk.IsPath.of_map (by rwa [qmap])
  have qlen : q.length = 2*M := (induced_walk_length p support).trans plen
  exact ⟨_,_,q,qpath,qlen⟩

/-- Every remainder component meets the size requirement for the
    sparse remainder cover. -/
theorem remainder_component_edges_ge [Finite V] (L : SparseSpineLayout G cut M h)
    (tree : G.IsTree) (Mpos : 0 < M)
    (nonemptySpines : ∃ C : CutComponent G cut, (L.kept C).Nonempty)
    (R : L.remainderGraph.ConnectedComponent) :
    2*M ≤ R.toSimpleGraph.edgeSet.ncard := by
  classical
  obtain ⟨a,b,p,hp,plen⟩ := L.remainder_component_contains_padding tree Mpos nonemptySpines R
  have eq : p.edgeSet.ncard = p.length := by
    rw [← p.coe_edges_toFinset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hp.edges_nodup,
      Walk.length_edges]
  exact (plen.symm.trans eq.symm).le.trans (Set.ncard_le_ncard p.edges_subset_edgeSet)

#print axioms remainder_component_contains_padding
#print axioms remainder_component_edges_ge

end GraphBurningProbe.SparseSpineLayout
