import BurningStarCoverGeometry
import Mathlib.Tactic

open SimpleGraph GraphBurning.TreeFourPoint GraphBurning.MetricRealization
open GraphBurning.TerminalSubgraphs GraphBurningProbe

namespace GraphBurning.StarTerminalCuts

variable {V : Type*} {G : SimpleGraph V}

/-- The first edge of a walk crossing a scalar level, together with both
pieces of the walk. No monotonicity of the scalar function is required. -/
private theorem crossing {a b : V} (p : G.Walk a b) (f : V → ℝ) (s : ℝ)
    (start : f a ≤ s) (finish : s < f b) :
    ∃ u v, ∃ l : G.Walk a u, ∃ h : G.Adj u v, ∃ r : G.Walk v b,
      p = l.append (.cons h r) ∧ f u ≤ s ∧ s < f v := by
  induction p with
  | nil => exact (not_lt_of_ge start finish).elim
  | @cons a c b adj q ih =>
    by_cases z : f c ≤ s
    · obtain ⟨u,v,l,h,r,eq,lo,hi⟩ := ih z finish
      exact ⟨u,v,.cons adj l,h,r,by rw [eq]; rfl,lo,hi⟩
    · exact ⟨a,c,.nil,adj,q,rfl,start,lt_of_not_ge z⟩

private theorem cut_members {a b u v : V} (tree : G.IsTree) (l : G.Walk a u) (adj : G.Adj u v)
    (r : G.Walk v b) (simple : (l.append (.cons adj r)).IsPath) :
    (cutForest G u v).Reachable u a ∧ ¬ (cutForest G u v).Reachable u b := by
  have h := simple.isTrail.edges_nodup
  rw [Walk.edges_append,Walk.edges_cons,List.nodup_append,List.nodup_cons] at h
  have left : s(u,v) ∉ l.edges := fun he => h.2.2 _ he _ (List.mem_cons_self ..) rfl
  have right : s(u,v) ∉ r.edges := h.2.1.1
  have la : (cutForest G u v).Reachable a u := ⟨l.toDeleteEdges {s(u,v)} (by grind)⟩
  have rb : (cutForest G u v).Reachable v b := ⟨r.toDeleteEdges {s(u,v)} (by grind)⟩
  exact ⟨la.symm,fun ub => cut_endpoints_disconnected tree adj (ub.trans rb.symm)⟩

private def cutPart (G : SimpleGraph V) (u v : V) : G.Subgraph :=
  (⊤ : G.Subgraph).induce ((cutForest G u v).connectedComponentMk u).supp

private theorem cutPart_mem {u v x : V} :
    x ∈ (cutPart G u v).verts ↔ (cutForest G u v).Reachable u x := by
  change x ∈ ((cutForest G u v).connectedComponentMk u).supp ↔ _
  rw [ConnectedComponent.mem_supp_iff,ConnectedComponent.eq]
  exact reachable_comm

private theorem cutPart_connected (u v : V) : (cutPart G u v).Connected := by
  let c := (cutForest G u v).connectedComponentMk u
  apply connected_induce_iff.mp
  apply c.connected_toSimpleGraph.mono
  intro a b h
  exact (G.deleteEdges_le _) h

variable [Fintype G.edgeSet]
private theorem dcomm (tree : G.IsTree) (w : Sym2 V → ℝ) (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) (x y : V) :
    weightedPathDist G w x y = weightedPathDist G w y x := by
  rw [← weighted_vertex_dist tree x w hw x y,← weighted_vertex_dist tree x w hw y x,_root_.dist_comm]
private theorem dnonneg (tree : G.IsTree) (w : Sym2 V → ℝ) (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) (x y : V) :
    0 ≤ weightedPathDist G w x y := by rw [← weighted_vertex_dist tree x w hw x y]; exact dist_nonneg
private theorem dtri (tree : G.IsTree) (w : Sym2 V → ℝ) (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) (x y z : V) :
    weightedPathDist G w x z ≤ weightedPathDist G w x y+weightedPathDist G w y z := by
  simpa only [weighted_vertex_dist] using _root_.dist_triangle (vertex (weightedSegments tree x w hw) x)
    (vertex (weightedSegments tree x w hw) y) (vertex (weightedSegments tree x w hw) z)

/-- Construct one terminal cap by cutting the first edge of the tip-to-root
path that crosses distance 2t. Its roots and tips are actual graph vertices.
Every vertex within t of the tip is retained and its height is at most 2t. -/
theorem cut_terminal [Finite V] (tree : G.IsTree) (w : Sym2 V → ℝ) (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e)
    (R : Region G) (t : ℝ) (t0 : 0 ≤ t) (mesh : ∀ e ∈ G.edgeSet, w e ≤ t)
    (long : 2*t < weightedPathDist G w R.tip.val R.root.val)
    (farthest : ∀ x : R.subgraph.verts, weightedPathDist G w x.val R.root.val ≤
      weightedPathDist G w R.tip.val R.root.val)
    (exitRoot : ∀ x ∈ R.subgraph.verts, ∀ y ∉ R.subgraph.verts, G.Adj x y → x = R.root.val) :
    ∃ C : Region G, C.tip.val=R.tip.val ∧ C.subgraph.verts ⊆ R.subgraph.verts ∧
      t < weightedPathDist G w R.tip.val C.root.val ∧ weightedPathDist G w R.tip.val C.root.val ≤ 2*t ∧
      (∀ x ∈ C.subgraph.verts, ∀ y ∉ C.subgraph.verts, G.Adj x y → x=C.root.val) ∧
      (∀ x : C.subgraph.verts, weightedPathDist G w x.val C.root.val ≤ weightedPathDist G w C.tip.val C.root.val) ∧
      ∀ x, weightedPathDist G w R.tip.val x ≤ t → x ∈ C.subgraph.verts := by
  classical
  let a := R.tip.val
  let b := R.root.val
  let D := weightedPathDist G w
  obtain ⟨p,hp⟩ := tree.connected.exists_isPath a b
  have d0 : D a a = 0 := by
    dsimp [D]; rw [← weighted_vertex_dist tree a w hw a a,_root_.dist_self]
  obtain ⟨u,v,l,adj,r,eq,lo,hi⟩ := crossing p (D a) (2*t) (by linarith) long
  have step : D u v = w s(u,v) := by
    simpa [D] using weightedPathDist_eq_sum tree w adj.toWalk (Walk.IsPath.of_adj adj)
  have lower : t < D a u := by
    have tri := dtri tree w hw a u v
    change D a v ≤ D a u+D u v at tri
    rw [step] at tri; linarith [mesh s(u,v) adj]
  let K := cutPart G u v
  have c := cutPart_connected (G := G) u v
  have side := cut_members tree l adj r (eq ▸ hp)
  have aK : a ∈ K.verts := cutPart_mem.mpr side.1
  have uK : u ∈ K.verts := cutPart_mem.mpr Reachable.rfl
  have bK : b ∉ K.verts := fun hb => side.2 (cutPart_mem.mp hb)
  have boundary : ∀ x ∈ K.verts, ∀ y ∉ K.verts, G.Adj x y → x=u :=
    fun _ hx _ hy h => (cut_crossing_adj tree adj h (cutPart_mem.mp hx) (fun z => hy (cutPart_mem.mpr z))).1
  have subset : K.verts ⊆ R.subgraph.verts := by
    intro z hz
    by_contra out
    obtain ⟨walk,sub⟩ := (K.connected_iff_forall_exists_walk_subgraph.mp c).2 aK hz
    have through := attachment_mem exitRoot walk R.tip.property out
    exact bK (sub.1 (walk.mem_verts_toSubgraph.mpr through))
  have add (x : V) (hx : x ∈ K.verts) (y : V) (hy : y ∉ K.verts) :
      D x y = D x u + D u y := by
    obtain ⟨q,hq⟩ := tree.connected.exists_isPath x y
    exact weighted_split tree w q hq (attachment_mem boundary q hx hy)
  letI : Fintype K.coe.edgeSet := Fintype.ofFinite _
  let C : Region G := ⟨K,c,⟨u,uK⟩,⟨a,aK⟩⟩
  refine ⟨C,rfl,subset,lower,lo,boundary,?_,?_⟩
  · intro x
    have h := farthest ⟨x.val,subset x.property⟩
    change D x.val b ≤ D a b at h
    rw [add _ x.property _ bK,add a aK _ bK] at h
    change D x.val u ≤ D a u
    linarith
  · intro x close
    by_contra out
    change D a x ≤ t at close
    rw [add a aK x out] at close
    linarith [show 0 ≤ D u x from dnonneg tree w hw u x]

#print axioms cut_terminal
open GraphBurning.StarStability GraphBurning.StarMassBounds GraphBurning.BudgetDiscretization
open GraphBurning.EqualTerminal

/-- Construct every equal-mass comparison profile at a given scale. Atoms at
distance greater than t are put on their respective tip. All other graph
vertices are retained by the cut and keep their positions exactly. -/
theorem comparison_at_cut {I : Type*} [Fintype I] [Nonempty I] [Finite V]
    (tree : G.IsTree) (base : V) (w : Sym2 V → ℝ) (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e)
    (R : I → Region G) (farthest : ∀ i (x : (R i).subgraph.verts),
      weightedPathDist G w x.val (R i).root.val ≤ weightedPathDist G w (R i).tip.val (R i).root.val)
    (exitRoot : ∀ i, ∀ x ∈ (R i).subgraph.verts, ∀ y ∉ (R i).subgraph.verts, G.Adj x y → x=(R i).root.val)
    {t Δ : ℝ} (tpos : 0 < t) (mesh : ∀ e ∈ G.edgeSet, w e ≤ t) (long : ∀ i, 2*t <
      weightedPathDist G w (R i).tip.val (R i).root.val) (Δt : Δ ≤ t)
    (tipSep : ∀ i j, i ≠ j → 2-2*Δ ≤ weightedPathDist G w (R i).tip.val (R j).tip.val)
    (scale : 3*t ≤ 1/(16*(Fintype.card I : ℝ))) (pc : 3 ≤ Fintype.card I)
    (close : |(∑ e ∈ G.edgeFinset, w e)-(Fintype.card I : ℝ)| ≤ 1/1000)
    {X : I → Type*} [∀ i, Fintype (X i)] (site : ∀ i, X i → V)
    (α : I → ℝ) (α0 : ∀ i, 0 ≤ α i) (q : ∀ i, X i → ℝ) (q0 : ∀ i x, 0 ≤ q i x)
    (unit : ∀ i, ∑ x,q i x=1) :
    let p := (Fintype.card I : ℝ)
    let A := Region.ambient tree base w hw
    let old := fun z : Σ i, X i => vertex A (site z.1 z.2)
    let mass := fun z : Σ i, X i => α z.1*q z.1 z.2
    let offset := fun z : Σ i, X i => dist (old z) (vertex A (R z.1).tip.val)
    ∃ n : ℝ → ℝ, Monotone n ∧ skew n/(30*p) ≤ J n 0 1-1/(∑ e ∈ G.edgeFinset,w e) ∧
      (∀ r ∈ Set.Icc (10*t) (1-10*t), n r = 1/p) ∧
      ∀ r, n r ≤ metricConcentration old mass r + tailMass offset mass t + ∑ i, |1/p-α i| := by
  classical
  choose C tip _ lower upper boundary maximal near using
    fun i => cut_terminal tree w hw (R i) t tpos.le mesh (long i) (farthest i) (exitRoot i)
  let D := weightedPathDist G w
  let A := Region.ambient tree base w hw
  let old := fun z : Σ i, X i => vertex A (site z.1 z.2)
  let mass := fun z : Σ i, X i => α z.1*q z.1 z.2
  let offset := fun z : Σ i, X i => dist (old z) (vertex A (R z.1).tip.val)
  have off_eq (i : I) (x : X i) : offset ⟨i,x⟩ = D (R i).tip.val (site i x) := by
    dsimp only [offset,old,A,D]
    rw [_root_.dist_comm,weighted_vertex_dist]
  let nearV (i : I) (x : X i) : (C i).subgraph.verts :=
    if h : offset ⟨i,x⟩ ≤ t then ⟨_,near i _ ((off_eq i x) ▸ h)⟩ else (C i).tip
  let demand (i : I) (x : X i) := vertex ((C i).model tree w hw) (nearV i x)
  let moved := fun z : Σ i, X i => (C z.1).inclusion tree base w hw (demand z.1 z.2)
  let B := Finset.univ.filter fun z => t < offset z
  have same (z : Σ i, X i) (outside : z ∉ B) : moved z = old z := by
    have le : offset z ≤ t := le_of_not_gt (fun h => outside (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
    rcases z with ⟨i,x⟩
    simp only [moved,demand,Region.inclusion_vertex,nearV,dif_pos le,old,A]
  have roots (i j : I) (ne : i ≠ j) : 2-2*(3*t) ≤ D (C i).root.val (C j).root.val := by
    have h := dtri tree w hw (R i).tip.val (C i).root.val (R j).tip.val
    have h' := dtri tree w hw (C i).root.val (C j).root.val (R j).tip.val
    rw [dcomm tree w hw (C j).root.val (R j).tip.val] at h'
    dsimp only [D]
    linarith [tipSep i j ne,upper i,upper j]
  have p3 : (3:ℝ) ≤ Fintype.card I := by exact_mod_cast pc
  have tiny : t < 1/16 := by
    have pos : 0 < (16*(Fintype.card I : ℝ)) := by linarith
    have h := (le_div_iff₀ pos).mp scale
    nlinarith [mul_nonneg tpos.le (sub_nonneg.mpr p3)]
  have apart : Pairwise (fun i j => Disjoint (C i).subgraph.verts (C j).subgraph.verts) := by
    intro i j ne
    apply Set.disjoint_left.mpr
    intro z zi zj
    have li := maximal i ⟨z,zi⟩
    have lj := maximal j ⟨z,zj⟩
    rw [tip i] at li
    rw [tip j] at lj
    have tri := dtri tree w hw (C i).root.val z (C j).root.val
    rw [dcomm tree w hw (C i).root.val z] at tri
    have g := roots i j ne
    dsimp only [D] at g
    linarith [upper i,upper j]
  have profile := terminal_comparison tree base w hw C apart boundary maximal (3*t)
    (fun i => by rw [tip i]; linarith [upper i]) scale roots demand q q0 unit pc close (10*t)
      (by linarith) (by linarith)
  letI : Nonempty (Space A) := ⟨vertex _ base⟩
  refine ⟨GraphBurning.EqualTerminal.profile moved q,profile.1,profile.2.1,profile.2.2,?_⟩
  intro r
  exact rebalance_profile old moved α α0 q q0 unit B same r

#print axioms comparison_at_cut

end GraphBurning.StarTerminalCuts
