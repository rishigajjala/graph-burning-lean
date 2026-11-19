import BurningTerminalPaths
import BurningMetricRealization

open SimpleGraph GraphBurningProbe GraphBurningProbe.TerminalPath GraphBurning.TreeFourPoint
open scoped Classical

namespace GraphBurning.SuppressedTree

variable {V : Type*} {G : SimpleGraph V}

/-- Vertices retained when all degree-two vertices are suppressed. -/
abbrev Terminal (G : SimpleGraph V) := {x : V // (G.neighborSet x).ncard ≠ 2}

/-- One edge for each path between distinct terminals having no interior
terminal. Its weight will be the sum of the ambient path weights. -/
def graph (G : SimpleGraph V) : SimpleGraph (Terminal G) where
  Adj x y := x ≠ y ∧ ∃ p : G.Walk x.val y.val,p.IsPath ∧
    ∀ z ∈ chainInterior p,(G.neighborSet z).ncard = 2
  symm := ⟨by
    rintro x y ⟨ne,p,hp,bare⟩
    exact ⟨ne.symm,p.reverse,hp.reverse,fun z hz => bare z
      ⟨by simpa using hz.1,hz.2.2,hz.2.1⟩⟩⟩
  loopless := ⟨fun x h => h.1 rfl⟩

noncomputable def piece {x y : Terminal G} (a : (graph G).Adj x y) : TerminalPath G where
  start := x.val
  finish := y.val
  walk := a.2.choose
  path := a.2.choose_spec.1
  distinct := fun eq => a.1 (Subtype.ext eq)
  start_terminal := x.property
  finish_terminal := y.property
  bare := a.2.choose_spec.2

private theorem reachable_of_path {x y : Terminal G} (p : G.Walk x.val y.val) (simple : p.IsPath) :
    (graph G).Reachable x y := by
  classical
  by_cases same : x=y
  · exact same ▸ Reachable.rfl
  by_cases within : ∃ z : Terminal G,z.val ∈ chainInterior p
  · obtain ⟨z,hz⟩ := within
    have a := reachable_of_path (x := x) (y := z) (p.takeUntil _ hz.1) (simple.takeUntil hz.1)
    have b := reachable_of_path (x := z) (y := y) (p.dropUntil _ hz.1) (simple.dropUntil hz.1)
    exact a.trans b
  · apply Adj.reachable (G := graph G)
    refine ⟨same,p,simple,?_⟩
    intro z hz
    by_contra bad
    exact within ⟨⟨z,bad⟩,hz⟩
termination_by p.length
decreasing_by
  · exact Walk.length_takeUntil_lt_length hz.1 hz.2.2
  · exact Walk.length_dropUntil_lt_length hz.1 hz.2.1

theorem terminal_nonempty [Fintype V] (tree : G.IsTree) : Nonempty (Terminal G) := by
  classical
  cases subsingleton_or_nontrivial V with
  | inl small =>
    obtain ⟨x⟩ := tree.connected.nonempty
    exact ⟨⟨x,by simp⟩⟩
  | inr nontriv =>
    obtain ⟨x,one⟩ := tree.exists_vert_degree_one_of_nontrivial
    refine ⟨⟨x,?_⟩⟩
    change Nat.card (G.neighborSet x) ≠ 2
    rw [Nat.card_eq_fintype_card,SimpleGraph.card_neighborSet_eq_degree,one]; decide

theorem connected [Fintype V] (tree : G.IsTree) : (graph G).Connected := by
  letI : Nonempty (Terminal G) := terminal_nonempty tree
  constructor
  intro x y
  obtain ⟨p,hp⟩ := tree.connected.exists_isPath x.val y.val
  exact reachable_of_path p hp

private theorem same_endpoints [Finite V] (tree : G.IsTree) {x y z t : Terminal G}
    (a : (graph G).Adj x y) (b : (graph G).Adj z t) {e : Sym2 V}
    (ha : e ∈ (piece a).walk.edges) (hb : e ∈ (piece b).walk.edges) : s(x,y)=s(z,t) := by
  have eq := (piece a).common_edge_same_edges (piece b) ha hb
  have mem (v : Terminal G) (inA : v.val ∈ (piece a).walk.support) :
      v=z ∨ v=t := by
    have inB : v.val ∈ (piece b).walk.support := by
      rcases (piece a).same_support_or_reverse tree (piece b) eq with h|h
      · rwa [h] at inA
      · simpa only [h,Walk.support_reverse,List.mem_reverse] using inA
    by_contra! avoid
    exact v.property ((piece b).bare _ ⟨inB,fun same => avoid.1 (Subtype.ext same),
      fun same => avoid.2 (Subtype.ext same)⟩)
  rcases mem x (piece a).walk.start_mem_support with hx|hx <;>
    rcases mem y (piece a).walk.end_mem_support with hy|hy
  · exact (a.1 (hx.trans hy.symm)).elim
  · exact Sym2.eq_iff.mpr (Or.inl ⟨hx,hy⟩)
  · exact Sym2.eq_iff.mpr (Or.inr ⟨hx,hy⟩)
  · exact (a.1 (hx.trans hy.symm)).elim

private def OnEdge (f : Sym2 (Terminal G)) (e : Sym2 V) : Prop :=
  ∃ x y : Terminal G,∃ a : (graph G).Adj x y,s(x,y)=f ∧ e ∈ (piece a).walk.edges

private theorem edge_unique [Finite V] (tree : G.IsTree) {f g : Sym2 (Terminal G)} {e : Sym2 V}
    (first : OnEdge f e) (second : OnEdge g e) : f=g := by
  obtain ⟨x,y,a,rfl,ha⟩ := first
  obtain ⟨z,t,b,rfl,hb⟩ := second
  exact same_endpoints tree a b ha hb

/-- Expand every suppressed edge into its original maximal path. -/
noncomputable def expand {x y : Terminal G} (p : (graph G).Walk x y) : G.Walk x.val y.val :=
  match p with
  | .nil => .nil
  | .cons a q => (piece a).walk.append (expand q)

private theorem origin {x y : Terminal G} (p : (graph G).Walk x y) {e : Sym2 V}
    (mem : e ∈ (expand p).edges) : ∃ f∈p.edges,OnEdge f e := by
  induction p with
  | nil => simp [expand] at mem
  | @cons x z y a q ih =>
    change e ∈ ((piece a).walk.append (expand q)).edges at mem
    rw [Walk.edges_append,List.mem_append] at mem
    rcases mem with first|rest
    · exact ⟨s(x,z),List.mem_cons_self ..,x,z,a,rfl,first⟩
    · obtain ⟨f,hf,inF⟩ := ih rest
      exact ⟨f,List.mem_cons_of_mem _ hf,inF⟩

theorem expand_trail [Finite V] (tree : G.IsTree) {x y : Terminal G}
    (p : (graph G).Walk x y) (trail : p.IsTrail) : (expand p).IsTrail := by
  induction p with
  | nil => exact Walk.IsPath.nil.isTrail
  | @cons x z y a q ih =>
    have nodup := trail.edges_nodup
    rw [Walk.edges_cons,List.nodup_cons] at nodup
    apply (Walk.isTrail_append ..).mpr
    refine ⟨(piece a).path.isTrail,ih ⟨nodup.2⟩,?_⟩
    intro e first rest
    obtain ⟨g,hg,fromG⟩ := origin q rest
    have same : s(x,z)=g := edge_unique tree ⟨x,z,a,rfl,first⟩ fromG
    exact nodup.1 (same ▸ hg)

theorem tree [Fintype V] (ambient : G.IsTree) : (graph G).IsTree := by
  refine ⟨connected ambient,?_⟩
  intro x q cycle
  have eq := (Walk.isPath_iff_nil.mp ((ambient.isAcyclic.isPath_iff_isTrail _).mpr (expand_trail ambient q cycle.isTrail))).eq_nil
  cases q with
  | nil => exact cycle.ne_nil rfl
  | cons a q =>
    have len := congrArg Walk.length eq
    change ((piece a).walk.append (expand q)).length = 0 at len
    rw [Walk.length_append,Nat.add_eq_zero_iff] at len
    exact (piece a).distinct (Walk.eq_of_length_eq_zero len.1)

theorem size [Fintype V] [Nontrivial V] (ambient : G.IsTree) :
    Nat.card (Terminal G)+2 ≤ 2*leafCount G := chain_terminal_count ambient

private theorem distance_symm [Fintype G.edgeSet] (tree : G.IsTree) (w : Sym2 V → ℝ) (x y : V) :
    weightedPathDist G w x y=weightedPathDist G w y x := by
  obtain ⟨q,simple⟩ := tree.connected.exists_isPath x y
  rw [weightedPathDist_eq_sum tree w q simple,weightedPathDist_eq_sum tree w q.reverse simple.reverse]
  simp

/-- An edge of the suppressed graph carries its original path length.
Nonedges do not enter any of the edge sums. -/
noncomputable def weight [Fintype G.edgeSet] (tree : G.IsTree) (w : Sym2 V → ℝ) : Sym2 (Terminal G) → ℝ :=
  Sym2.lift ⟨fun x y => weightedPathDist G w x.val y.val,fun x y => distance_symm tree w x.val y.val⟩

private theorem expand_sum [Fintype V] [Fintype G.edgeSet] (tree : G.IsTree) (w : Sym2 V → ℝ)
    {x y : Terminal G} (p : (graph G).Walk x y) (trail : p.IsTrail) :
    (∑ e ∈ (expand p).edges.toFinset,w e) = ∑ f ∈ p.edges.toFinset,weight tree w f := by
  classical
  induction p with
  | nil => simp [expand]
  | @cons x z y a q ih =>
    have nd := trail.edges_nodup
    rw [Walk.edges_cons,List.nodup_cons] at nd
    have nt := (expand_trail tree (.cons a q) trail).edges_nodup
    change ((piece a).walk.append (expand q)).edges.Nodup at nt
    rw [Walk.edges_append,List.nodup_append'] at nt
    change (∑ e ∈ ((piece a).walk.append (expand q)).edges.toFinset,w e)=_
    rw [Walk.edges_append,List.toFinset_append,Finset.sum_union,Walk.edges_cons,List.toFinset_cons,
      Finset.sum_insert (by simpa using nd.1),← ih ⟨nd.2⟩]
    · change _+_ = weightedPathDist G w x.val z.val+_
      exact congrArg (fun s => s + ∑ e ∈ (expand q).edges.toFinset,w e) (weightedPathDist_eq_sum tree w (piece a).walk (piece a).path).symm
    · exact Finset.disjoint_left.mpr (fun e h1 h2 => nt.2.2 (List.mem_toFinset.mp h1) (List.mem_toFinset.mp h2))

/-- Suppression preserves every terminal-to-terminal weighted distance. -/
theorem distance [Fintype V] [Fintype G.edgeSet] [Fintype (graph G).edgeSet]
    (ambient : G.IsTree) (w : Sym2 V → ℝ) (x y : Terminal G) :
    weightedPathDist (graph G) (weight ambient w) x y = weightedPathDist G w x.val y.val := by
  obtain ⟨p,simple⟩ := (connected ambient).exists_isPath x y
  rw [weightedPathDist_eq_sum (tree ambient) _ p simple,weightedPathDist_eq_sum ambient w (expand p)
    ((ambient.isAcyclic.isPath_iff_isTrail _).mpr (expand_trail ambient p simple.isTrail)),expand_sum ambient w p simple.isTrail]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext f
  simp

private theorem oriented_block [Fintype V] (ambient : G.IsTree) {x y : Terminal G}
    (a : (graph G).Adj x y) (e : Sym2 V) :
    OnEdge s(x,y) e ↔ e ∈ (piece a).walk.edges := by
  constructor
  · rintro ⟨u,v,b,ends,he⟩
    rcases Sym2.eq_iff.mp ends with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact he
    · have eq : (piece b).walk.reverse = (piece a).walk :=
        (ambient.existsUnique_path _ _).unique (piece b).path.reverse (piece a).path
      have rev : e ∈ (piece b).walk.reverse.edges := by rw [Walk.edges_reverse,List.mem_reverse]; exact he
      exact eq ▸ rev
  · exact fun h => ⟨x,y,a,rfl,h⟩

/-- Each coarse edge contains the exact finite set of original edges
of its maximal path. -/
noncomputable def block [Fintype G.edgeSet] (f : Sym2 (Terminal G)) : Finset (Sym2 V) :=
  G.edgeFinset.filter (OnEdge f)

private theorem block_adj [Fintype V] [Fintype G.edgeSet] (ambient : G.IsTree)
    {x y : Terminal G} (a : (graph G).Adj x y) :
    block s(x,y) = (piece a).walk.edges.toFinset := by
  ext e
  simp only [block,Finset.mem_filter,G.mem_edgeFinset,oriented_block ambient a,List.mem_toFinset]
  exact ⟨And.right,fun h => ⟨(piece a).walk.edges_subset_edgeSet h,h⟩⟩

theorem weight_eq_block [Fintype V] [Fintype G.edgeSet] (ambient : G.IsTree) (w : Sym2 V → ℝ)
    {f : Sym2 (Terminal G)} (edge : f ∈ (graph G).edgeSet) :
    weight ambient w f = ∑ e ∈ block f,w e := by
  induction f using Sym2.inductionOn with
  | _ x y =>
    have a : (graph G).Adj x y := edge
    rw [block_adj ambient a]
    exact weightedPathDist_eq_sum ambient w (piece a).walk (piece a).path

theorem weight_nonneg [Fintype V] [Fintype G.edgeSet] (ambient : G.IsTree) (w : Sym2 V → ℝ)
    (hw : ∀ e ∈ G.edgeSet,0 ≤ w e) (f) (edge : f ∈ (graph G).edgeSet) :
    0 ≤ weight ambient w f := by
  rw [weight_eq_block ambient w edge]
  exact Finset.sum_nonneg (fun e he => hw _ (G.mem_edgeFinset.mp (Finset.mem_filter.mp he).1))

theorem weight_pos [Fintype V] [Fintype G.edgeSet] (ambient : G.IsTree) (w : Sym2 V → ℝ)
    (hw : ∀ e ∈ G.edgeSet,0 < w e) (f) (edge : f ∈ (graph G).edgeSet) :
    0 < weight ambient w f := by
  induction f using Sym2.inductionOn with
  | _ x y =>
    have a : (graph G).Adj x y := edge
    rw [weight_eq_block ambient w edge,block_adj ambient a]
    apply Finset.sum_pos (fun e he => hw _ ((piece a).walk.edges_subset_edgeSet (List.mem_toFinset.mp he)))
    by_contra empty
    have nil : (piece a).walk.edges=[] := by simpa using Finset.not_nonempty_iff_eq_empty.mp empty
    exact (piece a).distinct (Walk.eq_of_length_eq_zero (by rw [← Walk.length_edges,nil]; rfl))

/-- The blocks partition every original edge, so suppression preserves
the total length for arbitrary real edge weights. -/
theorem length [Fintype V] [Fintype G.edgeSet] [Fintype (graph G).edgeSet]
    (ambient : G.IsTree) (w : Sym2 V → ℝ) :
    (∑ f ∈ (graph G).edgeFinset,weight ambient w f) = ∑ e ∈ G.edgeFinset,w e := by
  classical
  have disj : (↑(graph G).edgeFinset : Set (Sym2 (Terminal G))).PairwiseDisjoint block := by
    intro f _ g _ ne
    exact Finset.disjoint_left.mpr (fun e he hf => ne (edge_unique ambient
      (Finset.mem_filter.mp he).2 (Finset.mem_filter.mp hf).2))
  have cover : (graph G).edgeFinset.biUnion block = G.edgeFinset := by
    ext e
    constructor
    · rintro he
      obtain ⟨_,_,hb⟩ := Finset.mem_biUnion.mp he
      exact (Finset.mem_filter.mp hb).1
    · intro he
      obtain ⟨F,⟨⟨C,rfl⟩,mem⟩,_⟩ := TerminalPath.existsUnique_class_of_edge ambient (G.mem_edgeFinset.mp he)
      let x : Terminal G := ⟨C.start,C.start_terminal⟩
      let y : Terminal G := ⟨C.finish,C.finish_terminal⟩
      have a : (graph G).Adj x y := ⟨fun h => C.distinct (congrArg Subtype.val h),C.walk,C.path,C.bare⟩
      have same : (piece a).walk=C.walk := (ambient.existsUnique_path ..).unique (piece a).path C.path
      apply Finset.mem_biUnion.mpr
      refine ⟨s(x,y),(graph G).mem_edgeFinset.mpr a,?_⟩
      rw [block_adj ambient a,same,List.mem_toFinset]; exact mem
  calc
    _ = ∑ f ∈ (graph G).edgeFinset,∑ e ∈ block f,w e :=
      Finset.sum_congr rfl (fun f hf => weight_eq_block ambient w ((graph G).mem_edgeFinset.mp hf))
    _ = _ := by rw [← Finset.sum_biUnion disj,cover]

#print axioms length
#print axioms weight_pos

#print axioms tree
#print axioms distance
#print axioms size
end GraphBurning.SuppressedTree
