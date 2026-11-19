import BurningRegionGeometry

open scoped Classical
namespace GraphBurning.StarExtraction

open SimpleGraph Finset GraphBurningProbe GraphBurning.IntegerStar
open GraphBurning.TerminalSubgraphs GraphBurning.ReplacementPaths
universe u
variable {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}

namespace Regions
variable [Fintype W] (R : Regions H k) (tree : H.IsTree) (f : H →g G)

noncomputable def piece : NearPiece G where
  extra := k
  Arm i := (R.arm i).subgraph.verts
  finite i := inferInstanceAs (Fintype (R.arm i).subgraph.verts)
  graph i := (R.arm i).subgraph.coe
  tree i := (R.arm i).treeOf tree
  root i := (R.arm i).root
  attach i := f.comp (R.arm i).subgraph.hom
  core := f '' R.core.verts
  rootCore i := ⟨_,R.root_mem i,rfl⟩

theorem piece_support : (R.piece tree f).support=Set.range f := by
  ext v
  constructor
  · rintro (⟨y,_,rfl⟩ | ⟨i,y,rfl⟩)
    · exact ⟨y,rfl⟩
    · exact ⟨y.val,rfl⟩
  · rintro ⟨y,rfl⟩
    rcases R.sites y with h|⟨i,h⟩
    · exact Or.inl ⟨y,h,rfl⟩
    · exact Or.inr ⟨i,⟨y,h⟩,rfl⟩

private noncomputable def family :=
  Classical.choice (exists_family (T := R.core.coe)
    (show R.core.coe.IsTree from ⟨R.connected.coe,tree.isAcyclic.subgraph R.core⟩)
    R.root (fun j => (R.arm j).subgraph.coe.edgeSet.ncard))

variable (ambient : G.IsTree) (inj : Function.Injective f)

noncomputable def replacement : Replacement (R.piece tree f) where
  Vertex := (R.family tree).Vertex
  finite := (R.family tree).finite
  graph := (R.family tree).graph
  tree := (R.family tree).tree
  tip := (R.family tree).tip
  distance i j ne := by
    have h := (R.family tree).tipDist i j ne
    change _=(R.arm i).subgraph.coe.edgeSet.ncard+G.dist (f (R.arm i).root.val) (f (R.arm j).root.val)+
      (R.arm j).subgraph.coe.edgeSet.ncard
    have equal : G.dist (f (R.arm i).root.val) (f (R.arm j).root.val)=R.core.coe.dist (R.root i) (R.root j) :=
      (embedding_distance ambient tree.connected f inj _ _).trans
        (embedding_distance tree R.connected.coe R.core.hom R.core.hom_injective (R.root i) (R.root j))
    rw [equal]; exact h

noncomputable def central : CentralData (R.replacement tree f ambient inj) where
  Vertex := R.core.verts
  finite := Fintype.ofFinite _
  graph := R.core.coe
  tree := ⟨R.connected.coe,tree.isAcyclic.subgraph R.core⟩
  root := R.root
  attach := f.comp R.core.hom
  atRoot _ := rfl
  core := by rintro _ ⟨x,hx,rfl⟩; exact ⟨⟨x,hx⟩,rfl⟩
  metric i j := by
    change R.core.coe.dist _ _=G.dist (f (R.arm i).root.val) (f (R.arm j).root.val)
    rw [embedding_distance ambient tree.connected f inj]
    exact (embedding_distance tree R.connected.coe R.core.hom R.core.hom_injective (R.root i) (R.root j)).symm
  edges := (R.family tree).edges

noncomputable def deepest (i : Fin (k+1)) : (R.arm i).subgraph.verts :=
  Classical.choose (exists_dist_eq_branchHeight (R.arm i).subgraph.coe (R.arm i).root)

include tree in
theorem deepest_height (i : Fin (k+1)) :
    H.dist (R.deepest i).val (R.arm i).root.val=
      branchHeight (R.arm i).subgraph.coe (R.arm i).root := by
  rw [H.dist_comm]
  exact (embedding_distance tree (R.arm i).connected.coe _ (R.arm i).subgraph.hom_injective
    (R.arm i).root (R.deepest i)).trans (Classical.choose_spec (exists_dist_eq_branchHeight _ _))

noncomputable def original : OriginalData (R.replacement tree f ambient inj) where
  Vertex := W
  finite := inferInstance
  graph := H
  tree := tree
  attach := f
  covers := (R.piece_support tree f).subset
  tip i := (R.deepest i).val
  edges := R.edge_count.trans (R.family tree).edges.symm
  metric i j ne := by
    rw [R.two_arm_distance tree ne,R.deepest_height tree i,R.deepest_height tree j]
    change _=_+G.dist (f (R.arm i).root.val) (f (R.arm j).root.val)+_
    rw [embedding_distance ambient tree.connected f inj]
    rfl

theorem replacement_edges : (R.replacement tree f ambient inj).graph.edgeSet.ncard=H.edgeSet.ncard :=
  (R.original tree f ambient inj).edges.symm

include tree in
/-- Marked points used to recover the limbs can be replaced by the
chosen deepest tips without decreasing any inter-limb distances. -/
theorem distance_le_deepest {i j : Fin (k+1)} (ne : i≠j)
    (x : (R.arm i).subgraph.verts) (y : (R.arm j).subgraph.verts) :
    H.dist x.val y.val ≤ H.dist (R.deepest i).val (R.deepest j).val := by
  have bound (z : Fin (k+1)) (a : (R.arm z).subgraph.verts) :
      H.dist a.val (R.arm z).root.val≤H.dist (R.deepest z).val (R.arm z).root.val := by
    rw [R.deepest_height tree,H.dist_comm]
    exact (embedding_distance tree (R.arm z).connected.coe _ (R.arm z).subgraph.hom_injective _ a).le.trans
      (dist_le_branchHeight _ _ _)
  rw [R.two_arm_distance tree ne x y,R.two_arm_distance tree ne (R.deepest i) (R.deepest j)]
  exact Nat.add_le_add (Nat.add_le_add_right (bound i x) _) (bound j y)

end Regions

/-- An original subtree of the ambient tree together with its indexed
limbs. There are no replacement-geometry hypotheses in this record. -/
structure RecoveredPiece (G : SimpleGraph V) where
  Vertex : Type u
  finite : Fintype Vertex
  graph : SimpleGraph Vertex
  tree : graph.IsTree
  attach : graph →g G
  injective : Function.Injective attach
  extra : ℕ
  regions : Regions graph extra

instance (A : RecoveredPiece G) : Fintype A.Vertex := A.finite

/-- Build the input geometry of the integer schedule for any family of
recovered pieces. Every original piece and its replacement have exactly
the same number of edges. -/
noncomputable def models_of_regions {I : Type*} (ambient : G.IsTree) (A : I→RecoveredPiece G) (err : I→ℕ)
    (many : ∀ i,2≤(A i).extra)
    (diam : ∀ i (x y : (A i).regions.core.verts), (A i).graph.dist x.val y.val≤err i) :
    PieceModels G I where
  piece i := (A i).regions.piece (A i).tree (A i).attach
  replacement i := (A i).regions.replacement (A i).tree (A i).attach ambient (A i).injective
  central i := (A i).regions.central (A i).tree (A i).attach ambient (A i).injective
  original i := (A i).regions.original (A i).tree (A i).attach ambient (A i).injective
  err := err
  many := many
  coreDiam i := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [embedding_distance ambient (A i).tree.connected (A i).attach (A i).injective]
    exact diam i ⟨x,hx⟩ ⟨y,hy⟩

end GraphBurning.StarExtraction
