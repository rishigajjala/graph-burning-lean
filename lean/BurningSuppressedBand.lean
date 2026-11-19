import BurningSuppressedDegrees
import BurningSuppressedRealization
import BurningWeightedBandTests

open SimpleGraph Finset
open GraphBurning.MetricRealization GraphBurning.OptimalSplit GraphBurningProbe
open scoped Classical

namespace GraphBurning.BandTests

universe u

/-- Transport a two-band test across a surjective isometry. -/
theorem valid_of_surjective_isometry {Y Z : Type u} [MetricSpace Y] [MetricSpace Z]
    [Nonempty Y] [Nonempty Z] {r a b : ℝ} (rn : 0 ≤ r) (an : 0 ≤ a) (bn : 0 ≤ b)
    (f : Z → Y) (iso : Isometry f) (onto : Function.Surjective f) (h : Valid Z r a b) :
    Valid Y r a b := by
  apply combine (I := Unit) (Z := fun _ => Z) (fun _ => f) (fun _ => iso)
    rn (mult := 1) zero_lt_one (fun _ => a) (fun _ => b) (fun _ => an) (fun _ => bn)
  · simp
  · simp
  · intro y
    simp [Set.range_eq_univ.mpr onto]
  · exact fun _ => h

/-- Suppress degree-two vertices, retaining the exact length, leaf
count and entire realized metric space. -/
theorem suppressed_child {V : Type u} [Fintype V] {G : SimpleGraph V}
    (tree : G.IsTree) (base : V) (w : Sym2 V → ℝ) (pos : ∀ e ∈ G.edgeSet, 0 < w e) :
    ∃ C : WeightedChild (Tree.ambientSpace tree w pos base),
      (∀ x, C.G.degree x ≠ 2) ∧ C.leaves = leafCount G ∧
      C.length = (∑ e ∈ G.edgeFinset,w e) ∧ Function.Surjective C.toParent := by
  let ⟨root⟩ := SuppressedTree.terminal_nonempty tree
  let H := SuppressedTree.graph G
  let ht := SuppressedTree.tree tree
  let w' := SuppressedTree.weight tree w
  have pos' := SuppressedTree.weight_pos tree w pos
  obtain ⟨f,_⟩ := SuppressedTree.realization tree base root w (fun e he => (pos e he).le)
  let C : WeightedChild (Tree.ambientSpace tree w pos base) :=
    { V := SuppressedTree.Terminal G
      G := H
      tree := ht
      root := root
      weight := w'
      positive := pos'
      toParent := f
      iso := f.isometry }
  exact ⟨C,SuppressedTree.reduced tree,SuppressedTree.leaf_count tree,
    SuppressedTree.length tree w,f.surjective⟩

end GraphBurning.BandTests

#print axioms GraphBurning.BandTests.valid_of_surjective_isometry
#print axioms GraphBurning.BandTests.suppressed_child
