import BurningLimitPieceShapes
import BurningSuppressedRealization

namespace GraphBurning.LimitTransport

open SimpleGraph Finset Set GraphBurning.SuppressedTree GraphBurning.TreeFourPoint
open GraphBurning.MetricRealization GraphBurning.TerminalSubgraphs GraphBurning.StarOverlap GraphBurningProbe
open scoped Classical

/-- A realized tree spanned by one pair of endpoints is isometric
to the closed interval of their actual distance. -/
theorem interval_of_two {V : Type*} (T : RootedSegments V) (a b : Space T)
    (span : ∀ z,dist a b=dist a z+dist z b) :
    Nonempty (Set.Icc (0:ℝ) (dist a b) ≃ᵢ Space T) := by
  obtain ⟨f,iso,along⟩ := exists_isometric_segment T a b
  have onto : Function.Surjective f := by
    intro z
    let t : Set.Icc (0:ℝ) (dist a b) := ⟨dist a z,dist_nonneg,by linarith [span z,dist_nonneg (x := z) (y := b)]⟩
    have left := (along t).1
    have right := (along t).2
    change dist a (f t)=dist a z at left
    change dist (f t) b=dist a b-dist a z at right
    have r : dist b (f t)=dist b z := by
      rw [_root_.dist_comm b (f t),_root_.dist_comm b z]
      linarith [span z]
    refine ⟨t,Eq.symm (dist_eq_zero.mp ?_)⟩
    rw [segment_distance (space_geometry T) a b z (f t) (span z),left,r,sub_self,sub_self,max_self]
  exact ⟨⟨Equiv.ofBijective f ⟨iso.injective,onto⟩,iso⟩⟩

private theorem one_edge {W : Type*} [Fintype W] {S : SimpleGraph W} [Fintype S.edgeSet]
    (size : Fintype.card W≤2) (ne : S.edgeFinset.Nonempty) :
    ∃ a b : W,S.Adj a b ∧ (∀ x,x=a ∨ x=b) ∧ S.edgeFinset={s(a,b)} := by
  classical
  obtain ⟨e,he⟩ := ne
  induction e using Sym2.inductionOn with
  | _ a b =>
    have ab := S.mem_edgeFinset.mp he
    have adj : S.Adj a b := ab
    have all (x : W) : x=a ∨ x=b := by
      by_contra! no
      have ub := card_le_univ ({x,a,b} : Finset W)
      simp [no.1,no.2,adj.ne] at ub
      omega
    refine ⟨a,b,adj,all,?_⟩
    ext edge
    induction edge using Sym2.inductionOn with
    | _ x y =>
      constructor
      · intro h
        have xy : S.Adj x y := S.mem_edgeFinset.mp h
        rcases all x with rfl|rfl <;> rcases all y with rfl|rfl
        · exact (xy.ne rfl).elim
        · exact mem_singleton_self _
        · exact mem_singleton.mpr Sym2.eq_swap
        · exact (xy.ne rfl).elim
      · intro eq; exact (mem_singleton.mp eq).symm ▸ he

/-- A nonzero positive-weight finite tree with at most two graph leaves
is a metric interval of its total weight, including the interiors of
all its edges. -/
theorem interval_of_two_leaves {V : Type*} [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
    (tree : G.IsTree) (base : V) (w : Sym2 V→ℝ) (wn : ∀ e∈G.edgeSet,0≤w e)
    (positive : 0<∑ e∈G.edgeFinset,w e) (few : leafCount G≤2) :
    Nonempty (Set.Icc (0:ℝ) (∑ e∈G.edgeFinset,w e) ≃ᵢ Space (weightedSegments tree base w wn)) := by
  classical
  let S := graph G
  let v := weight tree w
  letI : Fintype S.edgeSet := Fintype.ofFinite _
  have total := SuppressedTree.length tree w
  change (∑ e∈S.edgeFinset,v e)=(∑ e∈G.edgeFinset,w e) at total
  have pres (G' : SimpleGraph V) [Fintype G'.edgeSet] (g : Sym2 V→ℝ)
      (pos : 0<∑ ed∈G'.edgeFinset,g ed) : G'.edgeFinset.Nonempty := by
    by_contra! empty
    rw [empty,sum_empty] at pos
    exact (lt_irrefl _ pos)
  have ge := pres G w positive
  obtain ⟨edge,mem⟩ := ge
  letI : Nontrivial V := by
    induction edge using Sym2.inductionOn with
    | _ x y => exact ⟨x,y,(G.mem_edgeFinset.mp mem : G.Adj x y).ne⟩
  have count := size tree
  rw [Nat.card_eq_fintype_card] at count
  have existsEdge : S.edgeFinset.Nonempty := by
    by_contra! empty
    rw [empty,sum_empty] at total
    linarith
  obtain ⟨a,b,ab,all,only⟩ := one_edge (S := S) (by omega) existsEdge
  let T := weightedSegments tree base w wn
  let x := vertex T a.val
  let y := vertex T b.val
  have distXY : dist x y=∑ e∈G.edgeFinset,w e := by
    rw [←total,only,sum_singleton]
    change dist (vertex T a.val) (vertex T b.val)=v s(a,b)
    rw [weighted_vertex_dist,←SuppressedTree.distance tree w a b]
    simpa [v] using weightedPathDist_eq_sum (SuppressedTree.tree tree) v ab.toWalk (Walk.IsPath.of_adj ab)
  rw [←distXY]
  apply interval_of_two T x y
  intro z
  obtain ⟨r,t,h⟩ := terminals_span tree base w wn z
  rcases all r with rfl|rfl <;> rcases all t with rfl|rfl
  · change dist x x=dist x z+dist z x at h
    rw [_root_.dist_self, _root_.dist_comm z x] at h
    have eq : x=z := dist_eq_zero.mp (by linarith)
    simp [eq]
  · exact h
  · change dist y x=dist y z+dist z x at h
    rw [_root_.dist_comm y x,_root_.dist_comm y z,_root_.dist_comm z x] at h
    linarith
  · change dist y y=dist y z+dist z y at h
    rw [_root_.dist_self,_root_.dist_comm z y] at h
    have eq : y=z := dist_eq_zero.mp (by linarith)
    simp [eq]

end GraphBurning.LimitTransport
