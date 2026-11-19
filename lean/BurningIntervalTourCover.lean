import BurningRecoveredIntegerModels
import BurningTerminalTour
import BurningPathPacking

namespace GraphBurning.IntervalCover

open SimpleGraph Finset GraphBurningProbe GraphBurning.TerminalTour GraphBurning.StarExtraction
open scoped Classical
variable {V : Type*} {G : SimpleGraph V}

private theorem duration_unit [Fintype G.edgeSet] {a b : V} (q : G.Walk a b) :
    duration (fun _ => 1) q=(q.length:ℝ) := by
  classical
  have sub : q.edges.toFinset⊆G.edgeFinset :=
    fun _ he => G.mem_edgeFinset.mpr (q.edges_subset_edgeSet (List.mem_toFinset.mp he))
  have count : (∑ e∈q.edges.toFinset,q.edges.count e)=q.length := by
    have h := Multiset.toFinset_sum_count_eq (q.edges : Multiset (Sym2 V))
    simp [q.length_edges] at h ⊢
  rw [duration]
  simp only [mul_one,←Nat.cast_sum]
  apply congrArg Nat.cast
  rw [←sum_subset sub (f := q.edges.count)]
  · exact count
  · intro e _ he
    exact List.count_eq_zero_of_not_mem (fun h => he (List.mem_toFinset.mpr h))

/-- Following a path between a and b and detouring once through each
branch gives a walk covering all vertices with length 2E-dist(a,b). -/
theorem covering_walk [Fintype V] (tree : G.IsTree) (a b : V) :
    ∃ q : G.Walk a b,(∀ x,x∈q.support) ∧ q.length+G.dist a b=2*G.edgeSet.ncard := by
  classical
  obtain ⟨q,all,len,_⟩ := weighted_terminal_contour tree a b (fun _ => 1) (by intros; norm_num)
  have lenOne : TreeFourPoint.weightedPathDist G (fun _ => 1) a b=(G.dist a b:ℝ) := by
    simpa using scaled_tree_distance tree 1 a b
  have edges : G.edgeFinset.card=G.edgeSet.ncard := by rw [←G.coe_edgeFinset,Set.ncard_coe_finset]
  rw [duration_unit,lenOne] at len
  simp only [sum_const,nsmul_eq_mul,mul_one,edges] at len
  refine ⟨q,all,?_⟩
  exact_mod_cast (show (q.length:ℝ)+G.dist a b=2*G.edgeSet.ncard by linarith)

private theorem interval_distance {a b : V} (q : G.Walk a b) {i j : ℕ} (le : i≤j) :
    G.dist (q.getVert i) (q.getVert j)≤j-i := by
  let seg := (q.drop i).take (j-i)
  have toJ : (q.drop i).getVert (j-i)=q.getVert j := by rw [Walk.drop_getVert,Nat.add_sub_of_le le]
  have h := G.dist_le (seg.copy rfl toJ)
  simpa [seg,Walk.take_length] using h.trans (by simp [seg, Walk.take_length])

theorem walk_cover {a b : V} (q : G.Walk a b) (S : Finset ℕ)
    (capacity : q.length+1≤∑ r∈S,(2*r+1)) :
    ∃ c : S→V,∀ x∈q.support,∃ r : S,G.dist (c r) x≤r.val := by
  classical
  obtain ⟨center,hit⟩ := path_cover_by_finset (by omega : 0<q.length+1) S capacity
  refine ⟨fun r => q.getVert (center r).val,fun x hx => ?_⟩
  obtain ⟨i,rfl,inside⟩ := Walk.mem_support_iff_exists_getVert.mp hx
  let j : Fin (q.length+1) := ⟨i,by omega⟩
  obtain ⟨r,hr⟩ := hit j
  obtain ⟨left,right⟩ := (path_dist_le_iff ..).mp hr
  change (center r).val≤ i+r.val at left
  change i≤(center r).val+r.val at right
  have lim := (center r).isLt
  by_cases le : (center r).val≤ i
  · exact ⟨r,(interval_distance q le).trans (by omega)⟩
  · refine ⟨r,?_⟩
    rw [G.dist_comm]
    exact (interval_distance q (by omega)).trans (by omega)

/-- A piece of length E whose endpoints are at distance at least E-h
takes at most E+h+1 units of path capacity. Each ball keeps its label. -/
theorem interval_piece_cover [Fintype V] (tree : G.IsTree) (a b : V) (h : ℕ)
    (thin : G.edgeSet.ncard≤G.dist a b+h) (S : Finset ℕ)
    (capacity : G.edgeSet.ncard+h+1≤∑ r∈S,(2*r+1)) :
    ∃ c : S→V,∀ x,∃ r : S,G.dist (c r) x≤r.val := by
  obtain ⟨q,all,len⟩ := covering_walk tree a b
  obtain ⟨c,hit⟩ := walk_cover q S (by omega)
  exact ⟨c,fun x => hit x (all x)⟩

end GraphBurning.IntervalCover
