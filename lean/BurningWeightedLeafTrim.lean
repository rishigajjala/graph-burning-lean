import BurningBranchMetric
import BurningBranchHeight

namespace GraphBurning.OptimalSplit.Tree
open SimpleGraph Finset GraphBurningProbe GraphBurning.TreeFourPoint MetricRealization TerminalSubgraphs
open scoped Classical
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

theorem adjacent_weighted (ht : G.IsTree) (w : Sym2 V → ℝ) {a b : V} (ab : G.Adj a b) :
    weightedPathDist G w a b = w s(a,b) := by
  rw [weightedPathDist_eq_sum ht w ab.toWalk (Walk.IsPath.of_adj ab)]
  simp

theorem weighted_comm (ht : G.IsTree) (w : Sym2 V → ℝ) (a b : V) :
    weightedPathDist G w a b = weightedPathDist G w b a := by
  obtain ⟨p,hp⟩ := ht.connected.exists_isPath a b
  rw [weightedPathDist_eq_sum ht w _ hp,weightedPathDist_eq_sum ht w p.reverse hp.reverse]
  simp

theorem leaf_split_dist (ht : G.IsTree) (w : Sym2 V → ℝ) {a b : V} (ab : G.Adj a b)
    (one : G.degree a = 1) {x : V} (ne : x≠a) :
    weightedPathDist G w a x = w s(a,b) + weightedPathDist G w b x := by
  have card : (G.neighborFinset a).card=1 := one
  obtain ⟨c,hc⟩ := card_eq_one.mp card
  have same {u : V} (au : G.Adj a u) : u=b := by
    have hu := (G.mem_neighborFinset _ _).mpr au
    have hb := (G.mem_neighborFinset _ _).mpr ab
    rw [hc,mem_singleton] at hu hb
    exact hu.trans hb.symm
  obtain ⟨p,hp⟩ := ht.connected.exists_isPath a x
  have hit : b ∈ p.support := by
    cases p with
    | nil => exact (ne rfl).elim
    | @cons _ y _ ay rest => exact (same ay) ▸ List.mem_cons_of_mem _ rest.start_mem_support
  rw [weighted_split ht w p hp hit,adjacent_weighted ht w ab]

noncomputable def trimmedWeight (w : Sym2 V → ℝ) (a b : V) (k : ℝ) (e : Sym2 V) :=
  if e=s(a,b) then k else w e

omit [Fintype V] in
theorem trim_nonneg {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0≤w e) (a b : V) {k : ℝ} (hk : 0≤k) :
    ∀ e ∈ G.edgeSet, 0 ≤ trimmedWeight w a b k e := by
  intro e he
  unfold trimmedWeight
  split <;> first | exact hk | exact hw e he

omit [Fintype V] in
theorem trim_pos {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0<w e) (a b : V) {k : ℝ} (hk : 0<k) :
    ∀ e ∈ G.edgeSet, 0 < trimmedWeight w a b k e := by
  intro e he
  unfold trimmedWeight
  split <;> first | exact hk | exact hw e he

theorem trim_others (ht : G.IsTree) (w : Sym2 V → ℝ) {a b x y : V} (one : G.degree a=1)
    (nx : x≠a) (ny : y≠a) (k : ℝ) :
    weightedPathDist G (trimmedWeight w a b k) x y = weightedPathDist G w x y := by
  obtain ⟨p,hp⟩ := ht.connected.exists_isPath x y
  have card : (G.neighborSet a).ncard=1 := by
    change Nat.card (G.neighborSet a)=1
    rw [Nat.card_eq_fintype_card,card_neighborSet_eq_degree,one]
  have na : a ∉ p.support := leaf_off_root_path p hp (mem_erase.mpr
    ⟨(Ne.symm ny),(mem_leavesAwayFromRoot G x a).mpr ⟨(Ne.symm nx),card⟩⟩)
  rw [weightedPathDist_eq_sum ht _ p hp,weightedPathDist_eq_sum ht _ p hp]
  apply sum_congr rfl
  intro f hf
  have ne : f ≠ s(a,b) := by
    rintro rfl
    exact na (p.fst_mem_support_of_mem_edges (List.mem_toFinset.mp hf))
  simp [trimmedWeight,ne]

/-- Shortening a terminal weighted edge embeds the shortened tree in the original
metric tree. Only its leaf moves, to the prescribed point of the original edge. -/
theorem trim_embedding (ht : G.IsTree) (w : Sym2 V → ℝ) (hw : ∀ e ∈ G.edgeSet, 0≤w e)
    {a b : V} (ab : G.Adj a b) (one : G.degree a=1) (k : ℝ) (hk : 0≤k) (base : V)
    (q : Space (weightedSegments ht base w hw))
    (bq : dist (vertex _ b) q = k) (qa : dist q (vertex _ a) = w s(a,b)-k) :
    ∃ f : Space (weightedSegments ht a (trimmedWeight w a b k) (trim_nonneg hw a b hk)) →
        Space (weightedSegments ht base w hw),
      Isometry f ∧ f (vertex _ a)=q ∧ ∀ x : V, x≠a → f (vertex _ x)=vertex _ x := by
  let W := trimmedWeight w a b k
  let src := weightedSegments ht a W (trim_nonneg hw a b hk)
  let tar := weightedSegments ht base w hw
  let loc (x : V) : Space tar := if x=a then q else vertex tar x
  have ba : dist (vertex tar b) (vertex tar a)=w s(a,b) := by
    rw [_root_.dist_comm,weighted_vertex_dist,adjacent_weighted ht w ab]
  have between : dist (vertex tar b) (vertex tar a) = dist (vertex tar b) q + dist q (vertex tar a) := by
    rw [ba,bq,qa]; ring
  have db (x : V) (ne : x≠a) : dist q (vertex tar x) = k + weightedPathDist G w b x := by
    rw [segment_distance (space_geometry tar) _ _ _ _ between,bq,_root_.dist_comm (vertex tar a) q,qa,
      weighted_vertex_dist,weighted_vertex_dist,leaf_split_dist ht w ab one ne]
    rw [max_eq_right (by linarith : weightedPathDist G w b x-k ≤
      w s(a,b)+weightedPathDist G w b x-(w s(a,b)-k))]
    ring
  have ds (x : V) (ne : x≠a) : dist (vertex src a) (vertex src x) = k + weightedPathDist G w b x := by
    rw [weighted_vertex_dist,leaf_split_dist ht W ab one ne,trim_others ht w one ab.ne.symm ne]
    simp [W,trimmedWeight]
  have keep (x y : V) : dist (loc x) (loc y)=dist (vertex src x) (vertex src y) := by
    by_cases nx : x=a <;> by_cases ny : y=a
    · simp [loc,nx,ny]
    · simpa [loc,nx,ny] using (db y ny).trans (ds y ny).symm
    · rw [_root_.dist_comm (loc x),_root_.dist_comm (vertex src x)]
      simpa [loc,nx,ny] using (db x nx).trans (ds x nx).symm
    · simp only [loc,if_neg nx,if_neg ny,tar,src,weighted_vertex_dist]
      exact (trim_others ht w one nx ny k).symm
  obtain ⟨f,iso,agree⟩ := extend_landmarks (space_geometry src) (space_geometry tar)
    (vertex src) loc keep (vertices_span ht a W (trim_nonneg hw a b hk))
  exact ⟨f,iso,by simpa [loc] using agree a,fun x ne => by simpa [loc,ne] using agree x⟩

end GraphBurning.OptimalSplit.Tree
