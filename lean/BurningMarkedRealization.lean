import BurningMarkedPartitionBounds
import BurningTerminalSubgraphs

namespace GraphBurning.TripodPartition
open SimpleGraph Finset TreeFourPoint MetricRealization TerminalSubgraphs
open scoped Classical
universe u v
variable {W : Type u} [Fintype W] {H : SimpleGraph W} {I : Type v} {L : ℕ} {allow : I → Set (Sym2 W)}

namespace Piece
variable (P : Piece H I L allow)

noncomputable def indexSet := univ.image P.id

omit [Fintype W] in
theorem indexSet_card : P.indexSet.card = P.marks := by
  rw [indexSet,card_image_of_injective _ P.id_inj,card_univ]
  rfl

omit [Fintype W] in
theorem has_tripod (positive : 0<P.marks) : Nonempty (Tripod P.G L) := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp positive
  exact ⟨P.mark i⟩

theorem original_edges (mark : I → Tripod H L) (P : Piece H I L (fun i => (mark i).edgeSet)) (j : P.K) :
    (Sym2.map P.embed) '' (P.mark j).edgeSet = (mark (P.id j)).edgeSet := by
  apply Set.eq_of_subset_of_ncard_le
  · rintro x ⟨e,he,rfl⟩
    exact P.original j e he
  · rw [Set.ncard_image_of_injective _ (Sym2.map.injective P.injective),
      (P.mark j).edgeSet_ncard,(mark _).edgeSet_ncard]
  · exact Set.toFinite _

theorem contains_original (mark : I → Tripod H L) (P : Piece H I L (fun i => (mark i).edgeSet))
    {i : I} (hi : i∈P.indexSet) : (mark i).edgeSet ⊆ P.edges := by
  obtain ⟨j,_,rfl⟩ := mem_image.mp hi
  rw [← P.original_edges mark j]
  rintro _ ⟨e,he,rfl⟩
  exact mem_image.mpr ⟨e,P.G.mem_edgeFinset.mpr ((P.mark j).edgeSet_subset he),rfl⟩

/-- An injective graph map between trees preserves all weighted vertex distances
when the weights are pulled back along the map. -/
theorem vertex_distance (tree : H.IsTree) (w : Sym2 W → ℝ) (x y : P.V) :
    weightedPathDist P.G (w ∘ Sym2.map P.embed) x y = weightedPathDist H w (P.embed x) (P.embed y) := by
  obtain ⟨p,hp⟩ := P.tree.connected.exists_isPath x y
  rw [weightedPathDist_eq_sum P.tree _ p hp,weightedPathDist_eq_sum tree _ (p.map P.embed) (hp.map P.injective),
    Walk.edges_map]
  have img : (p.edges.map (Sym2.map P.embed)).toFinset = p.edges.toFinset.image (Sym2.map P.embed) := by ext; simp
  rw [img,sum_image (Sym2.map.injective P.injective).injOn]
  apply sum_congr _ (fun _ _ => rfl)
  ext; simp

omit [Fintype W] in
theorem weight_nonneg (w : Sym2 W → ℝ) (nn : ∀ e∈H.edgeSet,0≤w e) :
    ∀ e∈P.G.edgeSet, 0 ≤ (w ∘ Sym2.map P.embed) e := by
  intro e he
  induction e using Sym2.inductionOn with | _ a b => exact nn _ (P.embed.map_adj he)

noncomputable def root : P.V := Classical.choice P.tree.connected.nonempty
noncomputable abbrev model (w : Sym2 W → ℝ) (nn : ∀ e∈H.edgeSet,0≤w e) :=
  weightedSegments P.tree P.root (w ∘ Sym2.map P.embed) (P.weight_nonneg w nn)

theorem metric_inclusion (tree : H.IsTree) (base : W) (w : Sym2 W → ℝ) (nn : ∀ e∈H.edgeSet,0≤w e) :
    ∃ f : Space (P.model w nn) → Space (weightedSegments tree base w nn), Isometry f ∧
      ∀ x : P.V, f (vertex _ x) = vertex _ (P.embed x) := by
  apply extend_landmarks (space_geometry _) (space_geometry _)
  · intro x y; rw [weighted_vertex_dist,weighted_vertex_dist]; exact (P.vertex_distance tree w x y).symm
  · exact vertices_span P.tree P.root _ _

noncomputable def inclusion (tree : H.IsTree) (base : W) (w : Sym2 W → ℝ) (nn : ∀ e∈H.edgeSet,0≤w e) :=
  (P.metric_inclusion tree base w nn).choose

theorem inclusion_iso (tree : H.IsTree) (base : W) (w : Sym2 W → ℝ) (nn : ∀ e∈H.edgeSet,0≤w e) :
    Isometry (P.inclusion tree base w nn) := (P.metric_inclusion tree base w nn).choose_spec.1

theorem inclusion_vertex (tree : H.IsTree) (base : W) (w : Sym2 W → ℝ) (nn : ∀ e∈H.edgeSet,0≤w e) (u : P.V) :
    P.inclusion tree base w nn (vertex _ u) = vertex _ (P.embed u) :=
  (P.metric_inclusion tree base w nn).choose_spec.2 u

end Piece

theorem Partition.retained_distinct (mark : I → Tripod H L) {a k : ℕ}
    {ps : List (Piece H I L (fun i => (mark i).edgeSet))}
    (q : Partition a H.edgeFinset.card k H.edgeFinset ps) (positive : 0<L) :
    ps.Pairwise (fun P Q => Disjoint P.indexSet Q.indexSet) := by
  apply q.edge_disjoint.imp
  intro P Q disj
  apply Finset.disjoint_left.mpr
  intro i pi qi
  have n := (mark i).edgeSet_ncard
  have non : (mark i).edgeSet.Nonempty := by
    by_contra! empty
    rw [empty,Set.ncard_empty] at n
    omega
  obtain ⟨e,he⟩ := non
  exact Finset.disjoint_left.mp disj (P.contains_original mark pi he) (Q.contains_original mark qi he)

/-- Every point of a nontrivial finite weighted tree lies on the realized segment
of an original edge. This also allows zero-length edges. -/
theorem point_on_edge [Nontrivial W] (tree : H.IsTree) (base : W) (w : Sym2 W → ℝ)
    (nn : ∀ e∈H.edgeSet,0≤w e) (z : Space (weightedSegments tree base w nn)) :
    ∃ a b : W, H.Adj a b ∧
      dist (vertex (weightedSegments tree base w nn) a) (vertex _ b) = dist (vertex _ a) z + dist z (vertex _ b) := by
  let R := weightedSegments tree base w nn
  let J := vertex R
  obtain ⟨a,b,bet⟩ := vertices_span tree base w nn z
  obtain ⟨p,hp⟩ := tree.connected.exists_isPath a b
  suffices step : ∀ {u v : W} (p : H.Walk u v), p.IsPath → dist (J u) (J v) = dist (J u) z + dist z (J v) →
      ∃ x y, H.Adj x y ∧ dist (J x) (J y) = dist (J x) z+dist z (J y) from step p hp bet
  intro u v p
  induction p with
  | @nil u =>
    intro _ bet
    have eq : J u=z := dist_eq_zero.mp (by
      rw [_root_.dist_self,_root_.dist_comm z (J u)] at bet; linarith)
    obtain ⟨t,ut⟩ := tree.connected.preconnected.exists_adj_of_nontrivial u
    exact ⟨u,t,ut,by rw [←eq]; simp⟩
  | @cons u t v ut p ih =>
    intro simple bet
    have middle : dist (J u) (J v)=dist (J u) (J t)+dist (J t) (J v) := by
      simp only [J,R,weighted_vertex_dist]
      exact weighted_split tree w (.cons ut p) simple (List.mem_cons_of_mem _ p.start_mem_support)
    have f := segment_distance (space_geometry R) (J u) (J v) z (J t) bet
    rcases max_cases (dist (J u) (J t)-dist (J u) z) (dist (J v) (J t)-dist (J v) z) with h|h
    · rw [h.1] at f; exact ⟨u,t,ut,by linarith⟩
    · rw [h.1,_root_.dist_comm (J v) (J t),_root_.dist_comm (J v) z,_root_.dist_comm z (J t)] at f
      exact ih simple.of_cons (by linarith)

/-- The weighted piece realizations jointly cover the entire metric realization. -/
theorem Partition.realizations_cover [Nontrivial W] {a k : ℕ} {ps : List (Piece H I L allow)}
    (part : Partition a H.edgeFinset.card k H.edgeFinset ps) (tree : H.IsTree) (base : W) (w : Sym2 W → ℝ)
    (nn : ∀ e∈H.edgeSet,0≤w e) (z : Space (weightedSegments tree base w nn)) :
    ∃ P∈ps, z ∈ Set.range (P.inclusion tree base w nn) := by
  let R := weightedSegments tree base w nn
  obtain ⟨x,y,xy,between⟩ := point_on_edge tree base w nn z
  obtain ⟨P,mem,leg⟩ := part.covered s(x,y) (H.mem_edgeFinset.mpr xy)
  obtain ⟨e,he,eq⟩ := mem_image.mp leg
  refine ⟨P,mem,?_⟩
  induction e using Sym2.inductionOn with
  | _ u v =>
    apply OptimalSplit.Tree.segment_in_range (space_geometry _) (space_geometry R)
      (P.inclusion_iso tree base w nn) (a:=vertex _ u) (b:=vertex _ v)
    rw [P.inclusion_vertex,P.inclusion_vertex]
    change s(P.embed u,P.embed v)=s(x,y) at eq
    rcases Sym2.eq_iff.mp eq with d|d
    · simpa only [d.1,d.2] using between
    · rw [d.1,d.2,_root_.dist_comm (vertex R y) (vertex R x),_root_.dist_comm (vertex R y) z,
        _root_.dist_comm z (vertex R x),add_comm]
      exact between

end GraphBurning.TripodPartition
