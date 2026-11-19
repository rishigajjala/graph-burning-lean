import BurningSuppressedRealization
import BurningChainLayout

open SimpleGraph GraphBurningProbe GraphBurning.TreeFourPoint GraphBurning.MetricRealization
open scoped Classical

namespace GraphBurning.ZeroEdgeQuotient

variable {V : Type*} {G : SimpleGraph V} (w : Sym2 V → ℝ)

/-- The connected components of the forest containing exactly the zero edges. -/
abbrev zeroForest (G : SimpleGraph V) (w : Sym2 V → ℝ) := G.deleteEdges {e | w e ≠ 0}
abbrev Classes (G : SimpleGraph V) (w : Sym2 V → ℝ) := (zeroForest G w).ConnectedComponent
abbrev project (G : SimpleGraph V) (w : Sym2 V → ℝ) := (zeroForest G w).connectedComponentMk

def graph (G : SimpleGraph V) (w : Sym2 V → ℝ) : SimpleGraph (Classes G w) where
  Adj A B := A ≠ B ∧ ∃ x y : V,G.Adj x y ∧ project G w x=A ∧ project G w y=B
  symm := ⟨fun _ _ ⟨ne,x,y,h,hx,hy⟩ => ⟨ne.symm,y,x,h.symm,hy,hx⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem project_surjective : Function.Surjective (project G w) :=
  fun C => ConnectedComponent.ind (fun x => ⟨x,rfl⟩) C

theorem zero_identified {x y : V} (xy : G.Adj x y) (zero : w s(x,y)=0) :
    project G w x=project G w y :=
  ConnectedComponent.connectedComponentMk_eq_of_adj (G := zeroForest G w)
    (deleteEdges_adj.mpr ⟨xy,fun h => h zero⟩)

theorem connected (tree : G.IsTree) : (graph G w).Connected :=
  connected_of_surjective_edge_or_eq tree.connected (project G w) (project_surjective w)
    (fun x y xy => by
      by_cases h : project G w x=project G w y
      · exact Or.inl h
      · exact Or.inr ⟨h,x,y,xy,rfl,rfl⟩)

private def side {e : Sym2 V} (he : w e ≠ 0) : Classes G w → (G.deleteEdges {e}).ConnectedComponent :=
  ConnectedComponent.map (Hom.ofLE (show zeroForest G w ≤ G.deleteEdges {e} by
    intro a b h
    obtain ⟨ab,nz⟩ := deleteEdges_adj.mp h
    apply deleteEdges_adj.mpr ⟨ab,?_⟩
    rintro rfl
    exact nz he))

private theorem side_cross (tree : G.IsTree) {x y : V} (xy : G.Adj x y) (pos : w s(x,y)≠0) :
    side (G := G) w pos (project G w x) ≠ side w pos (project G w y) :=
  fun eq => cut_endpoints_disconnected tree xy (ConnectedComponent.exact eq)

private theorem side_match {e : Sym2 V} (he : w e ≠ 0) {x y : V}
    (xy : G.Adj x y) (avoid : s(x,y)≠e) :
    side (G := G) w he (project G w x)=side w he (project G w y) :=
  ConnectedComponent.connectedComponentMk_eq_of_adj (G := G.deleteEdges {e})
    (deleteEdges_adj.mpr ⟨xy,avoid⟩)

theorem positive_edge {e : Sym2 V} (tree : G.IsTree) (edge : e∈G.edgeSet) (pos : w e≠0) :
    Sym2.map (project G w) e ∈ (graph G w).edgeSet := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    have xy : G.Adj x y := edge
    exact ⟨fun h => side_cross w tree xy pos (congrArg (side w pos) h),x,y,xy,rfl,rfl⟩

private theorem positive_injective (tree : G.IsTree) {e f : Sym2 V} (ee : e∈G.edgeSet)
    (fe : f∈G.edgeSet) (pos : w e≠0)
    (eq : Sym2.map (project G w) e=Sym2.map (project G w) f) : e=f := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    induction f using Sym2.inductionOn with
    | _ u v =>
      by_contra ne
      have diff := side_cross w tree (ee : G.Adj x y) pos
      have same := side_match w pos (fe : G.Adj u v) (Ne.symm ne)
      change s(project G w x,project G w y)=s(project G w u,project G w v) at eq
      rcases Sym2.eq_iff.mp eq with ⟨a,b⟩|⟨a,b⟩
      · exact diff ((congrArg _ a).trans (same.trans (congrArg _ b).symm))
      · exact diff ((congrArg _ a).trans (same.symm.trans (congrArg _ b).symm))

private theorem exists_lift {f : Sym2 (Classes G w)} (edge : f ∈ (graph G w).edgeSet) :
    ∃ e : Sym2 V,e∈G.edgeSet ∧ w e≠0 ∧ Sym2.map (project G w) e=f := by
  induction f using Sym2.inductionOn with
  | _ A B =>
    obtain ⟨ne,x,y,xy,rfl,rfl⟩ := (show (graph G w).Adj A B from edge)
    exact ⟨s(x,y),xy,fun zero => ne (zero_identified w xy zero),rfl⟩

private theorem same_after_step {e : Sym2 V} (he : w e≠0) {A B : Classes G w}
    (step : ((graph G w).deleteEdges {Sym2.map (project G w) e}).Adj A B) :
    side w he A=side w he B := by
  obtain ⟨adj,notEdge⟩ := deleteEdges_adj.mp step
  obtain ⟨_,x,y,xy,rfl,rfl⟩ := adj
  apply side_match w he xy
  rintro rfl
  exact notEdge rfl

private theorem same_after_walk {e : Sym2 V} (he : w e≠0) {A B : Classes G w}
    (p : ((graph G w).deleteEdges {Sym2.map (project G w) e}).Walk A B) :
    side w he A=side w he B := by
  induction p with
  | nil => rfl
  | cons xy _ ih => exact (same_after_step w he xy).trans ih

/-- Deleting a surviving edge induces exactly the original cut on all
vertex classes. No positive coordinate disappears in the quotient. -/
theorem cut_iff (tree : G.IsTree) {e : Sym2 V} (edge : e∈G.edgeSet) (he : w e≠0)
    (x y : V) :
    (G.deleteEdges {e}).Reachable x y ↔
    ((graph G w).deleteEdges {Sym2.map (project G w) e}).Reachable (project G w x) (project G w y) := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => exact Reachable.rfl
    | @cons x z y adj q ih =>
      obtain ⟨xz,avoid⟩ := deleteEdges_adj.mp adj
      by_cases same : project G w x=project G w z
      · rwa [same]
      · have clean : ((graph G w).deleteEdges {Sym2.map (project G w) e}).Adj (project G w x) (project G w z) := by
          rw [deleteEdges_adj]
          refine ⟨⟨same,x,z,xz,rfl,rfl⟩,?_⟩
          intro eq
          exact avoid (positive_injective w tree edge (G.mem_edgeSet.mpr xz) he (Set.mem_singleton_iff.mp eq).symm).symm
        exact clean.reachable.trans ih
  · rintro ⟨p⟩
    exact ConnectedComponent.exact (same_after_walk w he p)

theorem tree (ambient : G.IsTree) : (graph G w).IsTree := by
  refine ⟨connected w ambient,isAcyclic_iff_forall_adj_isBridge.mpr ?_⟩
  intro A B adj
  obtain ⟨ne,x,y,xy,rfl,rfl⟩ := adj
  have pos : w s(x,y) ≠ 0 := fun zero => ne (zero_identified w xy zero)
  apply isBridge_iff.mpr
  intro reachable
  exact cut_endpoints_disconnected ambient xy ((cut_iff w ambient (e := s(x,y)) xy pos x y).mpr reachable)

/-- The unique original positive edge joining the endpoint classes
supplies the weight of every genuine quotient edge. -/
noncomputable def weight (G : SimpleGraph V) (w : Sym2 V → ℝ) (f : Sym2 (Classes G w)) : ℝ :=
  if edge : f ∈ (graph G w).edgeSet then w (exists_lift w edge).choose else 0

theorem weight_project (tree : G.IsTree) {e : Sym2 V} (edge : e∈G.edgeSet) (he : w e≠0) :
    weight G w (Sym2.map (project G w) e)=w e := by
  let f := Sym2.map (project G w) e
  have hf := positive_edge w tree edge he
  rw [weight,dif_pos hf]
  obtain ⟨ee,hp,eq⟩ := (exists_lift w hf).choose_spec
  exact congrArg w (positive_injective w tree ee edge hp eq)

theorem weight_positive (wn : ∀ e∈G.edgeSet,0 ≤ w e) (f : Sym2 (Classes G w))
    (hf : f ∈ (graph G w).edgeSet) : 0 < weight G w f := by
  rw [weight,dif_pos hf]
  obtain ⟨edge,ne,_⟩ := (exists_lift w hf).choose_spec
  exact lt_of_le_of_ne (wn _ edge) ne.symm

private theorem sum_over_edges [Fintype G.edgeSet] [Fintype (graph G w).edgeSet]
    (tree : G.IsTree) (v : Sym2 V → ℝ) (u : Sym2 (Classes G w) → ℝ)
    (zero : ∀ e∈G.edgeSet,w e=0 → v e=0)
    (pos : ∀ e∈G.edgeSet,w e≠0 → u (Sym2.map (project G w) e)=v e) :
    (∑ f∈(graph G w).edgeFinset,u f) = ∑ e∈G.edgeFinset,v e := by
  classical
  let S := G.edgeFinset.filter (fun e => w e≠0)
  let m := Sym2.map (project G w)
  have im : S.image m=(graph G w).edgeFinset := by
    ext f
    rw [Finset.mem_image,(graph G w).mem_edgeFinset]
    constructor
    · rintro ⟨e,hs,rfl⟩
      obtain ⟨edge,hp⟩ := Finset.mem_filter.mp hs
      exact positive_edge w tree (G.mem_edgeFinset.mp edge) hp
    · intro fgood
      obtain ⟨e,edge,hp,eq⟩ := exists_lift w fgood
      exact ⟨e,Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr edge,hp⟩,eq⟩
  rw [← im,Finset.sum_image (fun e he f hf eq => positive_injective w tree
    (G.mem_edgeFinset.mp (Finset.mem_filter.mp he).1) (G.mem_edgeFinset.mp (Finset.mem_filter.mp hf).1)
    (Finset.mem_filter.mp he).2 eq)]
  calc
    _ = ∑ e∈S,v e := Finset.sum_congr rfl (fun e he =>
      pos _ (G.mem_edgeFinset.mp (Finset.mem_filter.mp he).1) (Finset.mem_filter.mp he).2)
    _ = _ := Finset.sum_subset (Finset.filter_subset ..) (fun e he out => zero _ (G.mem_edgeFinset.mp he)
      (not_not.mp (fun hp => out (Finset.mem_filter.mpr ⟨he,hp⟩))))

theorem length [Fintype G.edgeSet] [Fintype (graph G w).edgeSet] (ambient : G.IsTree) :
    (∑ f ∈ (graph G w).edgeFinset,weight G w f) = ∑ e ∈ G.edgeFinset,w e :=
  sum_over_edges w ambient w _ (fun _ _ h => h) (fun _ => weight_project w ambient)

private theorem dist_eq_cuts {U : Type*} (H : SimpleGraph U) [Fintype H.edgeSet]
    (v : Sym2 U → ℝ) (a b : U) : weightedPathDist H v a b =
    ∑ e ∈ H.edgeFinset,if (H.deleteEdges {e}).Reachable a b then 0 else v e := rfl

theorem distance [Fintype G.edgeSet] [Fintype (graph G w).edgeSet] (ambient : G.IsTree)
    (x y : V) : weightedPathDist (graph G w) (weight G w) (project G w x) (project G w y) =
    weightedPathDist G w x y := by
  rw [dist_eq_cuts,dist_eq_cuts]
  apply sum_over_edges w ambient
  · intro e _ z; simp [z]
  · intro e edge nz
    rw [← cut_iff w ambient edge nz,weight_project w ambient edge nz]

#print axioms tree
#print axioms cut_iff
#print axioms length
#print axioms distance
#print axioms weight_positive
end GraphBurning.ZeroEdgeQuotient
