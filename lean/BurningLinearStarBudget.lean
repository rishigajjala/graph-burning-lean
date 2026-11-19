import BurningMetricPackingCover
import BurningStarBranchCore
import BurningSeparatedMetricTips

open SimpleGraph GraphBurning.MetricRealization GraphBurning.TreeFourPoint GraphBurning.TerminalSubgraphs
open GraphBurning.StarStability GraphBurning.BudgetDiscretization GraphBurning.GraphStarStability
open GraphBurning.FiniteTreeDemand

namespace GraphBurning.LinearStarBudget

/-- Least scale-one uniform coefficient passing every finite probability
test on the specified sites. -/
noncomputable def coefficient {X Y : Type*} [Fintype X] [PseudoMetricSpace Y] (site : X → Y) : ℝ :=
  sInf {b : ℝ | 0 ≤ b ∧ ∀ w : X → ℝ, (∀ x,0 ≤ w x) → (∑ x,w x)=1 →
    1 ≤ b * J (metricConcentration site w) 0 1}

theorem coefficient_le {X Y : Type*} [Fintype X] [PseudoMetricSpace Y] (site : X → Y)
    {b : ℝ} (bn : 0 ≤ b)
    (valid : ∀ w : X → ℝ,(∀ x,0 ≤ w x) → (∑ x,w x)=1 → 1 ≤ b*J (metricConcentration site w) 0 1) :
    coefficient site ≤ b :=
  csInf_le ⟨0,fun _ hx => hx.1⟩ ⟨bn,valid⟩

theorem ordinary_le {X Y : Type*} [Fintype X] [PseudoMetricSpace Y] (site : X → Y) {a d : ℝ}
    (a0 : 0 < a) (d0 : 0 ≤ d)
    (test : ∀ w : X → ℝ,(∀ x,0 ≤ w x) → (∑ x,w x)=1 →
      d*skew (metricConcentration site w) ≤ J (metricConcentration site w) 0 1-1/a)
    [Nonempty Y] : coefficient site ≤ a := by
  apply coefficient_le site a0.le
  intro w wn unit
  let m := metricConcentration site w
  have hm : Monotone m := metricConcentration_mono site w wn
  have zero := oscillation_le_skew hm (b := 1/2) (ε := 1/2) (by norm_num) (le_refl _) (le_refl _)
  have sk : 0 ≤ skew m := by simpa using zero
  have h := test w wn unit
  change d*skew m ≤ J m 0 1-1/a at h
  have b : 1/a ≤ J m 0 1 := by linarith [mul_nonneg d0 sk]
  linarith [(div_le_iff₀ a0).mp b, mul_comm a (J m 0 1)]

/-- For k<a, a common-radius cover and the skew test force a deficit
at least d(1-R)(a-k)/4. -/
theorem cover_forces_deficit {X Y : Type*} [Fintype X] [PseudoMetricSpace Y] [Nonempty Y]
    (site : X → Y) (C : Finset Y) {k a d R : ℝ}
    (k0 : 0 < k) (ka : k < a) (num : (C.card : ℝ) ≤ k) (r0 : 0 ≤ R) (r1 : R < 1)
    (d0 : 0 ≤ d) (d1 : d ≤ 1) (hit : ∀ x,∃ c∈C,dist c (site x) ≤ R)
    (test : ∀ w : X → ℝ,(∀ x,0 ≤ w x) → (∑ x,w x)=1 →
      d*skew (metricConcentration site w) ≤ J (metricConcentration site w) 0 1-1/a) :
    d*(1-R)*(a-k)/4 ≤ a-coefficient site := by
  let c := d*(1-R)/2
  have a0 := k0.trans ka
  have c0 : 0 ≤ c := div_nonneg (mul_nonneg d0 (sub_nonneg.mpr r1.le)) (by norm_num)
  have c1 : c ≤ 1 := by dsimp [c]; nlinarith [mul_nonneg d0 r0]
  have den : 0 < k+a*c := by positivity
  have same : a-a*c*(a-k)/(k+a*c)=a*k*(1+c)/(k+a*c) := by field_simp; ring
  have coeff := coefficient_le site (b := a-a*c*(a-k)/(k+a*c)) (by rw [same]; positivity)
    (fun w wn unit => CheapCoverGain.cheap_cover site w wn unit C k0 ka num r0 r1 (fun x _ => hit x) d0 (test w wn unit))
  have weak : c*(a-k)/2 ≤ a*c*(a-k)/(k+a*c) := by
    apply (le_div_iff₀ den).mpr
    have vb := mul_le_mul_of_nonneg_left
      (show k+a*c ≤ 2*a by nlinarith [mul_nonneg a0.le (sub_nonneg.mpr c1)])
      (mul_nonneg c0 (sub_nonneg.mpr ka.le))
    nlinarith
  change d*(1-R)*(a-k)/4 ≤ a-coefficient site
  have eq : d*(1-R)*(a-k)/4 = c*(a-k)/2 := by dsimp [c]; ring
  linarith

/-- Distances in a connected subtree are at most its total weight. -/
theorem subtree_distance {V : Type*} [Finite V] {G : SimpleGraph V} [Fintype G.edgeSet]
    (tree : G.IsTree) (w : Sym2 V → ℝ) (hw : ∀ e ∈ G.edgeSet,0 ≤ w e)
    (C : G.Subgraph) (conn : C.Connected) (x y : C.verts) :
    weightedPathDist G w x.val y.val ≤ ∑ e ∈ ambientEdges C,w e := by
  classical
  letI : DecidableEq C.verts := Classical.decEq _
  letI : Fintype C.coe.edgeSet := Fintype.ofFinite _
  obtain ⟨q,simple⟩ := conn.coe.exists_isPath x y
  have ac : C.coe.IsTree := ⟨conn.coe,tree.isAcyclic.subgraph C⟩
  rw [← subgraph_dist tree C conn w x y,weightedPathDist_eq_sum ac _ q simple,← subgraph_length C w]
  change (∑ e ∈ _, w (Sym2.map C.hom e)) ≤ _
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro e he
    exact C.coe.mem_edgeFinset.mpr (q.edges_subset_edgeSet (List.mem_toFinset.mp he))
  intro e he _
  have ec := C.coe.mem_edgeFinset.mp he
  rw [C.edgeSet_coe] at ec
  exact hw _ (C.edgeSet_subset ec)

/-- The union of the central subtree and any one limb fits a common
ball of radius half its combined length. -/
theorem limb_cover {I V : Type*} [Fintype I] [Nonempty I] [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (tree : G.IsTree) (base : V) (w : Sym2 V → ℝ)
    (hw : ∀ e ∈ G.edgeSet,0 ≤ w e) (A : I → Region G) (K : G.Subgraph) (kc : K.Connected)
    (meet : ∀ i,K.verts ∩ (A i).subgraph.verts={(A i).root.val})
    (all : ∀ x,x ∈ K.verts ∨ ∃ i,x∈(A i).subgraph.verts)
    (apart : ∀ i,Disjoint K.edgeSet (A i).subgraph.edgeSet) {B r t : ℝ}
    (budget : (∑ e ∈ ambientEdges K,w e)+(∑ i,((A i).piece tree base w hw).offPath) ≤ B)
    (high : ∀ i,weightedPathDist G w (A i).root.val (A i).tip.val ≤ r)
    (t0 : 0 ≤ t) (room : r+B ≤ 2*t) :
    ∃ C : Finset (Space (weightedSegments tree base w hw)), C.card ≤ Fintype.card I ∧
      ∀ x,∃ c∈C,dist c (vertex (weightedSegments tree base w hw) x) ≤ t := by
  classical
  let T := weightedSegments tree base w hw
  letI : Nonempty (Space T) := ⟨vertex T base⟩
  let D (i : I) := K ⊔ (A i).subgraph
  have connect (i : I) : (D i).Connected := by
    have h : (A i).root.val ∈ K.verts ∩ (A i).subgraph.verts := by rw [meet i]; exact Set.mem_singleton _
    exact Subgraph.connected_sup kc.preconnected (A i).connected.preconnected ⟨_,h⟩
  have enough (i : I) : (∑ e ∈ ambientEdges (D i),w e) ≤ 2*t := by
    have union : ambientEdges (D i)=ambientEdges K ∪ ambientEdges (A i).subgraph := by
      ext e
      simp only [D,mem_ambientEdges,Subgraph.edgeSet_sup,Set.mem_union,Finset.mem_union]
    have dis : Disjoint (ambientEdges K) (ambientEdges (A i).subgraph) :=
      Finset.disjoint_left.mpr (fun _ h1 h2 => Set.disjoint_left.mp (apart i) (mem_ambientEdges.mp h1) (mem_ambientEdges.mp h2))
    rw [union,Finset.sum_union dis]
    have part := Finset.single_le_sum (f := fun j => ((A j).piece tree base w hw).offPath)
      (fun j _ => ((A j).piece tree base w hw).offPath_nonneg) (Finset.mem_univ i)
    rw [Region.piece_offPath,SeparatedTipHub.symm_dist tree w hw (A i).tip.val (A i).root.val] at part
    linarith [high i]
  let U (i : I) := (Finset.univ : Finset V).filter (fun v => v ∈ (D i).verts)
  have fit (i : I) : Fits (vertex T) t (U i) := by
    intro x hx y hy
    rw [weighted_vertex_dist]
    exact (subtree_distance tree w hw (D i) (connect i) ⟨x,(Finset.mem_filter.mp hx).2⟩ ⟨y,(Finset.mem_filter.mp hy).2⟩).trans (enough i)
  choose c hit using fun i => (fits_iff_exists_ball (space_geometry T) (vertex T) t0 (U i)).mp (fit i)
  refine ⟨Finset.univ.image c,(Finset.card_image_le.trans_eq Finset.card_univ),?_⟩
  intro x
  have inU : ∃ i,x ∈ (D i).verts := by
    rcases all x with hx|⟨i,hx⟩
    · exact ⟨Classical.choice inferInstance,Or.inl hx⟩
    · exact ⟨i,Or.inr hx⟩
  obtain ⟨i,hi⟩ := inU
  exact ⟨c i,Finset.mem_image_of_mem _ (Finset.mem_univ i),hit i x (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)⟩

#print axioms ordinary_le
#print axioms cover_forces_deficit
#print axioms limb_cover
end GraphBurning.LinearStarBudget
