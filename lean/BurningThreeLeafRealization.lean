import BurningThreeLeafShape

open Set SimpleGraph GraphBurningProbe
open GraphBurning.SuppressedTree GraphBurning.MetricRealization GraphBurning.OptimalSplit GraphBurning.TreeFourPoint
open scoped Classical

namespace GraphBurning.TripodGain

private noncomputable def clipped (a : ℝ) (an : 0≤a) (x : ℝ) : Icc 0 a :=
  ⟨max 0 (min x a),le_max_left ..,max_le an (min_le_right ..)⟩

private theorem clipped_dist (a : ℝ) (an : 0≤a) (x y : ℝ) :
    dist (clipped a an x) (clipped a an y) ≤ |x-y| := by
  change |max 0 (min x a)-max 0 (min y a)| ≤ _
  have low := abs_min_sub_min_le_max x a y a
  have high := abs_max_sub_max_le_max 0 (min x a) 0 (min y a)
  simp only [sub_self,abs_zero] at low high
  rw [max_eq_left (abs_nonneg (x-y))] at low
  rw [max_eq_right (abs_nonneg (min x a-min y a))] at high
  exact high.trans low

private theorem clipped_eq (a x : ℝ) (hx : x∈Icc 0 a) : (clipped a (hx.1.trans hx.2) x).val=x :=
  (max_eq_right (hx.1.trans_eq (min_eq_left hx.2).symm)).trans (min_eq_left hx.2)

/-- The metric realization of a positive weighted three-leaf tree has
three parameterized arms. Their lengths sum to the original total,
and the indexing orders the arms from longest to shortest. -/
theorem three_leaf_chart {V : Type*} [Fintype V] {G : SimpleGraph V} (tree : G.IsTree)
    (three : leafCount G=3) (base : V) (w : Sym2 V → ℝ) (pos : ∀ e∈G.edgeSet,0<w e) :
    let Y := Space (weightedSegments tree base w (fun e he => (pos e he).le))
    ∃ (A : Fin 3 → ℝ) (leg : Fin 3 → ℝ → Y) (hub : Y),
      (∀ i,0<A i) ∧ A 1≤A 0 ∧ A 2≤A 1 ∧ (∑ i,A i)=∑ e∈G.edgeFinset,w e ∧
      (∀ i,leg i 0=hub) ∧ (∀ i x y,dist (leg i x) (leg i y)≤|x-y|) ∧
      ∀ z,∃ i t,0≤t ∧ t≤A i ∧ leg i t=z := by
  classical
  obtain ⟨o,tips,inj,distinct,exhaust,edges,unique⟩ := three_leaf_shape tree three
  let H := graph G
  let S := weightedSegments (SuppressedTree.tree tree) o (weight tree w)
    (weight_nonneg tree w (fun e he => (pos e he).le))
  let B (i : Fin 3) := S.height (tips i)
  have eqB (i : Fin 3) : B i=weight tree w s(o,tips i) := Tree.adjacent_weighted (SuppressedTree.tree tree) _ (edges i)
  have bp (i : Fin 3) : 0<B i := by
    rw [eqB]
    exact weight_pos tree w pos _ (H.mem_edgeSet.mpr (edges i))
  have ed : H.edgeFinset=Finset.univ.image (fun i : Fin 3 => s(o,tips i)) := by
    ext e
    induction e using Sym2.inductionOn with
    | _ x y =>
      rw [SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeSet,Finset.mem_image]
      constructor
      · intro xy
        rcases exhaust x with rfl|⟨i,rfl⟩
        · rcases exhaust y with rfl|⟨i,rfl⟩
          · exact (H.loopless.irrefl _ xy).elim
          · exact ⟨i,Finset.mem_univ _,rfl⟩
        · have yo := unique i y xy
          exact ⟨i,Finset.mem_univ _,by rw [yo,Sym2.eq_swap]⟩
      · rintro ⟨i,_,eq⟩
        rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact edges i
        · exact (edges i).symm
  have ij : Function.Injective (fun i : Fin 3 => s(o,tips i)) := by
    intro i j eq
    rcases Sym2.eq_iff.mp eq with h|h
    · exact inj h.2
    · exact (distinct j h.1).elim
  have len : (∑ i,B i)=∑ e∈G.edgeFinset,w e := by
    rw [←SuppressedTree.length tree w,ed,Finset.sum_image ij.injOn]
    exact Finset.sum_congr rfl (fun i _ => eqB i)
  obtain ⟨F,land⟩ := SuppressedTree.realization tree base o w (fun e he => (pos e he).le)
  let γ (i : Fin 3) (x : ℝ) := F (ray S (tips i) (clipped (B i) (bp i).le x))
  let hub := F (vertex S o)
  have oHeight : S.height o=0 := by
    change weightedPathDist H _ o o=0
    simpa using weightedPathDist_eq_sum (SuppressedTree.tree tree) (weight tree w)
      (Walk.nil : H.Walk o o) Walk.IsPath.nil
  have zeroRay (v : Terminal G) (x : Icc 0 (S.height v)) (zero : x.val=0) :
      ray S v x=vertex S o := by
    apply dist_eq_zero.mp
    change x.val+S.height o-2*min x.val (min (S.height o) (S.overlap v o))=0
    rw [zero,oHeight,min_eq_left (S.nonneg v o)]
    norm_num
  have starts (i : Fin 3) : γ i 0=hub := congrArg F (zeroRay _ _ (clipped_eq _ _ ⟨le_rfl,(bp i).le⟩))
  have short (i : Fin 3) (x y : ℝ) : dist (γ i x) (γ i y)≤|x-y| := by
    dsimp only [γ]
    rw [F.dist_eq,(ray_isometry S (tips i)).dist_eq]
    exact clipped_dist .. 
  have full (z : Space (weightedSegments tree base w (fun e he => (pos e he).le))) :
      ∃ i t, 0≤t ∧ t≤B i ∧ γ i t=z := by
    obtain ⟨z',rfl⟩ := F.surjective z
    obtain ⟨⟨v,t,tn,cap⟩,rfl⟩ := SeparationQuotient.surjective_mk z'
    change ∃ i t',0≤t' ∧ t'≤B i ∧ γ i t'=F (ray S v ⟨t,tn,cap⟩)
    rcases exhaust v with rfl|⟨i,rfl⟩
    · have tz : t=0 := le_antisymm (cap.trans_eq oHeight) tn
      exact ⟨0,0,le_rfl,(bp _).le,(starts 0).trans (congrArg F (zeroRay _ _ tz)).symm⟩
    · refine ⟨i,t,tn,cap,congrArg F (congrArg (ray S _) (Subtype.ext ?_))⟩
      exact clipped_eq _ _ ⟨tn,cap⟩
  let σ := Tuple.sort (fun i => -B i)
  have order (i j : Fin 3) (ij : i≤j) : B (σ j)≤B (σ i) := by
    have le := Tuple.monotone_sort (fun i => -B i) ij
    exact neg_le_neg_iff.mp le
  refine ⟨fun i => B (σ i),fun i => γ (σ i),hub,fun i => bp _,order 0 1 (by decide),
    order 1 2 (by decide),(Equiv.sum_comp σ B).trans len,fun i => starts _,fun i => short _,?_⟩
  intro z
  obtain ⟨i,t,tn,cap,eq⟩ := full z
  exact ⟨σ.symm i,t,tn,by simpa using cap,by simpa using eq⟩

end GraphBurning.TripodGain
#print axioms GraphBurning.TripodGain.three_leaf_chart
