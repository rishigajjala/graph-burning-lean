import BurningLinearStarBudget

open SimpleGraph GraphBurning.MetricRealization GraphBurning.TreeFourPoint GraphBurning.TerminalSubgraphs
open GraphBurning.StarStability GraphBurning.BudgetDiscretization GraphBurning.GraphStarStability
open GraphBurning.MetricPackingCover GraphBurning.LinearStarBudget

namespace GraphBurning.LinearStarRecovery

private theorem deficit_estimates {p a R d δ : ℝ} (p3 : 3 ≤ p)
    (near : p-1/2 ≤ a) (pack : p*R ≤ a) (d0 : 0 < d) (δ0 : 0 ≤ δ)
    (large : p < a → d*(1-(3/5:ℝ))*(a-p)/4 ≤ δ)
    (small : R < 1 → d*(1-R)*(a-(p-1))/4 ≤ δ) :
    let q := δ/d
    a-p*R ≤ (10+8*p)*q ∧ |R-1| ≤ 10*q ∧ |a-p| ≤ (10+8*p)*q := by
  intro q
  have q0 : 0 ≤ q := div_nonneg δ0 d0.le
  have u : a-p ≤ 10*q := by
    by_cases pos : p < a
    · rw [show 10*q=10*δ/d by dsimp [q]; ring]
      apply (le_div_iff₀ d0).mpr
      linarith [large pos]
    · linarith [le_of_not_gt pos]
  have t : 1-R ≤ 8*q := by
    by_cases short : R < 1
    · rw [show 8*q=8*δ/d by dsimp [q]; ring]
      apply (le_div_iff₀ d0).mpr
      have s := small short
      have h := mul_nonneg (mul_nonneg d0.le (sub_nonneg.mpr short.le))
        (show 0 ≤ a-(p-1)-1/2 by linarith)
      nlinarith
    · linarith [le_of_not_gt short]
  have pt := mul_le_mul_of_nonneg_left t (show 0 ≤ p by linarith)
  have upper : R-1 ≤ 10*q := by
    by_cases yes : 1 ≤ R
    · nlinarith [mul_nonneg (sub_nonneg.mpr yes) (show 0 ≤ p-1 by linarith)]
    · linarith [le_of_not_ge yes]
  have pq := mul_nonneg (show 0 ≤ p by linarith) q0
  exact ⟨by nlinarith,abs_le.mpr ⟨by linarith,upper⟩,abs_le.mpr ⟨by nlinarith,by nlinarith⟩⟩

private theorem cast_error {p b : ℝ} (eq : p=b) (S : Scales b) : (eq.symm ▸ S : Scales p).error=S.error := by cases eq; rfl

set_option maxHeartbeats 1000000 in
/-- From a coarse near-star packing, recover actual limb subgraphs and
a connected core with error linear in the uniform coefficient deficit
and the mesh, independently of the initial coarse tolerance. -/
theorem recover {V : Type*} [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
    (tree : G.IsTree) (base : V) (w : Sym2 V → ℝ) (hw : ∀ e ∈ G.edgeSet,0 ≤ w e)
    (k : ℕ) (two : 2 ≤ k) (S : Scales ((k:ℝ)+1))
    (initial : Finset V) (card : initial.card=k+1) {ε μ : ℝ} (μ0 : 0 ≤ μ) (mesmall : μ ≤ ε)
    (mesh : ∀ e ∈ G.edgeSet,w e ≤ μ) (scale : 50*((k:ℝ)+1+1)^2*ε ≤ S.error)
    (length : |(∑ e ∈ G.edgeFinset,w e)-((k:ℝ)+1)| ≤ ε)
    (sep : ∀ x∈initial,∀ y∈initial,x≠y → 2*(1-ε) ≤ weightedPathDist G w x y) :
    let p := (k:ℝ)+1
    let a := ∑ e ∈ G.edgeFinset,w e
    let d := 1/(1000*p)
    let δ := a-coefficient (vertex (weightedSegments tree base w hw))
    let q := δ/d
    let err := 100*(p+1)^2*(q+μ)
    0 ≤ δ ∧ |a-p| ≤ (10+8*p)*q ∧
    ∃ (P : Finset V),P.card=k+1 ∧ ∃ (A : P → Region G) (K : G.Subgraph),
      K.Connected ∧
      (∀ i,i.val ∈ (A i).subgraph.verts ∧ K.verts ∩ (A i).subgraph.verts={(A i).root.val}) ∧
      Pairwise (fun i j => Disjoint (A i).subgraph.verts (A j).subgraph.verts) ∧
      (∀ x,x ∈ K.verts ∨ ∃ i,x ∈ (A i).subgraph.verts) ∧
      (∀ e ∈ G.edgeSet,e ∈ K.edgeSet ∨ ∃ i,e ∈ (A i).subgraph.edgeSet) ∧
      (∀ i,Disjoint K.edgeSet (A i).subgraph.edgeSet) ∧
      (∀ i (x : (A i).subgraph.verts),weightedPathDist G w x.val (A i).root.val ≤
          weightedPathDist G w (A i).tip.val (A i).root.val) ∧
      ∀ i, (∑ e ∈ ambientEdges K,w e)+(∑ j,((A j).piece tree base w hw).offPath)+
        |weightedPathDist G w (A i).root.val (A i).tip.val-1| ≤ err := by
  classical
  intro p a d δ q err
  let T := weightedSegments tree base w hw
  let site := vertex T
  letI : Nonempty (Space T) := ⟨site base⟩
  letI : Nonempty V := ⟨base⟩
  change |a-p| ≤ ε at length
  change 50*(p+1)^2*ε ≤ S.error at scale
  have p3 : 3 ≤ p := by dsimp [p]; exact_mod_cast (show 3 ≤ k+1 by omega)
  have p0 : 0 < p := by linarith
  have ep := μ0.trans mesmall
  have pe := mul_nonneg p0.le ep
  have ppe := mul_nonneg (sq_nonneg p) ep
  have cap := scale.trans S.tiny
  have tiny : ε ≤ 1/100 := by nlinarith
  have enough : k+1 ≤ (Finset.univ : Finset V).card := card ▸ Finset.card_le_univ initial
  obtain ⟨R,r0,⟨C,count,covered⟩,⟨P,_,pc,packed⟩,_⟩ :=
    exact_radius (space_geometry T) (site base) site Finset.univ k (by omega) enough
  have rLo : 1-ε ≤ R := by
    by_contra! short
    have impossible := packing_le_cover site (P := initial) (C := C) (r := R) (fun x hx y hy ne => by
      change 2*R < dist (vertex (weightedSegments tree base w hw) x) (vertex (weightedSegments tree base w hw) y)
      rw [weighted_vertex_dist]; linarith [sep x hx y hy ne]) (fun x _ => covered x (Finset.mem_univ _))
    omega
  have rp : 0 < R := by linarith
  have pci : Fintype.card P=k+1 := by simpa using pc
  have pcr : (Fintype.card P : ℝ)=p := by dsimp [p]; exact_mod_cast pci
  letI : Nontrivial P := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have separation (i j : P) (ne : i≠j) : 2*R ≤ weightedPathDist G w i.val j.val := by
    rw [← weighted_vertex_dist tree base w hw]
    exact packed _ i.property _ j.property (fun h => ne (Subtype.ext h))
  let E := a-p*R
  let H := 2*E+μ
  let B := E+p*(2*H+μ)
  have e0 : 0 ≤ E := by
    have bound := (SeparatedTipHub.exists_hub tree w hw (fun i : P => i.val) rp mesh separation).1
    simpa only [E,a,pcr] using bound
  have pack : p*R ≤ a := sub_nonneg.mp e0
  have upperA := (abs_le.mp length).2
  have lowerA := (abs_le.mp length).1
  have eHi : E ≤ (p+1)*ε := by
    dsimp [E]; nlinarith [mul_le_mul_of_nonneg_left rLo p0.le]
  have hHi : H ≤ (2*p+3)*ε := by dsimp [H]; linarith
  have bHi : B ≤ (4*p^2+8*p+1)*ε := by
    dsimp [B]
    nlinarith [mul_le_mul_of_nonneg_left (show 2*H+μ ≤ (4*p+7)*ε by linarith) p0.le]
  have rHi : R ≤ 1+ε := by
    by_cases one : 1 ≤ R
    · nlinarith [mul_nonneg (sub_nonneg.mpr one) (show 0 ≤ p-1 by linarith)]
    · linarith [le_of_not_ge one]
  have gap : 2*H < R := by nlinarith
  obtain ⟨A,K,conn,meet,apart,verts,edges,disjoint,arms,deep,cost⟩ :=
    StarBranchCore.recover tree base w hw (fun i : P => i.val) rp μ0 mesh separation (by simpa only [pcr] using gap)
  simp only [pcr] at arms cost
  change (∑ e ∈ ambientEdges K,w e)+(∑ i,((A i).piece tree base w hw).offPath) ≤ B at cost
  change ∀ i,R-(2*H+μ) ≤ weightedPathDist G w (A i).root.val (A i).tip.val ∧
    weightedPathDist G w (A i).root.val (A i).tip.val ≤ R at arms
  obtain ⟨D,num,coverD⟩ := limb_cover tree base w hw A K conn (fun i => (meet i).2) verts disjoint cost
    (fun i => (arms i).2) (t := 3/5) (by norm_num) (by nlinarith)
  have d0 : 0 < d := by dsimp [d]; positivity
  have d1 : d ≤ 1 := by dsimp [d]; apply (div_le_iff₀ (by positivity)).mpr; linarith
  have test (v : V → ℝ) (vn : ∀ x,0≤v x) (sum : ∑ x,v x=1) :
      d*skew (metricConcentration site v) ≤ J (metricConcentration site v) 0 1-1/a := by
    let S' : Scales (Fintype.card P : ℝ) := pcr.symm ▸ S
    have serr : S'.error = S.error := cast_error pcr S
    have small : 50*((Fintype.card P : ℝ)+1)^2*ε ≤ S'.error := by rw [serr,pcr]; exact scale
    have res := SeparatedMetricTips.skew_of_metric_tips (I := P) (by omega) S' tree base w hw ep small
      (fun e he => (mesh e he).trans mesmall) (by simpa only [pcr] using length) (fun i : P => site i.val)
      (fun i j ne => (show 2*(1-ε) ≤ 2*R by linarith).trans (packed _ i.property _ j.property (fun h => ne (Subtype.ext h))))
      id v vn sum
    simpa only [pcr,d,a,site,T,id_eq,Region.ambient] using res
  have a0 : 0 < a := by linarith
  have δ0 : 0 ≤ δ := sub_nonneg.mpr (ordinary_le site a0 d0.le test)
  have kReal : (k:ℝ) = p-1 := by dsimp [p]; ring
  have large (pa : p < a) : d*(1-(3/5:ℝ))*(a-p)/4 ≤ δ := by
    apply cover_forces_deficit site D p0 pa (by dsimp only [p]; exact_mod_cast (show D.card ≤ k+1 by omega))
      (by norm_num) (by norm_num) d0.le d1 coverD test
  have small (short : R < 1) : d*(1-R)*(a-(p-1))/4 ≤ δ := by
    have res := cover_forces_deficit site C (k := (k:ℝ)) (by positivity) (by linarith) (by exact_mod_cast count)
      r0 short d0.le d1 (fun x => covered x (Finset.mem_univ _)) test
    rwa [kReal] at res
  have est := deficit_estimates p3 (by linarith) pack d0 δ0 large small
  obtain ⟨eBound,rBound,aBound⟩ := est
  change E ≤ (10+8*p)*q at eBound
  change |R-1| ≤ 10*q at rBound
  have q0 : 0 ≤ q := div_nonneg δ0 d0.le
  have Hbound : 2*H+μ ≤ 4*((10+8*p)*q)+3*μ := by dsimp [H]; linarith
  have bBound : B ≤ (10+8*p)*q+p*(4*((10+8*p)*q)+3*μ) := by
    dsimp only [B]; exact add_le_add eBound (mul_le_mul_of_nonneg_left Hbound p0.le)
  refine ⟨δ0,aBound,P,pc,A,K,conn,meet,apart,verts,edges,disjoint,deep,?_⟩
  intro i
  let l := weightedPathDist G w (A i).root.val (A i).tip.val
  have limb : |l-1| ≤ 10*q+4*((10+8*p)*q)+3*μ := by
    apply abs_le.mpr
    constructor
    · linarith [(abs_le.mp rBound).1,show R-(2*H+μ) ≤ l from (arms i).1]
    · nlinarith [(abs_le.mp rBound).2,show l ≤ R from (arms i).2,mul_nonneg p0.le q0]
  change _+|l-1| ≤ err
  have joined := add_le_add (cost.trans bBound) limb
  dsimp only [err]
  apply joined.trans
  nlinarith [mul_nonneg (sq_nonneg p) q0,mul_nonneg p0.le q0,mul_nonneg p0.le μ0,mul_nonneg (sq_nonneg p) μ0]

#print axioms recover
end GraphBurning.LinearStarRecovery
