import BurningStarTerminalCuts

open SimpleGraph MeasureTheory
open GraphBurning.MetricRealization GraphBurning.TreeFourPoint GraphBurning.TerminalSubgraphs
open GraphBurning.StarCoverGeometry GraphBurning.StarMassBounds GraphBurning.StarStability
open GraphBurning.BudgetDiscretization GraphBurning.StarTerminalCuts

namespace GraphBurning.GraphStarStability

variable {V : Type*} {G : SimpleGraph V} [Fintype G.edgeSet]

/-- The route through the two attachment vertices remains exact when the
two branches share a central root. -/
theorem tip_route_shared (tree : G.IsTree) (w : Sym2 V → ℝ) (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e)
    (A B : Region G) (tip_out : B.tip.val ∉ A.subgraph.verts)
    (roots : A.root.val ∈ B.subgraph.verts → A.root.val = B.root.val)
    (ba : ∀ x ∈ A.subgraph.verts, ∀ y ∉ A.subgraph.verts, G.Adj x y → x=A.root.val)
    (bb : ∀ x ∈ B.subgraph.verts, ∀ y ∉ B.subgraph.verts, G.Adj x y → x=B.root.val) :
    weightedPathDist G w A.tip.val B.tip.val = weightedPathDist G w A.root.val A.tip.val+
      weightedPathDist G w A.root.val B.root.val+weightedPathDist G w B.root.val B.tip.val := by
  classical
  obtain ⟨p,hp⟩ := tree.connected.exists_isPath A.tip.val B.tip.val
  have ha := attachment_mem ba p A.tip.property tip_out
  let q := p.dropUntil A.root.val ha
  have hb : B.root.val ∈ q.support := by
    by_cases same : A.root.val ∈ B.subgraph.verts
    · rw [← roots same]; exact q.start_mem_support
    · have hb := attachment_mem bb q.reverse B.tip.property same
      simpa only [Walk.support_reverse,List.mem_reverse] using hb
  have e := weighted_split tree w p hp ha
  have f := weighted_split tree w q (hp.dropUntil ha) hb
  have flip : weightedPathDist G w A.tip.val A.root.val = weightedPathDist G w A.root.val A.tip.val := by
    rw [← weighted_vertex_dist tree A.root w hw A.tip.val A.root.val,
      ← weighted_vertex_dist tree A.root w hw A.root.val A.tip.val,_root_.dist_comm]
  linarith

/-- Fixed numerical parameters for every tree and every demand with the
same arm count. The mesh may be smaller than the terminal cut scale
independently of the star error. -/
structure Scales (p : ℝ) where
  error : ℝ
  top : ℝ
  count : ℕ
  error_pos : 0 < error
  top_pos : 0 < top
  count_pos : 0 < count
  top_arm : 3*top ≤ 1/(16*p)
  top_half : 10*top ≤ 1/2
  tiny : error ≤ 1/100
  length : p*error ≤ 1/1000
  coarse : 105*error ≤ 1/(4*p^2)
  bottom : 10*error ≤ dyadic top count
  mass : 40*(2*9/(count:ℝ)+top*(14*p)) ≤ 1/(1000*p)
  shift : 16*error ≤ (1/(1000*p))*(10*dyadic top count-4*error)

theorem scales_exist {p : ℝ} (p3 : 3 ≤ p) : Nonempty (Scales p) := by
  let d := 1/(1000*p)
  have p0 : 0 < p := by linarith
  have d0 : 0 < d := by dsimp [d]; positivity
  obtain ⟨T,t0,tlim,th,N,n0,coeff,e,e0,period⟩ := exists_fixed_scales (d := d) (K := 9) (W := 14*p)
    (cap := 1/(48*p)) d0 (by norm_num) (by positivity) (by positivity)
  let s := dyadic T N
  have s0 : 0 < s := by dsimp [s,dyadic]; positivity
  let δ := min (min (min (1/100) d) (1/(420*p^2))) (min (s/10) (e/4))
  have h₁ := (min_le_left _ _ : δ ≤ _)
  have h₂ := (min_le_right _ _ : δ ≤ _)
  have tiny : δ ≤ 1/100 := h₁.trans ((min_le_left _ _).trans (min_le_left _ _))
  have cost : δ ≤ d := h₁.trans ((min_le_left _ _).trans (min_le_right _ _))
  have gap : δ ≤ 1/(420*p^2) := h₁.trans (min_le_right _ _)
  have low : δ ≤ s/10 := h₂.trans (min_le_left _ _)
  have err : δ ≤ e/4 := h₂.trans (min_le_right _ _)
  have δ0 : 0 < δ := lt_min (lt_min (lt_min (by norm_num) d0) (by positivity))
    (lt_min (by positivity) (by positivity))
  have tr := (le_div_iff₀ (by positivity : 0 < 48*p)).mp tlim
  have ca := (le_div_iff₀ (by positivity : 0 < 1000*p)).mp cost
  have ga := (le_div_iff₀ (by positivity : 0 < 420*p^2)).mp gap
  have sh := (period (4*δ) (by linarith)).2
  refine ⟨⟨δ,T,N,δ0,t0,n0,(le_div_iff₀ (by positivity)).mpr (by linarith),th,tiny,
    by linarith,(le_div_iff₀ (by positivity)).mpr (by linarith),by linarith,coeff,by linarith⟩⟩

private theorem dyad_antitone {T : ℝ} (t0 : 0 ≤ T) : Antitone (dyadic T) := by
  apply antitone_nat_of_succ_le
  intro j
  rw [dyadic_succ]
  linarith [show 0 ≤ dyadic T j by dsimp [dyadic]; positivity]

private theorem branch_mass_sigma {I : Type*} [Fintype I] {X : I → Type*} [∀ i,Fintype (X i)]
    (α : I → ℝ) (q : ∀ i,X i → ℝ) (unit : ∀ i, ∑ x,q i x=1) (i : I) :
    branchMass (fun z : Σ i, X i => z.1) (fun z => α z.1*q z.1 z.2) i = α i := by
  classical
  simp only [branchMass,Finset.sum_filter,Fintype.sum_sigma]
  rw [Finset.sum_eq_single i]
  · simp [← Finset.mul_sum,unit]
  · intro j _ h; simp [h]
  · simp

#print axioms tip_route_shared
#print axioms scales_exist

/-- Stability of a weighted graph tree close to a unit-arm star for
arbitrary branch masses and finite vertex demands. All smallness thresholds
are chosen uniformly in the arm count. -/
theorem graph_stability_normalized {I : Type*} [Fintype I] [Nonempty I] [Finite V]
    (pc : 3 ≤ Fintype.card I) (S : Scales (Fintype.card I : ℝ))
    (tree : G.IsTree) (base : V) (w : Sym2 V → ℝ) (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e)
    (R : I → Region G) {Δ : ℝ} (Δ0 : 0 ≤ Δ) (error : Δ ≤ S.error)
    (mesh : ∀ e ∈ G.edgeSet,w e ≤ S.error)
    (lengthError : |(∑ e ∈ G.edgeFinset,w e)-(Fintype.card I : ℝ)| ≤ (Fintype.card I : ℝ)*Δ)
    (core : ∀ i j, weightedPathDist G w (R i).root.val (R j).root.val ≤ Δ)
    (armLo : ∀ i, 1-Δ ≤ weightedPathDist G w (R i).root.val (R i).tip.val)
    (armHi : ∀ i, weightedPathDist G w (R i).root.val (R i).tip.val ≤ 1+Δ)
    (farthest : ∀ i (x : (R i).subgraph.verts), weightedPathDist G w x.val (R i).root.val ≤
      weightedPathDist G w (R i).tip.val (R i).root.val)
    (off : ∀ i, ((R i).piece tree base w hw).offPath ≤ Δ)
    (tipOut : ∀ i j, i ≠ j → (R j).tip.val ∉ (R i).subgraph.verts)
    (roots : ∀ i j, i ≠ j → (R i).root.val ∈ (R j).subgraph.verts → (R i).root.val=(R j).root.val)
    (exitRoot : ∀ i, ∀ x ∈ (R i).subgraph.verts, ∀ y ∉ (R i).subgraph.verts, G.Adj x y → x=(R i).root.val)
    {X : I → Type*} [∀ i,Fintype (X i)] (site : ∀ i,X i → V)
    (member : ∀ i x, site i x ∈ (R i).subgraph.verts ∨ weightedPathDist G w (R i).root.val (site i x) ≤ Δ)
    (α : I → ℝ) (α0 : ∀ i,0 ≤ α i) (prob : ∑ i,α i=1)
    (q : ∀ i,X i → ℝ) (q0 : ∀ i x, 0 ≤ q i x) (unit : ∀ i, ∑ x,q i x=1) :
    let p := (Fintype.card I : ℝ)
    let a := ∑ e ∈ G.edgeFinset,w e
    let m := metricConcentration (fun z : Σ i, X i => vertex (Region.ambient tree base w hw) (site z.1 z.2))
      (fun z => α z.1*q z.1 z.2)
    (1/(1000*p))*skew m ≤ J m 0 1-1/a := by
  classical
  let p : ℝ := Fintype.card I
  let a := ∑ e ∈ G.edgeFinset,w e
  let d := 1/(1000*p)
  let A := Region.ambient tree base w hw
  let site' := fun z : Σ i, X i => vertex A (site z.1 z.2)
  let mass := fun z : Σ i, X i => α z.1*q z.1 z.2
  let m := metricConcentration site' mass
  let y := fun i => vertex A (R i).tip.val
  let o := fun i => vertex A (R i).root.val
  let offset := fun z : Σ i, X i => dist (site' z) (y z.1)
  let D := tailMass offset mass
  let s := dyadic S.top S.count
  letI : Nonempty (Space A) := ⟨vertex _ base⟩
  have p3 : (3:ℝ) ≤ p := by dsimp [p]; exact_mod_cast pc
  have p0 : 0 < p := by linarith
  have d0 : 0 < d := by dsimp [d]; positivity
  have dmax : d ≤ 1/12 := by dsimp [d]; apply (div_le_iff₀ (by positivity)).mpr; linarith
  have pd : p*d = 1/1000 := by dsimp [d]; field_simp
  have tiny : Δ ≤ 1/100 := error.trans S.tiny
  have close : |a-p| ≤ 1/1000 := lengthError.trans ((mul_le_mul_of_nonneg_left error p0.le).trans S.length)
  have len : 1/a ≤ 1/p+Δ := by
    have h := (abs_le.mp lengthError).1
    change -(p*Δ) ≤ a-p at h
    have ha := (abs_le.mp close).1
    have a1 : 1 ≤ a := by linarith
    apply (div_le_iff₀ (by linarith : 0 < a)).mpr
    have inv : (1/p)*p=1 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 1/p),
      mul_le_mul_of_nonneg_right a1 Δ0]
  have near : 3/5 ≤ a/p := (le_div_iff₀ p0).mpr (by linarith [(abs_le.mp close).1])
  have H : ArmData (fun z : Σ i,X i => z.1) site' o y Δ := by
    apply armData_of_regions tree base w hw R _ site' Δ0 core (fun i => by linarith [armLo i]) armHi farthest off
    intro z
    rcases member z.1 z.2 with h|h
    · left
      exact ⟨vertex ((R z.1).model tree w hw) (⟨_,h⟩ : (R z.1).subgraph.verts),
        (R z.1).inclusion_vertex tree base w hw _⟩
    · right; simpa only [weighted_vertex_dist,site',A] using h
  have mass0 (x) : 0 ≤ mass x := mul_nonneg (α0 _) (q0 _ _)
  have one : ∑ x,mass x=1 := by simp [mass,Fintype.sum_sigma,← Finset.mul_sum,unit,prob]
  have hm : Monotone m := metricConcentration_mono site' mass mass0
  have route (i j : I) (ne : i ≠ j) :
      dist (y i) (y j) = dist (o i) (y i)+dist (o i) (o j)+dist (o j) (y j) := by
    simpa only [y,o,A,weighted_vertex_dist] using tip_route_shared tree w hw (R i) (R j) (tipOut i j ne)
      (roots i j ne) (exitRoot i) (exitRoot j)
  have sep (i j : I) (ne : i ≠ j) : 2-2*Δ ≤ dist (y i) (y j) := by
    rw [route i j ne]
    have lb (k : I) : 1-Δ ≤ dist (o k) (y k) := by simpa only [o,y,A,weighted_vertex_dist] using armLo k
    linarith [lb i,lb j,dist_nonneg (x := o i) (y := o j)]
  obtain ⟨next,ne,_,cy⟩ := GraphBurning.TourOrder.cycle_of_weighted_hull pc tree base w hw y
  have L (i : I) : max (1+3*Δ) (dist (o i) (y i)+dist (o i) (o (next i))+dist (o (next i)) (y (next i))) ≤
      dist (y i) (y (next i)) := max_le (by linarith [sep i (next i) (Ne.symm (ne i))])
        (route i (next i) (Ne.symm (ne i))).ge
  have s_low : 10*S.error ≤ s := S.bottom
  have upper_s : s ≤ S.top := (dyad_antitone S.top_pos.le (Nat.zero_le _)).trans_eq (dyadic_zero _)
  have topHalf := S.top_half
  change d*skew m ≤ J m 0 1 - 1/a
  by_contra! fail
  have rel := relative_bounds (space_geometry A) H mass mass0 one p3 dmax (by linarith) (by linarith)
    ((mul_le_mul_of_nonneg_left error (by norm_num : (0:ℝ)≤105)).trans S.coarse) near len next
    (fun i => Ne.symm (ne i)) (fun i => dist (y i) (y (next i))) cy L fail.le
    (s := s) (u := S.top) (by linarith) upper_s (by linarith)
  have balance : ∑ i, |1/p-α i| ≤ (14*p)*skew m := by
    simpa only [mass,branch_mass_sigma α q unit,site',p,m] using rel.1
  have integral : J D s S.top ≤ 9*skew m := rel.2
  have sh : 4*(4*Δ) ≤ d*(10*s-4*Δ) := by
    have e := S.shift
    change 16*S.error ≤ d*(10*s-4*S.error) at e
    nlinarith [mul_le_mul_of_nonneg_left error d0.le]
  apply not_le_of_gt fail
  apply fixed_dyadic_stability hm (tailMass_antitone offset mass mass0) (p := p) (N := S.count)
    p3 d0.le (by linarith) (by linarith) S.count_pos S.top_pos.le topHalf (by linarith : 0 ≤ 4*Δ)
    (by linarith) sh (by positivity : 0 ≤ 14*p) S.mass integral
    (fun r hr => shifted_profile (space_geometry A) H mass mass0 one (by linarith [hr.1]) hr.2)
  intro j hj
  let t := dyadic S.top j
  have t0 : 0 < t := by dsimp only [t,dyadic]; exact mul_pos S.top_pos (by positivity)
  have st : s ≤ t := dyad_antitone S.top_pos.le hj.le
  have high : t ≤ S.top := (dyad_antitone S.top_pos.le (Nat.zero_le j)).trans_eq (dyadic_zero _)
  have long (i : I) : 2*t < weightedPathDist G w (R i).tip.val (R i).root.val := by
    have lb := armLo i
    rw [← weighted_vertex_dist tree base w hw (R i).root.val (R i).tip.val,_root_.dist_comm,
      weighted_vertex_dist] at lb
    linarith
  obtain ⟨n,hn,gain,flat,cmp⟩ := comparison_at_cut tree base w hw R farthest exitRoot t0
    (fun e he => (mesh e he).trans (by linarith [S.error_pos])) long (by linarith : Δ ≤ t)
    (fun i k h => by simpa only [y,A,weighted_vertex_dist] using sep i k h)
    (show 3*t ≤ 1/(16*p) by linarith [S.top_arm]) pc close site α α0 q q0 unit
  refine ⟨n,hn,?_,flat,fun r _ => ?_⟩
  · have nn : 0 ≤ skew n := by
      simpa [skew] using oscillation_le_skew hn (by norm_num : (0:ℝ)≤0) (le_rfl : (0:ℝ)≤0) (by norm_num)
    have mult : 2*d ≤ 1/(30*p) := by
      rw [le_div_iff₀ (by positivity : 0 < 30*p)]
      nlinarith [pd]
    exact (mul_le_mul_of_nonneg_right mult nn).trans ((by ring : (1/(30*p))*skew n = skew n/(30*p)).le.trans gain)
  · change n r ≤ m r+(D t+(14*p)*skew m)
    have h := cmp r
    change n r ≤ m r+D t+∑ i,|1/p-α i| at h
    linarith

#print axioms graph_stability_normalized

/-- Every finite probability demand on the graph vertices satisfies the
near-star inequality. Branches carrying zero mass receive an arbitrary
conditional distribution, which vanishes after multiplication by their mass. -/
theorem graph_star_stability {I : Type*} [Fintype I] [Nonempty I] [Finite V]
    (pc : 3 ≤ Fintype.card I) (S : Scales (Fintype.card I : ℝ))
    (tree : G.IsTree) (base : V) (w : Sym2 V → ℝ) (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e)
    (R : I → Region G) {Δ : ℝ} (Δ0 : 0 ≤ Δ) (error : Δ ≤ S.error)
    (mesh : ∀ e ∈ G.edgeSet,w e ≤ S.error)
    (lengthError : |(∑ e ∈ G.edgeFinset,w e)-(Fintype.card I : ℝ)| ≤ (Fintype.card I : ℝ)*Δ)
    (core : ∀ i j, weightedPathDist G w (R i).root.val (R j).root.val ≤ Δ)
    (armLo : ∀ i, 1-Δ ≤ weightedPathDist G w (R i).root.val (R i).tip.val)
    (armHi : ∀ i, weightedPathDist G w (R i).root.val (R i).tip.val ≤ 1+Δ)
    (farthest : ∀ i (x : (R i).subgraph.verts), weightedPathDist G w x.val (R i).root.val ≤
      weightedPathDist G w (R i).tip.val (R i).root.val)
    (off : ∀ i, ((R i).piece tree base w hw).offPath ≤ Δ)
    (tipOut : ∀ i j, i ≠ j → (R j).tip.val ∉ (R i).subgraph.verts)
    (roots : ∀ i j, i ≠ j → (R i).root.val ∈ (R j).subgraph.verts → (R i).root.val=(R j).root.val)
    (exitRoot : ∀ i, ∀ x ∈ (R i).subgraph.verts, ∀ y ∉ (R i).subgraph.verts, G.Adj x y → x=(R i).root.val)
    {X : Type*} [Fintype X] [Nonempty X] (label : X → I) (site : X → V) (ν : X → ℝ)
    (nonneg : ∀ x,0 ≤ ν x) (unit : ∑ x,ν x=1)
    (member : ∀ x,site x ∈ (R (label x)).subgraph.verts ∨
      weightedPathDist G w (R (label x)).root.val (site x) ≤ Δ) :
    let p := (Fintype.card I : ℝ)
    let a := ∑ e ∈ G.edgeFinset,w e
    let m := metricConcentration (fun x => vertex (Region.ambient tree base w hw) (site x)) ν
    (1/(1000*p))*skew m ≤ J m 0 1-1/a := by
  classical
  let A := Region.ambient tree base w hw
  let x₀ : X := Classical.choice inferInstance
  let splitMass (i : I) (x : X) := if label x=i then ν x else 0
  let α (i : I) := ∑ x,splitMass i x
  have split0 (i : I) (x : X) : 0 ≤ splitMass i x := by dsimp only [splitMass]; split <;> first | exact nonneg x | rfl
  have α0 (i : I) : 0 ≤ α i := Finset.sum_nonneg (fun x _ => split0 i x)
  have total : ∑ i, α i=1 := by
    dsimp only [α]
    rw [Finset.sum_comm]; simpa [splitMass] using unit
  let q (i : I) (x : X) := if α i=0 then (if x=x₀ then 1 else 0) else splitMass i x/α i
  have q0 (i : I) (x : X) : 0 ≤ q i x := by
    dsimp only [q]; split <;> first | split <;> norm_num | exact div_nonneg (split0 i x) (α0 i)
  have qunit (i : I) : ∑ x,q i x = 1 := by
    by_cases z : α i=0
    · simp [q,z]
    · simp only [q,if_neg z,← Finset.sum_div]
      exact div_self z
  have prod (i : I) (x : X) : α i*q i x=splitMass i x := by
    by_cases z : α i=0
    · have hz : ∑ x,splitMass i x =0 := z
      have h := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => split0 i x)).mp hz x (Finset.mem_univ _)
      simp [z,h]
    · simp [q,z,field]
  let sites (i : I) (x : X) := if label x=i then site x else (R i).tip.val
  have belongs (i : I) (x : X) : sites i x ∈ (R i).subgraph.verts ∨
      weightedPathDist G w (R i).root.val (sites i x) ≤ Δ := by
    by_cases h : label x=i
    · simpa [sites,h] using (h ▸ member x)
    · exact Or.inl (by simp [sites,h,(R i).tip.property])
  have main := graph_stability_normalized pc S tree base w hw R Δ0 error mesh lengthError core armLo armHi
    farthest off tipOut roots exitRoot sites belongs α α0 total q q0 qunit
  have collapse (r : ℝ) (c : Space A) :
      metricBallMass (fun z : Σ _i:I,X => vertex A (sites z.1 z.2)) (fun z => α z.1*q z.1 z.2) r c =
      metricBallMass (fun x => vertex A (site x)) ν r c := by
    simp only [metricBallMass, Finset.sum_filter,Fintype.sum_sigma,prod]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_eq_single (label x)]
    · simp [sites,splitMass]
    · intro i _ ne
      simp [sites,splitMass,Ne.symm ne]
    · simp
  have eq : metricConcentration (fun z : Σ _i:I,X => vertex A (sites z.1 z.2)) (fun z => α z.1*q z.1 z.2) =
      metricConcentration (fun x => vertex A (site x)) ν := by
    funext r
    change sSup (Set.range _) = sSup (Set.range _)
    exact congrArg (fun f : Space A → ℝ => sSup (Set.range f)) (funext (collapse r))
  let lifted := metricConcentration (fun z : Σ _i:I,X => vertex A (sites z.1 z.2)) (fun z => α z.1*q z.1 z.2)
  change (1/(1000*(Fintype.card I : ℝ)))*skew lifted ≤ J lifted 0 1-1/(∑ e ∈ G.edgeFinset,w e) at main
  dsimp only [lifted] at main
  simpa only [eq] using main

#print axioms graph_star_stability

end GraphBurning.GraphStarStability
