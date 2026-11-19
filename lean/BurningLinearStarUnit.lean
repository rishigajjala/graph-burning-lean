import BurningLinearStarRecovery
import BurningMixedStarSchedule
import BurningSkewIntegerCover

open SimpleGraph GraphBurning.MetricRealization GraphBurning.TerminalSubgraphs GraphBurning.TreeFourPoint
open GraphBurning.LinearStarBudget GraphBurning.GraphStarStability GraphBurning.IntegerStar GraphBurningProbe
open scoped Classical

namespace GraphBurning.LinearStarUnit

private theorem scaled_path {V : Type*} {G : SimpleGraph V} [Fintype G.edgeSet]
    (tree : G.IsTree) (n : ℕ) (x y : V) :
    weightedPathDist G (fun _ => 1/(n:ℝ)) x y = (G.dist x y : ℝ)/n := by
  obtain ⟨p,hp,len⟩ := tree.connected.exists_path_of_dist x y
  rw [weightedPathDist_eq_sum tree _ p hp]
  simp [List.toFinset_card_of_nodup hp.isTrail.edges_nodup,p.length_edges,len,div_eq_mul_inv]

/-- Convert actual regions and their total error into the integer-schedule
object, using the same tree for every ambient attachment map. -/
theorem schedule_of_regions {V : Type*} [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
    (tree : G.IsTree) (base : V) (n : ℕ) (np : 0 < n) (k : ℕ) (P : Finset V)
    (pc : P.card=k+1) (A : P → Region G) (K : G.Subgraph) (conn : K.Connected)
    (root : ∀ i,(A i).root.val ∈ K.verts) (sites : ∀ x,x ∈ K.verts ∨ ∃ i,x∈(A i).subgraph.verts)
    {err : ℝ} (budget : ∀ i,(∑ e ∈ ambientEdges K,(fun _ : Sym2 V => 1/(n:ℝ)) e)+
      (∑ j,((A j).piece tree base (fun _ => 1/(n:ℝ)) (fun _ _ => by positivity)).offPath)+
      |weightedPathDist G (fun _ => 1/(n:ℝ)) (A i).root.val (A i).tip.val-1| ≤ err) :
    ∃ W : NearPiece G,W.extra=k ∧ W.support=Set.univ ∧
      ∀ M t : ℕ,n ≤ M → (n:ℝ)*err+((M:ℝ)-n) ≤ t → W.regular M t := by
  classical
  let e := (Fintype.equivFinOfCardEq (show Fintype.card P=k+1 by simpa using pc)).symm
  let W : NearPiece G := {
    extra := k
    Arm := fun j => (A (e j)).subgraph.verts
    finite := fun j => inferInstanceAs (Fintype (A (e j)).subgraph.verts)
    graph := fun j => (A (e j)).subgraph.coe
    tree := fun j => (A (e j)).treeOf tree
    root := fun j => (A (e j)).root
    attach := fun j => (A (e j)).subgraph.hom
    core := K.verts
    rootCore := fun j => root (e j) }
  refine ⟨W,rfl,?_,?_⟩
  · apply Set.eq_univ_of_forall
    intro x
    rcases sites x with h|⟨i,h⟩
    · exact Or.inl h
    · obtain ⟨j,rfl⟩ := e.surjective i
      exact Or.inr ⟨j,⟨x,h⟩,rfl⟩
  let wt := fun _ : Sym2 V => 1/(n:ℝ)
  have wn (e : Sym2 V) (_ : e ∈ G.edgeSet) : 0 ≤ wt e := by dsimp [wt]; positivity
  let L := ∑ e ∈ ambientEdges K,wt e
  let off (i : P) := ((A i).piece tree base wt wn).offPath
  let l (i : P) := weightedPathDist G wt (A i).root.val (A i).tip.val
  change ∀ i,L+(∑ j,off j)+|l i-1| ≤ err at budget
  have ln : 0 ≤ L := Finset.sum_nonneg (fun e he => wn _ (K.edgeSet_subset (mem_ambientEdges.mp he)))
  have offn (i : P) : 0 ≤ off i := ((A i).piece tree base wt wn).offPath_nonneg
  have posSum : 0 ≤ ∑ i,off i := Finset.sum_nonneg (fun i _ => offn i)
  have nr : 0 < (n:ℝ) := by exact_mod_cast np
  have coreBound : L ≤ err := by linarith [budget (e 0),abs_nonneg (l (e 0)-1)]
  have len (i : P) : l i=(G.dist (A i).root.val (A i).tip.val : ℝ)/n := scaled_path tree n _ _
  have size (i : P) : (((A i).subgraph.coe.edgeSet.ncard : ℕ) : ℝ)/n ≤ 1+err := by
    let Q := (A i).subgraph
    have offEq := (A i).piece_offPath tree base wt wn
    rw [SeparatedTipHub.symm_dist tree wt wn (A i).tip.val (A i).root.val,← subgraph_length] at offEq
    have ct : (A i).subgraph.coe.edgeFinset.card=(A i).subgraph.coe.edgeSet.ncard := by
      rw [← (A i).subgraph.coe.coe_edgeFinset,Set.ncard_coe_finset]
    change off i=(∑ ed ∈ (A i).subgraph.coe.edgeFinset, wt (Sym2.map (A i).subgraph.hom ed))-l i at offEq
    simp only [wt,Finset.sum_const,nsmul_eq_mul,mul_one_div,ct] at offEq
    linarith [Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => offn j) (Finset.mem_univ i),
      budget i,le_abs_self (l i-1)]
  intro M t nM allowance
  have nMr : (n:ℝ) ≤ M := by exact_mod_cast nM
  have rt : (n:ℝ)*err ≤ t := by linarith
  constructor
  · intro x hx
    have near := subtree_distance tree wt wn K conn ⟨_,root (e 0)⟩ ⟨x,hx⟩
    change weightedPathDist G wt (A (e 0)).root.val x ≤ L at near
    rw [show weightedPathDist G wt (A (e 0)).root.val x=_ from scaled_path tree n _ _] at near
    have realBound := (div_le_iff₀ nr).mp (near.trans coreBound)
    change G.dist (A (e 0)).root.val x ≤ t
    exact_mod_cast (show (G.dist (A (e 0)).root.val x:ℝ) ≤ t by linarith)
  constructor
  · intro j
    have bound := (div_le_iff₀ nr).mp (size (e j))
    change (A (e j)).subgraph.coe.edgeSet.ncard ≤ M+t
    exact_mod_cast (show (((A (e j)).subgraph.coe.edgeSet.ncard:ℕ):ℝ) ≤ (M:ℝ)+t by linarith)
  · intro j
    letI : Fintype (W.Arm j) := W.finite j
    let i := e j
    have le : 1-err ≤ l i := by linarith [(budget i),neg_le_abs (l i-1)]
    rw [len] at le
    have realBound := (le_div_iff₀ nr).mp le
    obtain ⟨path,_,pl⟩ := (A i).connected.coe.exists_path_of_dist (A i).root (A i).tip
    have shorter : G.dist (A i).root.val (A i).tip.val ≤ (A i).subgraph.coe.dist (A i).root (A i).tip := by
      exact (SimpleGraph.dist_le (path.map (A i).subgraph.hom)).trans (by rw [Walk.length_map,pl])
    have vert : G.dist (A i).root.val (A i).tip.val ≤ branchHeight (W.graph j) (W.root j) :=
      shorter.trans (dist_le_branchHeight (W.graph j) (W.root j) (A i).tip)
    have vr : (G.dist (A i).root.val (A i).tip.val : ℝ) ≤ (branchHeight (W.graph j) (W.root j) : ℝ) := by exact_mod_cast vert
    exact_mod_cast (show (M:ℝ) ≤ (branchHeight (W.graph j) (W.root j) : ℝ)+t by linarith)

/-- For a tree with edge mesh 1/n the ordinary deficit controls the
integer near-piece error. It can be used directly by the rank assignment
once the round count M and an error budget t are specified. -/
theorem recover {V : Type*} [Fintype V] {G : SimpleGraph V} (tree : G.IsTree) (base : V)
    (n k : ℕ) (np : 0 < n) (two : 2 ≤ k) (S : Scales ((k:ℝ)+1)) (initial : Finset V)
    (card : initial.card=k+1) {ε : ℝ} (mesh : 1/(n:ℝ) ≤ ε)
    (small : 50*((k:ℝ)+1+1)^2*ε ≤ S.error)
    (length : |(G.edgeFinset.card:ℝ)/n-((k:ℝ)+1)| ≤ ε)
    (sep : ∀ x∈initial,∀ y∈initial,x≠y → 2*(1-ε) ≤ (G.dist x y:ℝ)/n) :
    let p := (k:ℝ)+1
    let a := (G.edgeFinset.card:ℝ)/n
    let d := 1/(1000*p)
    let δ := a-coefficient (vertex (scaledSegments tree base n))
    let q := δ/d
    0 ≤ δ ∧ |a-p| ≤ (10+8*p)*q ∧ ∃ W : NearPiece G,W.extra=k ∧ W.support=Set.univ ∧
      ∀ M t : ℕ,n ≤ M → 100*(p+1)^2*((n:ℝ)*q+1)+((M:ℝ)-n) ≤ t → W.regular M t := by
  intro p a d δ q
  let wt := fun _ : Sym2 V => 1/(n:ℝ)
  have wn (e : Sym2 V) (_ : e ∈ G.edgeSet) : 0 ≤ wt e := by dsimp [wt]; positivity
  have mass : (∑ e ∈ G.edgeFinset,wt e)=a := by
    simp only [wt,a,Finset.sum_const,nsmul_eq_mul,mul_one_div]
  obtain ⟨δ0,ab,P,pc,A,K,kc,roots,_,cover,_,_,_,all⟩ :=
    LinearStarRecovery.recover tree base wt wn k two S initial card (μ := 1/(n:ℝ))
      (by positivity) mesh (fun _ _ => le_rfl) small (by rwa [mass])
        (fun x hx y hy ne => by rw [show weightedPathDist G wt x y=_ from scaled_path tree n x y]; exact sep x hx y hy ne)
  have rootsIn (i : P) : (A i).root.val ∈ K.verts := by
    have h : (A i).root.val ∈ K.verts ∩ (A i).subgraph.verts := by rw [(roots i).2]; exact Set.mem_singleton _
    exact h.1
  simp only [mass] at all δ0 ab
  change 0 ≤ δ at δ0
  change |a-p| ≤ (10+8*p)*q at ab
  let err := 100*(p+1)^2*(q+1/n)
  obtain ⟨W,cardW,support,regular⟩ := schedule_of_regions tree base n np k P pc A K kc rootsIn cover (err := err) all
  refine ⟨δ0,ab,W,cardW,support,fun M t nM room => regular M t nM ?_⟩
  have nr : (n:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt np)
  have same : (n:ℝ)*err = 100*(p+1)^2*((n:ℝ)*q+1) := by dsimp [err]; field_simp
  rwa [same]

#print axioms schedule_of_regions
#print axioms recover
end GraphBurning.LinearStarUnit
