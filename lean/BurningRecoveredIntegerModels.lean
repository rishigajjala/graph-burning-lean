import BurningRegionIntegerBounds
import BurningSkewIntegerCover

namespace GraphBurning.StarExtraction

open SimpleGraph Finset GraphBurningProbe GraphBurning.IntegerStar
open GraphBurning.TerminalSubgraphs GraphBurning.TreeFourPoint GraphBurning.MetricRealization
open GraphBurning.GraphStarStability GraphBurning.LinearStarBudget
open scoped Classical
universe u
variable {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Recover all the subgraphs used by the replacement construction
and the integer schedule in a single application of linear star recovery.
The quantitative bound holds on precisely the same original pieces. -/
theorem recover_integer_regions [Fintype W] (tree : H.IsTree) (base : W) (ambient : G.IsTree)
    (f : H →g G) (inj : Function.Injective f) (n k : ℕ) (np : 0<n) (many : 2≤k)
    (S : Scales ((k:ℝ)+1)) (first : Finset W) (count : first.card=k+1) {ε : ℝ}
    (mesh : 1/(n:ℝ)≤ε) (tiny : 50*((k:ℝ)+1+1)^2*ε≤S.error)
    (length : |(H.edgeFinset.card:ℝ)/n-((k:ℝ)+1)|≤ε)
    (separation : ∀ x∈first,∀ y∈first,x≠y → 2*(1-ε)≤(H.dist x y:ℝ)/n) :
    let p := (k:ℝ)+1
    let a := (H.edgeFinset.card:ℝ)/n
    let δ := a-coefficient (vertex (scaledSegments tree base n))
    let q := δ/(1/(1000*p))
    0≤δ ∧ |a-p|≤(10+8*p)*q ∧ ∃ R : Regions H k,
      (R.replacement tree f ambient inj).graph.edgeSet.ncard=H.edgeSet.ncard ∧
      (R.piece tree f).support=Set.range f ∧
      ∀ M t : ℕ,n≤M → 100*(p+1)^2*((n:ℝ)*q+1)+((M:ℝ)-n)≤t →
        (R.piece tree f).regular M t ∧ ∀ x y : R.core.verts,H.dist x.val y.val≤t := by
  classical
  intro p a δ q
  let wt := fun _ : Sym2 W => 1/(n:ℝ)
  have wn (e : Sym2 W) (_ : e∈H.edgeSet) : 0≤wt e := by dsimp [wt]; positivity
  have mass : (∑ e∈H.edgeFinset,wt e)=a := by simp only [wt,a,sum_const,nsmul_eq_mul,mul_one_div]
  obtain ⟨δ0,close,P,pc,A,K,conn,meet,apart,sites,edges,disjoint,_,cost⟩ :=
    LinearStarRecovery.recover tree base wt wn k many S first count (μ := 1/(n:ℝ))
      (by positivity) mesh (fun _ _ => le_rfl) tiny (by rwa [mass])
      (fun x hx y hy ne => by
        rw [show weightedPathDist H wt x y=_ from scaled_tree_distance tree n x y]
        exact separation x hx y hy ne)
  simp only [mass] at δ0 close cost
  change 0≤δ at δ0
  change |a-p|≤(10+8*p)*q at close
  let e := (Fintype.equivFinOfCardEq (show Fintype.card P=k+1 by simpa using pc)).symm
  let R : Regions H k := {
    core := K
    connected := conn
    arm j := A (e j)
    meet j := (meet (e j)).2
    apart := fun {i j} ne => apart (e.injective.ne ne)
    sites := fun x => (sites x).imp_right (fun ⟨i,h⟩ => by obtain ⟨j,rfl⟩ := e.surjective i; exact ⟨j,h⟩)
    edges := fun a ha => (edges a ha).imp_right (fun ⟨i,h⟩ => by obtain ⟨j,rfl⟩ := e.surjective i; exact ⟨j,h⟩)
    disjoint j := disjoint (e j) }
  let err := 100*(p+1)^2*(q+1/n)
  have num := region_size_bounds tree base R n np (err := err) (by
    intro j
    have reindex := e.sum_comp (fun i => ((A i).piece tree base wt wn).offPath)
    change (∑ a∈ambientEdges K,wt a)+(∑ i,((A (e i)).piece tree base wt wn).offPath)+
      |weightedPathDist H wt (A (e j)).root.val (A (e j)).tip.val-1|≤err
    rw [reindex]
    exact cost (e j))
  refine ⟨δ0,close,R,R.replacement_edges tree f ambient inj,R.piece_support tree f,?_⟩
  intro M t nM room
  have nr : (n:ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt np
  have eqn : (n:ℝ)*err=100*(p+1)^2*((n:ℝ)*q+1) := by dsimp [err]; field_simp
  exact region_regular tree ambient f inj R nM num.1 num.2.1 num.2.2 (by rwa [eqn])

end GraphBurning.StarExtraction
