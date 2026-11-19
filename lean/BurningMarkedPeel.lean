import BurningDescendantCut
import BurningTripodDirections
import BurningBalancedBranches

namespace GraphBurning.TripodPartition
open SimpleGraph Finset OptimalSplit.Tree
open scoped Classical
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {L : ℕ}

def InRegion (T : Tripod G L) (S : Set V) := ∀ e ∈ T.edgeSet, ∀ z∈e, z∈S

theorem path_exits (ht : G.IsTree) {v : V} {U : Finset V} (sub : U ⊆ G.neighborFinset v)
    {x y : V} (p : G.Walk x y) (hx : x ∈ cone G v U) (ne : x ≠ v) (out : y ∉ cone G v U) :
    ∃ u∈U,s(v,u)∈p.edges := by
  induction p with
  | nil => exact (out hx).elim
  | @cons x y z xy p ih =>
    have hy := neighbor_closed ht sub hx ne xy
    by_cases atV : y=v
    · have vx : G.Adj v x := atV ▸ xy.symm
      refine ⟨x,(neighbor_in_cone_iff ht sub vx).mp hx,?_⟩
      simp only [Walk.edges_cons,List.mem_cons]
      exact Or.inl (by rw [atV]; exact Sym2.eq_swap)
    · obtain ⟨u,hu,hit⟩ := ih hy atV out
      exact ⟨u,hu,List.mem_cons_of_mem _ hit⟩

theorem separated_directions (ht : G.IsTree) {v : V} {U : Finset V} (sub : U ⊆ G.neighborFinset v)
    (T : Tripod G L) (left : ¬ InRegion T (cone G v U))
    (right : ¬ InRegion T (cone G v (G.neighborFinset v \ U))) :
    ∃ u∈U, s(v,u)∈T.edgeSet ∧ ∃ t∈G.neighborFinset v \ U, s(v,t)∈T.edgeSet := by
  let W := G.neighborFinset v \ U
  unfold InRegion at left right
  push Not at left right
  obtain ⟨el,hl,x,hx,outL⟩ := left
  obtain ⟨er,hr,y,hy,outR⟩ := right
  have both : cone G v U ∪ cone G v W = Set.univ := by
    rw [← cone_union]
    have eq : U ∪ W = G.neighborFinset v := union_sdiff_of_subset sub
    rw [eq,full_cone ht]
  have covers (z : V) : z∈cone G v U ∨ z∈cone G v W := by
    change z ∈ cone G v U ∪ cone G v W
    rw [both]; trivial
  have yv : y ≠ v := fun eq => outR (Or.inl eq)
  have xv : x ≠ v := fun eq => outL (Or.inl eq)
  obtain ⟨p,_,within⟩ := T.exists_path_using_edges hr hl hy hx
  obtain ⟨u,hu,hit⟩ := path_exits ht sub p ((covers y).resolve_right outR) yv outL
  obtain ⟨q,_,within'⟩ := T.exists_path_using_edges hl hr hx hy
  obtain ⟨t,ht',hit'⟩ := path_exits ht (U:=W) sdiff_subset q ((covers x).resolve_left outL) xv outR
  exact ⟨u,hu,within _ hit,t,ht',within' _ hit'⟩

theorem unique_up (ht : G.IsTree) {r v u t : V} (vu : G.Adj v u) (vt : G.Adj v t)
    (uup : u ∉ directions G r v) (tup : t ∉ directions G r v) : u=t := by
  have ne : v≠r := by intro eq; exact uup (by rw [eq,root_directions]; exact (G.mem_neighborFinset _ _).mpr (eq ▸ vu))
  obtain ⟨b,_,unique⟩ := first_neighbor ht v r ne
  have closer (w : V) (vw : G.Adj v w) (up : w ∉ directions G r v) : G.dist w r < G.dist v r := by
    rw [G.dist_comm (u:=w) (v:=r),G.dist_comm (u:=v) (v:=r)]
    rcases adjacent_levels ht vw r with a|a
    · exact (up (mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr vw,by omega⟩)).elim
    · omega
  exact (unique u ⟨vu,closer u vu uup⟩).trans (unique t ⟨vt,closer t vt tup⟩).symm

/-- A peeled subtree has between a and 4a edges; its complement is also connected.
A marked tripod meeting both sides must use the single parent edge at the cut. -/
theorem peel {I : Type*} (ht : G.IsTree) (root : V) (mark : I → Tripod G L)
    (apart : ∀ i j, i ≠ j → Disjoint (mark i).edgeSet (mark j).edgeSet)
    (a : ℕ) (ha : 0<a) (total : a≤G.edgeFinset.card) :
    ∃ v : V, ∃ U ⊆ G.neighborFinset v, a≤∑ u∈U,size G v u ∧ (∑ u∈U,size G v u)<4*a ∧
      ∀ i j, (¬ InRegion (mark i) (cone G v U)) →
        (¬ InRegion (mark i) (cone G v (G.neighborFinset v \ U))) →
        (¬ InRegion (mark j) (cone G v U)) →
        (¬ InRegion (mark j) (cone G v (G.neighborFinset v \ U))) → i=j := by
  obtain ⟨v,hv,bounded⟩ := deepest_cut ht root a total
  obtain ⟨U,us,lo,hi,closed⟩ := choose_directions mark apart v (directions G root v)
    (size G v) a ha bounded hv
  have sub : U ⊆ G.neighborFinset v := us.trans (filter_subset _ _)
  refine ⟨v,U,sub,lo,hi,?_⟩
  have lost (i : I) (l : ¬ InRegion (mark i) (cone G v U))
      (r : ¬ InRegion (mark i) (cone G v (G.neighborFinset v \ U))) :
      ∃ t, G.Adj v t ∧ t ∉ directions G root v ∧ s(v,t) ∈ (mark i).edgeSet := by
    obtain ⟨u,hu,iu,t,ht',it⟩ := separated_directions ht sub (mark i) l r
    obtain ⟨actual,notU⟩ := mem_sdiff.mp ht'
    exact ⟨t,(G.mem_neighborFinset _ _).mp actual,fun h => notU (closed i u hu iu t h it),it⟩
  intro i j li ri lj rj
  obtain ⟨s,vs,sup,is⟩ := lost i li ri
  obtain ⟨t,vt,tup,jt⟩ := lost j lj rj
  obtain rfl := unique_up ht vs vt sup tup
  by_contra ne
  exact Set.disjoint_left.mp (apart i j ne) is jt

end GraphBurning.TripodPartition
