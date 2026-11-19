import BurningBalancedBranches
import BurningWeightedLeafTrim

namespace GraphBurning.OptimalSplit.Tree.EdgeSplit
open SimpleGraph Finset GraphBurningProbe GraphBurning.TreeFourPoint MetricRealization TerminalSubgraphs
open scoped Classical
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {a b : V}

def side (G : SimpleGraph V) (a b : V) := cone G a {b}
def endpoint (G : SimpleGraph V) (a b : V) : side G a b := ⟨a,anchor_mem _ _⟩
def neighbor (ab : G.Adj a b) : side G a b := ⟨b,neighbor_mem ab (mem_singleton_self b)⟩
theorem sub (ab : G.Adj a b) : {b} ⊆ G.neighborFinset a :=
  singleton_subset_iff.mpr ((G.mem_neighborFinset _ _).mpr ab)
theorem tree (ht : G.IsTree) (ab : G.Adj a b) : (G.induce (side G a b)).IsTree :=
  cone_tree ht (sub ab)
theorem one (ht : G.IsTree) (ab : G.Adj a b) : (G.induce (side G a b)).degree (endpoint G a b) = 1 :=
  (anchor_degree ht (sub ab)).trans (card_singleton b)
theorem leaf_le (ht : G.IsTree) (ab : G.Adj a b) : leafCount (G.induce (side G a b)) ≤ leafCount G :=
  cone_leaf_le_all ht (sub ab)

noncomputable def weight (ab : G.Adj a b) (w : Sym2 V → ℝ) (k : ℝ) : Sym2 (side G a b) → ℝ :=
  trimmedWeight (restrictedWeight _ w) (endpoint G a b) (neighbor ab) k

omit [Fintype V] in
theorem restricted_positive {w : Sym2 V → ℝ} (pos : ∀ e ∈ G.edgeSet, 0<w e) (S : Set V) :
    ∀ e ∈ (G.induce S).edgeSet, 0 < restrictedWeight S w e := by
  intro e he
  induction e using Sym2.inductionOn with
  | _ x y => exact pos s(x.val,y.val) he

omit [Fintype V] in
theorem weight_pos (ab : G.Adj a b) {w : Sym2 V → ℝ} (pos : ∀ e ∈ G.edgeSet, 0<w e) {k : ℝ} (hk : 0<k) :
    ∀ e ∈ (G.induce (side G a b)).edgeSet, 0 < weight ab w k e :=
  trim_pos (restricted_positive pos _) _ _ hk

theorem length (ht : G.IsTree) (ab : G.Adj a b) (w : Sym2 V → ℝ) (k : ℝ) :
    (∑ e ∈ (G.induce (side G a b)).edgeFinset, weight ab w k e) = branchWeight G w a b-w s(a,b)+k := by
  let H := G.induce (side G a b)
  let e₀ := s(endpoint G a b,neighbor ab)
  have adj : H.Adj (endpoint G a b) (neighbor ab) := ab
  have mem : e₀∈H.edgeFinset := H.mem_edgeFinset.mpr adj
  have original : (∑ e ∈ H.edgeFinset, restrictedWeight _ w e) = branchWeight G w a b := by
    have h := (inducedLength_eq_sum (G:=G) (side G a b) w).symm.trans (cone_weight ht w (sub ab))
    rw [Finset.sum_singleton] at h
    dsimp only [H,restrictedWeight,Function.comp_apply]
    convert h using 1
  have rest : (∑ e ∈ H.edgeFinset.erase e₀, weight ab w k e) =
      ∑ e ∈ H.edgeFinset.erase e₀, restrictedWeight _ w e := by
    apply sum_congr rfl
    intro e he
    exact if_neg (mem_erase.mp he).1
  have orig := sum_erase_add H.edgeFinset (restrictedWeight _ w) mem
  have now := sum_erase_add H.edgeFinset (weight ab w k) mem
  rw [original] at orig
  rw [rest] at now
  change _+w s(a,b) = _ at orig
  have fixed : weight ab w k e₀=k := if_pos rfl
  rw [fixed] at now
  linarith

noncomputable abbrev child (ht : G.IsTree) (ab : G.Adj a b) (w : Sym2 V → ℝ) (pos : ∀ e∈G.edgeSet, 0<w e)
    (k : ℝ) (hk : 0<k) :=
  weightedSegments (tree ht ab) (endpoint G a b) (weight ab w k) (fun e he => (weight_pos ab pos hk e he).le)

/-- The shortened pendant endpoint maps to the cut point in the edge. Every
other original vertex stays at its ambient location. -/
theorem embed (ht : G.IsTree) (ab : G.Adj a b) (w : Sym2 V → ℝ) (pos : ∀ e∈G.edgeSet, 0<w e)
    (k : ℝ) (hk : 0<k) (base : V)
    (q : Space (weightedSegments ht base w (fun e he => (pos e he).le)))
    (bq : dist (vertex _ b) q=k) (qa : dist q (vertex _ a)=w s(a,b)-k) :
    ∃ f : Space (child ht ab w pos k hk) → Space (weightedSegments ht base w (fun e he => (pos e he).le)),
      Isometry f ∧ f (vertex _ (endpoint G a b))=q ∧
        ∀ x : side G a b, x.val≠a → f (vertex _ x)=vertex _ x.val := by
  let H := G.induce (side G a b)
  let A := endpoint G a b
  let B := neighbor ab
  let hnn := fun e he => (pos e he).le
  let ow := restrictedWeight (side G a b) w
  let old := inducedModel (tree ht ab) A w hnn
  let ambient := weightedSegments ht base w hnn
  obtain ⟨F,FI,fix⟩ := induced_embedding ht base (tree ht ab) A w hnn
  have ba : dist (vertex ambient b) (vertex ambient a) = w s(a,b) := by
    rw [_root_.dist_comm,weighted_vertex_dist,adjacent_weighted ht w ab]
  have pre : q ∈ Set.range F := by
    apply segment_in_range (space_geometry old) (space_geometry ambient) FI (a:=vertex old B) (b:=vertex old A)
    rw [fix,fix]
    change dist (vertex ambient b) (vertex ambient a) = dist (vertex ambient b) q + dist q (vertex ambient a)
    rw [ba,bq,qa]; ring
  obtain ⟨q',pre⟩ := pre
  have qb : dist (vertex old B) q'=k := by rw [← FI.dist_eq,fix,pre]; exact bq
  have aq : dist q' (vertex old A)=ow s(A,B)-k := by rw [← FI.dist_eq,fix,pre]; exact qa
  obtain ⟨f,fi,root,others⟩ := trim_embedding (tree ht ab) ow (restricted_nonneg hnn)
    (show H.Adj A B from ab) (one ht ab) k hk.le A q' qb aq
  refine ⟨F ∘ f,FI.comp fi,(congrArg F root).trans pre,?_⟩
  intro x hx
  have ne : x≠A := fun eq => hx (congrArg Subtype.val eq)
  exact (congrArg F (others x ne)).trans (fix x)

end GraphBurning.OptimalSplit.Tree.EdgeSplit
