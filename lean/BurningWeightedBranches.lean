import BurningOptimalSplit
import BurningTreeCut
import BurningTreeFourPoint

namespace GraphBurning.OptimalSplit
open SimpleGraph Finset GraphBurningProbe GraphBurning.TreeFourPoint

variable {V : Type*} {G : SimpleGraph V}

namespace Tree
theorem adjacent_levels (ht : G.IsTree) {a b : V} (adj : G.Adj a b) (v : V) :
    G.dist v a + 1 = G.dist v b ∨ G.dist v b + 1 = G.dist v a := by
  by_cases hv : (cutForest G a b).Reachable a v
  · exact Or.inl (by simpa using (cut_dist_across ht adj hv (cut_endpoints_disconnected ht adj)).symm)
  · have h := cut_dist_across ht adj (x := a) .rfl hv
    rw [G.dist_comm (u := a) (v := v),G.dist_comm (u := b) (v := v)] at h
    right
    simpa [Nat.add_comm] using h.symm

theorem first_neighbor (ht : G.IsTree) (v z : V) (hne : v ≠ z) :
    ∃! u, G.Adj v u ∧ G.dist u z < G.dist v z := by
  obtain ⟨p,hp⟩ := ht.connected.exists_walk_length_eq_dist v z
  cases p with
  | nil => exact (hne rfl).elim
  | @cons _ w _ vw rest =>
    have dw := G.dist_le rest
    simp only [Walk.length_cons] at hp
    have closer : G.dist w z < G.dist v z := by omega
    refine ⟨w,⟨vw,closer⟩,?_⟩
    rintro u ⟨vu,du⟩
    have four := tree_dist_four_point ht u w v z
    rw [dist_eq_one_iff_adj.mpr vu.symm,dist_eq_one_iff_adj.mpr vw.symm] at four
    apply ht.connected.dist_eq_zero_iff.mp
    omega

/-- An edge is in the branch towards u from v if one endpoint is closer to u. -/
def inBranch (G : SimpleGraph V) (v u : V) (f : Sym2 V) : Prop :=
  ∃ z ∈ f, G.dist u z < G.dist v z

theorem far_endpoint (ht : G.IsTree) {a b v : V} (ab : G.Adj a b) (h : G.dist v a+1=G.dist v b)
    (u : V) : inBranch G v u s(a,b) ↔ G.dist u b < G.dist v b := by
  constructor
  · rintro ⟨z,hz,hu⟩
    rcases Sym2.mem_iff.mp hz with za | zb
    · subst z
      have hd := ht.connected.dist_triangle (u := u) (v := a) (w := b)
      rw [dist_eq_one_iff_adj.mpr ab] at hd
      omega
    · rwa [zb] at hu
  · exact fun f => ⟨b,Sym2.mem_mk_right _ _,f⟩

theorem edge_unique_neighbor (ht : G.IsTree) (v : V) {f : Sym2 V} (hf : f ∈ G.edgeSet) :
    ∃! u, G.Adj v u ∧ inBranch G v u f := by
  induction f using Sym2.inductionOn with
  | _ a b =>
    have ab : G.Adj a b := hf
    rcases adjacent_levels ht ab v with hi|hi
    · have ne : v ≠ b := by rintro rfl; simp at hi
      simpa only [far_endpoint ht ab hi] using first_neighbor ht v b ne
    · have ne : v ≠ a := by rintro rfl; simp at hi
      rw [Sym2.eq_swap]
      simpa only [far_endpoint ht ab.symm hi] using first_neighbor ht v a ne

theorem edge_either (ht : G.IsTree) {v u : V} (vu : G.Adj v u) (f : Sym2 V) :
    inBranch G v u f ∨ inBranch G u v f := by
  induction f using Sym2.inductionOn with
  | _ a b =>
    have h := adjacent_levels ht vu a
    rw [G.dist_comm (u := a) (v := v),G.dist_comm (u := a) (v := u)] at h
    rcases h with h|h
    · exact Or.inr ⟨a,Sym2.mem_mk_left _ _,by omega⟩
    · exact Or.inl ⟨a,Sym2.mem_mk_left _ _,by omega⟩

theorem edge_both (ht : G.IsTree) {v u : V} (vu : G.Adj v u) {f : Sym2 V} (hf : f ∈ G.edgeSet) :
    inBranch G v u f ∧ inBranch G u v f ↔ f=s(v,u) := by
  constructor
  · rintro ⟨⟨b,hb,hb'⟩,⟨a,ha,ha'⟩⟩
    have ne : a ≠ b := by rintro rfl; omega
    have fe : f=s(a,b) := (Sym2.mem_and_mem_iff ne).mp ⟨ha,hb⟩
    have ab : G.Adj a b := by rw [fe] at hf; exact hf
    have four := tree_dist_four_point ht v b u a
    rw [dist_eq_one_iff_adj.mpr vu,dist_eq_one_iff_adj.mpr ab.symm,
      G.dist_comm (u := b) (v := u)] at four
    have va : v=a := ht.connected.dist_eq_zero_iff.mp (by omega)
    have ub : u=b := ht.connected.dist_eq_zero_iff.mp (by omega)
    simpa [va,ub] using fe
  · rintro rfl
    constructor
    · exact ⟨u,Sym2.mem_mk_right _ _,by simp [dist_eq_one_iff_adj.mpr vu]⟩
    · exact ⟨v,Sym2.mem_mk_left _ _,by simp [dist_eq_one_iff_adj.mpr vu.symm]⟩

section Finite
variable [Fintype V]
open scoped Classical

noncomputable def branchWeight (G : SimpleGraph V) (w : Sym2 V → ℝ) (v u : V) : ℝ :=
  ∑ f ∈ G.edgeFinset, if inBranch G v u f then w f else 0

theorem sum_branch_weight (ht : G.IsTree) (w : Sym2 V → ℝ) (v : V) :
    ∑ u ∈ G.neighborFinset v, branchWeight G w v u = ∑ f ∈ G.edgeFinset, w f := by
  unfold branchWeight
  rw [sum_comm]
  apply sum_congr rfl
  intro f hf
  obtain ⟨u,⟨vu,hit⟩,only⟩ := edge_unique_neighbor ht v (G.mem_edgeFinset.mp hf)
  rw [sum_eq_single u,if_pos hit]
  · intro u' hu' hne
    exact if_neg (fun hu => hne (only u' ⟨(G.mem_neighborFinset _ _).mp hu',hu⟩))
  · intro hn
    exact (hn ((G.mem_neighborFinset _ _).mpr vu)).elim

theorem opposite_weight (ht : G.IsTree) (w : Sym2 V → ℝ) {v u : V} (vu : G.Adj v u) :
    branchWeight G w v u + branchWeight G w u v = (∑ f ∈ G.edgeFinset, w f)+w s(v,u) := by
  have mem : s(v,u) ∈ G.edgeFinset := G.mem_edgeFinset.mpr vu
  have indiv (f : Sym2 V) (hf : f ∈ G.edgeFinset) :
      (if inBranch G v u f then w f else 0) + (if inBranch G u v f then w f else 0) =
        w f + (if f=s(v,u) then w f else 0) := by
    have both := edge_both ht vu (G.mem_edgeFinset.mp hf)
    have one := edge_either ht vu f
    by_cases h : inBranch G v u f <;> by_cases t : inBranch G u v f <;>
      simp_all
  unfold branchWeight
  rw [← sum_add_distrib,sum_congr rfl indiv,sum_add_distrib]
  simp [mem]

theorem branch_weight_pos (ht : G.IsTree) {w : Sym2 V → ℝ} (pos : ∀ e ∈ G.edgeSet, 0<w e)
    {v u : V} (vu : G.Adj v u) : 0 < branchWeight G w v u := by
  have mem : s(v,u) ∈ G.edgeFinset := G.mem_edgeFinset.mpr vu
  have nn (f : Sym2 V) (hf : f ∈ G.edgeFinset) :
      0 ≤ if inBranch G v u f then w f else 0 := by
    split <;> first | exact (pos f (G.mem_edgeFinset.mp hf)).le | exact le_refl _
  have h := single_le_sum nn mem
  rw [if_pos ((edge_both ht vu (G.mem_edgeFinset.mp mem)).mpr rfl).1] at h
  exact (pos _ vu).trans_le h

/-- The length model of a finite tree with positive edge weights; every incidence datum
is obtained from its graph, distance and edge-weight function. -/
noncomputable def model (ht : G.IsTree) (w : Sym2 V → ℝ) (pos : ∀ e ∈ G.edgeSet, 0<w e)
    (nontrivial : G.edgeSet.Nonempty) : BranchModel V V where
  branches := fun v => G.neighborFinset v
  weight := branchWeight G w
  edge v u := w s(v,u)
  length := ∑ f ∈ G.edgeFinset, w f
  length_pos := sum_pos (fun e he => pos e (G.mem_edgeFinset.mp he))
    (by obtain ⟨e,he⟩ := nontrivial; exact ⟨e,G.mem_edgeFinset.mpr he⟩)
  weight_pos v u h := branch_weight_pos ht pos ((G.mem_neighborFinset _ _).mp h)
  edge_pos v u h := pos _ ((G.mem_neighborFinset _ _).mp h)
  total := sum_branch_weight ht w
  opposite v u h := by
    have vu := (G.mem_neighborFinset _ _).mp h
    exact ⟨u,v,(G.mem_neighborFinset _ _).mpr vu.symm,by linarith [opposite_weight ht w vu]⟩

end Finite
end Tree
end GraphBurning.OptimalSplit
