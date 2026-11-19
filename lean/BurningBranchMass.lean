import BurningBranchSubtrees

namespace GraphBurning.OptimalSplit.Tree
open SimpleGraph Finset
open scoped Classical
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

theorem cone_contains_edge (ht : G.IsTree) {v : V} {U : Finset V} (sub : U ⊆ G.neighborFinset v)
    {f : Sym2 V} (hf : f ∈ G.edgeSet) :
    (∀ z ∈ f, z ∈ cone G v U) ↔ ∃ u ∈ U, inBranch G v u f := by
  induction f using Sym2.inductionOn with
  | _ a b =>
    have ab : G.Adj a b := hf
    constructor
    · intro all
      by_cases ne : a=v
      · have neq : b ≠ v := by simpa only [← ne] using ab.ne.symm
        obtain ⟨u,hu,h⟩ := (all b (Sym2.mem_mk_right _ _)).resolve_left neq
        exact ⟨u,hu,b,Sym2.mem_mk_right _ _,h⟩
      · obtain ⟨u,hu,h⟩ := (all a (Sym2.mem_mk_left _ _)).resolve_left ne
        exact ⟨u,hu,a,Sym2.mem_mk_left _ _,h⟩
    · rintro ⟨u,hu,z,hz,d⟩ y hy
      have zd : z ≠ v := fun eq => by simp [eq] at d
      have inZ : z ∈ cone G v U := Or.inr ⟨u,hu,d⟩
      by_cases eq : y=z
      · exact eq ▸ inZ
      · apply neighbor_closed ht sub inZ zd
        rcases Sym2.mem_iff.mp hz with h|h <;> rcases Sym2.mem_iff.mp hy with k|k <;>
          first | exact (eq (k.trans h.symm)).elim | simpa only [h,k] using ab | simpa only [h,k] using ab.symm

/-- The edge length of the subtree induced on the selected branches equals their total weight. -/
theorem cone_weight (ht : G.IsTree) (w : Sym2 V → ℝ) {v : V} {U : Finset V}
    (sub : U ⊆ G.neighborFinset v) :
    (∑ f ∈ G.edgeFinset, if ∀ z ∈ f, z ∈ cone G v U then w f else 0) =
      ∑ u ∈ U, branchWeight G w v u := by
  unfold branchWeight
  rw [sum_comm]
  apply sum_congr rfl
  intro f hf
  have mem := G.mem_edgeFinset.mp hf
  obtain ⟨u,⟨vu,hit⟩,only⟩ := edge_unique_neighbor ht v mem
  by_cases inside : u ∈ U
  · have all := (cone_contains_edge ht sub mem).mpr ⟨u,inside,hit⟩
    rw [if_pos all,sum_eq_single u,if_pos hit]
    · intro y hy ne
      exact if_neg (fun H => ne (only y ⟨(G.mem_neighborFinset _ _).mp (sub hy),H⟩))
    · exact fun h => (h inside).elim
  · have no : ∀ y ∈ U, ¬ inBranch G v y f := by
      intro y hy H
      exact inside ((only y ⟨(G.mem_neighborFinset _ _).mp (sub hy),H⟩) ▸ hy)
    have notAll : ¬ ∀ z ∈ f, z ∈ cone G v U := by
      intro h
      obtain ⟨y,hy,hit⟩ := (cone_contains_edge ht sub mem).mp h
      exact no y hy hit
    rw [if_neg notAll]
    exact (sum_eq_zero fun y hy => if_neg (no y hy)).symm

/-- Count edge lengths by the original edges, retaining exactly those with both ends
in the induced set. -/
noncomputable def inducedLength (G : SimpleGraph V) (S : Set V) (w : Sym2 V → ℝ) : ℝ :=
  ∑ f ∈ G.edgeFinset, if ∀ z ∈ f, z ∈ S then w f else 0

theorem inducedLength_eq_sum (S : Set V) (w : Sym2 V → ℝ) :
    inducedLength G S w = ∑ e ∈ (G.induce S).edgeFinset, w (Sym2.map Subtype.val e) := by
  let mapEdge := Sym2.map (Subtype.val : S → V)
  have image : (G.induce S).edgeFinset.image mapEdge = G.edgeFinset.filter (fun f => ∀ z∈f,z∈S) := by
    ext f
    constructor
    · intro h
      obtain ⟨e,he,rfl⟩ := mem_image.mp h
      induction e using Sym2.inductionOn with
      | _ a b =>
        have adj : G.Adj a.val b.val := (G.induce S).mem_edgeFinset.mp he
        apply mem_filter.mpr
        refine ⟨G.mem_edgeFinset.mpr adj,?_⟩
        intro z hz
        change z ∈ s(a.val,b.val) at hz
        rcases Sym2.mem_iff.mp hz with eq|eq
        · exact eq ▸ a.prop
        · exact eq ▸ b.prop
    · intro h
      obtain ⟨he,hit⟩ := mem_filter.mp h
      induction f using Sym2.inductionOn with
      | _ a b =>
        let x : S := ⟨a,hit _ (Sym2.mem_mk_left a b)⟩
        let y : S := ⟨b,hit _ (Sym2.mem_mk_right a b)⟩
        exact mem_image.mpr ⟨s(x,y),(G.induce S).mem_edgeFinset.mpr (G.mem_edgeFinset.mp he),rfl⟩
  unfold inducedLength
  rw [← sum_filter,← image,sum_image (Sym2.map.injective Subtype.val_injective).injOn]

end GraphBurning.OptimalSplit.Tree
