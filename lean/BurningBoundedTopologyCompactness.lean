import BurningSuppressedRealization
import Mathlib.Topology.Sequences

open SimpleGraph Filter GraphBurningProbe GraphBurning.SuppressedTree GraphBurning.TreeFourPoint
open scoped Classical Topology

namespace GraphBurning.BoundedTopologyCompactness

private theorem same_color {Z : Type*} [Fintype Z] (f : ℕ → Z) :
    ∃ z : Z,∃ σ : ℕ → ℕ,StrictMono σ ∧ ∀ i,f (σ i)=z := by
  have all : ∃ᶠ i in atTop, ∃ z∈(Finset.univ : Finset Z),f i=z :=
    Frequently.of_forall (fun i => ⟨f i,Finset.mem_univ _,rfl⟩)
  obtain ⟨z,_,freq⟩ := (Finset.frequently_exists _).mp all
  exact ⟨z,extraction_of_frequently_atTop freq⟩

/-- After passage to a subsequence any sequence of graphs of bounded order
has a single labeled underlying graph. -/
theorem fixed_topology {V : ℕ → Type*} [∀ i,Fintype (V i)] (G : ∀ i,SimpleGraph (V i))
    (N : ℕ) (size : ∀ i,Fintype.card (V i) ≤ N) :
    ∃ n ≤ N, ∃ H : SimpleGraph (Fin n),∃ σ : ℕ → ℕ,StrictMono σ ∧
      Nonempty (∀ i,H ≃g G (σ i)) := by
  let tag (i : ℕ) : Fin (N+1) := ⟨Fintype.card (V i),Nat.lt_succ_of_le (size i)⟩
  obtain ⟨n,α,mono,eqn⟩ := same_color tag
  let e (j : ℕ) := Fintype.equivFinOfCardEq (show Fintype.card (V (α j))=n.val from congrArg Fin.val (eqn j))
  let named (j : ℕ) := (G (α j)).comap (e j).symm
  obtain ⟨H,β,incr,fix⟩ := same_color named
  refine ⟨n.val,Nat.le_of_lt_succ n.isLt,H,α ∘ β,mono.comp incr,⟨fun j => ?_⟩⟩
  rw [← fix j]
  exact SimpleGraph.Iso.comap (e (β j)).symm (G _)

theorem length_relabel {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [Fintype G.edgeSet] [Fintype H.edgeSet] (f : G ≃g H) (w : Sym2 W → ℝ) :
    (∑ e ∈ G.edgeFinset,w (Sym2.map f e)) = ∑ e ∈ H.edgeFinset,w e := by
  classical
  have im : G.edgeFinset.image (Sym2.map f)=H.edgeFinset := by
    ext e
    rw [Finset.mem_image,H.mem_edgeFinset]
    constructor
    · rintro ⟨e,hm,rfl⟩
      exact (f.mapEdgeSet ⟨e,G.mem_edgeFinset.mp hm⟩).property
    · intro he
      obtain ⟨b,eq⟩ := f.mapEdgeSet.surjective ⟨e,he⟩
      exact ⟨b.val,G.mem_edgeFinset.mpr b.property,congrArg Subtype.val eq⟩
  rw [← im,Finset.sum_image]
  exact fun _ _ _ _ h => Sym2.map.injective f.injective h

/-- Coordinate compactness on the suppressed finite topology. The total
length converges and the sum of absolute changes of edge weights tends to
zero, the norm used by the concentration transport. -/
theorem weighted_subsequence {V : ℕ → Type*} [∀ i,Fintype (V i)] [∀ i,Nontrivial (V i)]
    (G : ∀ i,SimpleGraph (V i)) [∀ i,Fintype (G i).edgeSet] (ambient : ∀ i,(G i).IsTree)
    (w : ∀ i,Sym2 (V i) → ℝ) (wn : ∀ i e, e∈(G i).edgeSet → 0 ≤ w i e)
    (L : ℕ) (leaves : ∀ i,leafCount (G i) ≤ L) {A : ℝ}
    (lengthBound : ∀ i,(∑ e ∈ (G i).edgeFinset,w i e) ≤ A) :
    ∃ n, n+2 ≤ 2*L ∧ ∃ H : SimpleGraph (Fin n),H.IsTree ∧
      ∃ σ : ℕ → ℕ,StrictMono σ ∧ ∃ f : ∀ j,H ≃g graph (G (σ j)),
      ∃ b : Sym2 (Fin n) → ℝ,(∀ e,0 ≤ b e ∧ b e ≤ A) ∧
        (∀ e,Tendsto (fun j => weight (ambient (σ j)) (w (σ j)) (Sym2.map (f j) e)) atTop (𝓝 (b e))) ∧
        Tendsto (fun j => ∑ e ∈ H.edgeFinset,|weight (ambient (σ j)) (w (σ j)) (Sym2.map (f j) e)-b e|) atTop (𝓝 0) ∧
        Tendsto (fun j => ∑ e ∈ (G (σ j)).edgeFinset,w (σ j) e) atTop (𝓝 (∑ e ∈ H.edgeFinset,b e)) := by
  classical
  have cards (i : ℕ) : Fintype.card (Terminal (G i))+2 ≤ 2*L := by
    have h := SuppressedTree.size (ambient i)
    rw [Nat.card_eq_fintype_card] at h
    exact h.trans (Nat.mul_le_mul_left 2 (leaves i))
  obtain ⟨n,cap,H,α,incr,⟨φ⟩⟩ := fixed_topology (fun i => graph (G i)) (2*L-2) (fun i => by have := cards i; omega)
  have ht : H.IsTree := (φ 0).isTree_iff.mpr (SuppressedTree.tree (ambient _))
  have limit (i : ℕ) (e : Sym2 (Fin n)) :
      weight (ambient (α i)) (w (α i)) (Sym2.map (φ i) e) ∈ Set.Icc 0 A := by
    induction e using Sym2.inductionOn with
    | _ x y =>
      let u := (φ i x).val
      let v := (φ i y).val
      change 0 ≤ weightedPathDist (G (α i)) (w (α i)) u v ∧ weightedPathDist (G (α i)) (w (α i)) u v ≤ A
      obtain ⟨p,hp⟩ := (ambient (α i)).connected.exists_isPath u v
      rw [weightedPathDist_eq_sum (ambient (α i)) _ p hp]
      constructor
      · exact Finset.sum_nonneg (fun e he => wn _ _ (p.edges_subset_edgeSet (List.mem_toFinset.mp he)))
      · apply le_trans _ (lengthBound (α i))
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · exact fun _ he => (G _).mem_edgeFinset.mpr (p.edges_subset_edgeSet (List.mem_toFinset.mp he))
        · exact fun _ he _ => wn _ _ ((G _).mem_edgeFinset.mp he)
  let bSeq (i : ℕ) (e : Sym2 (Fin n)) : Set.Icc 0 A := ⟨_,limit i e⟩
  obtain ⟨v,β,incrβ,conv⟩ := CompactSpace.tendsto_subseq bSeq
  let b (e : Sym2 (Fin n)) := (v e).val
  let σ := α ∘ β
  let f (j : ℕ) : H ≃g graph (G (σ j)) := φ (β j)
  let curr (j : ℕ) (e : Sym2 (Fin n)) := weight (ambient (σ j)) (w (σ j)) (Sym2.map (f j) e)
  have coord (e : Sym2 (Fin n)) : Tendsto (fun j => curr j e) atTop (𝓝 (b e)) :=
    (continuous_subtype_val.tendsto _).comp ((continuous_apply e).tendsto _ |>.comp conv)
  have c0 (e : Sym2 (Fin n)) : Tendsto (fun j => |curr j e-b e|) atTop (𝓝 0) := by
    simpa using ((coord e).sub (tendsto_const_nhds (x := b e))).abs
  have csum := tendsto_finsetSum H.edgeFinset (fun e _ => c0 e)
  have lens := tendsto_finsetSum H.edgeFinset (fun e _ => coord e)
  have eq (j : ℕ) : (∑ e ∈ H.edgeFinset,curr j e) = ∑ e ∈ (G (σ j)).edgeFinset,w (σ j) e :=
    (length_relabel (f j) _).trans (SuppressedTree.length (ambient (σ j)) _)
  refine ⟨n,by have := cards 0; omega,H,ht,σ,incr.comp incrβ,f,b,fun e => (v e).property,coord,?_,?_⟩
  · simpa only [Finset.sum_const_zero] using csum
  · simpa only [eq] using lens

#print axioms fixed_topology
#print axioms length_relabel
#print axioms weighted_subsequence
end GraphBurning.BoundedTopologyCompactness
