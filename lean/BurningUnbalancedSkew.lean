import BurningWeightedBandTests

open SimpleGraph Finset
open GraphBurning.MetricRealization GraphBurning.OptimalSplit GraphBurningProbe
open scoped Classical

namespace GraphBurning.BandTests

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}
variable (tree : G.IsTree) (base : V) (w : Sym2 V → ℝ)
variable (positive : ∀ e ∈ G.edgeSet, 0 < w e) (nt : G.edgeSet.Nonempty)

local notation "Ambient" => Tree.ambientSpace tree w positive base
local notation "L" => (∑ e ∈ G.edgeFinset, w e)

/-- In the unbalanced large-split case, the three smaller trees provide
the required skew. Only one of the three needs a skewed test. -/
theorem skew_of_unbalanced {r : ℝ} (rp : 0 < r) (many : 4 ≤ leafCount G)
    (split : L/2 < (rootPiece tree base w positive nt).splitLength)
    (scale : 2*r ≤ (rootPiece tree base w positive nt).splitLength)
    (child_skew : ∀ P : WeightedChild Ambient, 3 ≤ P.leaves → P.leaves < leafCount G →
      2*r ≤ P.length → ∃ d, 0 < d ∧ d ≤ 1 ∧ Skew P.Model r P.length d) :
    ∃ d, 0 < d ∧ d ≤ 1 ∧ Skew Ambient r L d := by
  let C := rootPiece tree base w positive nt
  have ne : C.cut ≠ L/2 := by
    intro balanced
    have eq : C.splitLength = L/2 := by
      change (Tree.model tree w positive nt).score C.cut = L/2
      unfold BranchModel.score
      rw [balanced]
      change max (L/2) (L-L/2) = L/2
      rw [max_eq_left (by linarith)]
    exact split.ne eq.symm
  obtain ⟨P,profile,total,branch,cover⟩ := Tree.optimal_triple_with_leaves tree w positive nt
    C.cut_spec ne base
  obtain ⟨j,jn⟩ := branch many
  have length (i : Fin 3) : 2*r ≤ (P i).length := scale.trans (profile i).1
  have positiveLength (i : Fin 3) : 0 < (P i).length := by linarith only [rp,length i]
  have ord (i : Fin 3) : Ordinary (P i).Model r (P i).length :=
    ordinary_weighted (P i).tree (P i).root (P i).weight (P i).positive
      ((P i).has_edge (positiveLength i)) rp (length i)
  obtain ⟨d,dp,d1,skew⟩ := child_skew (P j) jn (profile j).2 (length j)
  letI : Nonempty Ambient := ⟨vertex _ base⟩
  letI : ∀ i, Nonempty (P i).Model := fun i => ⟨vertex _ (P i).root⟩
  have cover_count (y : Ambient) : (2:ℝ) ≤ ∑ i, if y ∈ Set.range (P i).toParent then 1 else 0 := by
    obtain ⟨k,hk⟩ := cover y
    let hits := (univ : Finset (Fin 3)).erase k
    have one (i : Fin 3) (hi : i ∈ hits) :
        (if y ∈ Set.range (P i).toParent then (1:ℝ) else 0) = 1 :=
      if_pos (hk i (ne_of_mem_erase hi).symm)
    calc
      (2:ℝ) = ∑ _ ∈ hits, (1:ℝ) := by simp [hits,card_erase_of_mem]
      _ = ∑ i ∈ hits, if y ∈ Set.range (P i).toParent then 1 else 0 :=
        sum_congr rfl fun i hi => (one i hi).symm
      _ ≤ ∑ i, if y ∈ Set.range (P i).toParent then 1 else 0 := by
        apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
        intro i _ _
        split <;> norm_num
  exact combine_with_skew (Y := Ambient) (Z := fun i : Fin 3 => (P i).Model)
    (fun i => (P i).toParent) (fun i => (P i).iso)
    rp.le (by norm_num) C.length_pos (fun i => (P i).length) (fun i => (positiveLength i).le)
    total cover_count ord j (positiveLength j) dp d1 skew

end GraphBurning.BandTests

#print axioms GraphBurning.BandTests.skew_of_unbalanced
