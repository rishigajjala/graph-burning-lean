import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max

namespace GraphBurningProbe

open Finset

/-- A finite family of edge sets with local hitting sets admits a disjoint
    subfamily whose local hitting sets together meet the entire family.
    To apply this to tripods, rank a tripod by the depth of its top vertex
    and take its edges incident with that vertex. -/
theorem hitting_set_from_ranked_disjoint_family {I E : Type*} [DecidableEq I] [DecidableEq E]
    (family : Finset I) (edges guards : I → Finset E) (rank : I → ℕ) (k : ℕ)
    (nonempty : ∀ i, (edges i).Nonempty) (size : ∀ i, (guards i).card ≤ k)
    (hit : ∀ i j, rank j ≤ rank i → ¬ Disjoint (edges i) (edges j) →
      ¬ Disjoint (guards i) (edges j)) :
    ∃ selected ⊆ family, ∃ cut : Finset E,
      (∀ i ∈ selected, ∀ j ∈ selected, i ≠ j → Disjoint (edges i) (edges j)) ∧
      (∀ j ∈ family, ¬ Disjoint cut (edges j)) ∧ cut.card ≤ k*selected.card := by
  classical
  induction family using Finset.strongInductionOn with
  | _ family ih =>
    by_cases populated : family.Nonempty
    · obtain ⟨top, htop, greatest⟩ := family.exists_max_image rank populated
      let rest := family.filter fun j => Disjoint (edges top) (edges j)
      have restSub : rest ⊆ family := filter_subset _ _
      have topNot : top ∉ rest := by
        intro h
        have disjoint := (mem_filter.mp h).2
        obtain ⟨e, he⟩ := nonempty top
        exact disjoint_left.mp disjoint he he
      have strict : rest ⊂ family := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨restSub, ?_⟩
        exact fun eq => topNot (eq ▸ htop)
      obtain ⟨S, hS, cut, separate, meets, budget⟩ := ih rest strict
      have topNotS : top ∉ S := fun h => topNot (hS h)
      refine ⟨insert top S, insert_subset_iff.mpr ⟨htop,hS.trans restSub⟩,
        guards top ∪ cut, ?_, ?_, ?_⟩
      · intro i hi j hj ne
        rcases mem_insert.mp hi with hi | hi
        · subst i
          have hjS := (mem_insert.mp hj).resolve_left ne.symm
          exact (mem_filter.mp (hS hjS)).2
        · rcases mem_insert.mp hj with hj | hj
          · subst j
            exact ((mem_filter.mp (hS hi)).2).symm
          · exact separate i hi j hj ne
      · intro j hj hd
        by_cases h : Disjoint (edges top) (edges j)
        · exact meets j (mem_filter.mpr ⟨hj,h⟩)
            (hd.mono_left subset_union_right)
        · exact hit top j (greatest j hj) h (hd.mono_left subset_union_left)
      · calc
          (guards top ∪ cut).card ≤ (guards top).card + cut.card := card_union_le ..
          _ ≤ k + k*S.card := Nat.add_le_add (size top) budget
          _ = k*(insert top S).card := by rw [card_insert_of_notMem topNotS, Nat.mul_succ, add_comm]
    · have empty : family = ∅ := not_nonempty_iff_eq_empty.mp populated
      subst family
      exact ⟨∅, by simp, ∅, by simp⟩

#print axioms hitting_set_from_ranked_disjoint_family

end GraphBurningProbe
