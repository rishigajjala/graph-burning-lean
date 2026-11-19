import BurningPathPacking
import Mathlib.Tactic

namespace GraphBurning.IntervalCover

open Finset
variable {I : Type*}

/-- Stop adding labels at the first time their total weight reaches
the target. The unused capacity is at most one label weight. -/
theorem take_target (S : Finset ℕ) (w : ℕ→ℕ) (target cap : ℕ)
    (large : target≤∑ r∈S,w r) (small : ∀ r∈S,w r≤cap) :
    ∃ A⊆S,target≤(∑ r∈A,w r) ∧ (∑ r∈A,w r)≤target+cap := by
  classical
  let options := S.powerset.filter (fun a => (∑ r∈a,w r)≤target+cap)
  have empty : ∅∈options := by simp [options]
  obtain ⟨A,hA,best⟩ := options.exists_max_image Finset.card ⟨_,empty⟩
  obtain ⟨inA,bound⟩ := mem_filter.mp hA
  have sub := mem_powerset.mp inA
  refine ⟨A,sub,?_,bound⟩
  by_contra! short
  by_cases eq : A=S
  · subst A; omega
  · obtain ⟨r,rs,ra⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨sub,eq⟩)
    have room : insert r A∈options := mem_filter.mpr ⟨mem_powerset.mpr (insert_subset rs sub),by
      rw [sum_insert ra]; have := small r rs; omega⟩
    have bigger := best (insert r A) room
    rw [card_insert_of_notMem ra] at bigger
    omega

theorem groups_for_targets (rows : Finset I) (need : I→ℕ) (w : ℕ→ℕ) (cap : ℕ)
    (S : Finset ℕ) (bound : ∀ r∈S,w r≤cap)
    (total : (∑ j∈rows,(need j+cap))≤∑ r∈S,w r) :
    ∃ F : I→Finset ℕ,(∀ j∈rows,F j⊆S ∧ need j≤∑ r∈F j,w r) ∧
      ∀ i∈rows,∀ j∈rows,i≠j → Disjoint (F i) (F j) := by
  classical
  induction rows using Finset.induction_on generalizing S with
  | empty => exact ⟨fun _ => ∅,by simp⟩
  | @insert a R fresh ih =>
    rw [sum_insert fresh] at total
    obtain ⟨A,sub,enough,size⟩ := take_target S w (need a) cap (by omega) bound
    have split := sum_sdiff (f := w) sub
    obtain ⟨F,cover,dj⟩ := ih (S \ A) (fun r hr => bound r (mem_sdiff.mp hr).1) (by omega)
    let rows := fun i => if i=a then A else F i
    refine ⟨rows,?_,?_⟩
    · intro i hi
      rcases mem_insert.mp hi with h|h
      · subst i; simpa [rows] using (show A⊆S ∧ need a≤∑ r∈A,w r from ⟨sub,enough⟩)
      · have ne : i≠a := fun eq => fresh (eq ▸ h)
        rw [show rows i=F i from if_neg ne]
        exact ⟨(cover i h).1.trans sdiff_subset,(cover i h).2⟩
    · intro i hi j hj ne
      have separate (z : I) (hz : z∈R) : Disjoint A (F z) := by
        apply Finset.disjoint_left.mpr
        intro r ra rf
        exact (mem_sdiff.mp ((cover z hz).1 rf)).2 ra
      rcases mem_insert.mp hi with h|h <;> rcases mem_insert.mp hj with g|g
      · exact (ne (h.trans g.symm)).elim
      · subst i; simpa [rows,Ne.symm ne] using separate j g
      · subst j; simpa [rows,ne] using (separate i h).symm
      · have i0 : i≠a := fun eq => fresh (eq ▸ h)
        have j0 : j≠a := fun eq => fresh (eq ▸ g)
        simpa [rows,i0,j0] using dj i h j g ne

end GraphBurning.IntervalCover
