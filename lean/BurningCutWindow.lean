import BurningSpineAllocation

namespace GraphBurningProbe.SpineCuts
open Finset

private theorem start_separation {M n : ℕ} (start : ℕ → ℕ)
    (step : ∀ i < n, M + 500*start i ≤ 500*start (i+1)) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ n) : (j-i)*M + 500*start i ≤ 500*start j := by
  induction j with
  | zero => simp_all
  | succ j ih =>
    by_cases eqn : i = j+1
    · simp [eqn]
    · have hle : i ≤ j := by omega
      have h := ih hle (by omega)
      have hs := step j (by omega)
      rw [show j+1-i = (j-i)+1 by omega, Nat.add_mul]
      omega

/-- Blocks whose closed coordinate intervals meet the given window. -/
def meeting (n : ℕ) (start : ℕ → ℕ) (lo hi : ℕ) :=
  (range n).filter fun i => start i ≤ hi ∧ lo ≤ start (i+1)

/-- In a window of width 2M, at most 1002 blocks of length at least M/500 can occur,
even when both blocks touching a closed endpoint are counted. -/
theorem meeting_card {n M lo hi : ℕ} (hM : 0 < M) (start : ℕ → ℕ)
    (width : hi ≤ lo+2*M) (step : ∀ i < n, M+500*start i ≤ 500*start (i+1)) :
    (meeting n start lo hi).card ≤ 1002 := by
  classical
  let S := meeting n start lo hi
  by_cases hn : S.Nonempty
  · let m := S.min' hn
    have hm := S.min'_mem hn
    have hmin := (mem_filter.mp hm).2.2
    change lo ≤ start (m+1) at hmin
    have cover : S ⊆ Icc m (m+1001) := by
      intro j hj
      have hmj : m ≤ j := S.min'_le j hj
      have hdata := mem_filter.mp hj
      have hjn := mem_range.mp hdata.1
      refine mem_Icc.mpr ⟨hmj, ?_⟩
      by_cases eqn : m = j
      · omega
      · have hh := start_separation start step (i := m+1) (j := j) (by omega) (by omega)
        have hprod : (j-(m+1))*M ≤ 1000*M := by omega
        have hdiff := Nat.le_of_mul_le_mul_right hprod hM
        omega
    have hc := card_le_card cover
    rw [Nat.card_Icc] at hc
    exact hc.trans (by omega)
  · have he := not_nonempty_iff_eq_empty.mp hn
    change S.card ≤ _
    simp [he]

/-- Count all fixed offsets of interest: each block contributes at most four
offsets, and the outer ends of the run contribute at most two more. -/
theorem fixed_offsets_card {n M lo hi : ℕ} (hM : 0 < M) (start : ℕ → ℕ)
    (width : hi ≤ lo+2*M) (step : ∀ i < n, M+500*start i ≤ 500*start (i+1))
    (marks : ℕ → Finset ℕ) (within : ∀ i < n, ∀ y ∈ marks i, start i ≤ y ∧ y ≤ start (i+1))
    (few : ∀ i < n, (marks i).card ≤ 4) :
    (((insert 0 {(start n)} : Finset ℕ) ∪ (range n).biUnion marks).filter
      (fun y => lo ≤ y ∧ y ≤ hi)).card ≤ 4100 := by
  let S := meeting n start lo hi
  have hbound : S.card ≤ 1002 := meeting_card hM start width step
  have sub : (((insert 0 {start n} : Finset ℕ) ∪ (range n).biUnion marks).filter
        (fun y => lo ≤ y ∧ y ≤ hi)) ⊆ (insert 0 {start n} : Finset ℕ) ∪ S.biUnion marks := by
    intro y hy
    obtain ⟨hy,yl,yu⟩ := mem_filter.mp hy
    rcases mem_union.mp hy with he | hm
    · exact mem_union_left _ he
    · obtain ⟨i,hi,hm⟩ := mem_biUnion.mp hm
      obtain ⟨hl,hr⟩ := within i (mem_range.mp hi) y hm
      exact mem_union_right _ (mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨hi, by omega⟩, hm⟩)
  have hull : (S.biUnion marks).card ≤ S.card*4 := by
    calc
      _ ≤ ∑ i ∈ S, (marks i).card := card_biUnion_le
      _ ≤ ∑ _i ∈ S, 4 := sum_le_sum (fun i hi => few i (mem_range.mp (mem_filter.mp hi).1))
      _ = _ := by simp
  have h₂ := card_insert_le 0 ({start n} : Finset ℕ)
  simp only [card_singleton] at h₂
  have h₃ := card_union_le (insert 0 {start n} : Finset ℕ) (S.biUnion marks)
  have hc := card_le_card sub
  omega

/-- Prefix sums of the concrete capacity list supply the required separation hypothesis. -/
theorem prefixCapacity_spacing (blocks : List ℕ) {M : ℕ}
    (small : ∀ b ∈ blocks, 2*M ≤ 1000*b) :
    ∀ i < blocks.length, M+500*SpineAllocation.prefixCapacity blocks i ≤
      500*SpineAllocation.prefixCapacity blocks (i+1) := by
  induction blocks with
  | nil => simp
  | cons w rest ih =>
    intro i hi
    have hb := small w (by simp)
    cases i with
    | zero => simp [SpineAllocation.prefixCapacity]; omega
    | succ i =>
      have hk := ih (fun b hm => small b (List.mem_cons_of_mem _ hm)) i (by simpa using hi)
      simp [SpineAllocation.prefixCapacity] at hk ⊢
      omega

end GraphBurningProbe.SpineCuts
