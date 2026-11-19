import BurningMixedStarSchedule

namespace GraphBurning.IntegerStar

open SimpleGraph Finset GraphBurningProbe RootedLimb
variable {V : Type*} {G : SimpleGraph V}

private def rotateRanks (q : ℕ) (pos : 0<q) : Fin q ≃ Fin q where
  toFun i := if h : i.val+1<q then ⟨i.val+1,h⟩ else ⟨0,pos⟩
  invFun i := if i.val=0 then ⟨q-1,by omega⟩ else ⟨i.val-1,by omega⟩
  left_inv i := by
    apply Fin.ext
    by_cases later : i.val+1<q
    · simp [later]
    · simp [later]
      omega
  right_inv i := by
    apply Fin.ext
    by_cases zero : i.val=0
    · simp [zero,show ¬q-1+1<q by omega]
    · simp [zero,show i.val-1+1<q by omega]
      omega

/-- In the balanced case, a first main ball covering two limbs saves one
auxiliary ball. Defer that first piece's other auxiliaries to the upper
end of the auxiliary range. The saved ball gives label zero to a vertex
of the homogeneous second piece. -/
theorem burns_balanced_deferred (conn : G.Connected) (S : ℕ → Set V) (w : ℕ → ℕ)
    {q M : ℕ} (several : 2 ≤ q) (covers : ∀ x, ∃ i : Fin q, x ∈ S i)
    (many : ∀ i<q, 2 ≤ w i) (arms : usedBefore (fun i => w i+1) q=M)
    (first : RowCover G (S 0) (M-1) (1+usedBefore w q-w 0) (w 0-1))
    (second : HomogeneousAt G (S 1) (w 1) M)
    (tail : ∀ (i : ℕ), i < q → 2 ≤ i → HomogeneousAt G (S i) (w i) M ∨
      ∃ t, RegularAt G (S i) (w i) M (i+1) t ∧ 3*t+2 ≤ i) : BurnsWithin G M := by
  classical
  let width := fun r => if r+1<q then w (r+1) else w 0-1
  let π := rotateRanks q (by omega)
  have shift (r : ℕ) (inside : r<q) : w 0+usedBefore width r=usedBefore w (r+1) := by
    induction r with
    | zero => simp
    | succ r ih =>
      have eq := ih (by omega)
      rw [usedBefore_succ,usedBefore_succ w (r+1)]
      rw [show width r=w (r+1) by simp [width,inside]]
      omega
  have last := shift (q-1) (by omega)
  have endRank : q-1+1=q := by omega
  rw [endRank] at last
  have finish : usedBefore width q=usedBefore width (q-1)+(w 0-1) := by
    conv_lhs => rw [← endRank,usedBefore_succ]
    simp [width,endRank]
  have total := (usedBefore_arms w q).symm.trans arms
  have count := usedBefore_lower w 2 q many
  have firstWidth := many 0 (by omega)
  have repaired : RowRepair G (S 1) (M-2) 1 (w 1) := by
    obtain ⟨P,e,sub,minHeight,size⟩ := second
    have has := many 1 (by omega)
    obtain ⟨z,c,aux,hit⟩ := P.repaired_row conn minHeight size
      (show M≤2*(M-2) by omega) (by omega) (by omega) (show M-(M-2)≤1+1 by omega)
    rw [← e]
    exact ⟨z,c,aux,fun x hx => hit x (sub hx)⟩
  obtain ⟨z,c₀,aux₀,h₀⟩ := repaired
  have rows (r : Fin q) : ∃ c : V, ∃ aux : Fin (width r) → V, ∀ x ∈ S (π r),
      x=z ∨ G.dist c x ≤ M-((π r).val+1) ∨
        ∃ j, G.dist (aux j) x ≤ 1+usedBefore width r+j.val := by
    by_cases early : r.val+1<q
    · have index : (π r).val = r.val+1 := by simp [π,rotateRanks,early]
      rw [index,show width r=w (r.val+1) by simp [width,early]]
      by_cases atStart : r.val=0
      · rw [atStart]
        simpa using (show ∃ c : V, ∃ aux : Fin (w 1) → V, ∀ x ∈ S 1,
          x=z ∨ G.dist c x ≤ M-2 ∨ ∃ j, G.dist (aux j) x ≤ 1+j.val from ⟨c₀,aux₀,h₀⟩)
      · have growth := usedBefore_lower width 2 r (fun j hj => by
          have before : j+1<q := by omega
          simpa [width,before] using many (j+1) before)
        have cover : RowCover G (S (r.val+1)) (M-(r.val+1+1)) (1+usedBefore width r) (w (r.val+1)) := by
          rcases tail (r.val+1) early (by omega) with H | ⟨t,H,small⟩
          · exact H.row conn (by omega) (by omega)
          · exact H.row conn (by omega)
        obtain ⟨c,aux,hit⟩ := cover
        exact ⟨c,aux,fun x hx => Or.inr (hit x hx)⟩
    · have index : (π r).val = 0 := by simp [π,rotateRanks,early]
      have rend : r.val=q-1 := by omega
      rw [index,show width r=w 0-1 by simp [width,early],rend]
      obtain ⟨c,aux,hit⟩ := first
      have eq : 1+usedBefore width (q-1)=1+usedBefore w q-w 0 := by omega
      rw [eq]
      exact ⟨c,aux,fun x hx => Or.inr (hit x hx)⟩
  choose main aux hit using rows
  refine burns_of_rows conn width (low := 1) (start := 1) (by omega) (by omega)
    (fun _ => z) (fun i => main (π.symm i)) aux ?_
  intro x
  obtain ⟨i,hi⟩ := covers x
  let r := π.symm i
  have h : π r=i := π.apply_symm_apply i
  have hx := hit r x (h ▸ hi)
  rcases hx with rfl | mainHit | auxHit
  · exact Or.inl ⟨0,by simp⟩
  · rw [h] at mainHit
    exact Or.inr ⟨i,Or.inl mainHit⟩
  · exact Or.inr ⟨r,Or.inr auxHit⟩

end GraphBurning.IntegerStar
