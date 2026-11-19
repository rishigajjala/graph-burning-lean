import BurningRootedLimbTail
import BurningStatement

namespace GraphBurning.IntegerStar

open SimpleGraph Finset GraphBurningProbe RootedLimb
variable {V : Type*} {G : SimpleGraph V}

/-- The first j rows use this many auxiliary labels. -/
def usedBefore (width : ℕ → ℕ) (j : ℕ) : ℕ := ∑ k ∈ range j, width k

@[simp] theorem usedBefore_zero (w : ℕ → ℕ) : usedBefore w 0 = 0 := by simp [usedBefore]
@[simp] theorem usedBefore_succ (w : ℕ → ℕ) (i : ℕ) :
    usedBefore w (i+1) = usedBefore w i + w i := by simp [usedBefore,sum_range_succ]

theorem usedBefore_mono (w : ℕ → ℕ) : Monotone (usedBefore w) :=
  monotone_nat_of_le_succ fun i => by rw [usedBefore_succ]; omega

/-- Assemble low labels, consecutive auxiliary blocks, and descending
main labels as one burning sequence. The intervening unused labels may
have arbitrary centers. -/
theorem burns_of_rows (conn : G.Connected) {M q low start : ℕ} (width : ℕ → ℕ)
    (lowRoom : low ≤ start) (room : start+usedBefore width q+q ≤ M)
    (early : Fin low → V) (main : Fin q → V) (aux : ∀ i : Fin q, Fin (width i) → V)
    (cover : ∀ x, (∃ k : Fin low, G.dist (early k) x ≤ k.val) ∨
      ∃ i : Fin q, G.dist (main i) x ≤ M-(i.val+1) ∨
        ∃ j, G.dist (aux i j) x ≤ start+usedBefore width i+j.val) : BurnsWithin G M := by
  classical
  let A := (i : Fin q) × Fin (width i)
  let smallLabel (a : A) := start+usedBefore width a.1+a.2.val
  have upper (a : A) : smallLabel a < start+usedBefore width q := by
    have bound := usedBefore_mono width (show a.1.val+1 ≤ q by omega)
    rw [usedBefore_succ] at bound
    have j := a.2.isLt
    dsimp [smallLabel]
    omega
  have lower (a : A) : start ≤ smallLabel a := by dsimp [smallLabel]; omega
  have ordered (a b : A) (h : a.1.val < b.1.val) : smallLabel a < smallLabel b := by
    have bound := usedBefore_mono width (show a.1.val+1 ≤ b.1.val by omega)
    rw [usedBefore_succ] at bound
    have j := a.2.isLt
    dsimp [smallLabel]
    omega
  have distinct : Function.Injective smallLabel := by
    rintro ⟨i,j⟩ ⟨i',j'⟩ eq
    have same : i=i' := by
      apply Fin.ext
      rcases lt_trichotomy i.val i'.val with h|h|h
      · exact False.elim ((ordered ⟨i,j⟩ ⟨i',j'⟩ h).ne eq)
      · exact h
      · exact False.elim ((ordered ⟨i',j'⟩ ⟨i,j⟩ h).ne eq.symm)
    subst i'
    have sameJ : j=j' := by
      apply Fin.ext
      simpa [smallLabel] using eq
    cases sameJ
    rfl
  let Slot := Fin low ⊕ (Fin q ⊕ A)
  let label : Slot → ℕ := Sum.elim Fin.val (Sum.elim (fun i : Fin q => M-(i.val+1)) smallLabel)
  let center : Slot → V := Sum.elim early (Sum.elim main (fun a : A => aux a.1 a.2))
  have lengthBound (i : Fin q) : start+usedBefore width q ≤ M-(i.val+1) := by
    have hi := i.isLt
    omega
  have bounded (s : Slot) : label s < M := by
    rcases s with k | i | a
    · change k.val < M
      omega
    · change M-(i.val+1) < M
      omega
    · exact (upper a).trans_le (by omega)
  have inj : Function.Injective label := by
    intro x y eq
    rcases x with k | i | a <;> rcases y with k' | i' | a' <;>
      simp only [label,Sum.elim_inl,Sum.elim_inr] at eq
    · exact congrArg Sum.inl (Fin.ext eq)
    · have h := lengthBound i'
      omega
    · have h := lower a'
      omega
    · have h := lengthBound i
      omega
    · have hi := i.isLt
      have hi' := i'.isLt
      have h : i=i' := Fin.ext (by omega)
      rw [h]
    · have h := lengthBound i
      have h' := upper a'
      omega
    · have h := lower a
      omega
    · have h := upper a
      have h' := lengthBound i'
      omega
    · rw [distinct eq]
  let f (s : Slot) : Fin M := ⟨label s,bounded s⟩
  have injF : Function.Injective f := fun _ _ eq => inj (congrArg Fin.val eq)
  let centers : Fin M → V := Function.extend f center (fun _ => Classical.choice conn.nonempty)
  have atSlot (s : Slot) : centers (f s) = center s :=
    injF.extend_apply _ _ _
  refine ⟨centers,fun x => ?_⟩
  obtain ⟨k,h⟩ | ⟨i,h | ⟨j,h⟩⟩ := cover x
  · exact ⟨f (.inl k),by rw [atSlot]; exact h⟩
  · exact ⟨f (.inr (.inl i)),by rw [atSlot]; exact h⟩
  · exact ⟨f (.inr (.inr ⟨i,j⟩)),by rw [atSlot]; exact h⟩

end GraphBurning.IntegerStar
