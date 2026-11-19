import BurningAssignedRows

namespace GraphBurningProbe.AssignedRows
open Finset SpinePairs InitialBlocks

/-- The physical original label on the chosen side of a complementary pair. -/
def sideLabel (M r : ℕ) (side : Bool) := 8*(if side then partner M r else r)

def labelEmbedding (M : ℕ) (S : Finset ℕ) (hs : S ⊆ representatives M) : ↥S × Bool ↪ ℕ where
  toFun := fun p => sideLabel M p.1.val p.2
  inj' := by
    rintro ⟨a,u⟩ ⟨b,v⟩ eqn
    have ha := (mem_Ico.mp (hs a.prop)).2
    have hb := (mem_Ico.mp (hs b.prop)).2
    cases u <;> cases v <;> dsimp [sideLabel,partner] at eqn
    · exact congrArg (fun x => (x,false)) (Subtype.ext (by omega))
    · omega
    · omega
    · exact congrArg (fun x => (x,true)) (Subtype.ext (by omega))

def signedPerm {α : Type*} (o : α → Bool) (π : Equiv.Perm α) : Equiv.Perm (α × Bool) where
  toFun := fun p => (π p.1, p.2 ^^ o p.1)
  invFun := fun p => (π.symm p.1, p.2 ^^ o (π.symm p.1))
  left_inv := by rintro ⟨a,b⟩; simp
  right_inv := by rintro ⟨a,b⟩; simp

noncomputable def shuffle (M : ℕ) (S : Finset ℕ) (hs : S ⊆ representatives M)
    (o : ↥S → Bool) (π : Equiv.Perm ↥S) : Equiv.Perm ℕ :=
  (signedPerm o π).viaFintypeEmbedding (labelEmbedding M S hs)

theorem shuffle_pair {M : ℕ} {S : Finset ℕ} (hs : S ⊆ representatives M)
    (o : ↥S → Bool) (π : Equiv.Perm ↥S) (r : ↥S) (side : Bool) :
    shuffle M S hs o π (sideLabel M r.val side) = sideLabel M (π r).val (side ^^ o r) := by
  exact (signedPerm o π).viaFintypeEmbedding_apply_image (labelEmbedding M S hs) (r,side)

theorem shuffle_fixed {M : ℕ} {S : Finset ℕ} (hs : S ⊆ representatives M)
    (o : ↥S → Bool) (π : Equiv.Perm ↥S) (r : ℕ) (hr : r ∉ Set.range (labelEmbedding M S hs)) :
    shuffle M S hs o π r = r :=
  (signedPerm o π).viaFintypeEmbedding_apply_notMem_range (labelEmbedding M S hs) hr

theorem sideLabel_eligible {M : ℕ} {r : ℕ} (hr : r ∈ representatives M) (side : Bool) :
    sideLabel M r side ∈ pairLabels M := by
  cases side with
  | false => exact mem_image.mpr ⟨r,representative_mem_labels hr,rfl⟩
  | true => exact mem_image.mpr ⟨_,partner_mem (representative_mem_labels hr),rfl⟩

theorem shuffle_sum {M : ℕ} {S A : Finset ℕ} (hs : S ⊆ representatives M)
    (o : ↥S → Bool) (π : Equiv.Perm ↥S) (eligible : pairLabels M ⊆ A) (w : ℕ → ℕ) :
    (∑ r ∈ A, w (shuffle M S hs o π r)) = ∑ r ∈ A, w r := by
  classical
  let σ := shuffle M S hs o π
  let E := labelEmbedding M S hs
  have maps (a : ℕ) (ha : a ∈ A) : σ a ∈ A := by
    by_cases hr : a ∈ Set.range E
    · obtain ⟨p,rfl⟩ := hr
      exact eligible ((shuffle_pair hs o π p.1 p.2) ▸ sideLabel_eligible (hs (π p.1).prop) _)
    · rwa [show σ a = a from shuffle_fixed hs o π a hr]
  have same : A.image σ = A := eq_of_subset_of_card_le (fun a ha => by
    obtain ⟨r,hr,rfl⟩ := mem_image.mp ha
    exact maps r hr) (by rw [card_image_of_injective _ σ.injective])
  have sumEq := sum_image (s := A) (g := σ) (f := w) (fun _ _ _ _ e => σ.injective e)
  rw [same] at sumEq
  exact sumEq.symm

theorem repOf_partner {M r : ℕ} (hr : r ∈ labels M) : repOf M (partner M r) = repOf M r := by
  simp [repOf,partner_partner hr,Nat.min_comm]

theorem shuffle_of_ordinary {M : ℕ} {S : Finset ℕ} (hs : S ⊆ representatives M)
    (o : ↥S → Bool) (π : Equiv.Perm ↥S) {r : ℕ} (hr : r ∉ pairLabels M) :
    shuffle M S hs o π r = r := by
  apply shuffle_fixed
  rintro ⟨p,rfl⟩
  exact hr (sideLabel_eligible (hs p.1.prop) p.2)

theorem shuffle_of_fixed_rep {M : ℕ} {S : Finset ℕ} (hs : S ⊆ representatives M)
    (o : ↥S → Bool) (π : Equiv.Perm ↥S) {r : ℕ} (hr : repOf M r ∉ S) :
    shuffle M S hs o π (8*r) = 8*r := by
  apply shuffle_fixed
  rintro ⟨⟨p,b⟩,he⟩
  change sideLabel M p.val b = 8*r at he
  cases b with
  | false =>
    have eqn : p.val = r := by unfold sideLabel at he; simp only [Bool.false_eq_true,if_false] at he; omega
    apply hr
    rw [← eqn,repOf_id (hs p.prop)]
    exact p.prop
  | true =>
    have eqn : partner M p.val = r := by unfold sideLabel at he; simp at he; exact he
    apply hr
    rw [← eqn,repOf_partner (representative_mem_labels (hs p.prop)),repOf_id (hs p.prop)]
    exact p.prop

/-- Which side of its own representative pair was used for the original interval. -/
def upperSide (M r : ℕ) := decide (r ≠ repOf M r)

theorem sideLabel_original {M r : ℕ} (hr : r ∈ labels M) :
    sideLabel M (repOf M r) (upperSide M r) = 8*r ∧
    sideLabel M (repOf M r) (!(upperSide M r)) = 8*partner M r := by
  by_cases h : r ≤ partner M r
  · simp [sideLabel,upperSide,repOf,min_eq_left h]
  · have ne : r ≠ partner M r := (partner_ne hr).symm
    simp [sideLabel,upperSide,repOf,min_eq_right (by omega : partner M r ≤ r),ne,partner_partner hr]

theorem shuffle_old_sides {M : ℕ} {S : Finset ℕ} (hs : S ⊆ representatives M)
    (o : ↥S → Bool) (π : Equiv.Perm ↥S) {r : ℕ} (hr : r ∈ labels M) (free : repOf M r ∈ S) :
    let p : ↥S := ⟨repOf M r,free⟩
    let rev := upperSide M r ^^ o p
    shuffle M S hs o π (8*r) = sideLabel M (π p).val rev ∧
      shuffle M S hs o π (8*partner M r) = sideLabel M (π p).val (!rev) := by
  dsimp only
  let p : ↥S := ⟨repOf M r,free⟩
  have h₁ := shuffle_pair hs o π p (upperSide M r)
  have h₂ := shuffle_pair hs o π p (!(upperSide M r))
  change shuffle M S hs o π (sideLabel M (repOf M r) _) = _ at h₁ h₂
  rw [(sideLabel_original hr).1] at h₁
  rw [(sideLabel_original hr).2] at h₂
  exact ⟨h₁,by simpa only [Bool.not_xor] using h₂⟩

end GraphBurningProbe.AssignedRows
