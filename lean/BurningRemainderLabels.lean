import BurningTwoBalls
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace GraphBurning

open SimpleGraph

private def goodOffsets (lo total : ℕ) : Finset (Fin 8) :=
  Finset.univ.filter fun j =>
    (lo + j.val + 1) % 8 ≠ 0 ∧ (lo + j.val) % 8 ≠ (total + 1) % 8

private theorem goodOffsets_card (lo total : ℕ) :
    6 ≤ (goodOffsets lo total).card := by
  let u : Finset (Fin 8) := Finset.univ
  let f := u.filter fun j => (lo + j.val + 1) % 8 = 0
  let g := u.filter fun j => (lo + j.val) % 8 = (total + 1) % 8
  have hf : f.card ≤ 1 := Finset.card_le_one.mpr (by
    intro i hi j hj
    have ih : (lo + i.val + 1) % 8 = 0 := (Finset.mem_filter.mp hi).2
    have jh : (lo + j.val + 1) % 8 = 0 := (Finset.mem_filter.mp hj).2
    apply Fin.ext
    omega)
  have hg : g.card ≤ 1 := Finset.card_le_one.mpr (by
    intro i hi j hj
    have ih : (lo + i.val) % 8 = (total + 1) % 8 := (Finset.mem_filter.mp hi).2
    have jh : (lo + j.val) % 8 = (total + 1) % 8 := (Finset.mem_filter.mp hj).2
    apply Fin.ext
    omega)
  have hu : (f ∪ g).card ≤ 2 := (Finset.card_union_le _ _).trans (by omega)
  have hEq : goodOffsets lo total = u \ (f ∪ g) := by
    ext j
    simp [goodOffsets, u, f, g]
  rw [hEq, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  simp
  omega

private def blockEmbedding (lo : ℕ) : ℕ × Fin 8 ↪ ℕ where
  toFun p := lo + 8 * p.1 + p.2.val
  inj' := by
    rintro ⟨q,i⟩ ⟨r,j⟩ h
    change lo + 8*q + i.val = lo + 8*r + j.val at h
    have hqr : q = r := by omega
    have hij : i = j := Fin.ext (by omega)
    subst r
    subst j
    rfl

private theorem good_candidates (lo hi total : ℕ) (hlo : lo ≤ hi) :
    ∃ candidates : Finset ℕ,
      6 * ((hi + 1 - lo) / 8) ≤ candidates.card ∧
      ∀ r ∈ candidates,
        lo ≤ r ∧ r ≤ hi ∧ (r+1) % 8 ≠ 0 ∧ (total-r+1) % 8 ≠ 0 := by
  let blocks := (hi + 1 - lo) / 8
  let pairs := (Finset.range blocks) ×ˢ (goodOffsets lo total)
  refine ⟨pairs.map (blockEmbedding lo), ?_, ?_⟩
  · rw [Finset.card_map, Finset.card_product, Finset.card_range, Nat.mul_comm 6]
    exact Nat.mul_le_mul_left _ (goodOffsets_card lo total)
  · intro r hr
    obtain ⟨⟨q,j⟩, hqj, rfl⟩ := Finset.mem_map.mp hr
    obtain ⟨hq', hj⟩ := Finset.mem_product.mp hqj
    have hq := Finset.mem_range.mp hq'
    have hj' : (lo + j.val + 1) % 8 ≠ 0 ∧ (lo + j.val) % 8 ≠ (total+1) % 8 :=
      (Finset.mem_filter.mp hj).2
    change lo ≤ lo+8*q+j.val ∧ lo+8*q+j.val ≤ hi ∧
      (lo+8*q+j.val+1) % 8 ≠ 0 ∧ (total-(lo+8*q+j.val)+1) % 8 ≠ 0
    dsimp [blocks] at hq
    omega

private theorem avoid_previously_used
    (candidates used : Finset ℕ) (total : ℕ)
    (small : ∀ r ∈ candidates, r ≤ total)
    (enough : 2 * used.card < candidates.card) :
    ∃ r ∈ candidates, r+1 ∉ used ∧ total-r+1 ∉ used := by
  let bad := (used.image fun r => r-1) ∪ (used.image fun r => total+1-r)
  have hcard : bad.card ≤ 2 * used.card := by
    have h₁ := Finset.card_image_le (s := used) (f := fun r => r-1)
    have h₂ := Finset.card_image_le (s := used) (f := fun r => total+1-r)
    exact (Finset.card_union_le _ _).trans (by omega)
  have hsub : ¬ candidates ⊆ bad := fun h => Nat.not_lt_of_ge
    ((Finset.card_le_card h).trans hcard) enough
  obtain ⟨r, hr, hrbad⟩ := Finset.not_subset.mp hsub
  refine ⟨r, hr, ?_, ?_⟩
  · intro hu
    have hm : r ∈ used.image (fun r => r-1) :=
      Finset.mem_image.mpr ⟨r+1, hu, by omega⟩
    exact hrbad (Finset.mem_union_left _ hm)
  · intro hu
    have hm : r ∈ used.image (fun r => total+1-r) :=
      Finset.mem_image.mpr ⟨total-r+1, hu, by have := small r hr; omega⟩
    exact hrbad (Finset.mem_union_right _ hm)

/-- Labels for one of the remaining pieces in the sparse case.
    The actual balls have radii one smaller than the labels, leaving
    one unit to cover adjacent leaves when they are put back. -/
theorem two_balls_avoiding_labels {V : Type*} [Fintype V] {T : SimpleGraph V}
    (tree : T.IsTree) {M : ℕ} (hM : 1024 ≤ M)
    (hlo : (M+7)/8 ≤ T.edgeSet.ncard)
    (hhi : T.edgeSet.ncard + 2 ≤ 3*((M+7)/8))
    (used : Finset ℕ) (fewUsed : 512 * used.card < M) :
    ∃ r s : ℕ, ∃ c d : V,
      s < r ∧ r+1 ≤ M/2 ∧ s+1 ≤ M/2 ∧
      (r+1)%8 ≠ 0 ∧ (s+1)%8 ≠ 0 ∧ r+1 ∉ used ∧ s+1 ∉ used ∧
      (2*(r+1)+1) + (2*(s+1)+1) ≤ T.edgeSet.ncard+6 ∧
      ∀ x, T.dist c x ≤ r ∨ T.dist d x ≤ s := by
  let E := T.edgeSet.ncard
  let lo := (E+2)/3
  let hi := 5*E/12
  let total := E/2
  have lower : lo ≤ hi := by dsimp [lo,hi,E] at *; omega
  have upper : hi ≤ total := by dsimp [hi,total]; omega
  obtain ⟨candidates, nc, good⟩ := good_candidates lo hi total lower
  have large : M ≤ 256 * (6 * ((hi+1-lo)/8)) := by
    have hME : M ≤ 8*E := by omega
    have hE : 128 ≤ E := by omega
    by_cases small : E ≤ 192
    · have hblocks : 1 ≤ (hi+1-lo)/8 := by dsimp [lo,hi]; omega
      omega
    by_cases mid : E < 216
    · have checked : ∀ e : Fin 23,
          16 ≤ 5*(193+(e : ℕ))/12+1-(195+(e : ℕ))/3 := by decide
      have hm := checked ⟨E-193, by omega⟩
      have hc1 : 193+(E-193) = E := by omega
      have hc2 : 195+(E-193) = E+2 := by omega
      change 16 ≤ 5*(193+(E-193))/12+1-(195+(E-193))/3 at hm
      rw [hc1,hc2] at hm
      have hblocks : 2 ≤ (hi+1-lo)/8 := by dsimp [lo,hi]; simpa using (show
          2 ≤ (5*E/12+1-(E+2)/3)/8 from by omega)
      omega
    · dsimp [lo,hi]
      omega
  have enough : 2 * used.card < candidates.card := by omega
  obtain ⟨r, hr, ru, su⟩ := avoid_previously_used candidates used total
    (fun x hx => (good x hx).2.1.trans upper) enough
  obtain ⟨lr, rh, rmod, smod⟩ := good r hr
  let s := total-r
  have less : s < r := by dsimp [s,total,lo,E] at *; omega
  have cap : E ≤ 2*r+2*s+1 := by dsimp [s,total,hi,E] at *; omega
  have three : E ≤ 3*r+1 := by dsimp [lo,E] at *; omega
  obtain ⟨c,d,cover⟩ := two_balls_cover_tree tree (Nat.le_of_lt less) cap three
  refine ⟨r,s,c,d,less,?_,?_,rmod,smod,ru,su,?_,cover⟩ <;>
    dsimp [s,total,hi,E] at * <;> omega

#print axioms two_balls_avoiding_labels

end GraphBurning
