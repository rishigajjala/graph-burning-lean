import BurningMetricPackingCover

open Finset Set GraphBurning.StarOverlap

namespace GraphBurning.MetricPackingCover

universe u v
variable {Y : Type u} [MetricSpace Y] [CompactSpace Y]

/-- Either there are k+1 points of the compact tree separated by at least
2r, or a single strictly smaller radius suffices for k balls to cover
each finite set of points. -/
theorem compact_cover_or_packing (tree : TreeGeometry Y) (base : Y) {k : ℕ}
    (k0 : 0 < k) {r : ℝ} (rp : 0 < r) :
    (∃ R, 0 ≤ R ∧ R < r ∧ ∀ (X : Type v) [Fintype X] (site : X → Y),
      ∃ C : Finset Y, C.card ≤ k ∧ ∀ x, ∃ c ∈ C, dist c (site x) ≤ R) ∨
    ∃ p : Fin (k+1) → Y, ∀ i j, i ≠ j → 2*r ≤ dist (p i) (p j) := by
  classical
  let J := Fin (k+1)
  let pair := (Finset.univ : Finset (J × J)).filter (fun a => a.1 ≠ a.2)
  have pairIn (i j : J) (ne : i ≠ j) : (i,j) ∈ pair := mem_filter.mpr ⟨mem_univ _,ne⟩
  have pairNonempty : pair.Nonempty := by
    let first : J := ⟨0,by omega⟩
    let second : J := ⟨1,by omega⟩
    exact ⟨(first,second),pairIn first second (fun h => by have := congrArg Fin.val h; contradiction)⟩
  let sep (p : J → Y) (a : J × J) := dist (p a.1) (p a.2)
  let score (p : J → Y) := pair.inf' pairNonempty (sep p)
  have cont : Continuous score := Continuous.finset_inf'_apply
    (f := fun a p => sep p a) pairNonempty
    (fun a _ => (continuous_apply a.1).dist (continuous_apply a.2))
  obtain ⟨p,_,best⟩ := isCompact_univ.exists_isMaxOn
    (show (univ : Set (J → Y)).Nonempty from ⟨fun _ => base,mem_univ _⟩) cont.continuousOn
  by_cases high : 2*r ≤ score p
  · refine Or.inr ⟨p,fun i j ne => high.trans ?_⟩
    exact Finset.inf'_le (sep p) (pairIn i j ne)
  have score_nonneg : 0 ≤ score p := Finset.le_inf' pairNonempty (sep p) (fun _ _ => dist_nonneg)
  let R := (score p/2+r)/2
  have R0 : 0 ≤ R := by dsimp [R]; linarith only [score_nonneg,rp]
  have Rr : R < r := by dsimp [R]; linarith only [lt_of_not_ge high]
  have strict : score p < 2*R := by dsimp [R]; linarith only [lt_of_not_ge high]
  refine Or.inl ⟨R,R0,Rr,?_⟩
  intro X _ site
  rcases cover_or_packing tree base site Finset.univ k R0 with ⟨C,cc,hit⟩|⟨P,_,pc,apart⟩
  · exact ⟨C,cc,fun x => hit x (Finset.mem_univ _)⟩
  · let equiv := (Finset.equivFinOfCardEq pc).symm
    let q (i : J) := site (equiv i).val
    have greater : 2*R < score q := by
      apply (Finset.lt_inf'_iff pairNonempty).2
      rintro ⟨i,j⟩ hp
      have ij : i ≠ j := (mem_filter.mp hp).2
      exact apart _ (equiv i).prop _ (equiv j).prop
        (fun he => ij (equiv.injective (Subtype.ext he)))
    have bound := best (mem_univ q)
    exact False.elim (not_lt_of_ge bound (strict.trans greater))

end GraphBurning.MetricPackingCover

#print axioms GraphBurning.MetricPackingCover.compact_cover_or_packing
