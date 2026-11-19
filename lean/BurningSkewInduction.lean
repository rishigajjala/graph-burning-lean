import BurningThreeLeafScaled
import BurningSuppressedBand
import BurningSmallCutSkew
import BurningStrictWeightedRadius
import BurningReducedLargeSkew

open SimpleGraph Finset
open GraphBurning.MetricRealization GraphBurning.OptimalSplit GraphBurningProbe
open scoped Classical

namespace GraphBurning.BandTests

universe u

/-- A positive skew test with nonnegative band coefficients. -/
def PositiveSkew (Y : Type u) [MetricSpace Y] (r length : ℝ) : Prop :=
  ∃ d, 0 < d ∧ d ≤ 1 ∧ Skew Y r length d

/-- Every finite positive-weight tree with at least three leaves has
positive skew at each cutoff of at most half its total length. -/
theorem weighted_positive_skew {Y : Type u} [MetricSpace Y] (P : WeightedChild Y)
    {r : ℝ} (rp : 0 < r) (three : 3 ≤ P.leaves) (scale : 2*r ≤ P.length) :
    PositiveSkew P.Model r P.length := by
  have ind (m : ℕ) : ∀ C : WeightedChild Y, C.leaves = m →
      ∀ r : ℝ, 0 < r → 3 ≤ m → 2*r ≤ C.length → PositiveSkew C.Model r C.length := by
    induction m using Nat.strong_induction_on with
    | h m smaller =>
      intro C count r rp three enough
      by_cases base : m = 3
      · exact TripodGain.weighted_three_leaf_skew_scaled C.tree (count.trans base) C.root
          C.weight C.positive rp enough
      have many : 4 ≤ m := by omega
      obtain ⟨S,reduced,leaves,llen,onto⟩ :=
        suppressed_child C.tree C.root C.weight C.positive
      have leaves_eq : leafCount S.G = m := leaves.trans count
      change S.length = C.length at llen
      have long : 2*r ≤ S.length := by rw [llen]; exact enough
      have positiveLength : 0 < S.length := by linarith only [rp,long]
      let nt := S.has_edge positiveLength
      let cut := rootPiece S.tree S.root S.weight S.positive nt
      letI : Nonempty S.Model := ⟨vertex _ S.root⟩
      have at_large (q : ℝ) (qp : 0 < q) (qs : 2*q ≤ cut.splitLength) :
          PositiveSkew S.Model q S.length := by
        apply skew_of_reduced_large S.tree S.root S.weight S.positive nt qp (by omega) reduced qs
        intro A a3 aS aL
        let A' := C.includeChild (S.includeChild A)
        have a'm : A'.leaves < m := by change A.leaves < m; omega
        exact smaller A'.leaves a'm A' rfl q qp a3 aL
      have local_test : PositiveSkew S.Model r S.length := by
        by_cases direct : 2*r ≤ cut.splitLength
        · exact at_large r rp direct
        apply skew_of_improved rp
        by_cases strict : 2*r < S.length
        · apply improved_of_small_cut_skew S.tree S.root S.weight S.positive nt
            (by linarith only [lt_of_not_ge direct]) strict
          intro q qp qs
          obtain ⟨d,dp,_,test⟩ := at_large q qp (by linarith only [qs])
          exact ⟨d,dp,test⟩
        · have nonpath : 3 ≤ S.leaves := by change 3 ≤ leafCount S.G; omega
          obtain ⟨c,s,sn,sc,cover⟩ := S.strict_half_radius nonpath
          have sr : s < r := by linarith only [sc,le_of_not_gt strict]
          exact improved_of_covering_radius S.tree S.root S.weight S.positive nt sn sr long c cover
      obtain ⟨d,dp,d1,test⟩ := local_test
      letI : Nonempty C.Model := ⟨vertex _ C.root⟩
      have gain := valid_of_surjective_isometry rp.le
        (mul_nonneg positiveLength.le (by linarith only [dp]))
        (mul_nonneg positiveLength.le (sub_nonneg.mpr d1)) S.toParent S.iso onto test
      have parentTest : Skew C.Model r S.length d := gain
      refine ⟨d,dp,d1,?_⟩
      rw [← llen]
      exact parentTest
  exact ind P.leaves P rfl r rp three scale

end GraphBurning.BandTests

#print axioms GraphBurning.BandTests.weighted_positive_skew
