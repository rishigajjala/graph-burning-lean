import BurningDenseShapeGroups
import BurningDenseRowEstimates

namespace GraphBurning.DenseSquare.DeficitPartition
open SimpleGraph Finset GraphBurningProbe GraphBurning.StarExtraction
open GraphBurning.ExceptionalCover GraphBurning.IntervalCover
open scoped Classical

/-- The finite cutoffs for grouping the dense partition and recovering
its star rows. They depend only on the fixed integer shift. -/
structure RowParameters (s : ℕ) where
  ε : ℝ
  positive : 0<ε
  small : ε≤1
  tiny : 6*ε≤1
  scales : ScalesAt ε
  cutoff : ℕ
  maxExceptions : ℕ
  reserve : max 2 s≤cutoff
  early : 9*(maxExceptions*max 1 (2*maxArms))≤cutoff
  sparse : ∀ n≥cutoff,(maxExceptions:ℝ)≤markRate*n/2
  count : ∀ {V : Type} [Fintype V] {G : SimpleGraph V} {M k : ℕ}
    {mark : Fin k → Tripod G (M/1000000000000000+1)} (D : DeficitPartition M s mark),
    cutoff≤M-s → (D.exceptions ε).card≤maxExceptions
  error : ∀ n≥cutoff,∀ q : ℕ,(markRate/2)*(n:ℝ)≤q → ∀ d : ℝ,d≤((maxArms:ℝ)^2+1)*ε →
    24*(errorSlope maxArms n*d+errorOffset maxArms s)≤q

theorem row_parameters (s : ℕ) : Nonempty (RowParameters s) := by
  have θ : 0<markRate/2 := by linarith only [markRate_pos]
  obtain ⟨a,ap,_,N,est⟩ := packed_twentyfour_threshold maxArms s θ
  obtain ⟨b,bp,_,sc⟩ := uniform_coarse_scales maxArms
  let ε := min a (min b (1/6))
  have ep : 0<ε := lt_min ap (lt_min bp (by norm_num))
  have ea : ε≤a := min_le_left _ _
  have eb : ε≤b := (min_le_right _ _).trans (min_le_left _ _)
  have es : ε≤1/6 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨η,en,K,count⟩ := uniform_exception_bound ep (by linarith)
  let E := ⌈(4*(s:ℝ)+2)/η⌉₊
  let bill := 9*(E*max 1 (2*maxArms))
  obtain ⟨F,big⟩ := exists_nat_gt (2*(E:ℝ)/markRate)
  let L := max 2 s + bill + F + K + N
  have pay : bill≤L := by dsimp [L]; omega
  have lateN : N≤L := by dsimp [L]; omega
  have lateK : K≤L := by dsimp [L]; omega
  refine ⟨⟨ε,ep,by linarith,by linarith,?_,L,E,by dsimp [L]; omega,pay,?_,?_,?_⟩⟩
  · intro j two width
    have all := sc (j+1) (by omega) width
    have cv {x y : ℝ} (eq : x=y) (h : ∃ S : GraphStarStability.Scales x,50*(x+1)^2*b≤S.error) :
        ∃ S : GraphStarStability.Scales y,50*(y+1)^2*b≤S.error := eq ▸ h
    obtain ⟨S,tiny⟩ := cv (Nat.cast_add_one j : ((j+1:ℕ):ℝ)=(j:ℝ)+1) all
    exact ⟨S,(mul_le_mul_of_nonneg_left eb (by positivity)).trans tiny⟩
  · intro n late
    have f : F≤n := by dsimp [L] at late; omega
    have bound : 2*(E:ℝ)/markRate≤n := big.le.trans (by exact_mod_cast f)
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    simpa only [mul_comm] using (div_le_iff₀ markRate_pos).mp bound
  · intro V inst G M k mark D fine
    exact count D (lateK.trans fine)
  · intro n late q many d deficit
    exact est n (lateN.trans late) q many d (deficit.trans
      (mul_le_mul_of_nonneg_left ea (by positivity)))

namespace RowParameters

def totalBound (s : ℕ) := 4*s+2
def meanBound (s : ℕ) := meanAllowance maxArms armDenominator (totalBound s) s
def lengthBound (s : ℕ) := lengthAllowance maxArms (totalBound s) s
def armLoss {s : ℕ} (C : RowParameters s) :=
  let e := C.maxExceptions*max 1 (2*maxArms)
  missingLimit (3*armDenominator) (lengthBound s) ((6*(meanBound s)+(e+1))+e)
def nonstarBound {s : ℕ} (C : RowParameters s) := C.armLoss+lengthBound s
def centerBound {s : ℕ} (C : RowParameters s) :=
  (C.nonstarBound+C.maxExceptions)*max 1 (3*maxArms)

end RowParameters
end GraphBurning.DenseSquare.DeficitPartition
