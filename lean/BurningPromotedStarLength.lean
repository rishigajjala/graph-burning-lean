import BurningCleanedStarFamily
import BurningPackedStarModels

open SimpleGraph Finset
open scoped Classical
namespace GraphBurning.StarExtraction

variable {V I : Type*} {G : SimpleGraph V}

/-- Every recovered coarse star retains at least pM-M/4 edges when a
fixed partition-scale offset costs at most M/8 across all its arms. -/
theorem PackedStar.quarter_length {n M B : ℕ} (P : PackedStar G n) (pos : 0<n) (nM : n≤M)
    (width : P.extra+1≤B) (offset : 8*B*(M-n)≤M) :
    4*((P.extra+1)*M)≤4*P.graph.edgeSet.ncard+M := by
  classical
  have pp : 0<(n:ℝ) := Nat.cast_pos.mpr pos
  have error0 : 0≤P.error := (by positivity : 0≤1/(n:ℝ)).trans P.mesh
  have one : (1:ℝ)≤50*((P.extra:ℝ)+1+1)^2 := by
    nlinarith only [sq_nonneg (P.extra:ℝ),Nat.cast_nonneg P.extra (α:=ℝ)]
  have small : P.error≤1/8 := by
    have h := mul_le_mul_of_nonneg_right one error0
    have t := P.tiny.trans P.scales.tiny
    linarith
  have low := (abs_le.mp P.length).1
  have le : ((P.extra:ℝ)+1)-P.error≤P.graph.edgeFinset.card/n := by linarith
  have len := (le_div_iff₀ pp).mp le
  rw [←P.graph.coe_edgeFinset,Set.ncard_coe_finset]
  have en := mul_le_mul_of_nonneg_right small pp.le
  have slope := (Nat.mul_le_mul_right (M-n) width)
  have scaled : 8*((P.extra+1)*(M-n))≤M := by
    calc
      _ ≤ 8*(B*(M-n)) := Nat.mul_le_mul_left 8 slope
      _ = _ := (Nat.mul_assoc ..).symm
      _ ≤ _ := offset
  have change : 8*(((P.extra:ℝ)+1)*((M:ℝ)-n))≤M := by
    have h : (8:ℝ)*(((P.extra:ℝ)+1)*((M-n:ℕ):ℝ))≤M := by exact_mod_cast scaled
    rwa [Nat.cast_sub nM] at h
  have nr : (n:ℝ)≤M := by exact_mod_cast nM
  exact_mod_cast (show 4*(((P.extra:ℝ)+1)*M)≤4*(P.graph.edgeFinset.card:ℝ)+M by
    linarith only [len,en,change,nr])

theorem promoted_quarter_length {n M B : ℕ} (P : I → PackedStar G n) (F : PieceModels G I)
    (pos : 0<n) (nM : n≤M) (width : ∀ i,(P i).extra+1≤B) (offset : 8*B*(M-n)≤M)
    (extra : ∀ i,(F.piece i).extra=(P i).extra)
    (edges : ∀ i,(F.replacement i).graph.edgeSet.ncard=(P i).graph.edgeSet.ncard)
    (i : I) : 4*(((F.piece i).extra+1)*M)≤4*(F.attached i).edges+M := by
  change _≤4*(F.original i).graph.edgeSet.ncard+M
  rw [(F.original i).edges,edges,extra]
  exact (P i).quarter_length pos nM (width i) offset

#print axioms PackedStar.quarter_length
#print axioms promoted_quarter_length
end GraphBurning.StarExtraction
