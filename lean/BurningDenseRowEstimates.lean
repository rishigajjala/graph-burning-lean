import BurningProvisionalStarModels
import BurningCoarseArmWindow
import BurningCounterexampleRankPruning

open SimpleGraph Finset GraphBurningProbe
open scoped Classical

namespace GraphBurning.StarExtraction

theorem packed_twentyfour_threshold (B s : ℕ) {θ : ℝ} (positive : 0<θ) :
    ∃ ε : ℝ,0<ε ∧ ε≤1 ∧ ∃ N : ℕ,∀ n≥N,∀ q : ℕ,θ*(n:ℝ)≤q →
      ∀ d : ℝ,d≤((B:ℝ)^2+1)*ε → 24*(errorSlope B n*d+errorOffset B s)≤q := by
  obtain ⟨ε,ep,small,N,works⟩ := packed_twelve_threshold B s (show 0<θ/4 by positivity)
  obtain ⟨N₁,big⟩ := exists_nat_gt (2/θ)
  refine ⟨ε,ep,small,max N N₁,?_⟩
  intro n late q density d bound
  have grow : 2/θ≤n := big.le.trans (by exact_mod_cast (le_max_right N N₁).trans late)
  have two : (2:ℝ)≤θ*n := by simpa only [mul_comm] using (div_le_iff₀ positive).mp grow
  have q2 : 2≤q := by exact_mod_cast two.trans density
  have down : q≤4*(q/2) := by omega
  have up : 2*(q/2)≤q := by omega
  have lower : θ/4*(n:ℝ)≤(q/2:ℕ) := by
    have cast : (q:ℝ)≤4*(q/2:ℕ) := by exact_mod_cast down
    linarith
  have half := works n ((le_max_left _ _).trans late) (q/2) lower d bound
  have room : 2*((q/2:ℕ):ℝ)≤q := by exact_mod_cast up
  linarith

theorem RecoveredStars.mean_bound {V I : Type*} [Fintype I] {G : SimpleGraph V}
    {n M B D A : ℕ} {P : I→PackedStar G n} (S : RecoveredStars P M B)
    (nB : n≤D*B*Fintype.card I) (debt : (∑ i,(P i).deficit)≤A) :
    (∑ i,S.models.err i)≤IntervalCover.meanAllowance B D A (M-n)*Fintype.card I := by
  let q := Fintype.card I
  have nb : (n:ℝ)≤D*B*q := by exact_mod_cast nB
  have pos : 0≤errorSlope B n := by dsimp [errorSlope]; positivity
  have cost := mul_le_mul_of_nonneg_left debt pos
  have factor : 0≤100*((B:ℝ)+1)^2*(1000*(B:ℝ))*A := by positivity
  have sl := mul_le_mul_of_nonneg_left nb factor
  have sum := S.total
  rw [Nat.cast_sum] at sum
  dsimp [errorSlope,errorOffset] at cost sum
  change (∑ i,S.models.err i)≤IntervalCover.meanAllowance B D A (M-n)*q
  have h : ((∑ i,S.models.err i:ℕ):ℝ)≤(IntervalCover.meanAllowance B D A (M-n):ℝ)*q := by
    dsimp [IntervalCover.meanAllowance]
    push_cast
    change (∑ i,(S.models.err i:ℝ))≤_
    change _≤_+((q:ℕ):ℝ)*_ at sum
    nlinarith only [sum,cost,sl]
  exact_mod_cast h

end GraphBurning.StarExtraction

namespace GraphBurning.ExceptionalCover

/-- A bounded family of bounded-length exceptional trees has a single
bounded set of original ambient vertices whose half-radius balls cover it.
The embedding may identify vertices between different pieces. -/
theorem half_radius_centers {V I : Type*} [Fintype I] {G : SimpleGraph V}
    {X : I→Type*} [∀ i,Fintype (X i)] (T : ∀ i,SimpleGraph (X i))
    (tr : ∀ i,(T i).IsTree) (attach : ∀ i,T i →g G) {M H : ℕ}
    (two : 2≤M) (cap : ∀ i,(T i).edgeSet.ncard≤H*M) :
    ∃ Z : Finset V,Z.card≤Fintype.card I*max 1 (3*H) ∧
      ∀ i x,∃ z∈Z,G.dist z (attach i x)≤M/2 := by
  classical
  let R := M/2
  have rpos : 0<R := by dsimp [R]; omega
  have triple : M≤3*R := by dsimp [R]; omega
  choose C count cover using fun i => exact_cover (T i) R
  let Z := univ.biUnion (fun i => (C i).image (attach i))
  have onePiece (i : I) : ((C i).image (attach i)).card≤max 1 (3*H) := by
    apply card_image_le.trans
    rw [count i]
    apply number_bounded (tr i) rpos
    calc (T i).edgeSet.ncard≤H*M := cap i
         _≤H*(3*R) := Nat.mul_le_mul_left _ triple
         _=(3*H)*R := by ring
  refine ⟨Z,?_,?_⟩
  · calc Z.card≤∑ i,((C i).image (attach i)).card := card_biUnion_le
         _≤∑ _i : I,max 1 (3*H) := sum_le_sum fun i _ => onePiece i
         _=_ := by simp
  · intro i x
    obtain ⟨c,hc,h⟩ := cover i x
    refine ⟨attach i c,mem_biUnion.mpr ⟨i,mem_univ _,mem_image_of_mem _ hc⟩,?_⟩
    obtain ⟨p,_,dist⟩ := (tr i).connected.exists_path_of_dist c x
    have inGraph : G.dist (attach i c) (attach i x)≤(T i).dist c x := by
      simpa only [Walk.length_map,dist] using G.dist_le (p.map (attach i))
    exact inGraph.trans h

end GraphBurning.ExceptionalCover
