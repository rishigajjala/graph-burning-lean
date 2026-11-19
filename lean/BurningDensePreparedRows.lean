import BurningDensePartitionArmWindow

namespace GraphBurning.DenseSquare.DeficitPartition

open SimpleGraph Finset GraphBurningProbe GraphBurning.IntervalCover GraphBurning.StarExtraction
open GraphBurning.ExceptionalCover
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {M s k : ℕ}
variable {mark : Fin k→Tripod G (M/1000000000000000+1)}
variable (D : DeficitPartition M s mark) (C : RowParameters s)

/-- The integer rows and their original metric data for an actual dense
counterexample. The half-radius centers cover all its nonstar pieces. -/
structure PreparedRow where
  recovered : RecoveredStars (D.packed C.scales) M maxArms
  centers : Finset V
  armWindow : D.ArmWindow C
  row : ProvisionalRow recovered.models M centers (RowParameters.lengthBound s+s)
    C.centerBound maxArms (RowParameters.meanBound s)
  originalArms : recovered.models.arms=D.armCount C
  quarter : ∀ i,24*recovered.models.err i≤D.starCount C
  nonstar_cover : ∀ i : D.Idx,i∉D.stars C.ε → ∀ x,∃ z∈centers,G.dist z ((D.piece i).embed x)≤M/2

theorem prepared_row [Nontrivial V] (tree : G.IsTree) (late : C.cutoff≤M-s)
    (square : G.edgeFinset.card≤M*M) (bad : ¬BurnsWithin G M) : Nonempty (D.PreparedRow C) := by
  classical
  let P := D.packed C.scales
  let I := ↥(D.stars C.ε)
  let n := M-s
  let q := D.starCount C
  have w := D.arm_window C tree late square bad
  obtain ⟨S⟩ := recover_stars tree D.scale_pos (Nat.sub_le ..) P w.width
  have arms : S.models.arms=D.armCount C := sum_congr rfl fun i _ => congrArg (·+1) (S.extra i)
  have count : Fintype.card I=q := Fintype.card_coe _
  have bound : D.armCount C≤maxArms*q := by
    calc D.armCount C≤∑ _i : I,maxArms := sum_le_sum fun i _ => w.width i
         _=maxArms*q := by simp only [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,count,Nat.mul_comm]
  have nb : n≤armDenominator*maxArms*Fintype.card I := by
    calc n≤M := Nat.sub_le .. 
         _≤armDenominator*D.armCount C := w.density
         _≤armDenominator*(maxArms*q) := Nat.mul_le_mul_left _ bound
         _=_ := by rw [count]; exact (Nat.mul_assoc ..).symm
  have add := D.restore
  have gap : M-n=s := by dsimp [n]; omega
  have avg := S.mean_bound (D:=armDenominator) nb w.total
  have major : (∑ i,S.models.err i)≤RowParameters.meanBound s*q := by
    change _≤IntervalCover.meanAllowance maxArms armDenominator (RowParameters.totalBound s) s*q
    change _≤meanAllowance maxArms armDenominator (RowParameters.totalBound s) (M-n)*Fintype.card I at avg
    rwa [gap,count] at avg
  have indiv (i : I) : 24*S.models.err i≤q := by
    have h := S.individual i
    rw [gap] at h
    have p := mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤24)
    exact_mod_cast p.trans (w.twelve i)
  have two : 2≤M := (le_max_left 2 s).trans (C.reserve.trans (late.trans (Nat.sub_le ..)))
  obtain ⟨Y,ys,yCover⟩ := half_radius_centers (fun i : ↥(D.intervals C.ε) => (D.piece i).G)
    (fun i => (D.piece i).tree) (fun i => (D.piece i).embed) two (fun i => (D.piece_edges i).2)
  obtain ⟨X,xs,xCover⟩ := half_radius_centers (fun i : ↥(D.exceptions C.ε) => (D.piece i).G)
    (fun i => (D.piece i).tree) (fun i => (D.piece i).embed) two (fun i => (D.piece_edges i).2)
  have Zcap : (Y∪X).card≤C.centerBound := by
    simp only [Fintype.card_coe] at ys xs
    calc (Y∪X).card≤Y.card+X.card := card_union_le ..
         _≤(D.intervals C.ε).card*max 1 (3*maxArms)+(D.exceptions C.ε).card*max 1 (3*maxArms) :=
           Nat.add_le_add ys xs
         _=((D.intervals C.ε).card+(D.exceptions C.ε).card)*max 1 (3*maxArms) := (Nat.add_mul ..).symm
         _≤C.centerBound := Nat.mul_le_mul_right _ (Nat.add_le_add w.intervals (C.count D late))
  have nc (i : D.Idx) (no : i∉D.stars C.ε) (x) : ∃ z∈Y∪X,G.dist z ((D.piece i).embed x)≤M/2 := by
    rcases D.grouped C.ε i with yes|ints|exc
    · exact (no yes).elim
    · obtain ⟨z,hz,h⟩ := yCover ⟨i,ints⟩ x
      exact ⟨z,mem_union_left _ hz,h⟩
    · obtain ⟨z,hz,h⟩ := xCover ⟨i,exc⟩ x
      exact ⟨z,mem_union_right _ hz,h⟩
  refine ⟨⟨S,Y∪X,w,?_,arms,indiv,nc⟩⟩
  refine ⟨Zcap,arms ▸ w.upper,fun i => ?_,?_,S.regular,?_,?_,bad⟩
  · rw [S.extra i]
    exact (Nat.le_succ _).trans (w.width i)
  · intro x
    rcases D.groups_cover tree C.scales x with (⟨i,mem⟩|⟨j,y,rfl⟩)|⟨j,y,rfl⟩
    · exact Or.inl ⟨i,(S.support i).symm ▸ mem⟩
    · obtain ⟨z,hz,h⟩ := xCover j y
      exact Or.inr ⟨z,mem_union_right _ hz,h⟩
    · obtain ⟨z,hz,h⟩ := yCover j y
      exact Or.inr ⟨z,mem_union_left _ hz,h⟩
  · change _≤RowParameters.meanBound s*Fintype.card I
    rw [count]; exact major
  · intro i
    have h := indiv i
    change 12*S.models.err i≤Fintype.card I
    rw [count]
    omega

end GraphBurning.DenseSquare.DeficitPartition

#print axioms GraphBurning.DenseSquare.DeficitPartition.prepared_row
