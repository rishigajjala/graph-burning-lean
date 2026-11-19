import BurningDenseRowParameters

namespace GraphBurning.DenseSquare.DeficitPartition

open SimpleGraph Finset GraphBurningProbe GraphBurning.IntervalCover GraphBurning.StarExtraction
open GraphBurning.ExceptionalCover GraphBurning.TripodPartition
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {M s k : ℕ}
variable {mark : Fin k→Tripod G (M/1000000000000000+1)}
variable (D : DeficitPartition M s mark) (C : RowParameters s)

noncomputable abbrev starCount := (D.stars C.ε).card
noncomputable abbrev armCount := ∑ i : ↥(D.stars C.ε),((D.packed C.scales i).extra+1)

theorem piece_edges (i : D.Idx) :
    blockSize*(M-s)≤(D.piece i).G.edgeSet.ncard ∧ (D.piece i).G.edgeSet.ncard≤maxArms*M := by
  have ⟨l,r⟩ := D.partition.bounds (D.piece i) (List.get_mem _ _)
  have eq : (D.piece i).G.edgeSet.ncard=(D.piece i).size := by
    rw [←(D.piece i).G.coe_edgeFinset,Set.ncard_coe_finset]; rfl
  rw [eq]
  exact ⟨l,(show (D.piece i).size≤maxArms*(M-s) by simpa only [maxArms,mul_assoc] using r).trans
    (Nat.mul_le_mul_left _ (Nat.sub_le ..))⟩

structure RowEstimates : Prop where
  many : (markRate/2)*((M-s:ℕ):ℝ)≤D.starCount C
  density : M≤armDenominator*D.armCount C
  width : ∀ i : ↥(D.stars C.ε),(D.packed C.scales i).extra+1≤maxArms
  twelve : ∀ i : ↥(D.stars C.ε),24*(errorSlope maxArms (M-s)*(D.packed C.scales i).deficit+
    errorOffset maxArms s)≤D.starCount C
  total : (∑ i : ↥(D.stars C.ε),(D.packed C.scales i).deficit)≤(RowParameters.totalBound s:ℝ)

theorem row_estimates (late : C.cutoff≤M-s) : D.RowEstimates C := by
  classical
  let n := M-s
  let q := D.starCount C
  let P := D.packed C.scales
  have sm : s≤n := (le_max_right _ _).trans (C.reserve.trans late)
  have ex := C.count D late
  have exR : ((D.exceptions C.ε).card:ℝ)≤markRate*(n:ℝ)/2 :=
    (show ((D.exceptions C.ε).card:ℝ)≤C.maxExceptions by exact_mod_cast ex).trans (C.sparse n late)
  have marked := D.marked_in_stars_or_exceptions C.ε
  have marked' : (TripodPartition.markedCount D.pieces:ℝ)≤q+((D.exceptions C.ε).card:ℝ) := by exact_mod_cast marked
  have den := D.many_marked.trans marked'
  have many : (markRate/2)*(n:ℝ)≤q := by
    change markRate*(n:ℝ)≤(q:ℝ)+(D.exceptions C.ε).card at den
    rw [show markRate/2*(n:ℝ)=markRate*n/2 by ring]
    have half {a b c : ℝ} (one : a≤b+c) (two : c≤a/2) : a/2≤b := by linarith
    exact half den exR
  have ar : (blockSize-1)*q≤D.armCount C := by
    have l := sum_le_sum (s:=univ) (fun (i : ↥(D.stars C.ε)) _ => (D.packed_bounds C.scales C.small i).1)
    simpa only [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,Fintype.card_coe,Nat.mul_comm] using l
  have density := arm_density sm den exR ar
  refine ⟨many,density,fun i => (D.packed_bounds C.scales C.small i).2,?_,?_⟩
  · intro i
    have long : 2*n≤(P i).graph.edgeFinset.card :=
      (Nat.mul_le_mul_right n (show 2≤blockSize by decide)).trans (D.partition.bounds (D.piece i) (List.get_mem _ _)).1
    have bound := (P i).deficit_le D.scale_pos long C.small
    have upper : ((P i).extra:ℝ)+1≤maxArms := by exact_mod_cast (D.packed_bounds C.scales C.small i).2
    have sq : (((P i).extra:ℝ)+1)^2≤(maxArms:ℝ)^2 := by gcongr
    have pay : (((P i).extra:ℝ)+1)^2+1≤(maxArms:ℝ)^2+1 := by linarith only [sq]
    exact C.error n late q many _ (bound.trans (mul_le_mul_of_nonneg_right pay C.positive.le))
  · simpa only [RowParameters.totalBound,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using D.packed_deficit_sum C.scales

structure ArmWindow : Prop extends D.RowEstimates C where
  lower : M≤D.armCount C+C.armLoss
  upper : D.armCount C≤M+(RowParameters.lengthBound s+s)
  nonstar_length :
    (∑ j : ↥(D.intervals C.ε),(D.piece j).G.edgeSet.ncard)+
    (∑ i : ↥(D.exceptions C.ε),(D.piece i).G.edgeSet.ncard)≤C.nonstarBound*M
  intervals : (D.intervals C.ε).card≤C.nonstarBound

theorem arm_window [Nontrivial V] (tree : G.IsTree) (late : C.cutoff≤M-s)
    (square : G.edgeFinset.card≤M*M) (bad : ¬BurnsWithin G M) : D.ArmWindow C := by
  classical
  let n := M-s
  let P := D.packed C.scales
  let q := D.starCount C
  let w := D.row_estimates C late
  have nq : 0<q := by
    have pos : 0<(markRate/2)*((M-s:ℕ):ℝ) := mul_pos (by linarith only [markRate_pos]) (Nat.cast_pos.mpr D.scale_pos)
    exact_mod_cast pos.trans_le w.many
  letI : Nonempty ↥(D.stars C.ε) := Fintype.card_pos_iff.mp (by simpa only [Fintype.card_coe] using nq)
  have room : s≤n := (le_max_right _ _).trans (C.reserve.trans late)
  have np := D.scale_pos
  have restore := D.restore
  have gap : M-n=s := by dsimp [n]; omega
  have large : M≤2*n := by dsimp [n] at *; omega
  have six (i : ↥(D.stars C.ε)) : 6*(errorSlope maxArms n*(P i).deficit+errorOffset maxArms (M-n))≤q := by
    rw [gap]
    have h := w.twelve i
    change 24*(errorSlope maxArms n*(P i).deficit+errorOffset maxArms s)≤(q:ℝ) at h
    linarith only [h,Nat.cast_nonneg q (α:=ℝ)]
  let E := ↥(D.exceptions C.ε)
  let e := Fintype.card E*max 1 (2*maxArms)
  let e₀ := C.maxExceptions*max 1 (2*maxArms)
  have ee : e≤e₀ := Nat.mul_le_mul_right _ (by simpa only [E,Fintype.card_coe] using C.count D late)
  have small : 9*e≤M := (Nat.mul_le_mul_left _ ee).trans (C.early.trans (late.trans (Nat.sub_le ..)))
  have a := arm_window_of_interval_models tree np (Nat.sub_le ..) large P w.width
    (show Fintype.card ↥(D.stars C.ε)=q from Fintype.card_coe _) rfl w.density w.total six
    (fun i : E => (D.piece i).G) (fun i => (D.piece i).tree) (fun i => (D.piece i).embed)
    (fun i => (D.piece_edges i).2) small
    (fun i : ↥(D.intervals C.ε) => (D.piece i).G) (fun i => (D.piece i).tree) (fun i => (D.piece i).embed)
    (fun i => interval_long room (D.piece_edges i).1) (D.intervalModel) (D.groups_cover tree C.scales)
    ((D.edge_total C.scales).le.trans square) bad
  let lim := missingLimit (3*armDenominator) (RowParameters.lengthBound s) ((6*RowParameters.meanBound s+(e+1))+e)
  change M≤D.armCount C+_ ∧ D.armCount C≤M+_ ∧ _≤_*M ∧ _≤_ at a
  rw [show M-(M-s)=s from gap] at a
  have lift : lim≤C.armLoss := by dsimp only [lim,RowParameters.armLoss,missingLimit]; gcongr
  obtain ⟨lo,hi,len,count⟩ := a
  have plus : lim+RowParameters.lengthBound s≤C.armLoss+RowParameters.lengthBound s := Nat.add_le_add lift le_rfl
  refine ⟨w,lo.trans (Nat.add_le_add_left lift _),hi,len.trans (Nat.mul_le_mul_right M plus),?_⟩
  have cc : Fintype.card ↥(D.intervals C.ε)≤C.nonstarBound := count.trans plus
  rw [Fintype.card_coe] at cc
  exact cc

end GraphBurning.DenseSquare.DeficitPartition
