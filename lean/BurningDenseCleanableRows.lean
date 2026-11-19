import BurningDensePreparedRows
import BurningDenseOldFamily
import BurningCleanedSequence
import BurningPromotedStarLength

namespace GraphBurning.DenseSquare.DeficitPartition

open SimpleGraph Finset GraphBurningProbe GraphBurning.StarExtraction
open scoped Classical

def RowParameters.windowBound {s : ℕ} (C : RowParameters s) :=
  max C.armLoss (RowParameters.lengthBound s+s)

variable {V : Type} [Fintype V] {G : SimpleGraph V} {M s k : ℕ}
variable {mark : Fin k→Tripod G (M/1000000000000000+1)}
variable {D : DeficitPartition M s mark} {C : RowParameters s}

theorem PreparedRow.four_card (_S : D.PreparedRow C)
    (late : C.cutoff≤M-s) (square : G.edgeFinset.card≤M*M) : 4*D.starCount C≤M := by
  let n := M-s
  let q := D.starCount C
  have sn : s≤n := (le_max_right _ _).trans (C.reserve.trans late)
  have rest := D.restore
  have room : 4*M≤8*n := by dsimp [n] at *; omega
  have each (i : ↥(D.stars C.ε)) : 8*n≤(D.packed C.scales i).graph.edgeSet.ncard :=
    (Nat.mul_le_mul_right _ (show 8≤blockSize by decide)).trans (D.piece_edges i).1
  have total : q*(8*n)≤∑ i : ↥(D.stars C.ε),(D.packed C.scales i).graph.edgeSet.ncard := by
    simpa only [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,Fintype.card_coe] using
      sum_le_sum (s:=univ) (fun i _ => each i)
  have upper : (∑ i : ↥(D.stars C.ε),(D.packed C.scales i).graph.edgeSet.ncard)≤M*M :=
    (Nat.le_add_right _ _).trans ((D.edge_total C.scales).le.trans square)
  have c : (4*q)*M≤M*M := calc
    _=q*(4*M) := by ring
    _≤q*(8*n) := Nat.mul_le_mul_left _ room
    _≤_ := total.trans upper
  exact Nat.le_of_mul_le_mul_right c (lt_of_lt_of_le D.scale_pos (Nat.sub_le ..))

theorem PreparedRow.cleanable [Nontrivial V] (S : D.PreparedRow C) (tree : G.IsTree)
    (late : C.cutoff≤M-s) (square : G.edgeFinset.card<M*M) :
    CleanableRow S.recovered.models (D.old (ε:=C.ε)) M S.centers C.windowBound C.centerBound
      maxArms (RowParameters.meanBound s) (armDenominator*maxArms) := by
  classical
  let F := S.recovered.models
  let q := D.starCount C
  have count : Fintype.card ↥(D.stars C.ε)=q := Fintype.card_coe _
  have upper : D.armCount C≤maxArms*q := by
    have h := sum_le_sum (s:=univ) (fun (i : ↥(D.stars C.ε)) _ => S.armWindow.width i)
    simpa only [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,Fintype.card_coe,Nat.mul_comm] using h
  refine ⟨?_,?_,?_,?_,?_,?_,S.recovered.original_range,S.recovered.original_dist,
    D.recovered_cover tree S.recovered,(D.recovered_edges S.recovered).trans_lt square⟩
  · obtain ⟨z,ar,width,cover,reg,debt,ind,bad⟩ := S.row
    exact ⟨z,ar.trans (Nat.add_le_add_left (le_max_right _ _) _),width,cover,reg,debt,ind,bad⟩
  · rw [S.originalArms]
    exact S.armWindow.lower.trans (Nat.add_le_add_left (le_max_left _ _) _)
  · intro i
    rw [S.recovered.extra]
    exact S.armWindow.width i
  · rw [count,Nat.mul_assoc]
    exact S.armWindow.density.trans (Nat.mul_le_mul_left _ upper)
  · rw [count]
    exact S.four_card late square.le
  · intro i
    rw [count]; exact S.quarter i

theorem PreparedRow.shifted_old {shift : ℕ} :
    ∃ N : ℕ,∀ {V : Type} [Fintype V] {G : SimpleGraph V} {M k : ℕ}
      {mark : Fin k→Tripod G (M/1000000000000000+1)} {D : DeficitPartition M s mark}
      (_S : D.PreparedRow C),N≤M → C.cutoff≤M-s →
      (∑ i : D.Nonstar C.ε,(D.old i).number (M-shift))≤C.centerBound ∧
      ∀ i : D.Nonstar C.ε,((D.old i).number (M-shift):ℝ)*M+C.ε*M/4≤((D.old i).edges:ℝ) := by
  obtain ⟨N,law⟩ := eventual_old_laws s shift C.positive (by linarith only [C.tiny])
  refine ⟨N,?_⟩
  intro V inst G M k mark D S fine late
  obtain ⟨cost,gap⟩ := law M fine D
  refine ⟨cost.trans ?_,gap⟩
  rw [show Fintype.card (D.Nonstar C.ε)=(D.intervals C.ε).card+(D.exceptions C.ε).card by
    simp only [Nonstar,Fintype.card_sum,Fintype.card_coe]]
  apply Nat.mul_le_mul _ (le_trans (Nat.mul_le_mul_right _ (by decide : 2≤3)) (le_max_right _ _))
  exact Nat.add_le_add S.armWindow.intervals (C.count D late)

theorem PreparedRow.promoted_length (S : D.PreparedRow C) (scale : 8*maxArms*s≤M)
    (i : ↥(D.stars C.ε)) :
    4*(((S.recovered.models.piece i).extra+1)*M)≤4*(S.recovered.models.attached i).edges+M := by
  have restore := D.restore
  exact promoted_quarter_length (D.packed C.scales) S.recovered.models D.scale_pos (Nat.sub_le ..)
    S.armWindow.width (by rwa [show M-(M-s)=s by omega]) S.recovered.extra S.recovered.replacement_edges i

end GraphBurning.DenseSquare.DeficitPartition

#print axioms GraphBurning.DenseSquare.DeficitPartition.PreparedRow.cleanable
#print axioms GraphBurning.DenseSquare.DeficitPartition.PreparedRow.shifted_old
#print axioms GraphBurning.DenseSquare.DeficitPartition.PreparedRow.promoted_length
