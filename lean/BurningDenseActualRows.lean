import BurningDenseCleanableRows
import BurningFinalCleanedSequence
import BurningDenseSequence

namespace GraphBurning.DenseSquare

open SimpleGraph Finset Filter GraphBurningProbe GraphBurning.StarExtraction
open DeficitPartition
open scoped Classical Topology

/-- The actual dense partitions of a putative unbounded counterexample
family contradict the integer schedule, with all constants fixed before
passing to the family. -/
theorem not_sequence_of_partitions {V : ℕ→Type} [∀ i,Fintype (V i)]
    (M : ℕ→ℕ) (G : ∀ i,SimpleGraph (V i)) (trees : ∀ i,(G i).IsTree)
    (order : ∀ i,Fintype.card (V i)=M i*M i) (growth : Tendsto M atTop atTop)
    {s : ℕ} {k : ℕ→ℕ} {mark : ∀ i,Fin (k i)→Tripod (G i) (M i/1000000000000000+1)}
    (D : ∀ i,DeficitPartition (M i) s (mark i)) (bad : ∀ i,¬BurnsWithin (G i) (M i)) : False := by
  classical
  obtain ⟨C⟩ := row_parameters s
  obtain ⟨N,fine⟩ := eventually_atTop.mp (tendsto_atTop.mp growth (s+C.cutoff))
  let t (j : ℕ) := j+N
  have inc : StrictMono t := fun _ _ h => Nat.add_lt_add_right h _
  let m (j : ℕ) := M (t j)
  have late (j : ℕ) : C.cutoff≤m j-s := by
    have h := fine (t j) (show N≤t j by dsimp [t]; omega)
    change C.cutoff≤M (t j)-s; omega
  have two (j : ℕ) : 2≤m j := (le_max_left 2 s).trans (C.reserve.trans ((late j).trans (Nat.sub_le ..)))
  letI nontriv (j : ℕ) : Nontrivial (V (t j)) := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [order]
    change 1<m j*m j
    have h := Nat.mul_le_mul (two j) (two j)
    omega)
  have square (j : ℕ) : (G (t j)).edgeFinset.card<m j*m j := by
    have edges := (trees (t j)).card_edgeFinset
    rw [order] at edges
    change _<M (t j)*M (t j)
    omega
  let R (j : ℕ) := Classical.choice ((D (t j)).prepared_row C
    (trees (t j)) (late j) (square j).le (bad _))
  let Y (j : ℕ) := ↥((D (t j)).stars C.ε)
  let O (j : ℕ) := (D (t j)).Nonstar C.ε
  let F (j : ℕ) := (R j).recovered.models
  let old (j : ℕ) := (D (t j)).old (ε:=C.ε)
  let Z (j : ℕ) := (R j).centers
  have mg : Tendsto m atTop atTop := growth.comp inc.tendsto_atTop
  have rows (j : ℕ) := (R j).cleanable (trees _) (late j) (square j)
  have large : Tendsto (fun j => Fintype.card (Y j)) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [tendsto_atTop.mp mg ((armDenominator*maxArms)*b+1)] with j high
    have upper := (rows j).density
    change m j≤(armDenominator*maxArms)*Fintype.card (Y j) at upper
    by_contra! lt
    have bound := Nat.mul_le_mul_left (armDenominator*maxArms) lt.le
    omega
  have oldLaw (K : ℕ) : ∀ᶠ j in atTop,
      (∑ i : O j,(old j i).number (m j-K))≤C.centerBound ∧
      ∀ i : O j,((old j i).number (m j-K):ℝ)*m j+(C.ε/4)*m j≤((old j i).edges:ℝ) := by
    obtain ⟨cut,pay⟩ := PreparedRow.shifted_old (C:=C) (shift:=K)
    filter_upwards [tendsto_atTop.mp mg cut] with j big
    obtain ⟨cost,gap⟩ := pay (R j) big (late j)
    refine ⟨cost,fun i => ?_⟩
    have h := gap i
    change ((old j i).number (m j-K):ℝ)*m j+C.ε*m j/4≤_ at h
    rwa [show C.ε/4*(m j:ℝ)=C.ε*m j/4 by ring]
  have starLen : ∀ᶠ j in atTop,∀ i : Y j,
      4*(((F j).piece i).extra+1)*m j≤4*((F j).original i).graph.edgeSet.ncard+m j := by
    filter_upwards [tendsto_atTop.mp mg (8*maxArms*s)] with j big
    intro i
    have h := (R j).promoted_length big i
    change 4*((((F j).piece i).extra+1)*m j)≤4*((F j).original i).graph.edgeSet.ncard+m j at h
    rw [Nat.mul_assoc]; exact h
  exact no_cleanable_sequence (X:=fun j => V (t j)) (Y:=Y) (T:=O) (H:=fun j => G (t j))
    (fun j => (trees _).connected) F old m Z (by norm_num [maxArms,blockSize,armDenominator] : 0<armDenominator*maxArms)
    (show 0<C.ε/4 by linarith only [C.positive]) (show C.ε/4≤3/4 by linarith only [C.small]) mg large
    (Eventually.of_forall rows) (fun K => (oldLaw K).mono (fun _ h => h.1))
    (fun K => (oldLaw K).mono (fun _ h => h.2)) starLen

/-- An unbounded family of square-order dense counterexamples would
give the impossible sequence of original star and interval partitions. -/
theorem no_unbounded_counterexamples (unbounded : ∀ N : ℕ,∃ X : Counterexample,N≤X.M) : False := by
  obtain ⟨s,X,growth,⟨parts⟩⟩ := partitions_of_unbounded unbounded
  exact not_sequence_of_partitions (fun i => (X i).M) (fun i => (X i).G) (fun i => (X i).tree)
    (fun _ => Fintype.card_fin _) growth parts (fun i => (X i).bad)

theorem counterexamples_bounded : ∃ N : ℕ,∀ X : Counterexample,X.M<N := by
  by_contra! unbounded
  exact no_unbounded_counterexamples unbounded

end GraphBurning.DenseSquare

#print axioms GraphBurning.DenseSquare.not_sequence_of_partitions
#print axioms GraphBurning.DenseSquare.no_unbounded_counterexamples
#print axioms GraphBurning.DenseSquare.counterexamples_bounded
