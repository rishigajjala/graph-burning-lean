import BurningCleanedSequence
import BurningFinalScheduleBounds

open SimpleGraph Finset Filter GraphBurningProbe
open GraphBurning.ExceptionalCover
open scoped Classical Topology

namespace GraphBurning.StarExtraction

private theorem promoted_gap {V : Type*} [Fintype V] {T : SimpleGraph V}
    {M R p : ℕ} (cover : number T R+1 ≤ p)
    (length : 4*(p*M) ≤ 4*T.edgeSet.ncard+M) :
    (number T R:ℝ)*M+3*(M:ℝ)/4 ≤ (T.edgeSet.ncard:ℝ) := by
  have a : ((number T R:ℝ)+1)*M ≤ (p:ℝ)*M := by exact_mod_cast Nat.mul_le_mul_right M cover
  have b : 4*((p:ℝ)*M) ≤ 4*(T.edgeSet.ncard:ℝ)+M := by exact_mod_cast length
  linarith only [a,b]

/-- After fixing the separation rank, choose the final schedule's shift.
The regular models and the positive exceptional surplus then contradict
the existence of the counterexample sequence. -/
theorem no_cleanable_sequence {X Y T : ℕ → Type*} [∀ n,Fintype (Y n)] [∀ n,Fintype (T n)]
    {H : ∀ n,SimpleGraph (X n)} (conn : ∀ n,(H n).Connected)
    (F : ∀ n,PieceModels (H n) (Y n)) (old : ∀ n,T n → AttachedTree (H n))
    (M : ℕ → ℕ) (Z : ∀ n,Finset (X n)) {W E B C D : ℕ} (Dp : 0 < D) {γ : ℝ}
    (gp : 0 < γ) (gsmall : γ ≤ 3/4)
    (growth : Tendsto M atTop atTop)
    (large : Tendsto (fun n => Fintype.card (Y n)) atTop atTop)
    (rows : ∀ᶠ n in atTop,CleanableRow (F n) (old n) (M n) (Z n) W E B C D)
    (cost : ∀ K : ℕ,∀ᶠ n in atTop,(∑ j,(old n j).number (M n-K))≤E)
    (gap : ∀ K : ℕ, ∀ᶠ n in atTop, ∀ j, ((old n j).number (M n-K):ℝ)*M n+γ*M n ≤
      ((old n j).edges:ℝ))
    (length : ∀ᶠ n in atTop,∀ i,
      4*(((F n).piece i).extra+1)*M n ≤ 4*((F n).original i).graph.edgeSet.ncard+M n) : False := by
  obtain ⟨k,c,_,σ,mono,moved,_,clean⟩ := cleaned_sequence conn F old M Z large rows cost
  let A := W+E+B*c
  let E' := E+B*c
  let B' := B*(k+A)+1
  obtain ⟨_,shift,threshold,_,_,finish⟩ := eventually_burns_of_separated_models B' A E' (2*C) (2*D)
    (by dsimp [B']; omega) (by omega) gp
  have growth' := growth.comp mono.tendsto_atTop
  have eventual : ∀ᶠ _ : ℕ in atTop, False := by
    filter_upwards [clean shift,mono.tendsto_atTop.eventually (gap shift),
      mono.tendsto_atTop.eventually length,tendsto_atTop.mp growth' threshold,
      mono.tendsto_atTop.eventually rows] with j row oldGap starLength huge original
    let L := F (σ j)
    let K := L.keep (moved j)
    let U := L.exceptions (old (σ j)) (moved j)
    let m := M (σ j)
    let εn := ∑ i,(U i).number (m-shift)
    let a := K.arms+εn-m
    let d := m-(K.arms+εn)
    have aA : a≤A := by
      have hu : K.arms+εn≤m+A := row.upperArms
      dsimp [a]; omega
    have dA : d≤A := by
      have hl : m≤K.arms+εn+A := row.lowerArms
      dsimp [d]; omega
    have floor (i : Kept (moved j)) : -(B':ℤ) ≤ K.surplus (m+d-a) i := by
      have base := row.floor a d dA i
      change -((B*(k+A):ℕ):ℤ) ≤ K.surplus (m+d-a) i at base
      have lower : -(B':ℤ) ≤ -((B*(k+A):ℕ):ℤ) := by dsimp [B']; omega
      exact lower.trans base
    have exception (inhabited : Nonempty (T (σ j) ⊕ ↥(moved j))) :
        (εn:ℝ)*m+γ*m ≤ ∑ i,((U i).edges:ℝ) := by
      letI := inhabited
      have each (i : T (σ j) ⊕ ↥(moved j)) : ((U i).number (m-shift):ℝ)*m+γ*m ≤ ((U i).edges:ℝ) := by
        cases i with
        | inl t => exact oldGap t
        | inr t =>
          have h := promoted_gap (T := (L.original t.val).graph)
            (R := m-shift) (M := m) (p := (L.piece t.val).extra+1)
            (row.promoted t) (by simpa only [mul_assoc] using starLength t.val)
          have small := mul_le_mul_of_nonneg_right gsmall (Nat.cast_nonneg m : (0:ℝ)≤m)
          change (number (L.original t.val).graph (m-shift):ℝ)*m+γ*m ≤
            ((L.original t.val).graph.edgeSet.ncard:ℝ)
          linarith only [small,h]
      have total := sum_le_sum (fun i (_ : i ∈ univ) => each i)
      simp only [sum_add_distrib,← sum_mul,← Nat.cast_sum,sum_const,card_univ,nsmul_eq_mul] at total
      have one : (1:ℝ)≤Fintype.card (T (σ j) ⊕ ↥(moved j)) := by
        exact_mod_cast (Fintype.card_pos (α := T (σ j) ⊕ ↥(moved j)))
      have pay := mul_le_mul_of_nonneg_right one (mul_nonneg gp.le (Nat.cast_nonneg m))
      change (εn:ℝ)*m+(Fintype.card (T (σ j) ⊕ ↥(moved j)):ℝ)*γ*m ≤
        ((∑ i, (U i).edges:ℕ):ℝ) at total
      have result : (εn:ℝ)*m+γ*m ≤ ((∑ i, (U i).edges:ℕ):ℝ) := by
        linarith only [pay,total,mul_assoc (Fintype.card (T (σ j) ⊕ ↥(moved j)):ℝ) γ (m:ℝ)]
      simpa only [Nat.cast_sum] using result
    have burn := finish m huge (conn (σ j)) K (fun i => (U i).graph)
      (fun i => (U i).tree) (fun i => (U i).attach) row.density row.space row.budget aA dA
      row.cover row.regular row.edges floor exception row.sumError row.maxError
    exact original.provisional.2.2.2.2.2.2.2 burn
  exact eventual.exists.choose_spec

end GraphBurning.StarExtraction

#print axioms GraphBurning.StarExtraction.no_cleanable_sequence
