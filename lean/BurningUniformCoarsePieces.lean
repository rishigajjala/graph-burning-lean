import BurningNearlySharpPieces
import BurningNearSharpCompactness

namespace GraphBurning.NormalizedTree

open Filter Finset GraphBurning.LimitTransport
open scoped Classical Topology

/-- For any fixed accuracy, every sufficiently large piece without a coarse
star or interval has a fixed positive deficit in its vertex coefficient.
There is no restriction on the number of leaves of the original tree. -/
theorem uniform_coarse_of_small_deficit {H A ε : ℝ} (H4 : 4≤H)
    (ep : 0<ε) (small : 6*ε≤1) :
    ∃ η : ℝ,0<η ∧ ∃ P₀ : ℕ,∀ Q : NormalizedTree,P₀≤Q.P →
      H≤Q.length → Q.length≤A → Q.deficit≤η → CoarseAlternative Q.tree Q.P ⌈A⌉₊ ε := by
  classical
  by_contra no
  let t (j:ℕ) := 1/((j:ℝ)+1)
  have tp (j:ℕ) : 0<t j := by dsimp [t]; positivity
  have candidates (j:ℕ) : ∃ Q : NormalizedTree,j+1≤Q.P ∧ H≤Q.length ∧ Q.length≤A ∧
      Q.deficit≤t j ∧ ¬CoarseAlternative Q.tree Q.P ⌈A⌉₊ ε := by
    by_contra! all
    exact no ⟨t j,tp j,j+1,all⟩
  choose Q mesh lower upper near bad using candidates
  have vanish : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have growth : Tendsto (fun j => (Q j).P) atTop atTop :=
    tendsto_atTop.mpr fun k => (eventually_ge_atTop k).mono fun j h => by have := mesh j; omega
  have meshLim : Tendsto (fun j => (Q j).mesh) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp growth
  have dl : Tendsto (fun j => (Q j).deficit) atTop (𝓝 0) :=
    squeeze_zero (fun j => (Q j).deficit_nonneg (by linarith only [H4,lower j])) near vanish
  obtain ⟨P,lo,hi,σ,inc,ls,e,en,el,D,old,lim,so,sl,distortion⟩ :=
    compactness_of_small_deficit Q H4 lower upper dl meshLim
  have C := pieceLimit_of_coordinates (fun i => (Q i).G) (fun i => (Q i).tree)
    (fun i => (Q i).root) (fun i => (Q i).P) (σ:=σ) (P:=P) (growth.comp inc.tendsto_atTop)
    ls old lim so sl en el distortion
  have coarse := C.eventually_coarse (dl.comp inc.tendsto_atTop) (by linarith : 2<P.length) hi ep small
  obtain ⟨j,shape⟩ := coarse.exists
  exact bad (σ j) shape

/-- Sequence form of the same uniform alternative. -/
theorem eventually_coarse (Q : ℕ→NormalizedTree) {H A ε : ℝ} (H4 : 4≤H)
    (lower : ∀ᶠ j in atTop,H≤(Q j).length) (upper : ∀ᶠ j in atTop,(Q j).length≤A)
    (growth : Tendsto (fun j => (Q j).P) atTop atTop)
    (sharp : Tendsto (fun j => (Q j).deficit) atTop (𝓝 0))
    (ep : 0<ε) (small : 6*ε≤1) :
    ∀ᶠ j in atTop,CoarseAlternative (Q j).tree (Q j).P ⌈A⌉₊ ε := by
  obtain ⟨η,pos,N,works⟩ := uniform_coarse_of_small_deficit (A:=A) H4 ep small
  filter_upwards [lower,upper,tendsto_atTop.mp growth N,sharp.eventually_le_const pos]
    with j lo hi fine near
  exact works (Q j) fine lo hi near

/-- The total deficit pays a fixed positive amount for every exceptional
piece in a finite family, with constants independent of the family. -/
theorem uniform_exception_count {H A ε : ℝ} (H4 : 4≤H) (ep : 0<ε) (small : 6*ε≤1) :
    ∃ η : ℝ,0<η ∧ ∃ P₀ : ℕ,∀ {I : Type*} [Fintype I] (Q : I→NormalizedTree),
      (∀ i,P₀≤(Q i).P) → (∀ i,H≤(Q i).length) → (∀ i,(Q i).length≤A) →
      ∀ B : Finset I,(∀ i∈B,¬CoarseAlternative (Q i).tree (Q i).P ⌈A⌉₊ ε) →
        (B.card:ℝ)*η≤∑ i,(Q i).deficit := by
  classical
  obtain ⟨η,pos,N,works⟩ := uniform_coarse_of_small_deficit (A:=A) H4 ep small
  refine ⟨η,pos,N,?_⟩
  intro I _ Q fine lo hi B bad
  calc (B.card:ℝ)*η=∑ _i∈B,η := by simp only [sum_const,nsmul_eq_mul]
       _≤∑ i∈B,(Q i).deficit := sum_le_sum fun i mem => le_of_lt (lt_of_not_ge
         (fun near => bad i mem (works (Q i) (fine i) (lo i) (hi i) near)))
       _≤∑ i,(Q i).deficit := sum_le_sum_of_subset_of_nonneg (subset_univ _)
         (fun i _ _ => (Q i).deficit_nonneg (by linarith only [lo i,H4]))

end GraphBurning.NormalizedTree

#print axioms GraphBurning.NormalizedTree.uniform_coarse_of_small_deficit
#print axioms GraphBurning.NormalizedTree.eventually_coarse
#print axioms GraphBurning.NormalizedTree.uniform_exception_count
