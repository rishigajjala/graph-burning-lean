import BurningSkewIntegerCover
import BurningCoverLawMeasure
import BurningIndependentRequests
import BurningCoverConditioning
import BurningSpineCoverTools

open SimpleGraph MeasureTheory ProbabilityTheory Finset
open GraphBurningProbe GraphBurningProbe.FiniteCoverExchange
open GraphBurning.CoverLawMeasure GraphBurning.FourthMoment
open scoped Classical

namespace GraphBurning.DenseMatch

/-- Local data for the dense matching argument. Every positive-probability
outcome covers the entire piece. -/
structure LocalLaw {V : Type*} [Fintype V] (G : SimpleGraph V) (P : ℕ) (b g : ℝ) where
  weight : Weights (Σ _ : Fin (P+1), V)
  probability : IsLaw weight
  cover : ∀ S, 0 < weight S → ∀ x, ∃ v ∈ S, G.dist v.2 x ≤ v.1.val
  count : expectation weight (fun S => (S.card : ℝ)) ≤ b
  tail : ∀ j : ℕ, j ≤ P →
    let t := (j : ℝ)/P
    expectation weight (fun S => ((S.filter (fun v => j < v.1.val)).card : ℝ)) ≤
      b*(1-t)-g*min t (1-t)

private theorem threshold {P j : ℕ} (Ppos : 0 < P) (hj : j ≤ P) :
    let t := (j : ℝ)/P
    0 ≤ t ∧ t ≤ 1 ∧
      (P:ℝ)*(1-t) = (P:ℝ)-j ∧
      (P:ℝ)*min t (1-t) = min (j:ℝ) ((P:ℝ)-j) := by
  let t := (j : ℝ)/P
  have pp : 0 < (P : ℝ) := Nat.cast_pos.mpr Ppos
  have tn : 0 ≤ t := div_nonneg (Nat.cast_nonneg j) pp.le
  have t1 : t ≤ 1 := (div_le_iff₀ pp).2 (by simpa using (Nat.cast_le.mpr hj : (j : ℝ) ≤ P))
  have eq : (P:ℝ)*t = (j:ℝ) := by dsimp [t]; field_simp
  have right : (P:ℝ)*(1-t) = (P:ℝ)-j := by linarith [show (P:ℝ)*(1-t) = P-P*t by ring]
  exact ⟨tn,t1,right,by rw [mul_min_of_nonneg _ _ pp.le,eq,right]⟩

private theorem slope {b g : ℝ} (gn : 0 ≤ g) (gb : g ≤ b) :
    0 ≤ g/b ∧ g/b ≤ 1 ∧ g/b*b = g := by
  have bn : 0 ≤ b := gn.trans gb
  rcases eq_or_lt_of_le bn with zero | pos
  · have z : g = 0 := le_antisymm (gb.trans_eq zero.symm) gn
    simp [← zero,z]
  · exact ⟨div_nonneg gn pos.le,(div_le_iff₀ pos).2 (by simpa using gb),div_mul_cancel₀ _ pos.ne'⟩

/-- A single matching of the independent local covers covers the original
graph. The same conditioning event is used at every integer threshold. -/
theorem burns_of_local_laws {I V : Type*} [Fintype I] {G : SimpleGraph V}
    (connected : G.Connected) {X : I → Type*} [∀ i, Fintype (X i)]
    (T : ∀ i, SimpleGraph (X i)) (tree : ∀ i, (T i).IsTree)
    (embed : ∀ i, T i →g G) (pieces_cover : ∀ x : V, ∃ i y, embed i y = x)
    {P B K : ℕ} (Ppos : 0 < P) (Bpos : 0 < B) (Kmin : 2 ≤ K)
    {A γ : ℝ} (An : 0 ≤ A) (AB : A < B) (γpos : 0 < γ) (γcap : γ ≤ 1)
    (cutoff : 2*((12*(B : ℝ)^2+2*(B : ℝ)^3)/γ^4)/((K : ℝ)-1) < 1/32)
    (b g : I → ℝ) (gn : ∀ i, 0 ≤ g i) (gb : ∀ i, g i ≤ b i)
    (bA : ∀ i, b i ≤ A) (law : ∀ i, LocalLaw (T i) P (b i) (g i))
    (total_count : (∑ i, b i) ≤ (P : ℝ))
    (total_gain : (γ + 2*A/(B-A))*(P:ℝ) ≤ ∑ i, g i) :
    BurnsWithin G (P+4*B+2*K+1) := by
  classical
  let Ball (i : I) := Σ _ : Fin (P+1), X i
  let Ω (i : I) := Finset (Ball i)
  letI ms (i : I) : MeasurableSpace (Ω i) := ⊤
  letI disc (i : I) : DiscreteMeasurableSpace (Ω i) := inferInstanceAs (@DiscreteMeasurableSpace (Ω i) ⊤)
  letI fs (i : I) : Fintype (Ω i) := inferInstanceAs (Fintype (Finset (Ball i)))
  let μ (i : I) : Measure (Ω i) := (mass (law i).weight (law i).probability).toMeasure
  letI prob (i : I) : IsProbabilityMeasure (μ i) :=
    inferInstanceAs (IsProbabilityMeasure (mass (law i).weight (law i).probability).toMeasure)
  let N (i : I) (S : Ω i) : ℝ := S.card
  let H (i : I) (j : ℕ) (S : Ω i) : ℝ := (S.filter fun z => j < z.1.val).card
  let Aset (i : I) := {S : Ω i | N i S ≤ B}
  let η (i : I) := cond (μ i) (Aset i)
  have ready (i : I) (j : ℕ) (hj : j ≤ P) :=
    condition_cover_at (μ i) (N i) (H i j) (b i) A B (g i/b i) ((j:ℝ)/P)
      Measurable.of_discrete Integrable.of_finite Integrable.of_finite
      (fun S => ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (card_filter_le ..)⟩)
      (by rw [integral_mass]; exact (law i).count) (bA i) AB
      (slope (gn i) (gb i)).1 (slope (gn i) (gb i)).2.1
      (threshold Ppos hj).1 (threshold Ppos hj).2.1
      (by rw [integral_mass,(slope (gn i) (gb i)).2.2]; exact (law i).tail j hj)
  have ready0 (i : I) := ready i 0 (Nat.zero_le P)
  letI probη (i : I) : IsProbabilityMeasure (η i) := (ready0 i).2.1
  let Req (i : I) (S : Ω i) : Type _ := ↥S
  letI rf (i : I) (S : Ω i) : Fintype (Req i S) := inferInstanceAs (Fintype (↥S))
  have reqCard (i : I) (S : Ω i) : Fintype.card (Req i S) = S.card := Fintype.card_coe S
  let request (i : I) (S : Ω i) (z : Req i S) : ℕ := z.val.1.val
  have cap (i : I) : ∀ᵐ S ∂η i, Fintype.card (Req i S) ≤ B := by
    filter_upwards [(ready0 i).2.2.1] with S hS
    simpa only [reqCard,N] using (Nat.cast_le.mp hS : S.card ≤ B)
  have count (i : I) : (∫ S, (Fintype.card (Req i S) : ℝ) ∂η i) ≤ b i := by
    simpa only [reqCard,N] using (ready0 i).2.2.2.1
  have tail (i : I) (j : ℕ) (hj : j ≤ P) :
      let t := (j:ℝ)/P
      (∫ S, ((univ.filter fun z => j < request i S z).card : ℝ) ∂η i) ≤
        b i*(1-t)-g i*min t (1-t)+(2*A/(B-A))*b i*min t (1-t) := by
    have h := (ready i j hj).2.2.2.2
    rw [(slope (gn i) (gb i)).2.2] at h
    have pointwise (S : Ω i) :
        ((univ.filter fun z => j < request i S z).card : ℝ) = H i j S := by
      exact congrArg (fun x : ℕ => (x : ℝ)) (attached_filter_card S (fun z => j < z.1.val))
    simpa only [pointwise] using h
  have summed_count : (∑ i, ∫ S, (Fintype.card (Req i S) : ℝ) ∂η i) ≤ (P : ℝ) :=
    (sum_le_sum fun i _ => count i).trans total_count
  have summed_tail (j : ℕ) (hj : j ≤ P) :
      (∑ i, ∫ S, ((univ.filter fun z => j < request i S z).card : ℝ) ∂η i) ≤
        (P : ℝ)-j-γ*min (j:ℝ) ((P:ℝ)-j) := by
    let t := (j:ℝ)/P
    let k := 2*A/(B-A)
    let m := min t (1-t)
    obtain ⟨tn,ht,radius_eq,min_eq⟩ := threshold Ppos hj
    change 0 ≤ t at tn
    change t ≤ 1 at ht
    change (P:ℝ)*(1-t) = P-j at radius_eq
    change (P:ℝ)*m = min (j:ℝ) ((P:ℝ)-j) at min_eq
    have mn : 0 ≤ m := le_min tn (sub_nonneg.mpr ht)
    have kn : 0 ≤ k := div_nonneg (by positivity) (sub_nonneg.mpr AB.le)
    have gain : γ*(P:ℝ)+k*(∑ i, b i) ≤ ∑ i, g i := calc
      _ ≤ γ*(P:ℝ)+k*P := add_le_add le_rfl (mul_le_mul_of_nonneg_left total_count kn)
      _ = (γ+k)*P := by ring
      _ ≤ _ := total_gain
    calc
      _ ≤ ∑ i, (b i*(1-t)-g i*m+k*b i*m) := sum_le_sum fun i _ => tail i j hj
      _ = (∑ i, b i)*(1-t)-(∑ i, g i)*m+k*(∑ i,b i)*m := by
        simp only [sum_add_distrib,sum_sub_distrib, mul_sum,sum_mul,mul_assoc]
      _ ≤ (P:ℝ)*(1-t)-γ*(P:ℝ)*m := by
        linarith only [mul_le_mul_of_nonneg_right gain mn,
          mul_le_mul_of_nonneg_right total_count (sub_nonneg.mpr ht)]
      _ = _ := by rw [radius_eq,mul_assoc γ,min_eq]
  obtain ⟨S,label,active,inj,fit⟩ := assign_supported_local_requests η request Bpos γpos γcap Kmin
    cutoff cap (fun i => Filter.Eventually.of_forall fun S z => Nat.lt_succ_iff.mp z.val.1.isLt)
    summed_count summed_tail
  apply burnsWithin_of_injective_ball_cover connected _ label (fun z => embed z.1 z.2.val.2)
    inj (fun z => Nat.lt_succ_of_le (fit z).2.2)
  intro x
  obtain ⟨i,y,rfl⟩ := pieces_cover x
  have actual : 0 < (law i).weight (S i) :=
    mass_positive_of_cond (law i).probability (active i).1
  obtain ⟨v,hv,hclose⟩ := (law i).cover (S i) actual y
  let req : Σ i, Req i (S i) := ⟨i,⟨v,hv⟩⟩
  refine ⟨req,?_⟩
  obtain ⟨walk,_,len⟩ := (tree i).connected.exists_path_of_dist v.2 y
  have homBound := SimpleGraph.dist_le (walk.map (embed i))
  rw [Walk.length_map,len] at homBound
  exact (homBound.trans hclose).trans (fit req).2.1

end GraphBurning.DenseMatch

#print axioms GraphBurning.DenseMatch.burns_of_local_laws
