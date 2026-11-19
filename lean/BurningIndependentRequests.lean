import BurningProbabilisticMatching

namespace GraphBurning.FourthMoment

open MeasureTheory ProbabilityTheory Finset

variable {I : Type*} [Fintype I] {Ω : I → Type*}
  [∀ i, MeasurableSpace (Ω i)] [∀ i, Finite (Ω i)] [∀ i, MeasurableSingletonClass (Ω i)]

/-- Each coordinate in the independent product has exactly its prescribed local law. -/
private theorem integral_coordinate (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    (i : I) (g : Ω i → ℝ) :
    (∫ w : (∀ i, Ω i), g (w i) ∂Measure.pi μ) = ∫ w, g w ∂μ i := by
  have h := measurePreserving_eval μ i
  have eqn := integral_map h.aemeasurable (f := g) Measurable.of_discrete.aestronglyMeasurable
  rw [h.map_eq] at eqn
  exact eqn.symm

/-- Independent sampling of finitely many local laws admits one outcome with an injective
assignment of all radius requests. Only the local expectations are needed. -/
theorem assign_independent_local_requests (μ : ∀ i, Measure (Ω i))
    [∀ i, IsProbabilityMeasure (μ i)]
    {Req : ∀ i, Ω i → Type*} [∀ i w, Fintype (Req i w)]
    (request : ∀ i w, Req i w → ℕ) {B M K : ℕ} (Bpos : 0 < B)
    {γ : ℝ} (γpos : 0 < γ) (γle : γ ≤ 1) (Kmin : 2 ≤ K)
    (cutoff : 2*((12*(B : ℝ)^2+2*(B : ℝ)^3)/γ^4)/((K : ℝ)-1) < 1/32)
    (cap : ∀ i w, Fintype.card (Req i w) ≤ B) (sizes : ∀ i w x, request i w x ≤ M)
    (meanCount : (∑ i, ∫ w, (Fintype.card (Req i w) : ℝ) ∂μ i) ≤ (M : ℝ))
    (meanTails : ∀ j ≤ M,
      (∑ i, ∫ w, ((univ.filter fun x => j < request i w x).card : ℝ) ∂μ i) ≤
      (M : ℝ)-j-γ*min (j : ℝ) ((M : ℝ)-j)) :
    ∃ (w : ∀ i, Ω i) (label : (Σ i, Req i (w i)) → ℕ), Function.Injective label ∧
      ∀ x, 1 ≤ label x ∧ request x.1 (w x.1) x.2 ≤ label x ∧ label x ≤ M+4*B+2*K := by
  classical
  let lift (i : I) (w : ∀ i, Ω i) := Req i (w i)
  let r (i : I) (w : ∀ i, Ω i) (x : lift i w) := request i (w i) x
  apply assign_group_requests (μ := Measure.pi μ) (Req := lift) r Bpos γpos γle Kmin cutoff
    (fun i w => cap i (w i)) (fun i w x => sizes i (w i) x)
  · exact iIndepFun_pi (X := fun i w => (Fintype.card (Req i w) : ℝ))
      (fun _ => Measurable.of_discrete.aemeasurable)
  · intro j
    exact iIndepFun_pi (X := fun i w => ((univ.filter fun x => j < request i w x).card : ℝ))
      (fun _ => Measurable.of_discrete.aemeasurable)
  · intro j
    exact iIndepFun_pi (X := fun i w => ((univ.filter fun x => request i w x ≤ j).card : ℝ))
      (fun _ => Measurable.of_discrete.aemeasurable)
  · convert meanCount using 1
    exact sum_congr rfl fun i _ =>
      integral_coordinate μ i (fun w => (Fintype.card (Req i w) : ℝ))
  · intro j hj
    calc
      _ = ∑ i, ∫ w, ((univ.filter fun x => j < request i w x).card : ℝ) ∂μ i :=
        sum_congr rfl fun i _ =>
          integral_coordinate μ i (fun w => ((univ.filter fun x => j < request i w x).card : ℝ))
      _ ≤ _ := meanTails j hj

/-- In a finite outcome space a sampled point has positive singleton probability almost surely. -/
private theorem nonzero_atom_ae {X : Type*} [MeasurableSpace X] [Finite X] (μ : Measure X) :
    ∀ᵐ w ∂μ, μ {w} ≠ 0 := by
  have one (z : X) : ∀ᵐ w ∂μ, w = z → μ {w} ≠ 0 := by
    by_cases zero : μ {z} = 0
    · have null : ({z} : Set X)ᶜ ∈ ae μ := compl_mem_ae_iff.mpr zero
      filter_upwards [null] with w hw he
      exact False.elim (hw he)
    · exact Filter.Eventually.of_forall fun w he => he ▸ zero
  filter_upwards [ae_all_iff.mpr one] with w hw
  exact hw w rfl

/-- Almost-sure caps and size bounds suffice. The selected local outcomes all have
positive probability, including when a conditioning event removed some outcomes. -/
theorem assign_supported_local_requests (μ : ∀ i, Measure (Ω i))
    [∀ i, IsProbabilityMeasure (μ i)]
    {Req : ∀ i, Ω i → Type*} [∀ i w, Fintype (Req i w)]
    (request : ∀ i w, Req i w → ℕ) {B M K : ℕ} (Bpos : 0 < B)
    {γ : ℝ} (γpos : 0 < γ) (γle : γ ≤ 1) (Kmin : 2 ≤ K)
    (cutoff : 2*((12*(B : ℝ)^2+2*(B : ℝ)^3)/γ^4)/((K : ℝ)-1) < 1/32)
    (cap : ∀ i, ∀ᵐ w ∂μ i, Fintype.card (Req i w) ≤ B)
    (sizes : ∀ i, ∀ᵐ w ∂μ i, ∀ x, request i w x ≤ M)
    (meanCount : (∑ i, ∫ w, (Fintype.card (Req i w) : ℝ) ∂μ i) ≤ (M : ℝ))
    (meanTails : ∀ j ≤ M,
      (∑ i, ∫ w, ((univ.filter fun x => j < request i w x).card : ℝ) ∂μ i) ≤
      (M : ℝ)-j-γ*min (j : ℝ) ((M : ℝ)-j)) :
    ∃ (w : ∀ i, Ω i) (label : (Σ i, Req i (w i)) → ℕ),
      (∀ i, μ i {w i} ≠ 0 ∧ Fintype.card (Req i (w i)) ≤ B) ∧ Function.Injective label ∧
      ∀ x, 1 ≤ label x ∧ request x.1 (w x.1) x.2 ≤ label x ∧ label x ≤ M+4*B+2*K := by
  classical
  let S (i : I) : Set (Ω i) := {w | μ i {w} ≠ 0 ∧
    Fintype.card (Req i w) ≤ B ∧ ∀ x, request i w x ≤ M}
  have full (i : I) : ∀ᵐ w ∂μ i, w ∈ S i := by
    filter_upwards [nonzero_atom_ae (μ i), cap i, sizes i] with w hw hp hs
    exact ⟨hw,hp,hs⟩
  let η (i : I) := Measure.comap (Subtype.val : S i → Ω i) (μ i)
  have push (i : I) : MeasurePreserving (Subtype.val : S i → Ω i) (η i) (μ i) := by
    have eqn := measurePreserving_subtype_coe (μa := μ i) (s := S i) MeasurableSet.of_discrete
    rwa [Measure.restrict_eq_self_of_ae_mem (full i)] at eqn
  letI prob (i : I) : IsProbabilityMeasure (η i) := by
    refine ⟨?_⟩
    have eqn := congrArg (fun ν : Measure (Ω i) => ν Set.univ) (push i).map_eq
    simpa [Measure.map_apply (push i).measurable MeasurableSet.univ] using eqn
  have integral (i : I) (g : Ω i → ℝ) :
      (∫ w : S i, g w.val ∂η i) = ∫ w, g w ∂μ i :=
    (push i).integral_comp (MeasurableEmbedding.subtype_coe MeasurableSet.of_discrete) g
  obtain ⟨w, f, inj, fit⟩ := assign_independent_local_requests η
    (Req := fun i z => Req i z.val) (fun i z => request i z.val) Bpos γpos γle Kmin cutoff
    (fun _ z => z.property.2.1) (fun _ z => z.property.2.2)
    (by
      calc
        _ = ∑ i, ∫ z, (Fintype.card (Req i z) : ℝ) ∂μ i :=
          sum_congr rfl fun i _ => integral i (fun z => (Fintype.card (Req i z) : ℝ))
        _ ≤ _ := meanCount) (by
      intro j hj
      calc
        _ = ∑ i, ∫ z, ((univ.filter fun x => j < request i z x).card : ℝ) ∂μ i :=
          sum_congr rfl fun i _ =>
            integral i (fun z => ((univ.filter fun x => j < request i z x).card : ℝ))
        _ ≤ _ := meanTails j hj)
  exact ⟨fun i => (w i).val, f, fun i => ⟨(w i).property.1,(w i).property.2.1⟩,inj,fit⟩

/-- Real requests may be matched directly. At each integer threshold rounding up
preserves the strict upper tail exactly. -/
theorem assign_supported_local_real_requests (μ : ∀ i, Measure (Ω i))
    [∀ i, IsProbabilityMeasure (μ i)]
    {Req : ∀ i, Ω i → Type*} [∀ i w, Fintype (Req i w)]
    (request : ∀ i w, Req i w → ℝ) {B M K : ℕ} (Bpos : 0 < B)
    {γ : ℝ} (γpos : 0 < γ) (γle : γ ≤ 1) (Kmin : 2 ≤ K)
    (cutoff : 2*((12*(B : ℝ)^2+2*(B : ℝ)^3)/γ^4)/((K : ℝ)-1) < 1/32)
    (cap : ∀ i, ∀ᵐ w ∂μ i, Fintype.card (Req i w) ≤ B)
    (sizes : ∀ i, ∀ᵐ w ∂μ i, ∀ x, request i w x ≤ M)
    (meanCount : (∑ i, ∫ w, (Fintype.card (Req i w) : ℝ) ∂μ i) ≤ (M : ℝ))
    (meanTails : ∀ j : ℕ, j ≤ M →
      (∑ i, ∫ w, ((univ.filter fun x => (j : ℝ) < request i w x).card : ℝ) ∂μ i) ≤
      (M : ℝ)-j-γ*min (j : ℝ) ((M : ℝ)-j)) :
    ∃ (w : ∀ i, Ω i) (label : (Σ i, Req i (w i)) → ℕ),
      (∀ i, μ i {w i} ≠ 0 ∧ Fintype.card (Req i (w i)) ≤ B) ∧ Function.Injective label ∧
      ∀ x, 1 ≤ label x ∧ request x.1 (w x.1) x.2 ≤ label x ∧ label x ≤ M+4*B+2*K := by
  obtain ⟨w, f, support, inj, fit⟩ := assign_supported_local_requests μ
    (fun i z x => ⌈request i z x⌉₊) Bpos γpos γle Kmin cutoff cap
    (by simpa only [Nat.ceil_le] using sizes) meanCount (by simpa only [Nat.lt_ceil] using meanTails)
  exact ⟨w,f,support,inj,fun x => ⟨(fit x).1,Nat.ceil_le.mp (fit x).2.1,(fit x).2.2⟩⟩

end GraphBurning.FourthMoment
