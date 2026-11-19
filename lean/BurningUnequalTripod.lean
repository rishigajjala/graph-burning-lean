import BurningTripodStages

open Set MeasureTheory
open GraphBurning.ConcentrationReplacement GraphBurning.BudgetDiscretization
open GraphBurning.SharpConcentration GraphBurning.StarOverlap
open scoped Classical

namespace GraphBurning.TripodGain

universe u v
variable {Y : Type v} [PseudoMetricSpace Y] [Nonempty Y]

private theorem three_cases (i : Fin 3) :
    (i≠2 → i=0 ∨ i=1) ∧ (i≠0 → i=1 ∨ i=2) ∧ (i≠1 → i=2 ∨ i=0) := by
  fin_cases i <;> decide

/-- Every tripod with all pairwise arm lengths at least two and at least
one pair longer than two has a uniform coefficient strictly below its
total length. All finite nonnegative demands obey the same coefficient.
The arms may be unit-speed curves in a common metric tree. -/
theorem unequal_tripod_scaled (T : TreeGeometry Y) (leg : Fin 3 → ℝ → Y) (hub : Y)
    (root : ∀ i, leg i 0 = hub) (short : ∀ i x y, dist (leg i x) (leg i y) ≤ |x-y|)
    (A : Fin 3 → ℝ) (positive : ∀ i, 0 < A i)
    {R : ℝ} (Rp : 0<R) (mark : 2*R < A 0 + A 1) (other₀ : 2*R ≤ A 1+A 2) (other₁ : 2*R ≤ A 2+A 0) :
    ∃ c : ℝ, 0<c ∧ c < ∑ i, A i ∧ ∀ {X : Type u} [Fintype X]
      (arm : X → Fin 3) (at_ w : X → ℝ), (∀ x, 0 ≤ w x) →
      (∀ x, 0 ≤ at_ x) → (∀ x, at_ x ≤ A (arm x)) →
      demandMass w*R^2 ≤ c*primitive (metricConcentration (fun x => leg (arm x) (at_ x)) w) R := by
  classical
  let L := A 0 + A 1 + A 2
  have lp : 0<L := by dsimp [L]; linarith [positive 0,positive 1,positive 2]
  have sumA : (∑ i, A i)=L := by simp [Fin.sum_univ_three,L,add_assoc]
  let G (i j : Fin 3) := joinArms (leg i) (leg j)
  have shortG (i j : Fin 3) := joinArms_short _ _ ((root i).trans (root j).symm) (short i) (short j)
  have rootG (i j : Fin 3) : G i j 0=hub := by simp [G,joinArms,root]
  have stage (i j : Fin 3) (span : 2*R≤A i+A j) :=
    stage_exists.{u,v} Y (a := -A i) (b := A j) (h := 0) (r := R)
      (by linarith [positive i]) (positive j) Rp (by linarith)
  obtain ⟨s₂,δ₂,ε₂,sn₂,sh₂,gp₂,dp₂,ep₂,S₂⟩ := stage 0 1 mark.le
  obtain ⟨s₀,δ₀,ε₀,sn₀,sh₀,_,dp₀,ep₀,S₀⟩ := stage 1 2 other₀
  obtain ⟨s₁,δ₁,ε₁,sn₁,sh₁,_,dp₁,ep₁,S₁⟩ := stage 2 0 other₁
  have sp₂ : 0<s₂ := gp₂ (by linarith)
  let δ := min δ₀ (min δ₁ δ₂)
  let ε := min ε₀ (min ε₁ ε₂)
  have dp : 0<δ := lt_min dp₀ (lt_min dp₁ dp₂)
  have ep : 0<ε := lt_min ep₀ (lt_min ep₁ ep₂)
  let cap := min (min δ ε) (min 1 (min (A 0/3) (A 1/3)))
  have cp : 0<cap := lt_min (lt_min dp ep) (lt_min zero_lt_one
    (lt_min (by positivity [positive 0]) (by positivity [positive 1])))
  obtain ⟨r,rp,rc,descent⟩ := descend.{u,v} Y (a := -A 0) (b := A 1) (h := 0) (r := s₂) (cap := cap)
    (by linarith [positive 0]) (positive 1) sp₂ (by linarith) cp
  have rδ : r ≤ δ := (rc.trans (min_le_left ..)).trans (min_le_left ..)
  have rε : r ≤ ε := (rc.trans (min_le_left ..)).trans (min_le_right ..)
  have r1 : r ≤ 1 := (rc.trans (min_le_right ..)).trans (min_le_left ..)
  have r₀ : r ≤ A 0/3 := ((rc.trans (min_le_right ..)).trans (min_le_right ..)).trans (min_le_left ..)
  have r₁ : r ≤ A 1/3 := ((rc.trans (min_le_right ..)).trans (min_le_right ..)).trans (min_le_right ..)
  let K := ⋃ i, leg i '' Icc 0 (A i)
  have continuous (i : Fin 3) : Continuous (leg i) := Metric.continuous_iff.mpr fun b ε ep =>
    ⟨ε,ep,fun a hab => (short i a b).trans_lt (by simpa [Real.dist_eq] using hab)⟩
  have compact : IsCompact K := isCompact_iUnion fun i => isCompact_Icc.image (continuous i)
  obtain ⟨F,_,finite,covers⟩ := compact.finite_cover_balls (show 0 < r/2 by positivity)
  letI : Fintype F := finite.fintype
  have net (y : Y) (hy : y∈K) : ∃ i : F, dist i.val y ≤ r/2 := by
    obtain ⟨v,hv,inc⟩ := Set.mem_iUnion₂.mp (covers hy)
    exact ⟨⟨v,hv⟩,by simpa [Metric.mem_ball,dist_comm] using (Metric.mem_ball.mp inc).le⟩
  have hubK : hub∈K := Set.mem_iUnion.mpr ⟨0,0,⟨le_rfl,(positive 0).le⟩,root 0⟩
  obtain ⟨z,_⟩ := net hub hubK
  have kp : 0 < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨z⟩
  let c := L/(1+r^2/(2*Fintype.card F*R^2))
  refine ⟨c,by dsimp [c]; positivity,?_,?_⟩
  · rw [sumA]
    dsimp [c]
    apply (div_lt_iff₀ (by positivity)).mpr
    have gain := mul_pos lp (div_pos (sq_pos_of_pos rp) (show 0<2*(Fintype.card F:ℝ)*R^2 by positivity))
    linarith
  intro X _ arm at_ w nn nonneg bounded
  let p (x : X) := leg (arm x) (at_ x)
  let N := Finset.univ.filter (fun x => at_ x ≤ δ)
  let D (i : Fin 3) := Finset.univ.filter (fun x => arm x ≠ i)
  let E (i : Fin 3) := N.filter (fun x => arm x=i)
  let Q := primitive (metricConcentration p w)
  let mass (U : Finset X) := ∑ x ∈ U, w x
  let coord (i : Fin 3) (x : X) := if arm x=i then -at_ x else at_ x
  have coords (i j k : Fin 3) (covered : ∀ x, arm x ≠ k → arm x=i ∨ arm x=j) :
      ∀ x∈D k, -A i ≤ coord i x ∧ coord i x ≤ A j ∧ G i j (coord i x) = p x := by
    intro x hx
    have cc := covered x (Finset.mem_filter.mp hx).2
    have bound := bounded x
    by_cases ai : arm x=i
    · rw [ai] at bound
      simp only [coord,ai,if_true,G,joinArms,neg_nonpos.mpr (nonneg x),neg_neg,p]
      exact ⟨by linarith,by linarith [positive j,nonneg x],True.intro⟩
    · have aj := cc.resolve_left ai
      rw [aj] at bound
      have ji : j ≠ i := fun eq => ai (aj.trans eq)
      simp only [coord,aj,ji,if_false,G,joinArms,p]
      refine ⟨by linarith [positive i,nonneg x],bound,?_⟩
      by_cases zero : at_ x≤0
      · rw [le_antisymm zero (nonneg x)]; simp [root]
      · simp [zero]
  have covering (i j k : Fin 3) (h : ∀ x, arm x ≠ k → arm x=i ∨ arm x=j) :
      ∀ x∈D k, p x ∈ G i j '' Icc (-A i) (A j) := by
    intro x hx
    obtain ⟨a,b,hp⟩ := coords i j k h x hx
    exact ⟨coord i x,⟨a,b⟩,hp⟩
  have p₂ := covering 0 1 2 (fun x => (three_cases (arm x)).1)
  have p₀ := covering 1 2 0 (fun x => (three_cases (arm x)).2.1)
  have p₁ := covering 2 0 1 (fun x => (three_cases (arm x)).2.2)
  have disj (i : Fin 3) : Disjoint (D i) (E i) :=
    Finset.disjoint_left.mpr fun x hx he => (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp he).2
  have near (i j k : Fin 3) {t : ℝ} (dt : δ ≤ t) : ∀ x∈E k, dist (G i j 0) (p x) ≤ t := by
    intro x hx
    have h := short (arm x) 0 (at_ x)
    rw [root] at h
    simp [abs_of_nonneg (nonneg x)] at h
    rw [rootG]
    exact (h.trans ((Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2)).trans dt
  have h₂ := S₂.apply (G 0 1) (shortG 0 1) p w nn (D 2) (E 2) (disj 2) p₂
    (near 0 1 2 ((min_le_right ..).trans (min_le_right ..)))
  have h₀ := S₀.complete T sn₀ (by linarith) (G 1 2) (shortG 1 2) p w nn (D 0) (E 0) (disj 0) p₀
    (near 1 2 0 (min_le_left ..))
  have h₁ := S₁.complete T sn₁ (by linarith) (G 2 0) (shortG 2 0) p w nn (D 1) (E 1) (disj 1) p₁
    (near 2 0 1 ((min_le_right ..).trans (min_le_left ..)))
  have low := descent (G 0 1) (shortG 0 1) p w nn (D 2) p₂
  have en (i : Fin 3) : 0 ≤ mass (E i) := Finset.sum_nonneg fun x _ => nn x
  have lost (i : Fin 3) (x : X) : |coord i x|=at_ x := by
    dsimp [coord]; split <;> simp [abs_of_nonneg (nonneg x)]
  have hole := omit_hub_segment T (G 0 1) (shortG 0 1) p w (coord 0) nn (D 2) N
      (a := -A 0) (b := A 1) (h := 0) rp (by linarith) (by linarith)
      (coords 0 1 2 (fun x => (three_cases (arm x)).1)) (by
        intro x hx gap
        rw [sub_zero,lost] at gap
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,gap.le.trans rδ⟩)
  have pMass : mass (D 2)+mass (D 0)+mass (D 1)=2*demandMass w := by
    simp only [mass,D,demandMass,Finset.sum_filter,←Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    generalize arm x=i
    fin_cases i <;> simp (config := { decide := true }) <;> ring
  have nMass : mass (E 0)+mass (E 1)+mass (E 2)=mass N := by
    simp only [mass,E,Finset.sum_filter,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    generalize arm x=i
    fin_cases i <;> simp (config := { decide := true })
  have pay₀ := mul_le_mul_of_nonneg_right (show ε ≤ ε₀ from min_le_left ..) (en 0)
  have pay₁ := mul_le_mul_of_nonneg_right (show ε ≤ ε₁ from (min_le_right ..).trans (min_le_left ..)) (en 1)
  have pay₂ := mul_le_mul_of_nonneg_right (show ε ≤ ε₂ from (min_le_right ..).trans (min_le_right ..)) (en 2)
  have budget : mass (D 2)*(R^2-r^2)+(mass (D 0)+mass (D 1))*R^2+ε*mass N ≤
      2*L*Q R-(A 1- -A 0)*Q r := by
    rw [←nMass]
    dsimp only [Q,L,mass] at *
    linarith only [h₂,h₀,h₁,low,pay₀,pay₁,pay₂]
  have net' := net_primitive p w nn rp (fun i : F => i.val) (fun x => net (p x)
    (Set.mem_iUnion.mpr ⟨arm x,at_ x,⟨nonneg x,bounded x⟩,rfl⟩))
  exact (small_hole_scaled lp rp Rp kp (Finset.sum_nonneg (fun x _ => nn x))
      (show r^2≤ε by nlinarith [mul_nonneg rp.le (sub_nonneg.mpr r1)])
      pMass budget hole net')

/-- Every tripod with all pairwise arm lengths at least two and at least
one pair longer than two has a uniform coefficient strictly below its
total length. All finite nonnegative demands obey the same coefficient.
The arms may be unit-speed curves in a common metric tree. -/
theorem unequal_tripod (T : TreeGeometry Y) (leg : Fin 3 → ℝ → Y) (hub : Y)
    (root : ∀ i, leg i 0 = hub) (short : ∀ i x y, dist (leg i x) (leg i y) ≤ |x-y|)
    (A : Fin 3 → ℝ) (positive : ∀ i, 0 < A i)
    (mark : 2 < A 0 + A 1) (other₀ : 2 ≤ A 1+A 2) (other₁ : 2 ≤ A 2+A 0) :
    ∃ c : ℝ, c < ∑ i, A i ∧ ∀ {X : Type u} [Fintype X]
      (arm : X → Fin 3) (at_ w : X → ℝ), (∀ x, 0 ≤ w x) →
      (∀ x, 0 ≤ at_ x) → (∀ x, at_ x ≤ A (arm x)) →
      demandMass w ≤ c*primitive (metricConcentration (fun x => leg (arm x) (at_ x)) w) 1 := by
  obtain ⟨c,_,strict,H⟩ := unequal_tripod_scaled.{u,v} T leg hub root short A positive (R:=1)
    zero_lt_one (by simpa using mark) (by simpa using other₀) (by simpa using other₁)
  refine ⟨c,strict,?_⟩
  intro X _ arm t w nn tn cap
  simpa using H arm t w nn tn cap

end GraphBurning.TripodGain
#print axioms GraphBurning.TripodGain.unequal_tripod_scaled
#print axioms GraphBurning.TripodGain.unequal_tripod
