import BurningTripodInterval

open Set MeasureTheory
open GraphBurning.BudgetDiscretization GraphBurning.ConcentrationReplacement
open GraphBurning.SharpConcentration GraphBurning.StarOverlap
open scoped Classical

namespace GraphBurning.TripodGain

variable {Y X : Type*} [PseudoMetricSpace Y] [Nonempty Y] [Fintype X]

theorem restricted_curve (T : TreeGeometry Y) (γ : ℝ → Y)
    (short : ∀ a b, dist (γ a) (γ b) ≤ |a-b|)
    (p : X → Y) (w : X → ℝ) (nn : ∀ x, 0 ≤ w x) (D : Finset X)
    {a b r : ℝ} (pos : 0 < r) (span : 2*r ≤ b-a)
    (hit : ∀ x ∈ D, p x ∈ γ '' Icc a b) :
    (∑ x ∈ D, w x)*r^2 ≤ (b-a)*primitive (metricConcentration p w) r := by
  classical
  let v (x : X) := if x ∈ D then w x else 0
  have vpos (x : X) : 0 ≤ v x := by dsimp [v]; split <;> simp [nn]
  have le (x : X) : v x ≤ w x := by dsimp [v]; split <;> simp [nn]
  have sup (x : X) (h : 0 < v x) := hit x (show x ∈ D by by_contra hm; simp [v,hm] at h)
  have bound := curve_sharp T γ short p v vpos pos span sup
  have cmp : primitive (metricConcentration p v) r ≤ primitive (metricConcentration p w) r :=
    intervalIntegral.integral_mono_on pos.le (metricConcentration_mono p v vpos).intervalIntegrable
      (metricConcentration_mono p w nn).intervalIntegrable
      (fun t _ => concentration_mono_weights p nn le t)
  have m : demandMass v = ∑ x ∈ D, w x := by simp [demandMass,v]
  rw [m] at bound
  exact bound.trans (mul_le_mul_of_nonneg_left cmp (by linarith))

/-- The three inner arm segments of common length s have sharp coefficient
3s at scale s. A hub-centered ball covers all of them at every larger
scale and improves their coefficient at scale one. -/
theorem equal_core (T : TreeGeometry Y) (leg : Fin 3 → ℝ → Y) (hub : Y)
    (root : ∀ i, leg i 0 = hub)
    (short : ∀ i a b, dist (leg i a) (leg i b) ≤ |a-b|)
    (arm : X → Fin 3) (at_ : X → ℝ) (w : X → ℝ) (nn : ∀ x, 0 ≤ w x)
    (zero : ∀ x, 0 ≤ at_ x) {s : ℝ} (pos : 0 < s) (top : s ≤ 1) :
    let p := fun x => leg (arm x) (at_ x)
    let D := Finset.univ.filter (fun x => at_ x ≤ s)
    (∑ x ∈ D, w x)*(s^2+3*s*(1-s)) ≤ 3*s*primitive (metricConcentration p w) 1 := by
  classical
  let p (x : X) := leg (arm x) (at_ x)
  let D := Finset.univ.filter (fun x => at_ x ≤ s)
  let pair (i j : Fin 3) := D.filter (fun x => arm x = i ∨ arm x = j)
  let Q := primitive (metricConcentration p w)
  have restrict (i j : Fin 3) : (∑ x ∈ pair i j, w x)*s^2 ≤ 2*s*Q s := by
    have h := restricted_curve T (joinArms (leg i) (leg j))
      (joinArms_short _ _ ((root i).trans (root j).symm) (short i) (short j)) p w nn (pair i j)
      (a := -s) (b := s) pos (by linarith) (by
        intro x hx
        obtain ⟨hd,hi|hj⟩ := Finset.mem_filter.mp hx
        · refine ⟨-at_ x,⟨by linarith [(Finset.mem_filter.mp hd).2],by linarith [zero x]⟩,?_⟩
          simp [joinArms,neg_nonpos.mpr (zero x),p,hi]
        · refine ⟨at_ x,⟨by linarith [zero x],(Finset.mem_filter.mp hd).2⟩,?_⟩
          by_cases hz : at_ x ≤ 0
          · have eq := le_antisymm hz (zero x)
            simp [p,hj,eq,joinArms,root]
          · simp [p,hj,joinArms,hz])
    dsimp [Q]
    linarith
  have twice : (∑ x ∈ pair 0 1, w x)+(∑ x ∈ pair 1 2, w x)+(∑ x ∈ pair 2 0, w x) =
      2*(∑ x ∈ D, w x) := by
    simp only [pair,Finset.sum_filter,← Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    generalize arm x = i
    fin_cases i <;> simp (config := { decide := true }) <;> ring
  have small : (∑ x ∈ D, w x)*s^2 ≤ 3*s*Q s := by
    have h := add_le_add (add_le_add (restrict 0 1) (restrict 1 2)) (restrict 2 0)
    rw [←add_mul,←add_mul,twice] at h
    linarith
  let v (x : X) := if x ∈ D then w x else 0
  have vpos (x : X) : 0 ≤ v x := by dsimp [v]; split <;> simp [nn]
  have vle (x : X) : v x ≤ w x := by dsimp [v]; split <;> simp [nn]
  have m : demandMass v = ∑ x ∈ D, w x := by simp [demandMass,v]
  have band := single_interval_average
    (fun _ _ => (metricConcentration_mono p w nn).intervalIntegrable) top
    (mass := demandMass v) (fun t ht => by
      apply (cover_mass_one p v vpos t hub ?_).trans (concentration_mono_weights p nn vle t)
      intro x hx
      have hd : x ∈ D := by by_contra hm; simp [v,hm] at hx
      have h := short (arm x) 0 (at_ x)
      rw [root] at h
      simpa [p,abs_of_nonneg (zero x)] using
        h.trans (show |0-at_ x| ≤ t by simpa [abs_of_nonneg (zero x)] using ((Finset.mem_filter.mp hd).2.trans ht)))
  rw [m] at band
  change _ ≤ Q 1 - Q s at band
  change (∑ x ∈ D, w x)*(s^2+3*s*(1-s)) ≤ 3*s*Q 1
  have h := mul_le_mul_of_nonneg_left band (show 0 ≤ 3*s by positivity)
  linarith only [small,h]

/-- A strict uniform test on tripods whose arms have length s or at least
s+2. It applies, for example, to every tripod with all arms at least
8/3, by taking s=2/3 and gaining exactly 1/5 in the total coefficient. -/
theorem long_arm_test (T : TreeGeometry Y) (leg : Fin 3 → ℝ → Y) (hub : Y)
    (root : ∀ i, leg i 0 = hub)
    (short : ∀ i a b, dist (leg i a) (leg i b) ≤ |a-b|)
    (A : Fin 3 → ℝ) (arm : X → Fin 3) (at_ : X → ℝ) (w : X → ℝ)
    (nn : ∀ x, 0 ≤ w x) (zero : ∀ x, 0 ≤ at_ x) (cap : ∀ x, at_ x ≤ A (arm x))
    {s : ℝ} (half : 1/2 < s) (top : s < 1) (long : ∀ i, A i = s ∨ 2 ≤ A i-s) :
    let p := fun x => leg (arm x) (at_ x)
    let c := 3*s/(s^2+3*s*(1-s))
    demandMass w ≤ ((∑ i, A i)-3*s+c)*primitive (metricConcentration p w) 1 ∧
      (∑ i, A i)-3*s+c < ∑ i, A i := by
  classical
  let p := fun x => leg (arm x) (at_ x)
  let D := Finset.univ.filter (fun x => at_ x ≤ s)
  let D' (i : Fin 3) := Finset.univ.filter (fun x => s < at_ x ∧ arm x = i)
  let q := primitive (metricConcentration p w) 1
  let d := s^2+3*s*(1-s)
  have sn : 0 < s := by linarith
  have extra := mul_pos (sub_pos.mpr top) (show 0 < 2*s-1 by linarith)
  have done : 1 < d := by dsimp [d]; linarith
  have dp : 0 < d := by linarith
  have core := equal_core T leg hub root short arm at_ w nn zero sn top.le
  change (∑ x ∈ D, w x)*d ≤ 3*s*q at core
  have coreBound : (∑ x ∈ D, w x) ≤ (3*s/d)*q := by
    rw [div_mul_eq_mul_div,le_div_iff₀ dp]
    exact core
  have outer (i : Fin 3) : (∑ x ∈ D' i, w x) ≤ (A i-s)*q := by
    rcases long i with eq|h
    · have nil : D' i = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro x hx
        obtain ⟨lt,ai⟩ := (Finset.mem_filter.mp hx).2
        have ax := cap x
        rw [ai,eq] at ax
        linarith
      simp [nil,eq]
    · have bound := restricted_curve T (leg i) (short i) p w nn (D' i)
          (a := s) (b := A i) (r := 1) zero_lt_one (by linarith) (by
            intro x hx
            obtain ⟨lt,ai⟩ := (Finset.mem_filter.mp hx).2
            refine ⟨at_ x,⟨lt.le,?_⟩,?_⟩
            · simpa [←ai] using cap x
            · simp [p,ai])
      simpa [q] using bound
  have partition : (∑ x ∈ D, w x)+(∑ i, ∑ x ∈ D' i, w x) = demandMass w := by
    simp only [demandMass,D,D',Finset.sum_filter]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 3))),←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : at_ x ≤ s
    · simp [h,not_lt.mpr h]
    · simp [h,lt_of_not_ge h]
  have tails := Finset.sum_le_sum (s := Finset.univ) fun i _ => outer i
  rw [←Finset.sum_mul,Finset.sum_sub_distrib] at tails
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at tails
  have strict : 3*s/d < 3*s := by
    rw [div_lt_iff₀ dp]
    have gain := mul_lt_mul_of_pos_left done (show 0 < 3*s by positivity)
    linarith
  change demandMass w ≤ ((∑ i, A i)-3*s+3*s/d)*q ∧ (∑ i, A i)-3*s+3*s/d < ∑ i, A i
  constructor
  · rw [←partition,add_mul]
    linarith only [tails,coreBound]
  · linarith only [strict]

/-- In particular the coefficient improves by one fifth for every tripod
with three arms of length at least eight thirds. -/
theorem long_tripod_fifth (T : TreeGeometry Y) (leg : Fin 3 → ℝ → Y) (hub : Y)
    (root : ∀ i, leg i 0 = hub)
    (short : ∀ i a b, dist (leg i a) (leg i b) ≤ |a-b|)
    (A : Fin 3 → ℝ) (full : ∀ i, 8/3 ≤ A i) (arm : X → Fin 3)
    (at_ w : X → ℝ) (nn : ∀ x, 0 ≤ w x) (zero : ∀ x, 0 ≤ at_ x)
    (cap : ∀ x, at_ x ≤ A (arm x)) :
    demandMass w ≤ ((∑ i, A i)-1/5)*primitive
      (metricConcentration (fun x => leg (arm x) (at_ x)) w) 1 := by
  obtain ⟨h,_⟩ := long_arm_test T leg hub root short A arm at_ w nn zero cap
    (s := 2/3) (by norm_num) (by norm_num) (fun i => Or.inr (by linarith [full i]))
  convert h using 1
  ring

end GraphBurning.TripodGain
#print axioms GraphBurning.TripodGain.long_arm_test
