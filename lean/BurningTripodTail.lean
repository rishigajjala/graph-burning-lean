import BurningTripodCompact

open Set MeasureTheory
open GraphBurning.ConcentrationReplacement GraphBurning.BudgetDiscretization
open GraphBurning.SharpConcentration GraphBurning.StarOverlap
open scoped Classical

namespace GraphBurning.TripodGain

universe u v
variable {Y : Type v} [PseudoMetricSpace Y] [Nonempty Y]

/-- If the two shorter arms have sum below 2r and total length is at
least 4r, shorten the remaining arm until the central tripod has length
2r. Its strict gain persists after covering the terminal interval. -/
theorem terminal_gain (T : TreeGeometry Y) (leg : Fin 3 → ℝ → Y) (hub : Y)
    (root : ∀ i, leg i 0=hub) (short : ∀ i x y, dist (leg i x) (leg i y) ≤ |x-y|)
    (A : Fin 3 → ℝ) (pos : ∀ i, 0<A i) {r : ℝ} (rp : 0<r)
    (short_pair : A 1+A 2<2*r) (long : 4*r≤∑ i,A i) :
    ∃ c, 0<c ∧ c < ∑ i, A i ∧ ArmTest.{u,v} leg A r c := by
  classical
  let B (i : Fin 3) := if i=0 then 2*r-A 1-A 2 else A i
  have bpos (i : Fin 3) : 0<B i := by dsimp [B]; split <;> first | linarith | exact pos _
  have cut : (∑ i,B i)=2*r := by
    simp [B,Fin.sum_univ_three]
    ring
  obtain ⟨c,cp,cl,hc⟩ := compact_exact.{u,v} T leg hub root short B bpos cut
  have sl : A 0+A 1+A 2=∑ i,A i := by simp [Fin.sum_univ_three,add_assoc]
  have length : 2*r ≤ A 0-B 0 := by dsimp [B]; linarith
  refine ⟨c+(A 0-B 0),by linarith,?_,?_⟩
  · rw [cut] at cl
    simp [B]; linarith
  intro X _ arm t w nn tn bounds
  let S := Finset.univ.filter (fun x => t x ≤ B (arm x))
  let E := Finset.univ.filter (fun x => ¬ t x ≤ B (arm x))
  let p (x : X) := leg (arm x) (t x)
  let Q := primitive (metricConcentration p w) r
  have core := restricted_test hc rp.le cp.le arm t w S nn tn (fun x hx => (Finset.mem_filter.mp hx).2)
  have tail := restricted_curve T (leg 0) (short 0) p w nn E rp length (by
    intro x hx
    have large := (Finset.mem_filter.mp hx).2
    have ai : arm x=0 := by
      by_contra ne
      have eq : B (arm x)=A (arm x) := by simp [B,ne]
      exact large (eq ▸ bounds x)
    rw [ai] at large
    refine ⟨t x,⟨(lt_of_not_ge large).le,?_⟩,?_⟩
    · simpa [←ai] using bounds x
    · simp [p,ai])
  have mass : (∑ x ∈ S, w x)+(∑ x ∈ E, w x)=demandMass w := by
    simp only [demandMass,S,E,Finset.sum_filter,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : t x ≤ B (arm x) <;> simp [h]
  change (∑ x ∈ S,w x)*r^2 ≤ c*Q at core
  change (∑ x ∈ E,w x)*r^2 ≤ (A 0-B 0)*Q at tail
  change demandMass w*r^2 ≤ (c+(A 0-B 0))*Q
  rw [←mass,add_mul,add_mul]
  exact add_le_add core tail

end GraphBurning.TripodGain
#print axioms GraphBurning.TripodGain.terminal_gain
