import BurningThreeLeafClassification
import BurningBandTests

open Set SimpleGraph MeasureTheory GraphBurningProbe
open GraphBurning.ConcentrationReplacement GraphBurning.BudgetDiscretization
open GraphBurning.SharpConcentration GraphBurning.StarOverlap GraphBurning.StarStability
open GraphBurning.MetricRealization
open scoped Classical

namespace GraphBurning.TripodGain

universe v

/-- At every feasible positive cutoff, a positive weighted tree with three leaves
has a positive skew parameter common to all finite demand distributions. -/
theorem weighted_three_leaf_skew_scaled {V : Type v} [Fintype V] {G : SimpleGraph V}
    (tree : G.IsTree) (three : leafCount G=3) (base : V)
    (w : Sym2 V → ℝ) (pos : ∀ e∈G.edgeSet,0<w e) {r : ℝ} (rp : 0<r)
    (length : 2*r≤∑ e∈G.edgeFinset,w e) :
    let Y := Space (weightedSegments tree base w (fun e he => (pos e he).le))
    let L := ∑ e∈G.edgeFinset,w e
    ∃ d, 0<d ∧ d≤1 ∧ BandTests.Skew Y r L d := by
  classical
  let R := weightedSegments tree base w (fun e he => (pos e he).le)
  letI : Nonempty (Space R) := ⟨vertex R base⟩
  obtain ⟨A,leg,hub,positive,ab,bc,sumA,root,short,full⟩ := three_leaf_chart tree three base w pos
  let L := ∑ e∈G.edgeFinset,w e
  have sites {X : Type v} (point : X → Space R) :
      ∃ (arm : X → Fin 3) (t : X → ℝ), (∀ x, 0≤t x) ∧ (∀ x,t x≤A (arm x)) ∧ (∀ x,leg (arm x) (t x)=point x) := by
    choose arm t tn cap eq using (fun x => full (point x))
    exact ⟨arm,t,tn,cap,eq⟩
  by_cases unit_ : A 0=r ∧ A 1=r ∧ A 2=r
  · have er (i : Fin 3) : A i=r := by fin_cases i <;> aesop
    have l3 : L=3*r := by rw [←show ∑ i,A i=L from sumA,Fin.sum_univ_three]; simp only [er]; ring
    refine ⟨1/6,by norm_num,by norm_num,BandTests.skew_iff.mpr ?_⟩
    intro X _ p m nn
    obtain ⟨arm,t,tn,cap,eq⟩ := sites p
    have h := equilateral_star_skew rp (show 3≤Fintype.card (Fin 3) by decide) leg hub root short
      arm t m nn tn (fun x => (cap x).trans_eq (er _))
    rw [show (fun x => leg (arm x) (t x))=p from funext eq] at h
    change demandMass m*r^2 ≤ L*(_-(1/6)*_)
    rw [l3]
    norm_num at h ⊢
    linarith only [h]
  · obtain ⟨c,cn,cl,ct⟩ := all_tripods.{v,v} (space_geometry R) leg hub root short A positive ab bc
      rp (by rw [sumA]; exact length) unit_
    apply BandTests.skew_of_improved rp
    refine ⟨c,cn,cl.trans_eq sumA,BandTests.ordinary_iff.mpr ?_⟩
    intro X _ p m nn
    obtain ⟨arm,t,tn,upper,eq⟩ := sites p
    have coef := ct arm t m nn tn upper
    rwa [show (fun x => leg (arm x) (t x))=p from funext eq] at coef

end GraphBurning.TripodGain

#print axioms GraphBurning.TripodGain.weighted_three_leaf_skew_scaled
