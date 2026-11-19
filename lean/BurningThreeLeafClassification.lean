import BurningThreeLeafRealization

open Set SimpleGraph MeasureTheory GraphBurningProbe
open GraphBurning.ConcentrationReplacement GraphBurning.BudgetDiscretization
open GraphBurning.SharpConcentration GraphBurning.StarOverlap GraphBurning.StarStability
open GraphBurning.MetricRealization
open scoped Classical

namespace GraphBurning.TripodGain

universe u v

private theorem strict_to_skew {L c : ℝ} (Lp : 0<L) (cl : c<L) :
    ∃ d, 0<d ∧ d≤1/6 ∧ ∀ (f : ℝ → ℝ) (m : ℝ), Monotone f → (∀ x,0≤f x) →
      m≤c*primitive f 1 → m≤L*(primitive f 1-d*skew f) := by
  let d := min (1/6) ((L-c)/L)
  have dp : 0<d := lt_min (by norm_num) (div_pos (sub_pos.mpr cl) Lp)
  have less : d*L ≤ L-c := (le_div_iff₀ Lp).mp (min_le_right ..)
  refine ⟨d,dp,min_le_left ..,?_⟩
  intro f m hm fn bound
  have nonneg {s : ℝ} (hs : 0≤s) : 0≤primitive f s :=
    intervalIntegral.integral_nonneg hs (fun t _ => fn t)
  have skew_le : skew f ≤ primitive f 1 := by
    unfold skew J
    rw [←primitive_sub (fun _ _ => hm.intervalIntegrable) (1/2) 1]
    change primitive f 1-primitive f (1/2)-primitive f (1/2)≤primitive f 1
    linarith only [nonneg (s := 1/2) (by norm_num)]
  have a := mul_le_mul_of_nonneg_left skew_le (mul_nonneg Lp.le dp.le)
  have b := mul_le_mul_of_nonneg_right less (nonneg (s := 1) (by norm_num))
  linarith only [a,b,bound]

/-- All positive weighted finite trees with three leaves and total length
at least two pass a strictly improved skew test on their actual continuous
realization. The single parameter works for every finite site set and
every nonnegative distribution of demand. -/
theorem weighted_three_leaf_skew {V : Type v} [Fintype V] {G : SimpleGraph V} (tree : G.IsTree)
    (three : leafCount G=3) (base : V) (w : Sym2 V → ℝ) (pos : ∀ e∈G.edgeSet,0<w e)
    (length : 2≤∑ e∈G.edgeFinset,w e) :
    let Y := Space (weightedSegments tree base w (fun e he => (pos e he).le))
    let L := ∑ e∈G.edgeFinset,w e
    ∃ d, 0<d ∧ d≤1/6 ∧ ∀ {X : Type u} [Fintype X] (point : X → Y) (mass : X → ℝ),
      (∀ x,0≤mass x) →
      demandMass mass ≤ L*(primitive (metricConcentration point mass) 1-d*skew (metricConcentration point mass)) := by
  classical
  let R := weightedSegments tree base w (fun e he => (pos e he).le)
  letI : Nonempty (Space R) := ⟨vertex R base⟩
  obtain ⟨A,leg,hub,positive,ab,bc,sumA,root,short,full⟩ := three_leaf_chart tree three base w pos
  let L := ∑ e∈G.edgeFinset,w e
  have lp : 0<L := by dsimp [L]; linarith
  have sites {X : Type u} (point : X → Space R) :
      ∃ (arm : X → Fin 3) (t : X → ℝ), (∀ x, 0≤t x) ∧ (∀ x,t x≤A (arm x)) ∧ (∀ x,leg (arm x) (t x)=point x) := by
    choose arm t tn cap eq using (fun x => full (point x))
    exact ⟨arm,t,tn,cap,eq⟩
  by_cases unit_ : A 0=1 ∧ A 1=1 ∧ A 2=1
  · have a1 (i : Fin 3) : A i=1 := by fin_cases i <;> aesop
    have l3 : L=3 := by rw [←show ∑ i,A i=L from sumA,Fin.sum_univ_three]; norm_num [a1]
    refine ⟨1/6,by norm_num,le_rfl,?_⟩
    intro X _ p m nn
    obtain ⟨arm,t,tn,cap,eq⟩ := sites p
    have h := unit_star_skew (show 3≤Fintype.card (Fin 3) by decide) leg hub root short
      arm t m nn tn (fun x => (cap x).trans_eq (a1 _))
    rw [show (fun x => leg (arm x) (t x))=p from funext eq] at h
    change demandMass m ≤ L*(primitive (metricConcentration p m) 1-(1/6)*skew (metricConcentration p m))
    rw [l3]; norm_num at h ⊢; linarith only [h]
  · obtain ⟨c,cn,cl,ct⟩ := all_tripods.{u,v} (space_geometry R) leg hub root short A positive ab bc
      (r := 1) zero_lt_one (by rw [sumA]; simpa using length) unit_
    have ls : c<L := cl.trans_eq sumA
    obtain ⟨d,dp,cap,test⟩ := strict_to_skew lp ls
    refine ⟨d,dp,cap,?_⟩
    intro X _ p m nn
    obtain ⟨arm,t,tn,upper,eq⟩ := sites p
    have coef := ct arm t m nn tn upper
    rw [show (fun x => leg (arm x) (t x))=p from funext eq] at coef
    apply test _ _ (metricConcentration_mono p m nn) _ (by simpa using coef)
    intro r
    obtain ⟨z,h⟩ := metricConcentration_attained p m r
    rw [←h]
    exact Finset.sum_nonneg (fun x _ => nn x)

end GraphBurning.TripodGain
#print axioms GraphBurning.TripodGain.weighted_three_leaf_skew
