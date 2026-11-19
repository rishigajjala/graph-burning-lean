import BurningTripodSplit
import BurningScaleGain

open Set MeasureTheory
open GraphBurning.ConcentrationReplacement GraphBurning.BudgetDiscretization
open GraphBurning.SharpConcentration GraphBurning.StarOverlap
open scoped Classical

namespace GraphBurning.TripodGain

universe u v
variable {Y : Type v} [PseudoMetricSpace Y] [Nonempty Y]

/-- Every normalized positive tripod has a strictly smaller uniform
coefficient than its length, with the sole possible exception of the
tripod whose three arms all equal the available radius. -/
theorem all_tripods (T : TreeGeometry Y) (leg : Fin 3 → ℝ → Y) (hub : Y)
    (root : ∀ i, leg i 0=hub) (short : ∀ i x y, dist (leg i x) (leg i y) ≤ |x-y|)
    (A : Fin 3 → ℝ) (positive : ∀ i, 0<A i) (ab : A 1≤A 0) (bc : A 2≤A 1)
    {r : ℝ} (rp : 0<r) (scale : 2*r≤∑ i,A i) (nonunit : ¬(A 0=r ∧ A 1=r ∧ A 2=r)) :
    ∃ c, 0≤c ∧ c<∑ i,A i ∧ ArmTest.{u,v} leg A r c := by
  classical
  let L := ∑ i,A i
  have lp : 0<L := by change 0<∑ i,A i; linarith
  by_cases top : A 0+A 1<2*r
  · let s := (A 0+A 1)/2
    have sp : 0<s := by dsimp [s]; linarith [positive 0,positive 1]
    obtain ⟨c,cp,cl,ct⟩ := compact_tripod.{u,v} T leg hub root short A positive sp
      (show s<r by dsimp [s]; linarith) scale
      (by intro i; fin_cases i <;> dsimp [s] <;> linarith [positive 0,positive 1])
      (by intro i j ne; fin_cases i <;> fin_cases j <;> first | exact (ne rfl).elim | dsimp [s]; linarith)
    exact ⟨c,cp.le,cl,ct⟩
  by_cases long : 2*r≤A 1+A 2
  · have mark : 2*r<A 0+A 1 := by
      by_contra! eq
      exact nonunit ⟨by linarith,by linarith,by linarith⟩
    obtain ⟨c,cp,cl,ct⟩ := unequal_tripod_scaled.{u,v} T leg hub root short A positive rp mark long
      (show 2*r≤A 2+A 0 by linarith)
    exact ⟨c,cp.le,cl,ct⟩
  by_cases enough : 4*r≤L
  · obtain ⟨c,cp,cl,ct⟩ := terminal_gain.{u,v} T leg hub root short A positive rp (lt_of_not_ge long) enough
    exact ⟨c,cp.le,cl,ct⟩
  rcases lt_or_eq_of_le scale with strict|eq
  · obtain ⟨cut,b,half,cutmax,bn,bcap,bcut,local_⟩ := tripod_local.{u,v} T leg hub root short A positive
    change cut≤max (L/2) (A 1+A 2) at cutmax
    have ct : cut/2<r := by
      have hi : max (L/2) (A 1+A 2)<2*r := max_lt (by linarith) (lt_of_not_ge long)
      linarith
    obtain ⟨s,sp,sc,k,kp,tr⟩ := positive_scale_transfer lp bn bcap bcut ct strict
    have sr : s<r := sc.trans_lt ct
    obtain ⟨d,_,dl,ds⟩ : ∃ d, 0<d ∧ d<L ∧ ArmTest.{u,v} leg A s d := by
      by_cases branch : 2*s≤A 1+A 2
      · exact unequal_tripod_scaled.{u,v} T leg hub root short A positive sp
          (by linarith) branch (by linarith)
      · have cspan : 4*s≤L := by
          rcases max_cases (L/2) (A 1+A 2) with l|rr
          · linarith only [l.1,cutmax,sc]
          · linarith only [rr.1,cutmax,sc,lt_of_not_ge branch]
        exact terminal_gain.{u,v} T leg hub root short A positive sp (lt_of_not_ge branch) cspan
    obtain ⟨c,cn,cl,apply_⟩ := tr.improved_coefficient lp sp sc kp dl
    refine ⟨c,cn,cl,?_⟩
    intro X _ arm t w nn tn bound
    let p (x : X) := leg (arm x) (t x)
    let f := metricConcentration p w
    have baseline (q : ℝ) (qp : 0<q) (cq : q≤cut/2) : 0≤defect L (demandMass w) f q := by
      apply sub_nonneg.mpr
      exact tripod_sharp T leg hub root short A positive arm t w nn tn bound qp (by linarith)
    exact apply_ (demandMass w) (Finset.sum_nonneg fun x _ => nn x) f (metricConcentration_mono p w nn)
      (local_ arm t w nn tn bound) baseline (ds arm t w nn tn bound)
  · obtain ⟨c,cp,cl,ct⟩ := compact_exact.{u,v} T leg hub root short A positive eq.symm
    exact ⟨c,cp.le,cl,ct⟩

end GraphBurning.TripodGain
#print axioms GraphBurning.TripodGain.all_tripods
