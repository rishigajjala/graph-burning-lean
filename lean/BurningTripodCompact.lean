import BurningTripodModel

open Set MeasureTheory
open GraphBurning.ConcentrationReplacement GraphBurning.BudgetDiscretization
open GraphBurning.SharpConcentration GraphBurning.StarOverlap GraphBurning.FiniteTreeDemand
open scoped Classical

namespace GraphBurning.TripodGain

universe u v
variable {Y : Type v} [PseudoMetricSpace Y] [Nonempty Y]

/-- The coefficient is common to all finite configurations of demand sites. -/
def ArmTest (leg : Fin 3 → ℝ → Y) (A : Fin 3 → ℝ) (r c : ℝ) : Prop :=
  ∀ {X : Type u} [Fintype X] (arm : X → Fin 3) (t w : X → ℝ),
    (∀ x, 0≤w x) → (∀ x, 0≤t x) → (∀ x, t x≤A (arm x)) →
    demandMass w*r^2 ≤ c*primitive (metricConcentration (fun x => leg (arm x) (t x)) w) r

theorem restricted_test {leg : Fin 3 → ℝ → Y} {A : Fin 3 → ℝ} {r c : ℝ}
    (H : ArmTest.{u,v} leg A r c) (rr : 0≤r) (cn : 0≤c)
    {X : Type u} [Fintype X] (arm : X → Fin 3) (t w : X → ℝ) (S : Finset X)
    (nn : ∀ x, 0≤w x) (tn : ∀ x, 0≤t x) (bound : ∀ x∈S, t x≤A (arm x)) :
    (∑ x ∈ S, w x)*r^2 ≤ c*primitive (metricConcentration (fun x => leg (arm x) (t x)) w) r := by
  classical
  let p (x : X) := leg (arm x) (t x)
  let q (x : S) := p x.val
  let v (x : S) := w x.val
  have vn (x : S) : 0≤v x := nn _
  have cmp (a : ℝ) : metricConcentration q v a ≤ metricConcentration p w a := by
    obtain ⟨z,hz⟩ := metricConcentration_attained q v a
    rw [←hz]
    apply le_trans (b := metricBallMass p w a z)
    · unfold metricBallMass
      rw [Finset.sum_filter,Finset.sum_filter]
      change (∑ x : S, (fun x : X => if dist z (p x)≤a then w x else 0) x.val) ≤ _
      rw [Finset.sum_coe_sort S (fun x => if dist z (p x)≤a then w x else 0)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun x _ _ => by split <;> simp [nn])
    · apply le_csSup _ (Set.mem_range_self z)
      use ∑ x, w x
      rintro _ ⟨y,rfl⟩
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) (fun x _ _ => nn x)
  have low := H (fun x : S => arm x.val) (fun x => t x.val) v vn (fun x => tn _) (fun x => bound _ x.property)
  change demandMass v*r^2 ≤ c*primitive (metricConcentration q v) r at low
  have m : demandMass v = ∑ x∈S, w x := Finset.sum_coe_sort S w
  rw [m] at low
  exact low.trans (mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on rr
    (metricConcentration_mono q v vn).intervalIntegrable (metricConcentration_mono p w nn).intervalIntegrable
    (fun s _ => cmp s)) cn)

/-- When all pairwise arm diameters fit below 2r, the single-ball band
above the covering radius makes the coefficient strictly smaller than
the length. No fixed finite support is needed. -/
theorem compact_tripod (T : TreeGeometry Y) (leg : Fin 3 → ℝ → Y) (hub : Y)
    (root : ∀ i, leg i 0=hub) (short : ∀ i x y, dist (leg i x) (leg i y) ≤ |x-y|)
    (A : Fin 3 → ℝ) (pos : ∀ i, 0<A i) {s r : ℝ} (sp : 0<s) (sr : s<r)
    (span : 2*r ≤ ∑ i, A i) (single : ∀ i, A i ≤ 2*s)
    (pair : ∀ i j, i≠j → A i+A j ≤ 2*s) :
    ∃ c, 0<c ∧ c < ∑ i, A i ∧ ArmTest.{u,v} leg A r c := by
  let L := ∑ i, A i
  let den := s^2+L*(r-s)
  have lp : 0<L := by change 0<∑ i,A i; linarith
  have dp : 0<den := by dsimp [den]; positivity
  have upper : r^2 < den := by
    have gap := mul_pos (sub_pos.mpr sr) (show 0<L-r-s by dsimp [L]; linarith)
    dsimp [den]
    linarith
  have rp := sp.trans sr
  refine ⟨L*r^2/den,by positivity,?_,?_⟩
  · apply (div_lt_iff₀ dp).mpr
    exact mul_lt_mul_of_pos_left upper lp
  intro X _ arm t w nn tn bound
  let p (x : X) := leg (arm x) (t x)
  have fit : Fits p s Finset.univ := by
    intro x _ y _
    by_cases eq : arm x=arm y
    · have b := bound x
      rw [eq] at b
      have ab : |t x-t y| ≤ 2*s := abs_le.mpr ⟨by linarith [bound y,single (arm y),tn x],
        by linarith [b,single (arm y),tn y]⟩
      simpa [p,eq] using (short (arm y) (t x) (t y)).trans ab
    · have root_dist (x : X) : dist hub (p x) ≤ t x := by
        have h := short (arm x) 0 (t x)
        rw [root] at h
        simpa [p,abs_of_nonneg (tn x)] using h
      have tri := dist_triangle (p x) hub (p y)
      rw [dist_comm (p x) hub] at tri
      linarith [root_dist x,root_dist y,bound x,bound y,pair _ _ eq]
  obtain ⟨z,zcover⟩ := (fits_iff_exists_ball T p sp.le Finset.univ).mp fit
  have band := single_interval_average (fun _ _ => (metricConcentration_mono p w nn).intervalIntegrable) sr.le
    (fun R hR => cover_mass_one p w nn R z (fun x _ => (zcover x (Finset.mem_univ _)).trans hR))
  have below := tripod_sharp T leg hub root short A pos arm t w nn tn bound sp (by linarith)
  let Q := primitive (metricConcentration p w)
  change demandMass w*s^2 ≤ L*Q s at below
  change demandMass w*(r-s) ≤ Q r-Q s at band
  have total := add_le_add below (mul_le_mul_of_nonneg_left band lp.le)
  change demandMass w*r^2 ≤ (L*r^2/den)*Q r
  rw [div_mul_eq_mul_div,le_div_iff₀ dp]
  have eq : demandMass w*den ≤ L*Q r := by dsimp [den]; linarith only [total]
  have m := mul_le_mul_of_nonneg_right eq (sq_nonneg r)
  linarith only [m]

/-- A positive tripod whose total length is exactly 2r always fits the
compact case because each pair of arms omits a positive third arm. -/
theorem compact_exact (T : TreeGeometry Y) (leg : Fin 3 → ℝ → Y) (hub : Y)
    (root : ∀ i, leg i 0=hub) (short : ∀ i x y, dist (leg i x) (leg i y) ≤ |x-y|)
    (A : Fin 3 → ℝ) (pos : ∀ i, 0<A i) {r : ℝ} (span : ∑ i,A i=2*r) :
    ∃ c, 0<c ∧ c < ∑ i, A i ∧ ArmTest.{u,v} leg A r c := by
  let m := min (A 0) (min (A 1) (A 2))
  have mp : 0<m := lt_min (pos 0) (lt_min (pos 1) (pos 2))
  have lm (i : Fin 3) : m ≤ A i := by
    fin_cases i
    · exact min_le_left .. 
    · exact (min_le_right ..).trans (min_le_left ..)
    · exact (min_le_right ..).trans (min_le_right ..)
  have len : A 0+A 1+A 2=2*r := by simpa [Fin.sum_univ_three,add_assoc] using span
  let s := (2*r-m)/2
  have sp : 0<s := by dsimp [s]; linarith [lm 0,pos 1,pos 2]
  apply compact_tripod T leg hub root short A pos sp (by dsimp [s]; linarith) span.ge
  · intro i
    fin_cases i <;> dsimp [s] <;> linarith [lm 0,lm 1,lm 2,pos 0,pos 1,pos 2]
  · intro i j ne
    fin_cases i <;> fin_cases j <;> first | exact (ne rfl).elim | dsimp [s]; linarith [lm 0,lm 1,lm 2]

end GraphBurning.TripodGain
#print axioms GraphBurning.TripodGain.compact_exact
