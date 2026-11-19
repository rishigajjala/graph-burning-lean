import BurningTripodBandTest

open Set MeasureTheory
open GraphBurning.ConcentrationReplacement GraphBurning.BudgetDiscretization
open GraphBurning.StarOverlap
open scoped Classical

namespace GraphBurning.TripodGain

universe u v
variable {Y : Type v} [PseudoMetricSpace Y] [Nonempty Y]

/-- A stage describes one entire annulus of available radii, with a
strict hub surplus on that annulus. The constants are uniform over
all finite choices of demand sites and weights. -/
structure Stage (Y : Type v) [PseudoMetricSpace Y] (a b h s r δ ε : ℝ) : Prop where
  apply : ∀ {X : Type u} [Fintype X] (γ : ℝ → Y) (_ : ∀ x y, dist (γ x) (γ y) ≤ |x-y|)
    (p : X → Y) (w : X → ℝ) (_ : ∀ x, 0 ≤ w x) (D E : Finset X), Disjoint D E →
    (∀ x ∈ D, p x ∈ γ '' Icc a b) → (∀ x ∈ E, dist (γ h) (p x) ≤ δ) →
    (∑ x ∈ D, w x)*(r^2-s^2)+ε*(∑ x ∈ E, w x) ≤
      (b-a)*(primitive (metricConcentration p w) r-primitive (metricConcentration p w) s)

theorem stage_exists (Y : Type v) [PseudoMetricSpace Y] [Nonempty Y]
    {a b h r : ℝ} (left : a<h) (right : h<b) (pos : 0<r) (span : 2*r ≤ b-a) :
    ∃ s δ ε : ℝ, 0 ≤ s ∧ s ≤ r/2 ∧ (2*r<b-a → 0<s) ∧ 0<δ ∧ 0<ε ∧ Stage.{u,v} Y a b h s r δ ε := by
  obtain ⟨s,sn,sbound,sp,T,hT,len⟩ :
      ∃ s, 0 ≤ s ∧ s ≤ r/2 ∧ (2*r<b-a → 0<s) ∧ ∃ T : List Tile,
        AffineBand s r T ∧ (T.length:ℝ)*(s+r)=b-a := by
    rcases lt_or_eq_of_le span with strict|eq
    · obtain ⟨s,sp,sb,T,B,len⟩ := next_scale pos strict
      exact ⟨s,sp.le,sb,fun _ => sp,T,B,len⟩
    · obtain ⟨T,card,B⟩ := affine_band_of_count (s := 0) pos 2 le_rfl
      exact ⟨0,le_rfl,by linarith,fun h => (lt_irrefl _ (eq ▸ h)).elim,T,B,by simp [card]; linarith⟩
  have count : 0 < T.length := by
    by_contra! hz
    have eq : T.length=0 := by omega
    rw [eq] at len
    simp only [Nat.cast_zero,zero_mul] at len
    linarith
  obtain ⟨δ,ε,dp,ep,law⟩ := band_hub_gain.{u,v} (Y := Y) hT sn (by linarith) count left
    (show h<a+T.length*(s+r) by linarith)
  refine ⟨s,δ,ε,sn,sbound,sp,dp,ep,⟨?_⟩⟩
  intro X _ γ hs p w nn D E disj cover near
  have eq : a+T.length*(s+r)=b := by linarith
  have law' := law γ hs p w nn D E disj (by simpa [eq] using cover) near
  simpa [len] using law'

/-- The part of a stage required when descending the longest pair path. -/
def Ordinary (Y : Type v) [PseudoMetricSpace Y] (a b s r : ℝ) : Prop :=
  ∀ {X : Type u} [Fintype X] (γ : ℝ → Y) (_ : ∀ x y, dist (γ x) (γ y) ≤ |x-y|)
    (p : X → Y) (w : X → ℝ) (_ : ∀ x, 0 ≤ w x) (D : Finset X),
    (∀ x ∈ D, p x ∈ γ '' Icc a b) →
    (∑ x ∈ D, w x)*(r^2-s^2) ≤
      (b-a)*(primitive (metricConcentration p w) r-primitive (metricConcentration p w) s)

omit [Nonempty Y] in
theorem Stage.ordinary {a b h s r δ ε : ℝ} (S : Stage.{u,v} Y a b h s r δ ε) :
    Ordinary.{u,v} Y a b s r := by
  intro X _ γ hs p w nn D path
  simpa using S.apply γ hs p w nn D ∅ (by simp) path (by simp)

omit [Nonempty Y] in
theorem Ordinary.trans {a b s t r : ℝ} (low : Ordinary.{u,v} Y a b s t)
    (high : Ordinary.{u,v} Y a b t r) : Ordinary.{u,v} Y a b s r := by
  intro X _ γ hs p w nn D path
  linarith only [high γ hs p w nn D path,low γ hs p w nn D path]

/-- Repeated exact band tilings reach a positive radius at most any
prescribed target after finitely many stages, retaining the sharp cost
on all intervening radii. -/
theorem descend (Y : Type v) [PseudoMetricSpace Y] [Nonempty Y] {a b h r cap : ℝ}
    (left : a<h) (right : h<b) (rp : 0<r) (span : 2*r<b-a) (cap_pos : 0<cap) :
    ∃ s, 0<s ∧ s≤cap ∧ Ordinary.{u,v} Y a b s r := by
  suffices all : ∀ n : ℕ, ∀ R : ℝ, 0<R → 2*R<b-a → R≤(n:ℝ)*cap →
      ∃ s, 0<s ∧ s≤cap ∧ Ordinary.{u,v} Y a b s R by
    obtain ⟨n,hn⟩ := exists_nat_ge (r/cap)
    exact all n r rp span ((div_le_iff₀ cap_pos).mp hn)
  intro n
  induction n with
  | zero =>
    intro R hp _ hb; simp at hb; linarith
  | succ n ih =>
    intro R hp hspan hb
    by_cases hit : R≤cap
    · exact ⟨R,hp,hit,by intro X _ γ hs p w nn D hx; simp⟩
    obtain ⟨s,δ,ε,sn,sh,spos,_,_,S⟩ := stage_exists.{u,v} Y left right hp hspan.le
    have np : 1 ≤ n := by
      by_contra! hz
      have eq : n=0 := by omega
      subst n; simp at hb; linarith
    have less := mul_le_mul_of_nonneg_right (show (1:ℝ)≤n by exact_mod_cast np) cap_pos.le
    simp only [Nat.cast_succ,add_mul,one_mul] at hb
    obtain ⟨t,tp,tcap,H⟩ := ih s (spos hspan) (by linarith) (by linarith)
    exact ⟨t,tp,tcap,H.trans S.ordinary⟩

/-- On the two unmarked paths the rest of the radius budget comes from
ordinary sharpness below the chosen lower scale. -/
theorem Stage.complete {a b h s r δ ε : ℝ} (S : Stage.{u,v} Y a b h s r δ ε)
    (T : TreeGeometry Y) (sn : 0 ≤ s) (span : 2*s ≤ b-a)
    {X : Type u} [Fintype X] (γ : ℝ → Y) (short : ∀ x y, dist (γ x) (γ y) ≤ |x-y|)
    (p : X → Y) (w : X → ℝ) (nn : ∀ x, 0≤w x) (D E : Finset X) (disj : Disjoint D E)
    (path : ∀ x ∈ D, p x ∈ γ '' Icc a b) (near : ∀ x ∈ E, dist (γ h) (p x) ≤ δ) :
    (∑ x ∈ D, w x)*r^2+ε*(∑ x ∈ E, w x) ≤ (b-a)*primitive (metricConcentration p w) r := by
  have band := S.apply γ short p w nn D E disj path near
  rcases lt_or_eq_of_le sn with sp|rfl
  · have lower := restricted_curve T γ short p w nn D sp span path
    linarith only [band,lower]
  · simpa [primitive] using band

end GraphBurning.TripodGain
#print axioms GraphBurning.TripodGain.descend
