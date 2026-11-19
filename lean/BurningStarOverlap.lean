import BurningBudgetDiscretization
import Mathlib.Tactic

open GraphBurning.BudgetDiscretization
open scoped BigOperators

namespace GraphBurning.StarOverlap

variable {Y : Type*} [PseudoMetricSpace Y]

/-- The two metric properties of a real tree used in the overlap argument.
The segment assumption only asks for one point at each prescribed distance. -/
structure TreeGeometry (Y : Type*) [PseudoMetricSpace Y] : Prop where
  split : ∀ x y : Y, ∀ u : ℝ, 0 ≤ u → u ≤ dist x y →
    ∃ z : Y, dist x z = u ∧ dist z y = dist x y-u
  four_point : ∀ a b c d : Y, dist a b + dist c d ≤
    max (dist a c + dist b d) (dist a d + dist b c)

/-- The point of a ball nearest the basepoint belongs to every intersecting
ball whose nearest point is no deeper. The score is distance to the center
minus radius, allowing negative scores for balls containing the basepoint. -/
theorem ball_gate (tree : TreeGeometry Y) (base a : Y) {R : ℝ} (hR : 0 ≤ R) :
    ∃ z : Y, dist z a ≤ R ∧ ∀ b : Y, ∀ S : ℝ,
      dist base b-S ≤ dist base a-R → dist a b ≤ R+S → dist z b ≤ S := by
  by_cases h : dist base a ≤ R
  · refine ⟨base, h, ?_⟩
    intro b S score _
    linarith
  · have cap : R ≤ dist a base := by rw [dist_comm a base]; exact (lt_of_not_ge h).le
    obtain ⟨z, za, zb⟩ := tree.split a base R hR cap
    refine ⟨z, by simpa [dist_comm z a] using za.le, ?_⟩
    intro b S score meet
    have f := tree.four_point z b a base
    rw [dist_comm z a, za, zb, dist_comm b base, dist_comm b a, dist_comm a base] at f
    have h₁ : R+dist base b ≤ S+dist base a := by linarith
    have h₂ : dist base a-R+dist a b ≤ S+dist base a := by linarith
    linarith [(max_le h₁ h₂).trans' f]

/-- For any two intersecting balls specified by center distance, the
interpolating point nearest the second center and still in the first
ball is at distance at most max(0,d−R) from the second center. -/
private theorem pair_center (tree : TreeGeometry Y) (a b : Y) {R : ℝ} (hR : 0 ≤ R) :
    ∃ z : Y, dist z a ≤ R ∧ dist z b ≤ max 0 (dist a b-R) := by
  by_cases h : dist a b ≤ R
  · exact ⟨b, by simpa [dist_comm b a] using h, by simp⟩
  · obtain ⟨z,ha,hb⟩ := tree.split a b R hR (le_of_not_ge h)
    exact ⟨z, by simpa [dist_comm z a] using ha.le, hb.le.trans (le_max_right _ _)⟩

variable {I : Type*} [Fintype I] {X : I → Type*} [∀ i, Fintype (X i)]

/-- A demand in terminal i is eligible to accompany the whole of terminal j
when the path via their two roots fits in the diameter of the ball. -/
def Eligible (o : I → Y) (H : I → ℝ) (point : (Σ i, X i) → Y) (r : ℝ)
    (i j : I) (x : X i) : Prop :=
  dist (o i) (o j) + H j + dist (o i) (point ⟨i,x⟩) ≤ 2*r

open Classical in
noncomputable def activeMass (o : I → Y) (H : I → ℝ) (point : (Σ i, X i) → Y)
    (w : ∀ i, X i → ℝ) (r : ℝ) (i j : I) : ℝ :=
  ∑ x, if Eligible o H point r i j x then w i x else 0

omit [Fintype I] [∀ i, Fintype (X i)] in
/-- One center for a chosen pair of terminals. -/
private theorem pair_witness (tree : TreeGeometry Y) (o : I → Y) (H : I → ℝ)
    (point : (Σ i, X i) → Y) {r : ℝ} (small : ∀ i, H i ≤ r)
    (height : ∀ i x, dist (o i) (point ⟨i,x⟩) ≤ H i) (i j : I) :
    ∃ z : Y, (∀ x, dist z (point ⟨j,x⟩) ≤ r) ∧
      ∀ x, Eligible o H point r i j x → dist z (point ⟨i,x⟩) ≤ r := by
  obtain ⟨z,hj,hi⟩ := pair_center tree (o j) (o i) (sub_nonneg.mpr (small j))
  refine ⟨z, fun x => (dist_triangle _ (o j) _).trans (by linarith [height j x]), ?_⟩
  intro x hx
  unfold Eligible at hx
  have h₁ : 0 ≤ r-dist (o i) (point ⟨i,x⟩) := by linarith [height i x, small i]
  rw [dist_comm (o j) (o i)] at hi
  have h₂ : dist (o i) (o j)-(r-H j) ≤ r-dist (o i) (point ⟨i,x⟩) := by linarith
  exact (dist_triangle _ (o i) _).trans (by linarith [hi.trans (max_le h₁ h₂)])

omit [∀ i, Fintype (X i)] in
/-- One terminal and one center simultaneously collect every eligible demand
from all the other terminals. This includes both neighbors of a cyclic order. -/
theorem simultaneous_witness [Nonempty I] (tree : TreeGeometry Y) (base : Y)
    (o : I → Y) (H : I → ℝ) (point : (Σ i, X i) → Y) {r : ℝ}
    (small : ∀ i, H i ≤ r) (height : ∀ i x, dist (o i) (point ⟨i,x⟩) ≤ H i) :
    ∃ j : I, ∃ z : Y, (∀ x, dist z (point ⟨j,x⟩) ≤ r) ∧
      ∀ i x, Eligible o H point r i j x → dist z (point ⟨i,x⟩) ≤ r := by
  classical
  obtain ⟨j, _, score⟩ := Finset.exists_max_image Finset.univ
    (fun i => dist base (o i)-(r-H i)) Finset.univ_nonempty
  obtain ⟨z, hz, gate⟩ := ball_gate tree base (o j) (sub_nonneg.mpr (small j))
  refine ⟨j, z, fun x => (dist_triangle _ (o j) _).trans (by linarith [height j x]), ?_⟩
  intro i x hx
  unfold Eligible at hx
  have score' := score i (Finset.mem_univ i)
  have near := gate (o i) (r-dist (o i) (point ⟨i,x⟩))
    (by linarith [height i x]) (by rw [dist_comm (o j) (o i)]; linarith)
  exact (dist_triangle _ (o i) _).trans (by linarith)

/-- Convert a simultaneous ball witness to mass with normalized global
weights. The terminal distributions each have mass one. -/
private theorem mass_of_witness [Nonempty I] (o : I → Y) (H : I → ℝ)
    (point : (Σ i, X i) → Y) (w : ∀ i, X i → ℝ)
    (hw : ∀ i x, 0 ≤ w i x) (unit : ∀ i, ∑ x, w i x = 1)
    (r : ℝ) (j : I) (s : Finset I) (hj : j ∉ s) (z : Y)
    (full : ∀ x, dist z (point ⟨j,x⟩) ≤ r)
    (active : ∀ i ∈ s, ∀ x, Eligible o H point r i j x → dist z (point ⟨i,x⟩) ≤ r) :
    let p : ℝ := Fintype.card I
    1 + ∑ i ∈ s, activeMass o H point w r i j ≤
      p * metricConcentration point (fun v => w v.1 v.2/p) r := by
  classical
  let p : ℝ := Fintype.card I
  have hp : 0 < p := Nat.cast_pos.mpr Fintype.card_pos
  let part (i : I) := ∑ x : X i, if dist z (point ⟨i,x⟩) ≤ r then w i x else 0
  have pn (i : I) : 0 ≤ part i := Finset.sum_nonneg fun x _ => by
    split <;> first | exact hw _ _ | exact le_rfl
  have pj : part j = 1 := by simp [part, full, unit]
  have step (i : I) (hi : i ∈ s) : activeMass o H point w r i j ≤ part i := by
    apply Finset.sum_le_sum
    intro x _
    by_cases hx : Eligible o H point r i j x
    · simp [hx, active i hi x hx]
    · simp only [if_neg hx]
      split <;> first | exact hw _ _ | exact le_rfl
  have total : (∑ i, part i) = metricBallMass point (fun v => w v.1 v.2) r z := by
    simp [part, metricBallMass, Finset.sum_filter, Fintype.sum_sigma]
  have ball : metricBallMass point (fun v => w v.1 v.2) r z ≤
      metricConcentration point (fun v => w v.1 v.2) r := by
    apply le_csSup _ (Set.mem_range_self z)
    use ∑ v : Σ i, X i, w v.1 v.2
    rintro _ ⟨c, rfl⟩
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun x _ _ => hw _ _)
  letI : Nonempty Y := ⟨z⟩
  have scale := metricConcentration_mul point (fun v => w v.1 v.2/p) r p hp.le
  have he : (fun v : Σ i, X i => p*(w v.1 v.2/p)) = (fun v => w v.1 v.2) := by
    funext v; field_simp
  rw [he] at scale
  change _ ≤ p * metricConcentration point (fun v => w v.1 v.2/p) r
  rw [← scale]
  calc
    _ ≤ part j + ∑ i ∈ s, part i := add_le_add (by rw [pj]) (Finset.sum_le_sum step)
    _ = ∑ i ∈ insert j s, part i := (Finset.sum_insert hj).symm
    _ ≤ ∑ i, part i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => pn i)
    _ ≤ _ := total.le.trans ball

/-- The two incoming directions at the selected terminal together cost
only one copy of the excess concentration. Every remaining direction
costs at most one. The strict geometry of a cyclic order is only used
through the distinctness of its two neighbors. -/
theorem directed_terminal_overlap [Nonempty I] (tree : TreeGeometry Y) (base : Y)
    (o : I → Y) (H : I → ℝ) (point : (Σ i, X i) → Y) (w : ∀ i, X i → ℝ)
    (hw : ∀ i x, 0 ≤ w i x) (unit : ∀ i, ∑ x, w i x = 1)
    {r : ℝ} (small : ∀ i, H i ≤ r) (height : ∀ i x, dist (o i) (point ⟨i,x⟩) ≤ H i)
    (prev next : I → I) (hp : ∀ j, prev j ≠ j) (hn : ∀ j, next j ≠ j)
    (hd : ∀ j, prev j ≠ next j) :
    let p : ℝ := Fintype.card I
    let ψ := p * metricConcentration point (fun v => w v.1 v.2/p) r - 1
    ∑ j, (activeMass o H point w r (prev j) j + activeMass o H point w r (next j) j)
      ≤ (2*p-1)*ψ := by
  classical
  let p : ℝ := Fintype.card I
  let ψ := p * metricConcentration point (fun v => w v.1 v.2/p) r - 1
  let α := activeMass o H point w r
  have one (i j : I) (hne : i ≠ j) : α i j ≤ ψ := by
    obtain ⟨z,full,act⟩ := pair_witness tree o H point small height i j
    have bound := mass_of_witness o H point w hw unit r j {i} (by simpa using hne.symm) z full
      (by intro k hk; obtain rfl := Finset.mem_singleton.mp hk; exact act)
    simpa [α, ψ, p, le_sub_iff_add_le, add_comm (1:ℝ)] using bound
  obtain ⟨j,z,full,act⟩ := simultaneous_witness tree base o H point small height
  have hj : j ∉ ({prev j, next j} : Finset I) := by simp [Ne.symm (hp j), Ne.symm (hn j)]
  have pair := mass_of_witness o H point w hw unit r j {prev j, next j} hj z full
    (fun i _ => act i)
  have best : α (prev j) j + α (next j) j ≤ ψ := by
    simpa [α, ψ, p, le_sub_iff_add_le, add_comm (1:ℝ), hd j] using pair
  let g (k : I) := α (prev k) k + α (next k) k
  have all (k : I) : g k ≤ 2*ψ := by dsimp [g]; linarith [one _ _ (hp k), one _ _ (hn k)]
  have rest := Finset.sum_le_sum (s := Finset.univ.erase j) (fun k _ => all k)
  have ec : (Finset.univ.erase j).card + 1 = Fintype.card I := by
    simpa using Finset.card_erase_add_one (Finset.mem_univ j)
  have realec : ((Finset.univ.erase j).card : ℝ)+1 = p := by dsimp [p]; exact_mod_cast ec
  change ∑ k, g k ≤ (2*p-1)*ψ
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
  change g j ≤ ψ at best
  simp only [Finset.sum_const, nsmul_eq_mul] at rest
  nlinarith [congrArg (fun x : ℝ => x*ψ) realec]

#print axioms ball_gate
#print axioms simultaneous_witness
#print axioms directed_terminal_overlap

end GraphBurning.StarOverlap
