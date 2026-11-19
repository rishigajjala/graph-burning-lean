import BurningStarOverlap

open Set
open GraphBurning.StarOverlap

namespace GraphBurning.DiameterFamily

variable {Y : Type*} [PseudoMetricSpace Y]

/-- The projection coordinate on the diameter, measured from its first endpoint. -/
noncomputable def position (u v x : Y) : ℝ := (dist u x - dist v x + dist u v)/2

/-- The distance from a point to its projection on the diameter. -/
noncomputable def height (u v x : Y) : ℝ := (dist u x + dist v x - dist u v)/2

theorem first_dist (u v x : Y) : dist u x = position u v x + height u v x := by
  unfold position height
  ring

theorem last_dist (u v x : Y) : dist v x = dist u v - position u v x + height u v x := by
  unfold position height
  ring

theorem height_nonneg (u v x : Y) : 0 ≤ height u v x := by
  unfold height
  linarith [dist_triangle_right u v x]

/-- The diameter midpoint covers all points within the diameter distance
from both endpoints. -/
theorem diameter_midpoint (tree : TreeGeometry Y) (u v : Y) (C : Set Y)
    (ends : ∀ x ∈ C, dist u x ≤ dist u v ∧ dist v x ≤ dist u v) :
    ∃ c : Y, ∀ x ∈ C, dist c x ≤ dist u v/2 := by
  have h : 0 ≤ dist u v/2 := by positivity
  obtain ⟨c,cu,cv⟩ := tree.split u v (dist u v/2) h (by linarith)
  refine ⟨c,fun x hx => ?_⟩
  have t := tree.four_point c x u v
  rw [dist_comm c u,cu, cv, dist_comm x u, dist_comm x v] at t
  have a := (ends x hx).1
  have b := (ends x hx).2
  have bound : max (dist u v/2+dist v x) (dist u v-dist u v/2+dist u x) ≤
      dist u v+dist u v/2 := max_le (by linarith) (by linarith)
  linarith [t.trans bound]

/-- One ball anchored at either diameter endpoint reaches every point
within twice its radius from that endpoint. -/
theorem end_ball (tree : TreeGeometry Y) (u v : Y) (C : Set Y) {R : ℝ}
    (radius : 0 ≤ R) (end_bound : ∀ x ∈ C, dist v x ≤ dist u v) :
    ∃ c : Y, ∀ x ∈ C, dist u x ≤ 2*R → dist c x ≤ R := by
  obtain ⟨c,_,gate⟩ := ball_gate tree v u radius
  refine ⟨c,fun x hx close => gate x R ?_ (by linarith)⟩
  rw [dist_comm v u]
  exact sub_le_sub_right (end_bound x hx) _

/-- At least one of two parts contains two of the three designated points.
The minimum of the three interpoint distances lower-bounds the largest
part length whenever that length bounds each part's diameter. -/
theorem triple_lower_bound (u v w : Y) (I J : Set Y) {cut short : ℝ}
    (in_u : u ∈ I ∪ J) (in_v : v ∈ I ∪ J) (in_w : w ∈ I ∪ J)
    (dI : ∀ x ∈ I, ∀ y ∈ I, dist x y ≤ cut)
    (dJ : ∀ x ∈ J, ∀ y ∈ J, dist x y ≤ cut)
    (uv : short ≤ dist u v) (uw : short ≤ dist u w) (vw : short ≤ dist v w) :
    short ≤ cut := by
  rcases in_u with uI | uJ
  · rcases in_v with vI | vJ
    · exact uv.trans (dI _ uI _ vI)
    · rcases in_w with wI | wJ
      · exact uw.trans (dI _ uI _ wI)
      · exact vw.trans (dJ _ vJ _ wJ)
  · rcases in_v with vI | vJ
    · rcases in_w with wI | wJ
      · exact vw.trans (dI _ vI _ wI)
      · exact uw.trans (dJ _ uJ _ wJ)
    · exact uv.trans (dJ _ uJ _ vJ)

/-- Derive the one- and two-ball families directly from a diameter and a longest
off-diameter path. A point with a different projection uses edges disjoint
from that longest path. Points with the same projection are reached together
from the nearer diameter endpoint. -/
theorem local_family_of_diameter (tree : TreeGeometry Y) (C : Set Y) (u v w : Y)
    {L cut : ℝ} (length : 0 < L) (half_le : L/2 ≤ cut) (hw : w ∈ C)
    (ends : ∀ x ∈ C, dist u x ≤ dist u v ∧ dist v x ≤ dist u v)
    (orient : dist u w ≤ dist v w)
    (spanning : dist u v + height u v w ≤ L)
    (highest : ∀ x ∈ C, height u v x ≤ height u v w)
    (disjoint : ∀ x ∈ C, position u v x ≠ position u v w →
      dist u v + height u v w + height u v x ≤ L)
    (short_le : dist u w ≤ cut) :
    ∃ a, 0 ≤ a ∧ a ≤ L/12 ∧ L/4+a ≤ cut/2 ∧
      (∀ r ≥ L/2-2*a, ∃ c : Y, ∀ x ∈ C, dist c x ≤ r) ∧
      (∀ t, 0 ≤ t → t ≤ L/4-3*a → ∃ c d : Y, ∀ x ∈ C,
        dist c x ≤ L/4-3*a-t ∨ dist d x ≤ L/4+a+t) := by
  let D := dist u v
  let H := height u v w
  let b := position u v w
  let e := L-D-H
  let a := if 2*H ≤ L-D then 0 else max 0 (dist u w/2-L/4)
  have e₀ : 0 ≤ e := sub_nonneg.mpr (by dsimp [D,H,e]; linarith)
  have h₀ : 0 ≤ H := height_nonneg u v w
  have far := (ends w hw).2
  have dW : dist u w = b+H := first_dist u v w
  have dV : dist v w = D-b+H := last_dist u v w
  have hle : H ≤ b := by change dist v w ≤ D at far; linarith
  have bcap : 2*b ≤ D := by linarith
  have nonneg : 0 ≤ a := by dsimp [a]; split <;> simp
  have a_cap : a ≤ L/12 := by
    dsimp [a]
    split
    · linarith
    · apply max_le
      · linarith
      · change D+H ≤ L at spanning
        linarith
  have a_cut : L/4+a ≤ cut/2 := by
    have hm : max 0 (dist u w/2-L/4) ≤ cut/2-L/4 := max_le (by linarith) (by linarith)
    dsimp [a]
    split <;> linarith
  have diameter : D ≤ L-4*a := by
    dsimp [a]
    by_cases small : 2*H ≤ L-D
    · rw [if_pos small]
      linarith
    · rw [if_neg small]
      rcases le_total 0 (dist u w/2-L/4) with hr | hr
      · rw [max_eq_right hr]
        dsimp [e] at e₀
        linarith
      · rw [max_eq_left hr]
        linarith
  have distances (x : Y) (hx : x ∈ C) :
      dist u x + dist v x ≤ L-4*a ∨ dist u x ≤ 2*(L/4+a) := by
    have dX : dist u x + dist v x = D+2*height u v x := by
      rw [first_dist u v x, last_dist u v x]
      dsimp [D]
      ring
    by_cases small : 2*H ≤ L-D
    · left
      have z := highest x hx
      rw [dX]
      have az : a = 0 := if_pos small
      rw [az]
      linarith
    · have large : L-D < 2*H := lt_of_not_ge small
      have az : a = max 0 (dist u w/2-L/4) := if_neg small
      by_cases eq : position u v x = b
      · right
        have uX := first_dist u v x
        have z := highest x hx
        have m := le_max_right 0 (dist u w/2-L/4)
        rw [eq] at uX
        rw [az]
        linarith
      · left
        have z := disjoint x hx eq
        change D+H+height u v x ≤ L at z
        rw [dX,az]
        rcases le_total 0 (dist u w/2-L/4) with hr | hr
        · rw [max_eq_right hr]
          linarith
        · rw [max_eq_left hr]
          linarith
  refine ⟨a,nonneg,a_cap,a_cut,?_,?_⟩
  · intro r hr
    obtain ⟨c,hc⟩ := diameter_midpoint tree u v C ends
    exact ⟨c,fun x hx => (hc x hx).trans (by change D/2 ≤ r; linarith)⟩
  · intro t tn tcap
    obtain ⟨c,hc⟩ := end_ball tree v u C (R := L/4-3*a-t) (by linarith) (fun x hx => by
      rw [dist_comm v u]
      exact (ends x hx).1)
    obtain ⟨d,hd⟩ := end_ball tree u v C (R := L/4+a+t) (by linarith)
      (fun x hx => (ends x hx).2)
    refine ⟨c,d,fun x hx => ?_⟩
    rcases distances x hx with total | near
    · by_cases h : dist v x ≤ 2*(L/4-3*a-t)
      · exact Or.inl (hc x hx h)
      · exact Or.inr (hd x hx (by linarith [lt_of_not_ge h]))
    · exact Or.inr (hd x hx (by linarith))

end GraphBurning.DiameterFamily

#print axioms GraphBurning.DiameterFamily.diameter_midpoint
#print axioms GraphBurning.DiameterFamily.end_ball
#print axioms GraphBurning.DiameterFamily.triple_lower_bound
#print axioms GraphBurning.DiameterFamily.local_family_of_diameter
