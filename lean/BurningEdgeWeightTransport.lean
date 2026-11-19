import BurningProfileTransport

open SimpleGraph Finset Set
open GraphBurning.MetricRealization GraphBurning.TreeFourPoint
open scoped Classical

namespace GraphBurning.EdgeWeightTransport

/-- A normalized position on a root path. The same coordinates can be
used as the edge weights of a fixed combinatorial tree vary. -/
abbrev Site (V : Type*) := V × Set.Icc (0 : ℝ) 1

private theorem height_nonneg {V : Type*} (T : RootedSegments V) (v : V) : 0 ≤ T.height v :=
  T.self v ▸ T.nonneg v v

noncomputable def point {V : Type*} (T : RootedSegments V) (x : Site V) : Space T :=
  ray T x.1 ⟨x.2.val*T.height x.1, mul_nonneg x.2.property.1 (height_nonneg T x.1),
    mul_le_of_le_one_left (height_nonneg T x.1) x.2.property.2⟩

theorem point_surjective {V : Type*} (T : RootedSegments V) : Function.Surjective (point T) := by
  intro x
  obtain ⟨y,rfl⟩ := SeparationQuotient.surjective_mk x
  have factor : ∃ t : Set.Icc (0:ℝ) 1, t.val*T.height y.tip = y.level := by
    rcases eq_or_lt_of_le (height_nonneg T y.tip) with zero | pos
    · have h : y.level = 0 := le_antisymm (y.le_height.trans_eq zero.symm) y.nonneg
      refine ⟨⟨0,⟨le_rfl,zero_le_one⟩⟩,?_⟩
      simp [h]
    · refine ⟨⟨y.level/T.height y.tip,
        ⟨div_nonneg y.nonneg pos.le, (div_le_iff₀ pos).2 (by simpa using y.le_height)⟩⟩,?_⟩
      exact div_mul_cancel₀ _ pos.ne'
  obtain ⟨t,ht⟩ := factor
  refine ⟨(y.tip,t),?_⟩
  unfold point ray
  congr 1
  cases y
  congr

private theorem vertex_diff {V : Type*} [Fintype V] {G : SimpleGraph V} (tree : G.IsTree)
    (w w' : Sym2 V → ℝ) (a b : V) :
    |weightedPathDist G w a b-weightedPathDist G w' a b| ≤
      ∑ e ∈ G.edgeFinset, |w e-w' e| := by
  obtain ⟨p,hp⟩ := tree.connected.exists_isPath a b
  rw [weightedPathDist_eq_sum tree w p hp,weightedPathDist_eq_sum tree w' p hp,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => abs_nonneg _))
  exact fun e he => G.mem_edgeFinset.mpr (p.edges_subset_edgeSet (List.mem_toFinset.mp he))

/-- The correspondence given by normalized root paths has distortion at
most five times the sum of the edge weight changes. Zero weights are allowed. -/
theorem dist_change {V : Type*} [Fintype V] {G : SimpleGraph V} (tree : G.IsTree)
    (root : V) (w w' : Sym2 V → ℝ) (wn : ∀ e ∈ G.edgeSet, 0 ≤ w e)
    (wn' : ∀ e ∈ G.edgeSet, 0 ≤ w' e) (x y : Site V) :
    let T := weightedSegments tree root w wn
    let U := weightedSegments tree root w' wn'
    |dist (point T x) (point T y) - dist (point U x) (point U y)| ≤
      5*(∑ e ∈ G.edgeFinset, |w e-w' e|) := by
  let T := weightedSegments tree root w wn
  let U := weightedSegments tree root w' wn'
  let D := ∑ e ∈ G.edgeFinset, |w e-w' e|
  have Dn : 0 ≤ D := sum_nonneg fun _ _ => abs_nonneg _
  have height_bound (v : V) : |T.height v-U.height v| ≤ D :=
    vertex_diff tree w w' root v
  have overlap_bound (a b : V) : |T.overlap a b-U.overlap a b| ≤ 3*D/2 := by
    have h₁ := abs_le.mp (vertex_diff tree w w' root a)
    have h₂ := abs_le.mp (vertex_diff tree w w' root b)
    have h₃ := abs_le.mp (vertex_diff tree w w' a b)
    dsimp [T,U,weightedSegments]
    exact abs_le.mpr ⟨by linarith only [h₁.1,h₂.1,h₃.2],
      by linarith only [h₁.2,h₂.2,h₃.1]⟩
  have depth (z : Site V) : |z.2.val*T.height z.1-z.2.val*U.height z.1| ≤ D := by
    rw [← mul_sub,abs_mul,abs_of_nonneg z.2.property.1]
    exact (mul_le_mul_of_nonneg_left (height_bound z.1) z.2.property.1).trans
      (mul_le_of_le_one_left Dn z.2.property.2)
  let a := x.2.val*T.height x.1
  let b := y.2.val*T.height y.1
  let a' := x.2.val*U.height x.1
  let b' := y.2.val*U.height y.1
  let p := T.overlap x.1 y.1
  let q := U.overlap x.1 y.1
  have hD : D ≤ 3*D/2 := by linarith only [Dn]
  have hInner : |min b p-min b' q| ≤ 3*D/2 := (abs_min_sub_min_le_max ..).trans
    (max_le ((depth y).trans hD) (overlap_bound x.1 y.1))
  have hOuter : |min a (min b p)-min a' (min b' q)| ≤ 3*D/2 :=
    (abs_min_sub_min_le_max ..).trans (max_le ((depth x).trans hD) hInner)
  have A := abs_le.mp (show |a-a'| ≤ D from depth x)
  have B := abs_le.mp (show |b-b'| ≤ D from depth y)
  have C := abs_le.mp hOuter
  change |(a+b-2*min a (min b p)) - (a'+b'-2*min a' (min b' q))| ≤ 5*D
  exact abs_le.mpr ⟨by linarith only [A.1,B.1,C.2],by linarith only [A.2,B.2,C.1]⟩

end GraphBurning.EdgeWeightTransport

#print axioms GraphBurning.EdgeWeightTransport.point_surjective
#print axioms GraphBurning.EdgeWeightTransport.dist_change
