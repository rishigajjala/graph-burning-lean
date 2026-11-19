import BurningTreeFourPoint
import BurningStarOverlap
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic

open SimpleGraph
open GraphBurning.TreeFourPoint

namespace GraphBurning.MetricRealization

variable {V : Type*}

/-- Depth of the vertices and the depth of the common part of two root paths. -/
structure RootedSegments (V : Type*) where
  height : V → ℝ
  overlap : V → V → ℝ
  nonneg : ∀ a b, 0 ≤ overlap a b
  le_height : ∀ a b, overlap a b ≤ height a
  self : ∀ a, overlap a a = height a
  symm : ∀ a b, overlap a b = overlap b a
  nested : ∀ a b c, min (overlap a b) (overlap b c) ≤ overlap a c

/-- A representative point at the given level on one specified root path. -/
structure SegmentPoint (T : RootedSegments V) where
  tip : V
  level : ℝ
  nonneg : 0 ≤ level
  le_height : level ≤ T.height tip

variable {T : RootedSegments V}

private def shared (x y : SegmentPoint T) : ℝ :=
  min x.level (min y.level (T.overlap x.tip y.tip))

private theorem shared_self (x : SegmentPoint T) : shared x x = x.level := by
  simp [shared, T.self, min_eq_left x.le_height]

private theorem shared_symm (x y : SegmentPoint T) : shared x y = shared y x := by
  rw [shared, shared, T.symm x.tip y.tip, min_left_comm]

private theorem shared_le (x y : SegmentPoint T) : shared x y ≤ x.level :=
  min_le_left _ _

private theorem shared_nonneg (x y : SegmentPoint T) : 0 ≤ shared x y :=
  le_min x.nonneg (le_min y.nonneg (T.nonneg _ _))

private theorem shared_nested (x y z : SegmentPoint T) :
    min (shared x y) (shared y z) ≤ shared x z := by
  unfold shared
  refine le_min ((min_le_left _ _).trans (min_le_left _ _)) (le_min ?_ ?_)
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  · apply le_trans _ (T.nested x.tip y.tip z.tip)
    exact min_le_min ((min_le_right _ _).trans (min_le_right _ _))
      ((min_le_right _ _).trans (min_le_right _ _))

noncomputable instance : PseudoMetricSpace (SegmentPoint T) where
  dist x y := x.level+y.level-2*shared x y
  dist_self x := by rw [shared_self]; ring
  dist_comm x y := by rw [shared_symm x y]; ring
  dist_triangle x y z := by
    have h := shared_nested x y z
    have h₁ := shared_le y z
    have h₂ := (shared_symm x y).le.trans (shared_le y x)
    rcases le_total (shared x y) (shared y z) with le | le
    · rw [min_eq_left le] at h; linarith
    · rw [min_eq_right le] at h; linarith

/-- Identify representatives at the same position on a common initial segment. -/
abbrev Space (T : RootedSegments V) := SeparationQuotient (SegmentPoint T)

noncomputable def vertex (T : RootedSegments V) (v : V) : Space T :=
  SeparationQuotient.mk ⟨v, T.height v, (T.self v) ▸ T.nonneg v v, le_refl _⟩

theorem vertex_dist (T : RootedSegments V) (u v : V) :
    dist (vertex T u) (vertex T v) = T.height u + T.height v-2*T.overlap u v := by
  change _ + _ - 2*(min (T.height u) (min (T.height v) (T.overlap u v))) = _
  have right : T.overlap u v ≤ T.height v := (T.symm u v).le.trans (T.le_height v u)
  rw [min_eq_right right, min_eq_right (T.le_height u v)]

/-- The closed root path to a vertex, parametrized by its distance from the root. -/
noncomputable def ray (T : RootedSegments V) (v : V) (s : Set.Icc 0 (T.height v)) : Space T :=
  SeparationQuotient.mk ⟨v,s.val,s.property.1,s.property.2⟩

theorem ray_isometry (T : RootedSegments V) (v : V) : Isometry (ray T v) := by
  apply Isometry.of_dist_eq
  intro s t
  change s.val+t.val-2*min s.val (min t.val (T.overlap v v)) = |s.val-t.val|
  rw [T.self,min_eq_left t.property.2]
  rcases le_total s.val t.val with le|le
  · rw [min_eq_left le,abs_of_nonpos (sub_nonpos.mpr le)]; ring
  · rw [min_eq_right le,abs_of_nonneg (sub_nonneg.mpr le)]; ring

/-- With finitely many vertices, the realization is a finite union of compact
root paths. -/
instance [Finite V] (T : RootedSegments V) : CompactSpace (Space T) := by
  have cover : (Set.univ : Set (Space T)) = ⋃ v, Set.range (ray T v) := by
    symm
    apply Set.univ_subset_iff.mp
    intro x _
    obtain ⟨y,rfl⟩ := SeparationQuotient.surjective_mk x
    exact Set.mem_iUnion.mpr ⟨y.tip,⟨⟨y.level,y.nonneg,y.le_height⟩,rfl⟩⟩
  exact ⟨cover.symm ▸ isCompact_iUnion (fun v => isCompact_range (ray_isometry T v).continuous)⟩

private def shorten (x : SegmentPoint T) (s : ℝ) (hs : 0 ≤ s) (high : s ≤ x.level) :
    SegmentPoint T := ⟨x.tip,s,hs,high.trans x.le_height⟩

private theorem shorten_shared (x y : SegmentPoint T) (s : ℝ) (hs : 0 ≤ s) (high : s ≤ x.level) :
    shared (shorten x s hs high) y = min s (shared x y) := by
  simp [shared,shorten, ← min_assoc, min_eq_left high]

private theorem shorten_distance (x : SegmentPoint T) (s : ℝ) (hs : 0 ≤ s) (high : s ≤ x.level) :
    dist x (shorten x s hs high) = x.level-s := by
  change x.level+s-2*shared x (shorten x s hs high) = _
  rw [shared_symm,shorten_shared,shared_self,min_eq_left high]; ring

private theorem split_near (x y : SegmentPoint T) (u : ℝ) (lo : 0 ≤ u)
    (cut : u ≤ x.level-shared x y) :
    ∃ z : SegmentPoint T, dist x z = u ∧ dist z y = dist x y-u := by
  let s := x.level-u
  have hs : 0 ≤ s := by dsimp [s]; linarith [shared_nonneg x y]
  have high : s ≤ x.level := by dsimp [s]; linarith
  refine ⟨shorten x s hs high, ?_, ?_⟩
  · rw [shorten_distance]; dsimp [s]; ring
  · change s+y.level-2*shared (shorten x s hs high) y = x.level+y.level-2*shared x y-u
    rw [shorten_shared, min_eq_right (show shared x y ≤ s by dsimp [s]; linarith)]
    dsimp [s]; ring

private theorem split_representatives (x y : SegmentPoint T) (u : ℝ)
    (lo : 0 ≤ u) (hi : u ≤ dist x y) :
    ∃ z : SegmentPoint T, dist x z = u ∧ dist z y = dist x y-u := by
  by_cases h : u ≤ x.level-shared x y
  · exact split_near x y u lo h
  · have other : dist x y-u ≤ y.level-shared y x := by
      change x.level+y.level-2*shared x y-u ≤ _
      rw [shared_symm y x]; linarith
    obtain ⟨z,yz,zx⟩ := split_near y x (dist x y-u) (sub_nonneg.mpr hi) other
    rw [dist_comm y x] at zx
    exact ⟨z,by rw [_root_.dist_comm x z,zx]; ring, by rw [_root_.dist_comm z y,yz]⟩

private theorem min_pairing {A B C D E F : ℝ}
    (a₁ : min C F ≤ A) (a₂ : min E D ≤ A) (b₁ : min C E ≤ B) (b₂ : min F D ≤ B) :
    min (C+D) (E+F) ≤ A+B := by
  grind

private theorem point_four (a b c d : SegmentPoint T) :
    dist a b+dist c d ≤ max (dist a c+dist b d) (dist a d+dist b c) := by
  have acb := shared_nested a c b
  have adb := shared_nested a d b
  have cad := shared_nested c a d
  have cbd := shared_nested c b d
  rw [shared_symm c b] at acb cbd
  rw [shared_symm d b] at adb
  rw [shared_symm c a] at cad
  have h := min_pairing acb adb cad cbd
  change a.level+b.level-2*shared a b+(c.level+d.level-2*shared c d) ≤
    max (a.level+c.level-2*shared a c+(b.level+d.level-2*shared b d))
      (a.level+d.level-2*shared a d+(b.level+c.level-2*shared b c))
  rw [min_le_iff] at h
  rcases h with h|h
  · exact le_trans (by linarith) (le_max_left _ _)
  · exact le_trans (by linarith) (le_max_right _ _)

/-- The separation quotient of the root paths is a metric realization
with segment interpolation and the four-point property at all real positions. -/
theorem space_geometry (T : RootedSegments V) : StarOverlap.TreeGeometry (Space T) where
  split x y u lo hi := by
    obtain ⟨x,rfl⟩ := SeparationQuotient.surjective_mk x
    obtain ⟨y,rfl⟩ := SeparationQuotient.surjective_mk y
    obtain ⟨z,hz,hz'⟩ := split_representatives x y u lo hi
    exact ⟨SeparationQuotient.mk z,hz,hz'⟩
  four_point a b c d := by
    obtain ⟨a,rfl⟩ := SeparationQuotient.surjective_mk a
    obtain ⟨b,rfl⟩ := SeparationQuotient.surjective_mk b
    obtain ⟨c,rfl⟩ := SeparationQuotient.surjective_mk c
    obtain ⟨d,rfl⟩ := SeparationQuotient.surjective_mk d
    exact point_four a b c d

/-- Isometrically parametrize the segment between any two realized points.
Four-point comparison forces the distances between separately chosen
interpolating points to equal the differences of their parameters. -/
theorem exists_isometric_segment (T : RootedSegments V) (x y : Space T) :
    ∃ f : Set.Icc 0 (dist x y) → Space T, Isometry f ∧
      ∀ t, dist x (f t) = t.val ∧ dist (f t) y = dist x y-t.val := by
  let f (t : Set.Icc 0 (dist x y)) :=
    Classical.choose ((space_geometry T).split x y t.val t.property.1 t.property.2)
  have spec (t : Set.Icc 0 (dist x y)) :
      dist x (f t) = t.val ∧ dist (f t) y = dist x y-t.val :=
    Classical.choose_spec ((space_geometry T).split x y t.val t.property.1 t.property.2)
  refine ⟨f, Isometry.of_dist_eq ?_, spec⟩
  have ordered (s t : Set.Icc 0 (dist x y)) (st : s.val ≤ t.val) :
      dist (f s) (f t) = t.val-s.val := by
    have four := (space_geometry T).four_point (f s) (f t) x y
    rw [_root_.dist_comm (f s) x, _root_.dist_comm (f t) x,
      (spec s).1, (spec t).1, (spec s).2, (spec t).2] at four
    rw [max_eq_right (by linarith)] at four
    linarith [_root_.dist_triangle x (f s) (f t), (spec s).1, (spec t).1]
  intro s t
  change dist (f s) (f t) = |s.val-t.val|
  rcases le_total s.val t.val with h|h
  · rw [ordered s t h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [_root_.dist_comm (f s) (f t), ordered t s h, abs_of_nonneg (sub_nonneg.mpr h)]

variable {G : SimpleGraph V} [Fintype G.edgeSet]

private theorem weighted_self (hT : G.IsTree) (w : Sym2 V → ℝ) (u : V) :
    weightedPathDist G w u u = 0 := by
  classical
  simpa using weightedPathDist_eq_sum hT w (Walk.nil : G.Walk u u) Walk.IsPath.nil

private theorem weighted_symm (hT : G.IsTree) (w : Sym2 V → ℝ) (u v : V) :
    weightedPathDist G w u v = weightedPathDist G w v u := by
  classical
  obtain ⟨p,hp⟩ := hT.connected.exists_isPath u v
  rw [weightedPathDist_eq_sum hT w p hp, weightedPathDist_eq_sum hT w p.reverse hp.reverse]
  simp

private theorem weighted_triangle (hT : G.IsTree) (w : Sym2 V → ℝ)
    (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) (a b c : V) :
    weightedPathDist G w a c ≤ weightedPathDist G w a b + weightedPathDist G w b c := by
  simpa [weighted_self hT w b, weighted_symm hT w c b] using weighted_path_four_point hT w hw a c b b

/-- The root path overlaps of a finite tree with nonnegative real edge lengths. -/
noncomputable def weightedSegments (hT : G.IsTree) (root : V) (w : Sym2 V → ℝ)
    (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) : RootedSegments V where
  height a := weightedPathDist G w root a
  overlap a b := (weightedPathDist G w root a+weightedPathDist G w root b-weightedPathDist G w a b)/2
  nonneg a b := by
    have h := weighted_triangle hT w hw a root b
    rw [weighted_symm hT w a root] at h; linarith
  le_height a b := by linarith [weighted_triangle hT w hw root a b]
  self a := by rw [weighted_self hT w a]; ring
  symm a b := by rw [weighted_symm hT w a b]; ring
  nested a b c := by
    have h := weighted_path_four_point hT w hw a c root b
    rw [weighted_symm hT w a root, weighted_symm hT w c b,
      weighted_symm hT w c root] at h
    rcases le_total (weightedPathDist G w root a + weightedPathDist G w b c)
      (weightedPathDist G w a b + weightedPathDist G w root c) with le|le
    · rw [max_eq_right le] at h
      exact (min_le_left _ _).trans (by linarith)
    · rw [max_eq_left le] at h
      exact (min_le_right _ _).trans (by linarith)

/-- The embedded vertices carry their original weighted graph-path distances. -/
theorem weighted_vertex_dist (hT : G.IsTree) (root : V) (w : Sym2 V → ℝ)
    (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) (a b : V) :
    dist (vertex (weightedSegments hT root w hw) a) (vertex (weightedSegments hT root w hw) b)
      = weightedPathDist G w a b := by
  rw [vertex_dist]
  dsimp only [weightedSegments]
  ring

/-- Positive edge lengths separate the original vertices in the realization. -/
theorem weighted_vertex_injective (hT : G.IsTree) (root : V) (w : Sym2 V → ℝ)
    (hw : ∀ e ∈ G.edgeSet, 0 < w e) :
    Function.Injective (vertex (weightedSegments hT root w (fun e he => (hw e he).le))) := by
  classical
  intro a b same
  by_contra ne
  obtain ⟨p,hp⟩ := hT.connected.exists_isPath a b
  have edges : p.edges.toFinset.Nonempty := by
    by_contra! empty
    have noEdge : p.edges = [] := by simpa using empty
    exact ne (Walk.eq_of_length_eq_zero (by rw [← p.length_edges, noEdge]; rfl))
  have pos := Finset.sum_pos (s := p.edges.toFinset)
    (fun e he => hw e (p.edges_subset_edgeSet (List.mem_toFinset.mp he))) edges
  rw [← weightedPathDist_eq_sum hT w p hp] at pos
  have h := weighted_vertex_dist hT root w (fun e he => (hw e he).le) a b
  rw [same,_root_.dist_self] at h
  linarith

noncomputable abbrev unitSegments (hT : G.IsTree) (root : V) : RootedSegments V :=
  weightedSegments hT root (fun _ => 1) (fun _ _ => zero_le_one)

/-- With unit edge lengths the realization agrees exactly with graph distance. -/
theorem unit_vertex_dist (hT : G.IsTree) (root a b : V) :
    dist (vertex (unitSegments hT root) a) (vertex (unitSegments hT root) b) =
      (G.dist a b : ℝ) := by
  classical
  obtain ⟨p,hp,len⟩ := hT.connected.exists_path_of_dist a b
  rw [weighted_vertex_dist, weightedPathDist_eq_sum hT _ p hp]
  simp [List.toFinset_card_of_nodup hp.isTrail.edges_nodup, p.length_edges, len]

open MeasureTheory GraphBurning.BudgetDiscretization GraphBurningProbe.FiniteCoverExchange

open Classical in
/-- On a unit-edge tree, the test on finite probability demands in the concrete
metric realization produces a discrete-radius cover law with the prescribed tails. -/
theorem tree_cover_of_unit_probability_test {Ω X : Type*} [MeasurableSpace Ω]
    [Fintype V] [Fintype X] [Nonempty X] (hT : G.IsTree) (root : V) (site : X → V)
    (μ : Measure Ω) [IsFiniteMeasure μ] (M : ℕ) (radius : Ω → ℝ)
    (cap : ∀ z, radius z ≤ M) (meas : Measurable radius)
    (test : ∀ p ∈ stdSimplex ℝ X,
      1 ≤ ∫ z, metricConcentration (fun x => vertex (unitSegments hT root) (site x)) p (radius z) ∂μ) :
    ∃ ν : Weights (Σ _ : Fin (M+1), V), IsLaw ν ∧
      (∀ S, 0 < ν S → ∀ x, ∃ b ∈ S, G.dist b.2 (site x) ≤ b.1.val) ∧
      expectation ν (fun S => (S.card : ℝ)) ≤ μ.real Set.univ ∧
      ∀ j : ℕ, expectation ν (fun S => ((S.filter (fun b => j < b.1.val)).card : ℝ)) ≤
        μ.real {z | (j : ℝ) < radius z} := by
  letI : Nonempty (Space (unitSegments hT root)) := ⟨vertex _ root⟩
  exact tree_cover_of_metric_probability_test hT site (fun x => vertex (unitSegments hT root) (site x))
    (fun a b => (unit_vertex_dist hT root (site a) (site b)).ge) μ M radius cap meas test

#print axioms ray_isometry
#print axioms exists_isometric_segment
#print axioms space_geometry
#print axioms weighted_vertex_dist
#print axioms weighted_vertex_injective
#print axioms unit_vertex_dist
#print axioms tree_cover_of_unit_probability_test

end GraphBurning.MetricRealization
