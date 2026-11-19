import BurningLimitDemandTransport
import BurningCoarseArmWindow

namespace GraphBurning.LimitTransport

open SimpleGraph Finset Set Filter Metric GromovHausdorff
open GraphBurning.MetricRealization GraphBurning.TreeFourPoint GraphBurning.StarExtraction
open scoped Classical Topology

/-- Surjective coordinates of distortion E give Gromov--Hausdorff
distance at most E/2, even when neither coordinate map is injective. -/
theorem gh_le_of_coordinates {A X Y : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MetricSpace Y] [CompactSpace Y] [Nonempty Y] (x : A→X) (y : A→Y)
    (ontoX : Function.Surjective x) (ontoY : Function.Surjective y) {E : ℝ}
    (en : 0≤E) (bound : ∀ a b,|dist (x a) (x b)-dist (y a) (y b)|≤E) :
    ghDist X Y≤E/2 := by
  classical
  obtain ⟨a,_⟩ := ontoX (Classical.choice (inferInstance : Nonempty X))
  letI : Nonempty A := ⟨a⟩
  apply le_of_forall_pos_le_add
  intro δ positive
  let d := E/2+δ
  have dp : 0<d := by dsimp [d]; linarith
  have room (i j : A) : |dist (x i) (x j)-dist (y i) (y j)|≤2*d :=
    (bound i j).trans (by dsimp [d]; linarith)
  letI : MetricSpace (X ⊕ Y) := glueMetricApprox x y d dp room
  let fl := @Sum.inl X Y
  let fr := @Sum.inr X Y
  have il : Isometry fl := Isometry.of_dist_eq fun _ _ => rfl
  have ir : Isometry fr := Isometry.of_dist_eq fun _ _ => rfl
  apply (ghDist_le_hausdorffDist il ir).trans
  refine hausdorffDist_le_of_mem_dist dp.le ?_ ?_
  · rintro _ ⟨v,rfl⟩
    obtain ⟨i,rfl⟩ := ontoX v
    exact ⟨fr (y i),mem_range_self _,le_of_eq (glueDist_glued_points x y d i)⟩
  · rintro _ ⟨v,rfl⟩
    obtain ⟨i,rfl⟩ := ontoY v
    exact ⟨fl (x i),mem_range_self _,by rw [_root_.dist_comm]; exact le_of_eq (glueDist_glued_points x y d i)⟩

/-- Each designated point of the limit may be lifted simultaneously.
The same lift controls all pair distances. -/
theorem lift_sites {I A X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (old : A→X) (limit : A→Y) (onto : Function.Surjective limit) {E : ℝ}
    (bound : ∀ a b,|dist (old a) (old b)-dist (limit a) (limit b)|≤E)
    (sites : I→Y) : ∃ u : I→X, ∀ i j,|dist (u i) (u j)-dist (sites i) (sites j)|≤E := by
  choose v hv using fun i => onto (sites i)
  exact ⟨old ∘ v,fun i j => by simpa only [Function.comp_apply,hv] using bound (v i) (v j)⟩

/-- A radius-r packing in the limit gives an actual finite vertex packing
in the original weighted tree, shrinking the radius by E/2 plus one mesh. -/
theorem vertex_marks_of_limit {I A Y V : Type*} [Fintype I] [PseudoMetricSpace Y]
    {G : SimpleGraph V} [Fintype G.edgeSet] (tree : G.IsTree) (root : V) (w : Sym2 V→ℝ)
    (wn : ∀ e∈G.edgeSet,0≤w e) (old : A→Space (weightedSegments tree root w wn))
    (limit : A→Y) (onto : Function.Surjective limit) {E r μ : ℝ}
    (bound : ∀ a b,|dist (old a) (old b)-dist (limit a) (limit b)|≤E)
    (mesh0 : 0≤μ) (mesh : ∀ e∈G.edgeSet,w e≤μ)
    (tip : I→Y) (far : ∀ i j,i≠j → 2*r≤dist (tip i) (tip j))
    (remain : 0<r-E/2-μ) :
    ∃ P : Finset V,P.card=Fintype.card I ∧
      ∀ x∈P,∀ y∈P,x≠y → 2*(r-E/2-μ)≤weightedPathDist G w x y := by
  classical
  obtain ⟨sites,h⟩ := lift_sites old limit onto bound tip
  obtain ⟨v,sep⟩ := SeparatedMetricTips.vertex_packing tree root w wn mesh0 mesh sites (r := r-E/2)
    (fun i j ne => by linarith [(abs_le.mp (h i j)).1,far i j ne])
  have inj : Function.Injective v := by
    intro i j eq
    by_contra ne
    have s := sep i j ne
    rw [eq,←weighted_vertex_dist tree root w wn,_root_.dist_self] at s
    linarith
  refine ⟨Finset.univ.image v,by simp [card_image_of_injective _ inj],?_⟩
  rintro _ hx _ hy ne
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hy
  exact sep i j (fun eq => ne (congrArg v eq))

end GraphBurning.LimitTransport
