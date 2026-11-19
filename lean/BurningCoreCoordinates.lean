import BurningAlmostSharpTrim
import BurningCoefficientTest
import BurningRegionGeometry

open SimpleGraph Finset
open GraphBurning.MetricRealization GraphBurning.TerminalSubgraphs
open GraphBurning.BudgetDiscretization GraphBurning.StarStability
open GraphBurning.LinearStarBudget
open scoped Classical

namespace GraphBurning

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

/-- Choosing a coefficient just below the actual coefficient bounds the
trimmed length by the deficit and an arbitrary positive slack. -/
theorem leaf_core_of_small_deficit (tree : G.IsTree) (base : V) {P N : ℕ}
    (Ppos : 0 < P) (Nmin : 2 ≤ N)
    (long : 4 ≤ (G.edgeFinset.card:ℝ)/P)
    (many : 4*((G.edgeFinset.card:ℝ)/P) ≤ (N:ℝ))
    {s : ℝ} (sp : 0 < s)
    (small : (G.edgeFinset.card:ℝ)/P-coefficient (vertex (scaledSegments tree base P))+s ≤ 1/16) :
    ∃ C : LeafCore G N,
      (C.T.edgeFinset.card:ℝ)/P + (C.rounds:ℝ)/P ≤ (G.edgeFinset.card:ℝ)/P ∧
      (G.edgeFinset.card:ℝ)/P - (C.T.edgeFinset.card:ℝ)/P ≤ 2*((G.edgeFinset.card:ℝ)/P)^2*
        ((G.edgeFinset.card:ℝ)/P-coefficient (vertex (scaledSegments tree base P))+s) := by
  let a := (G.edgeFinset.card:ℝ)/P
  let point := vertex (scaledSegments tree base P)
  let ε := a-coefficient point+s
  let b := a-ε
  have pp : 0 < (P:ℝ) := Nat.cast_pos.mpr Ppos
  have al : 2*P ≤ G.edgeFinset.card := by
    have h : (2:ℝ)*P ≤ G.edgeFinset.card :=
      (le_div_iff₀ pp).1 ((by norm_num : (2:ℝ)≤4).trans long)
    exact_mod_cast h
  have spec := coefficient_of_normalized_tree tree base Ppos al
  have en : 0 ≤ ε := add_nonneg (sub_nonneg.mpr spec.2.1) sp.le
  have bp : 1 ≤ b := by dsimp only [b]; linarith only [long,small]
  have b0 : 0 < b := zero_lt_one.trans_le bp
  have a0 : 0 < a := by linarith only [long]
  have below : b < coefficient point := by dsimp [b,ε]; linarith only [sp]
  obtain ⟨w,wn,unit,failed⟩ := witness_below_coefficient point b0.le below
  have small_profile : J (metricConcentration point w) 0 1 ≤ 1/a+ε := by
    have test : J (metricConcentration point w) 0 1 < 1/b :=
      (lt_div_iff₀ b0).2 (by linarith only [failed])
    have ba : 1 ≤ b*a := by
      nlinarith only [mul_le_mul bp (show 1 ≤ a by linarith only [long]) (by norm_num) b0.le]
    have same : 1/b-1/a = ε/(b*a) := by
      rw [div_sub_div _ _ b0.ne' a0.ne']
      congr 1
      dsimp [b]
      ring
    have frac : ε/(b*a) ≤ ε := (div_le_iff₀ (mul_pos b0 a0)).2
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left ba en)
    linarith only [test,same,frac]
  obtain ⟨C,bound⟩ := bounded_leaf_core_of_near_sharp tree base Ppos Nmin long many
  refine ⟨C,?_,bound w wn unit ε en small small_profile⟩
  have sum : C.T.edgeFinset.card+C.rounds ≤ G.edgeFinset.card := by
    have h := C.loss
    rw [← C.T.coe_edgeFinset,← G.coe_edgeFinset,Set.ncard_coe_finset,Set.ncard_coe_finset] at h
    have mono : C.rounds ≤ N*C.rounds := by
      simpa only [one_mul] using Nat.mul_le_mul_right C.rounds (by omega : 1 ≤ N)
    omega
  rw [← add_div,← Nat.cast_add]
  exact div_le_div_of_nonneg_right (by exact_mod_cast sum) pp.le

/-- The whole trimmed realization embeds isometrically in the original.
Every point of the original is within one mesh plus the trim distance
of the image. -/
theorem LeafCore.realization {N : ℕ} (C : LeafCore G N)
    (tree : G.IsTree) (base : V) (root : C.W) {P : ℕ} :
    let Y := Space (scaledSegments tree base P)
    let Z := Space (scaledSegments C.tree root P)
    ∃ f : Z → Y, Isometry f ∧
      (∀ v : C.W, f (vertex (scaledSegments C.tree root P) v) =
        vertex (scaledSegments tree base P) (C.embed v)) ∧
      ∀ x : Y, ∃ z : Z, dist x (f z) ≤ (C.rounds:ℝ)/P+1/P := by
  intro Y Z
  let T := scaledSegments tree base P
  let R := scaledSegments C.tree root P
  have preserve (x y : C.W) :
      dist (vertex T (C.embed x)) (vertex T (C.embed y)) = dist (vertex R x) (vertex R y) := by
    rw [scaled_vertex_dist,scaled_vertex_dist,
      StarExtraction.embedding_distance tree C.tree.connected C.embed C.injective]
  obtain ⟨f,iso,agree⟩ := extend_landmarks (space_geometry R) (space_geometry T) (vertex R)
    (fun v => vertex T (C.embed v)) preserve
    (vertices_span C.tree root (fun _ => 1/(P:ℝ)) (fun _ _ => by positivity))
  refine ⟨f,iso,agree,fun x => ?_⟩
  obtain ⟨v,close⟩ := SeparatedMetricTips.vertex_net tree base (fun _ => 1/(P:ℝ))
    (fun _ _ => by positivity) (show 0 ≤ (1:ℝ)/P by positivity) (fun _ _ => le_rfl) x
  refine ⟨vertex R (C.near v),?_⟩
  calc
    dist x (f (vertex R (C.near v))) ≤ dist x (vertex T v)+dist (vertex T v)
      (f (vertex R (C.near v))) := dist_triangle .. 
    _ ≤ (C.rounds:ℝ)/P+1/P := by
      rw [agree,scaled_vertex_dist]
      have h := div_le_div_of_nonneg_right (by exact_mod_cast C.close v :
        (G.dist v (C.embed (C.near v)):ℝ)≤C.rounds) (by positivity : 0 ≤ (P:ℝ))
      linarith only [close,h]

/-- Lift a correspondence from an isometric subtree to an ambient tree
within distance r of the subtree. The extra distortion is at most 2r. -/
theorem lift_core_coordinates {X Y Z A : Type u} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
    (embed : X → Y) (iso : Isometry embed) (point : A → X) (point_onto : Function.Surjective point)
    (limit : A → Z) (limit_onto : Function.Surjective limit) {r e : ℝ} (rn : 0 ≤ r)
    (near : ∀ y : Y, ∃ x : X, Dist.dist y (embed x) ≤ r)
    (err : ∀ a b, |dist (point a) (point b)-dist (limit a) (limit b)|≤e) :
    ∃ (B : Type u) (old : B → Y) (lim : B → Z),
      Function.Surjective old ∧ Function.Surjective lim ∧
      ∀ a b, |dist (old a) (old b)-dist (lim a) (lim b)| ≤ e+2*r := by
  let B := {p : Y × A // dist p.1 (embed (point p.2)) ≤ r}
  let old (p : B) := p.val.1
  let lim (p : B) := limit p.val.2
  refine ⟨B,old,lim,?_,?_,?_⟩
  · intro y
    obtain ⟨x,hit⟩ := near y
    obtain ⟨a,rfl⟩ := point_onto x
    exact ⟨⟨(y,a),hit⟩,rfl⟩
  · intro z
    obtain ⟨a,rfl⟩ := limit_onto z
    exact ⟨⟨(embed (point a),a),by simpa only [_root_.dist_self] using rn⟩,rfl⟩
  · intro a b
    have from_embed := dist_dist_dist_le (old a) (old b)
      (embed (point a.val.2)) (embed (point b.val.2))
    rw [Real.dist_eq,iso.dist_eq] at from_embed
    have ha : dist (old a) (embed (point a.val.2)) ≤ r := a.prop
    have hb : dist (old b) (embed (point b.val.2)) ≤ r := b.prop
    have joined := abs_sub_le (dist (old a) (old b)) (dist (point a.val.2) (point b.val.2))
      (dist (lim a) (lim b))
    linarith only [joined,from_embed,ha,hb,err a.val.2 b.val.2]

end GraphBurning

#print axioms GraphBurning.leaf_core_of_small_deficit
#print axioms GraphBurning.LeafCore.realization

#print axioms GraphBurning.lift_core_coordinates
