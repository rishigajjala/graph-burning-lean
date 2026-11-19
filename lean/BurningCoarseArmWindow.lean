import BurningArmCountWindow
import BurningIntervalEndpoints

namespace GraphBurning.IntervalCover

open SimpleGraph Finset GraphBurningProbe GraphBurning.StarExtraction
open GraphBurning.MetricRealization GromovHausdorff
open scoped Classical
universe u
variable {V : Type u} {G : SimpleGraph V}

noncomputable def intervalDistance {Y : Type*} [Fintype Y] {T : SimpleGraph Y}
    (tree : T.IsTree) (root : Y) (n : ℕ) (ℓ : ℝ) (nonneg : 0≤ℓ) : ℝ := by
  letI : Nonempty (Set.Icc (0:ℝ) ℓ) := ⟨⟨0,le_rfl,nonneg⟩⟩
  letI : Nonempty (Space (scaledSegments tree root n)) := ⟨vertex _ root⟩
  exact ghDist (Set.Icc (0:ℝ) ℓ) (Space (scaledSegments tree root n))

/-- Coarse interval inputs use just normalized length and
Gromov--Hausdorff distance to the comparison interval. -/
structure IntervalModel {Y : Type*} [Fintype Y] {T : SimpleGraph Y} (tree : T.IsTree) (n M : ℕ) where
  root : Y
  length : ℝ
  nonneg : 0≤length
  error : ℝ
  close : intervalDistance tree root n length nonneg < error
  mass : ((T.edgeSet.ncard:ℕ):ℝ)/n ≤ length+error
  round : 3*(n:ℝ)*error+2≤M

theorem IntervalModel.endpoints {Y : Type*} [Fintype Y] {T : SimpleGraph Y} {tree : T.IsTree} {n M : ℕ}
    (P : IntervalModel tree n M) (positive : 0<n) : ∃ a b : Y,T.edgeSet.ncard≤T.dist a b+M := by
  letI : Nonempty (Set.Icc (0:ℝ) P.length) := ⟨⟨0,le_rfl,P.nonneg⟩⟩
  letI : Nonempty (Space (scaledSegments tree P.root n)) := ⟨vertex _ P.root⟩
  exact endpoints_of_interval tree P.root positive P.nonneg P.close P.mass P.round

/-- The arm-count window with the manuscript's coarse metric interval
models in place of any choice of graph endpoints or interval covers. -/
theorem arm_window_of_interval_models {I J E : Type*} [Fintype I] [Nonempty I] [Fintype J] [Fintype E]
    (ambient : G.IsTree) {n M B A D H p q : ℕ} (positive : 0<n) (nM : n≤M) (large : M≤2*n)
    (P : I→PackedStar G n) (width : ∀ i,(P i).extra+1≤B)
    (size : Fintype.card I=q) (arms : (∑ i,((P i).extra+1))=p) (density : M≤D*p)
    (total : (∑ i,(P i).deficit)≤A)
    (small : ∀ i,6*(errorSlope B n*(P i).deficit+errorOffset B (M-n))≤q)
    {X : E→Type*} [∀ j,Fintype (X j)] (U : ∀ j,SimpleGraph (X j)) (exTree : ∀ j,(U j).IsTree)
    (f : ∀ j,U j →g G) (exLength : ∀ j,(U j).edgeSet.ncard≤H*M)
    (exSmall : 9*(Fintype.card E*max 1 (2*H))≤M)
    {Y : J→Type*} [∀ j,Fintype (Y j)] (T : ∀ j,SimpleGraph (Y j)) (tree : ∀ j,(T j).IsTree)
    (g : ∀ j,T j →g G) (long : ∀ j,24*D*M≤(T j).edgeSet.ncard)
    (interval : ∀ j,IntervalModel (tree j) n M)
    (all : ∀ x,((∃ i,x∈Set.range (P i).attach) ∨ (∃ j y,f j y=x)) ∨ ∃ j y,g j y=x)
    (square : (∑ i,(P i).graph.edgeSet.ncard)+((∑ j,(T j).edgeSet.ncard)+(∑ j,(U j).edgeSet.ncard))≤M*M)
    (bad : ¬ BurnsWithin G M) :
    let s := M-n
    let ex := Fintype.card E*max 1 (2*H)
    let C := meanAllowance B D A s
    let K := lengthAllowance B A s
    let lim := missingLimit (3*D) K ((6*C+(ex+1))+ex)
    M≤p+lim ∧ p≤M+(K+s) ∧
      (∑ j,(T j).edgeSet.ncard)+(∑ j,(U j).edgeSet.ncard)≤(lim+K)*M ∧ Fintype.card J≤lim+K := by
  choose a b thin using fun j => (interval j).endpoints positive
  exact arm_window_of_nonburning ambient positive nM large P width size arms density total small
    U exTree f exLength exSmall T tree g a b long thin all square bad

end GraphBurning.IntervalCover
