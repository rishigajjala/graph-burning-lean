import BurningRecoveredIntegerModels

namespace GraphBurning.StarExtraction

open SimpleGraph Finset GraphBurningProbe GraphBurning.IntegerStar
open GraphBurning.TerminalSubgraphs GraphBurning.TreeFourPoint GraphBurning.MetricRealization
open GraphBurning.GraphStarStability GraphBurning.LinearStarBudget
open scoped Classical
universe u
variable {V : Type u} {G : SimpleGraph V}

/-- Local coarse star input on an actual subtree, before recovery of
the central subgraph, limbs or replacement. -/
structure PackedStar (G : SimpleGraph V) (n : ℕ) where
  Vertex : Type u
  [finite : Fintype Vertex]
  graph : SimpleGraph Vertex
  tree : graph.IsTree
  base : Vertex
  attach : graph →g G
  injective : Function.Injective attach
  extra : ℕ
  many : 2≤extra
  scales : Scales ((extra:ℝ)+1)
  first : Finset Vertex
  count : first.card=extra+1
  error : ℝ
  mesh : 1/(n:ℝ)≤error
  tiny : 50*((extra:ℝ)+1+1)^2*error≤scales.error
  length : |(graph.edgeFinset.card:ℝ)/n-((extra:ℝ)+1)|≤error
  separation : ∀ x∈first,∀ y∈first,x≠y → 2*(1-error)≤(graph.dist x y:ℝ)/n

attribute [instance] PackedStar.finite

noncomputable def PackedStar.deficit {n : ℕ} (P : PackedStar G n) : ℝ :=
  (P.graph.edgeFinset.card:ℝ)/n-coefficient (vertex (scaledSegments P.tree P.base n))

def errorSlope (B n : ℕ) : ℝ := 100*((B:ℝ)+1)^2*(n*(1000*(B:ℝ)))
def errorOffset (B s : ℕ) : ℝ := 100*((B:ℝ)+1)^2+s+1

/-- One explicit rounding rule for every piece; the slope is uniform
over all arm counts at most B. -/
noncomputable def radiusError (B n s : ℕ) (δ : ℝ) : ℕ :=
  ⌈errorSlope B n*δ+(100*((B:ℝ)+1)^2+s)⌉₊

theorem error_le_rounded (B n s : ℕ) {p δ : ℝ} (p0 : 0≤p) (d0 : 0≤δ) (bound : p≤B) :
    100*(p+1)^2*((n:ℝ)*(δ/(1/(1000*p)))+1)+s ≤ radiusError B n s δ := by
  have p2 : (p+1)^2≤((B:ℝ)+1)^2 := by gcongr
  have d : (n:ℝ)*δ*(1000*p)+1≤n*δ*(1000*B)+1 := by gcongr
  have up := mul_le_mul (mul_le_mul_of_nonneg_left p2 (by norm_num : (0:ℝ)≤100)) d
    (by positivity) (by positivity)
  apply le_trans _ (Nat.le_ceil _)
  simp only [one_div,div_inv_eq_mul]
  dsimp [errorSlope]
  linarith only [show 100*(p+1)^2*((n:ℝ)*(δ*(1000*p))+1)
      ≤100*((B:ℝ)+1)^2*(n*(1000*(B:ℝ)))*δ+100*((B:ℝ)+1)^2 by linarith only [up]]

theorem rounded_error_bounds {I : Type*} [Fintype I] (B n s : ℕ) (δ : I→ℝ) (d0 : ∀ i,0≤δ i) :
    (∀ i,(radiusError B n s (δ i) : ℝ)≤errorSlope B n*δ i+errorOffset B s) ∧
    ((∑ i,radiusError B n s (δ i) : ℕ) : ℝ) ≤
      errorSlope B n*(∑ i,δ i)+Fintype.card I*errorOffset B s := by
  have each (i : I) : (radiusError B n s (δ i) : ℝ)≤errorSlope B n*δ i+errorOffset B s := by
    have nn : 0≤errorSlope B n := by dsimp [errorSlope]; positivity
    have q := Nat.ceil_lt_add_one (show 0≤errorSlope B n*δ i+(100*((B:ℝ)+1)^2+s) by positivity [d0 i])
    dsimp [radiusError,errorOffset]
    linarith
  refine ⟨each,?_⟩
  rw [Nat.cast_sum]
  apply (sum_le_sum (fun i (_ : i∈univ) => each i)).trans_eq
  rw [sum_add_distrib,←mul_sum,sum_const,card_univ,nsmul_eq_mul]

/-- Recover the entire family of integer models on the same pieces,
without selecting replacement trees or rounding errors by hand.
The sum of the ordinary deficits gives the aggregate error allowance. -/
theorem packed_family_models {I : Type*} [Fintype I] (ambient : G.IsTree) {n M B : ℕ}
    (pos : 0<n) (nM : n≤M) (A : I→PackedStar G n) (bound : ∀ i,(A i).extra+1≤B) :
    ∃ F : PieceModels G I,
      (∀ i,(F.piece i).extra=(A i).extra ∧ (F.piece i).support=Set.range (A i).attach ∧
        (F.replacement i).graph.edgeSet.ncard=(A i).graph.edgeSet.ncard ∧
        (F.piece i).regular M (F.err i) ∧ F.err i=radiusError B n (M-n) (A i).deficit) ∧
      (∀ i,(F.err i : ℝ)≤errorSlope B n*(A i).deficit+errorOffset B (M-n)) ∧
      ((∑ i,F.err i : ℕ) : ℝ)≤errorSlope B n*(∑ i,(A i).deficit)+Fintype.card I*errorOffset B (M-n) := by
  classical
  let t := fun i => radiusError B n (M-n) (A i).deficit
  have get (i : I) := recover_integer_regions (A i).tree (A i).base ambient (A i).attach (A i).injective
    n (A i).extra pos (A i).many (A i).scales (A i).first (A i).count (A i).mesh (A i).tiny (A i).length
    (A i).separation
  have nonneg (i : I) : 0≤(A i).deficit := (get i).1
  choose R changeSize support adapt using fun i => (get i).2.2
  have both (i : I) := adapt i M (t i) nM (by
    have hi : ((A i).extra:ℝ)+1≤B := by exact_mod_cast bound i
    have pay := error_le_rounded B n (M-n) (show 0≤((A i).extra:ℝ)+1 by positivity) (nonneg i) hi
    rwa [Nat.cast_sub nM] at pay)
  let pieces (i : I) : RecoveredPiece G :=
    ⟨(A i).Vertex,(A i).finite,(A i).graph,(A i).tree,(A i).attach,(A i).injective,(A i).extra,R i⟩
  let F := models_of_regions ambient pieces t (fun i => (A i).many) (fun i => (both i).2)
  have sum := rounded_error_bounds B n (M-n) (fun i => (A i).deficit) nonneg
  exact ⟨F,fun i => ⟨rfl,support i,changeSize i,(both i).1,rfl⟩,sum.1,sum.2⟩

end GraphBurning.StarExtraction
