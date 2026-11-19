import BurningPackedDeficitUpper

namespace GraphBurning.StarExtraction

open SimpleGraph Finset GraphBurning.MetricRealization GraphBurning.GraphStarStability
open scoped Classical

/-- Choose the coarse error before partitioning so every recovered star
has its full twelvefold error budget available even after rank pruning. -/
theorem packed_twelve_threshold (B s : ℕ) {θ : ℝ} (positive : 0<θ) :
    ∃ ε : ℝ,0<ε ∧ ε≤1 ∧ ∃ N : ℕ,∀ n≥N,∀ q : ℕ,θ*(n:ℝ)≤q →
      ∀ d : ℝ,d≤((B:ℝ)^2+1)*ε → 12*(errorSlope B n*d+errorOffset B s)≤q := by
  obtain ⟨ε,ep,small,N,works⟩ := packed_error_threshold B s (show 0<θ/4 by positivity)
  obtain ⟨N₁,big⟩ := exists_nat_gt (2/θ)
  refine ⟨ε,ep,small,max N N₁,?_⟩
  intro n late q density d bound
  have grow : 2/θ≤n := big.le.trans (by exact_mod_cast (le_max_right N N₁).trans late)
  have two : (2:ℝ)≤θ*n := by simpa only [mul_comm] using (div_le_iff₀ positive).mp grow
  have q2 : 2≤q := by exact_mod_cast two.trans density
  have down : q≤4*(q/2) := by omega
  have up : 2*(q/2)≤q := by omega
  have lower : θ/4*(n:ℝ)≤(q/2:ℕ) := by
    have cast : (q:ℝ)≤4*(q/2:ℕ) := by exact_mod_cast down
    linarith
  have half := works n ((le_max_left _ _).trans late) (q/2) lower d bound
  have room : 2*((q/2:ℕ):ℝ)≤q := by exact_mod_cast up
  linarith

/-- The recovered integer pieces with the information from their original
subtrees that is needed when a short pair is promoted to an exception. -/
structure RecoveredStars {V I : Type*} [Fintype I] {G : SimpleGraph V} {n : ℕ}
    (P : I→PackedStar G n) (M B : ℕ) where
  models : PieceModels G I
  extra : ∀ i,(models.piece i).extra=(P i).extra
  support : ∀ i,(models.piece i).support=Set.range (P i).attach
  replacement_edges : ∀ i,(models.replacement i).graph.edgeSet.ncard=(P i).graph.edgeSet.ncard
  original_range : ∀ i,Set.range (models.original i).attach=(models.piece i).support
  original_dist : ∀ i x y,G.dist ((models.original i).attach x) ((models.original i).attach y)=
    (models.original i).graph.dist x y
  regular : ∀ i,(models.piece i).regular M (models.err i)
  rounded : ∀ i,models.err i=radiusError B n (M-n) (P i).deficit
  individual : ∀ i,(models.err i:ℝ)≤errorSlope B n*(P i).deficit+errorOffset B (M-n)
  total : ((∑ i,models.err i:ℕ):ℝ)≤errorSlope B n*(∑ i,(P i).deficit)+
    Fintype.card I*errorOffset B (M-n)

theorem recover_stars {V I : Type*} [Fintype I] {G : SimpleGraph V} {n M B : ℕ}
    (ambient : G.IsTree) (pos : 0<n) (nM : n≤M) (P : I→PackedStar G n)
    (bound : ∀ i,(P i).extra+1≤B) : Nonempty (RecoveredStars P M B) := by
  classical
  let t := fun i => radiusError B n (M-n) (P i).deficit
  have get (i : I) := recover_integer_regions (P i).tree (P i).base ambient (P i).attach (P i).injective
    n (P i).extra pos (P i).many (P i).scales (P i).first (P i).count (P i).mesh (P i).tiny
    (P i).length (P i).separation
  have nonneg (i : I) : 0≤(P i).deficit := (get i).1
  choose R changeSize support adapt using fun i => (get i).2.2
  have both (i : I) := adapt i M (t i) nM (by
    have hi : ((P i).extra:ℝ)+1≤B := by exact_mod_cast bound i
    have pay := error_le_rounded B n (M-n) (show 0≤((P i).extra:ℝ)+1 by positivity) (nonneg i) hi
    rwa [Nat.cast_sub nM] at pay)
  let pieces (i : I) : RecoveredPiece G :=
    ⟨(P i).Vertex,(P i).finite,(P i).graph,(P i).tree,(P i).attach,(P i).injective,(P i).extra,R i⟩
  let F := models_of_regions ambient pieces t (fun i => (P i).many) (fun i => (both i).2)
  obtain ⟨ind,total⟩ := rounded_error_bounds B n (M-n) (fun i => (P i).deficit) nonneg
  refine ⟨⟨F,fun _ => rfl,support,changeSize,fun i => (support i).symm,?_,fun i => (both i).1,
    fun _ => rfl,ind,total⟩⟩
  intro i x y
  exact embedding_distance ambient (P i).tree.connected (P i).attach (P i).injective x y

end GraphBurning.StarExtraction

#print axioms GraphBurning.StarExtraction.packed_twelve_threshold
#print axioms GraphBurning.StarExtraction.recover_stars
