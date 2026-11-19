import BurningVertexSkew
import BurningWeightedClassification
import BurningMarkedLimit
import BurningLimitDemandTransport

open SimpleGraph Finset Filter MeasureTheory GraphBurningProbe
open GraphBurning.MetricRealization GraphBurning.BudgetDiscretization
open GraphBurning.StarStability GraphBurning.BandTests GraphBurning.LimitTransport
open GraphBurning.GraphStarStability GraphBurning.SharpConcentration
open scoped Classical Topology

namespace GraphBurning

namespace BoundedTreeLimit

/-- The classification phrased directly for the positive-weight limit
models furnished by compactness. -/
theorem Model.classification (M : Model) (many : 3 ≤ leafCount M.G) (long : 2 ≤ M.length) :
    PositiveSkew (Space M.segments) 1 M.length ∧
      (Improved (Space M.segments) 1 M.length ∨
        (M.length = (⌈M.length⌉₊:ℕ) ∧ ∃ p : Fin ⌈M.length⌉₊ → Space M.segments,
          ∀ i j, i ≠ j → 2 ≤ dist (p i) (p j))) := by
  rcases M with @⟨V,vf,G,ef,tree,root,w,pos⟩
  letI : Fintype V := vf
  let canon := @SimpleGraph.fintypeEdgeSet V G (@Sym2.instFintype V vf)
    (fun a b => Classical.propDecidable (G.Adj a b))
  have same : ef = canon := Subsingleton.elim _ _
  subst ef
  let M : Model := @Model.mk V vf G canon tree root w pos
  change 2 ≤ M.length at long
  have nt : G.edgeSet.Nonempty := by
    by_contra no
    have empty : G.edgeFinset = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      (fun e he => no ⟨e,G.mem_edgeFinset.mp he⟩)
    have h : M.length = 0 := by simp [Model.length,M,empty]
    linarith only [h,long]
  have all := weighted_classification tree root w pos nt many zero_lt_one (by simpa using long)
  obtain ⟨sk,h⟩ := all
  refine ⟨sk,?_⟩
  rcases h with gain|⟨eq,m,apart,_⟩
  · exact Or.inl gain
  · refine Or.inr ⟨by simpa only [div_one,mul_one] using eq,?_⟩
    change ∃ p : Fin ⌈M.length⌉₊ → Space M.segments, ∀ i j, i ≠ j → 2 ≤ dist (p i) (p j)
    have card : ⌈M.length/1⌉₊ = ⌈M.length⌉₊ := by rw [div_one]
    rw [← card]
    exact ⟨m,fun i j ne => by simpa only [mul_one] using apart i j ne⟩

end BoundedTreeLimit

/-- A strictly smaller ordinary coefficient gives a positive integral
floor with a coefficient still strictly below the original one. -/
theorem floor_of_improved {Y : Type} [MetricSpace Y] [Nonempty Y] {L : ℝ}
    (Lp : 0 < L) (gain : Improved Y 1 L) :
    ∃ b, 0 < b ∧ b < L ∧ UniformFloor Y (1/b) := by
  obtain ⟨a,an,al,test⟩ := gain
  let b := (a+L)/2
  have bp : 0 < b := by dsimp [b]; linarith only [Lp,an]
  have bl : b < L := by dsimp [b]; linarith only [al]
  have ab : a ≤ b := by dsimp [b]; linarith only [al]
  refine ⟨b,bp,bl,?_⟩
  intro n p w wn unit
  let f := metricConcentration p w
  have val := ordinary_iff.mp test (Fin n) p w wn
  rw [unit,one_pow,mul_one] at val
  have nonneg : 0 ≤ J f 0 1 := intervalIntegral.integral_nonneg zero_le_one fun t _ => by
    obtain ⟨x,hx⟩ := metricConcentration_attained p w t
    change 0 ≤ metricConcentration p w t
    rw [← hx]
    exact Finset.sum_nonneg fun x _ => wn x
  exact (div_le_iff₀ bp).2 (by linarith only [val,mul_le_mul_of_nonneg_right ab nonneg])

namespace NormalizedTree

/-- On a subsequence of a nearly sharp marked family, a single
strictly positive skew parameter works eventually. -/
theorem marked_subsequence_skew (Q : ℕ → NormalizedTree) {H A δ : ℝ}
    (H4 : 4 ≤ H) (lower : ∀ j, H ≤ (Q j).length) (upper : ∀ j, (Q j).length ≤ A)
    (dp : 0 < δ) (marks : ∀ j, MarkedLimit.Marked (Space (Q j).segments) δ)
    (defLim : Tendsto (fun j => (Q j).deficit) atTop (𝓝 0))
    (meshLim : Tendsto (fun j => (Q j).mesh) atTop (𝓝 0)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ d : ℝ, 0 < d ∧
      ∀ᶠ j in atTop, (Q (σ j)).VertexSkew d := by
  obtain ⟨M,ML,_,σ,mono,alen,e,en,elim,D,old,lim,oldSurj,limSurj,close⟩ :=
    compactness_of_small_deficit Q H4 lower upper defLim meshLim
  letI : Nonempty (Space M.segments) := ⟨vertex M.segments M.root⟩
  letI : ∀ j, Nonempty (Space (Q (σ j)).segments) := fun j => ⟨vertex _ (Q (σ j)).root⟩
  have leaves : 3 ≤ leafCount M.G := by
    obtain ⟨j,hj⟩ := (elim.eventually_lt_const (show 0 < δ/3 by positivity)).exists
    obtain ⟨a,b,c,mark⟩ := MarkedLimit.marked_of_correspondence (old j) (lim j) (oldSurj j)
      (close j) (marks (σ j))
    have h : MarkedLimit.Marked (Space M.segments) (δ/2) :=
      ⟨a,b,c,mark.mono (by linarith only [hj])⟩
    exact MarkedLimit.three_leaves M.tree M.root M.w (fun f hf => (M.positive f hf).le)
      (by positivity : 0 < δ/2) h
  have ML2 : 2 ≤ M.length := by linarith only [H4,ML]
  obtain ⟨_,decision⟩ := M.classification leaves ML2
  rcases decision with gain|⟨count,p,apart⟩
  · obtain ⟨b,bp,bL,floor⟩ := floor_of_improved (by linarith only [ML2]) gain
    obtain ⟨η,ηp,fixed⟩ := eventual_gain (fun j => space_geometry (Q (σ j)).segments)
      old lim oldSurj en elim alen close bp bL floor
    have loss := eventual_deficit fixed (fun j => vertex (Q (σ j)).segments)
    have too_small := (defLim.comp mono.tendsto_atTop).eventually_lt_const ηp
    obtain ⟨j,h,k⟩ := (loss.and too_small).exists
    exact False.elim (h.not_gt k)
  · let n := ⌈M.length⌉₊
    have p3 : 3 ≤ n := by
      have h : (3:ℝ) ≤ (n:ℝ) := by rw [← count]; linarith only [ML,H4]
      exact_mod_cast h
    obtain ⟨S⟩ := scales_exist (show (3:ℝ) ≤ (Fintype.card (Fin n):ℝ) by
      rw [Fintype.card_fin]; exact_mod_cast p3)
    let t := S.error/(50*((n:ℝ)+1)^2)
    have den : 0 < 50*((n:ℝ)+1)^2 := by positivity
    have tp : 0 < t := div_pos S.error_pos den
    have cap : 50*((n:ℝ)+1)^2*t ≤ S.error := by dsimp [t]; field_simp; exact le_rfl
    refine ⟨σ,mono,1/(1000*(n:ℝ)),by positivity,?_⟩
    have side := Metric.tendsto_nhds.mp alen t tp
    filter_upwards [side,elim.eventually_le_const tp,
      (meshLim.comp mono.tendsto_atTop).eventually_le_const tp] with j lj ej μj
    choose a hit using fun i => limSurj j (p i)
    have pack (i k : Fin n) (ne : i≠k) : 2*(1-t) ≤ dist (old j (a i)) (old j (a k)) := by
      have hj := (abs_le.mp (close j (a i) (a k))).1
      rw [hit,hit] at hj
      linarith only [hj,ej,tp,apart i k ne]
    have len : |(Q (σ j)).length-(n:ℝ)| ≤ t := by
      rw [← show M.length = (n:ℝ) from count]
      simpa only [Real.dist_eq] using lj.le
    exact vertex_skew_of_near_packing (Q (σ j)) p3 S tp.le cap μj
      (by linarith only [H4,lower (σ j)]) len (fun i => old j (a i)) pack

/-- Uniform skew for all sufficiently finely discretized normalized
trees of bounded length whose realized tree contains a marked tripod of
a fixed positive arm length. -/
theorem uniform_marked_vertex_skew {H A δ : ℝ} (H4 : 4 ≤ H) (dp : 0 < δ) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ ∃ P₀ : ℕ, ∀ Q : NormalizedTree, P₀ ≤ Q.P →
      H ≤ Q.length → Q.length ≤ A → MarkedLimit.Marked (Space Q.segments) δ → Q.VertexSkew d := by
  by_contra no
  let t (j : ℕ) := 1/((j:ℝ)+1)
  have tp (j : ℕ) : 0 < t j := by dsimp [t]; positivity
  have t1 (j : ℕ) : t j ≤ 1 := (div_le_iff₀ (by positivity : 0 < (j:ℝ)+1)).2 (by nlinarith)
  have candidates (j : ℕ) : ∃ Q : NormalizedTree, j+1 ≤ Q.P ∧
      H ≤ Q.length ∧ Q.length ≤ A ∧ MarkedLimit.Marked (Space Q.segments) δ ∧ ¬ Q.VertexSkew (t j) := by
    by_contra! all
    exact no ⟨t j,tp j,t1 j,j+1,all⟩
  choose Q mesh lower upper marks bad using candidates
  have tLim : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have μLim : Tendsto (fun j => (Q j).mesh) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => by positivity) _ tLim
    intro j
    exact one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast mesh j)
  have defLim : Tendsto (fun j => (Q j).deficit) atTop (𝓝 0) := by
    have upperLim : Tendsto (fun j => A*t j) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := A)).mul tLim
    apply squeeze_zero (fun j => (Q j).deficit_nonneg (by linarith only [H4,lower j])) _ upperLim
    intro j
    have long : 2 ≤ (Q j).length := by linarith only [H4,lower j]
    have h : (Q j).deficit < (Q j).length*t j :=
      lt_of_not_ge (fun z => bad j (vertex_skew_of_deficit (Q j) long (tp j).le z))
    exact h.le.trans (mul_le_mul_of_nonneg_right (upper j) (tp j).le)
  obtain ⟨σ,mono,d,dpos,skewed⟩ := marked_subsequence_skew Q H4 lower upper dp marks defLim μLim
  obtain ⟨j,good,small⟩ := (skewed.and ((tLim.comp mono.tendsto_atTop).eventually_le_const dpos)).exists
  exact bad (σ j) (good.mono small)

end NormalizedTree
end GraphBurning

#print axioms GraphBurning.NormalizedTree.marked_subsequence_skew
#print axioms GraphBurning.NormalizedTree.uniform_marked_vertex_skew
