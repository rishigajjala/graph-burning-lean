import BurningCompactPieceTransfer
import BurningTwoLeafInterval
import BurningWeightedClassification

namespace GraphBurning.LimitTransport

open SimpleGraph Finset Filter GraphBurningProbe GraphBurning.MetricRealization
open GraphBurning.BoundedTreeLimit GraphBurning.LinearStarBudget GraphBurning.IntervalCover
open GraphBurning.BudgetDiscretization GraphBurning.SharpConcentration GraphBurning.StarStability
open scoped Classical Topology

/-- At scale one an ordinary finite-demand saving gives a strictly positive
coefficient and a lower bound for every probability demand. -/
theorem floor_of_ordinary {Y : Type} [PseudoMetricSpace Y] [Nonempty Y] {b : ℝ}
    (nn : 0≤b) (ordinary : BandTests.Ordinary Y 1 b) : 0<b ∧ UniformFloor Y (1/b) := by
  have test := BandTests.ordinary_iff.mp ordinary
  have bp : 0<b := by
    by_contra! no
    have eq := le_antisymm no nn
    have x := test (Fin 1) (fun _ => Classical.choice (inferInstance : Nonempty Y))
      (fun _ => 1) (fun _ => zero_le_one)
    simp [eq,demandMass] at x
    norm_num at x
  refine ⟨bp,fun n s w wn unit => (div_le_iff₀ bp).mpr ?_⟩
  have h := test (Fin n) s w wn
  rw [unit] at h
  simpa only [one_pow,one_mul,mul_comm] using h

/-- The two possible shapes of an almost-sharp discrete piece at resolution ε.
The packing has at least three vertices and at most B. The interval uses the
same integer radius unit as the original tree. -/
def CoarseAlternative {V : Type*} [Fintype V] {G : SimpleGraph V} (tree : G.IsTree)
    (n B : ℕ) (ε : ℝ) : Prop :=
  (∃ k : ℕ,2≤k ∧ k+1≤B ∧ PackingAt G n k ε) ∨
    ∃ m : IntervalModel tree n n,m.error=ε ∧ |(G.edgeFinset.card:ℝ)/n-m.length|≤ε

variable {V : ℕ→Type u} [∀ i,Fintype (V i)] {G : ∀ i,SimpleGraph (V i)}
    {tree : ∀ i,(G i).IsTree} {root : ∀ i,V i} {n : ℕ→ℕ}

private noncomputable abbrev canonicalEdges {W : Type} [Fintype W] (F : SimpleGraph W) :
    Fintype F.edgeSet := inferInstance

private theorem model_classification (P : Model) (nt : P.G.edgeSet.Nonempty)
    (three : 3≤leafCount P.G) (scale : 2≤P.length) :
    BandTests.Improved (Space P.segments) 1 P.length ∨
      (P.length=(⌈P.length⌉₊:ℕ) ∧ ∃ tip : Fin ⌈P.length⌉₊→Space P.segments,
        ∀ i j,i≠j→2≤dist (tip i) (tip j)) := by
  cases P with
  | mk W F tr base w pos =>
    rename_i vertices edges
    have edgeEq : edges=canonicalEdges F := Subsingleton.elim _ _
    subst edges
    have c := BandTests.weighted_classification tr base w pos nt three (r:=1) (by norm_num)
      (by simpa only [mul_one] using scale)
    rcases c.2 with good | ⟨eq,sites⟩
    · exact Or.inl good
    · obtain ⟨tip,far,_⟩ := sites
      let len := ∑ e∈F.edgeFinset,w e
      have bins : ⌈len⌉₊=⌈len/1⌉₊ := by rw [div_one]
      refine Or.inr ⟨by simpa only [div_one,mul_one] using eq,fun i => tip (Fin.cast bins i),?_⟩
      intro i j ne
      simpa only [mul_one] using far (Fin.cast bins i) (Fin.cast bins j)
        (fun h => ne (Fin.cast_injective bins h))

theorem PieceLimit.eventually_coarse {P : Model} {σ : ℕ→ℕ} (C : PieceLimit G tree root n P σ)
    (sharp : Tendsto (fun j => mass G n (σ j)-
      coefficient (vertex (scaledSegments (tree (σ j)) (root (σ j)) (n (σ j))))) atTop (𝓝 0))
    {A ε : ℝ} (long : 2<P.length) (upper : P.length≤A) (eps : 0<ε) (small : 6*ε≤1) :
    ∀ᶠ j in atTop,CoarseAlternative (tree (σ j)) (n (σ j)) ⌈A⌉₊ ε := by
  classical
  letI : Nonempty (Space P.segments) := ⟨vertex _ P.root⟩
  by_cases few : leafCount P.G≤2
  · have iso := interval_of_two_leaves P.tree P.root P.w (fun e he => (P.positive e he).le)
      (show 0<P.length by linarith) few
    have close := Metric.tendsto_nhds.mp C.lengths ε eps
    filter_upwards [C.interval (by linarith) iso ε eps small,close] with j m near
    obtain ⟨m,eq,err⟩ := m
    refine Or.inr ⟨m,err,?_⟩
    rw [eq]
    exact (Real.dist_eq _ _ ▸ near).le
  have nt : P.G.edgeSet.Nonempty := by
    by_contra! none
    have f : P.G.edgeFinset=∅ := by ext e; simp [none]
    have zero : P.length=0 := by simp [Model.length,f]
    linarith
  have three : 3≤leafCount P.G := by omega
  rcases model_classification P nt three long.le with ⟨b,bn,bl,ord⟩ | ⟨eq,tip,apart⟩
  · obtain ⟨bp,floor⟩ := floor_of_ordinary bn ord
    obtain ⟨k,s,w,wn,unit,viol⟩ := witnesses_of_vanishing_deficit _ _ _ _ C sharp bp bl
    exact False.elim ((not_lt_of_ge (floor k s w wn unit)) viol)
  · let k := ⌈P.length⌉₊-1
    have ceilLong : 2<⌈P.length⌉₊ := by exact_mod_cast (show (2:ℝ)<(⌈P.length⌉₊:ℕ) from long.trans_le eq.le)
    have integer : k+1=⌈P.length⌉₊ := by dsimp [k]; omega
    have exactLen : P.length=(k:ℝ)+1 := by
      calc P.length=(⌈P.length⌉₊:ℕ) := eq
           _=(k+1:ℕ) := by rw [integer]
           _=_ := by push_cast; rfl
    have bound : k+1≤⌈A⌉₊ := integer ▸ Nat.ceil_mono upper
    let p (i : Fin (k+1)) := tip (Fin.cast integer i)
    have far (i j : Fin (k+1)) (ne : i≠j) : 2≤dist (p i) (p j) := by
      exact apart (Fin.cast integer i) (Fin.cast integer j)
        (fun h => ne (Fin.cast_injective integer h))
    filter_upwards [C.packing k exactLen ⟨p,far⟩ ε eps (by linarith)] with j pack
    exact Or.inl ⟨k,by dsimp [k]; omega,bound,pack⟩

/-- Along any sequence of bounded-leaf trees whose radius units tend to
infinity and whose ordinary vertex coefficients approach their normalized
lengths, every sufficiently late tree has one of the two coarse shapes. -/
theorem eventually_coarse_of_vanishing_deficit [∀ i,Nontrivial (V i)]
    (growth : Tendsto n atTop atTop) (L : ℕ) (leaves : ∀ i,leafCount (G i)≤L)
    {H A ε : ℝ} (long : 2<H) (low : ∀ i,H≤mass G n i) (upper : ∀ i,mass G n i≤A)
    (sharp : Tendsto (fun i => mass G n i-
      coefficient (vertex (scaledSegments (tree i) (root i) (n i)))) atTop (𝓝 0))
    (eps : 0<ε) (small : 6*ε≤1) :
    ∀ᶠ i in atTop,CoarseAlternative (tree i) (n i) ⌈A⌉₊ ε := by
  classical
  by_contra notEv
  have bad : ∃ᶠ i in atTop,¬CoarseAlternative (tree i) (n i) ⌈A⌉₊ ε := by
    simpa only [Filter.Frequently,not_not] using notEv
  obtain ⟨β,inc,fail⟩ := extraction_of_frequently_atTop bad
  obtain ⟨P,_,σ,mono,C⟩ := compactness_with_transfer (fun i => G (β i))
    (fun i => tree (β i)) (fun i => root (β i)) (fun i => n (β i))
    (growth.comp inc.tendsto_atTop) L (fun i => leaves _) (fun i => upper _)
  have lenLo : H≤P.length := ge_of_tendsto C.lengths (Eventually.of_forall fun i => low _)
  have lenHi : P.length≤A := le_of_tendsto C.lengths (Eventually.of_forall fun i => upper _)
  have good := C.eventually_coarse ((sharp.comp inc.tendsto_atTop).comp mono.tendsto_atTop)
    (long.trans_le lenLo) lenHi eps small
  obtain ⟨i,shape⟩ := good.exists
  exact fail (σ i) shape

end GraphBurning.LimitTransport
