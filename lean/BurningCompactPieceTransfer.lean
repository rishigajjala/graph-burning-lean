import BurningLimitOldMarks

namespace GraphBurning.LimitTransport

open SimpleGraph Finset Filter GraphBurningProbe GraphBurning.MetricRealization
open GraphBurning.BoundedTreeLimit GraphBurning.LinearStarBudget GraphBurning.IntervalCover
open GraphBurning.BudgetDiscretization GraphBurning.SharpConcentration GraphBurning.StarStability
open scoped Classical Topology
variable {V : ℕ→Type u} [∀ i,Fintype (V i)] (G : ∀ i,SimpleGraph (V i))
    (tree : ∀ i,(G i).IsTree) (root : ∀ i,V i) (n : ℕ→ℕ)

noncomputable def mass (i : ℕ) : ℝ := ((G i).edgeFinset.card:ℝ)/n i

/-- The consequences on the original pieces along a single compact
subsequence. All four conclusions use this same subsequence and
this same positive-weight limit tree. -/
structure PieceLimit (P : Model) (σ : ℕ→ℕ) : Prop where
  lengths : Tendsto (fun j => mass G n (σ j)) atTop (𝓝 P.length)
  strict : ∀ b : ℝ,0<b → b<P.length → UniformFloor (Space P.segments) (1/b) →
    ∃ η : ℝ,0<η ∧ ∀ᶠ j in atTop,
      (0<mass G n (σ j)-η ∧ UniformFloor (Space (scaledSegments (tree (σ j)) (root (σ j)) (n (σ j))))
        (1/(mass G n (σ j)-η))) ∧
      η≤mass G n (σ j)-coefficient (vertex (scaledSegments (tree (σ j)) (root (σ j)) (n (σ j))))
  marks : ∀ k (s : Fin k→Space P.segments), ∃ v : ∀ j, Fin k→V (σ j), ∀ i l,
    Tendsto (fun j => ((G (σ j)).dist (v j i) (v j l):ℝ)/n (σ j)) atTop (𝓝 (dist (s i) (s l)))
  oldMarks : ∀ k (s : ∀ j,Fin k→V (σ j)), ∃ τ : ℕ→ℕ,StrictMono τ ∧ ∃ v : Fin k→Space P.segments,
    ∀ i l,Tendsto (fun j => ((G (σ (τ j))).dist (s (τ j) i) (s (τ j) l):ℝ)/n (σ (τ j))) atTop
      (𝓝 (dist (v i) (v l)))
  packing : ∀ k : ℕ, P.length=(k:ℝ)+1 →
    (∃ tips : Fin (k+1)→Space P.segments,∀ i j,i≠j → 2≤dist (tips i) (tips j)) →
    ∀ ε : ℝ,0<ε → ε<1 → ∀ᶠ j in atTop,PackingAt (G (σ j)) (n (σ j)) k ε
  interval : ∀ (_ : 0≤P.length), Nonempty (Set.Icc (0:ℝ) P.length ≃ᵢ Space P.segments) →
    ∀ ε : ℝ,0<ε → 6*ε≤1 → ∀ᶠ j in atTop,
      ∃ m : IntervalModel (tree (σ j)) (n (σ j)) (n (σ j)),m.length=P.length ∧ m.error=ε

/-- Transfer from any surjective correspondence with the original pieces.
The parameter sets may vary with the index, including when the weighted
limit was first obtained on a sequence of subtrees. -/
theorem pieceLimit_of_coordinates {P : Model} {σ : ℕ→ℕ}
    (grow : Tendsto (fun j => n (σ j)) atTop atTop)
    (ls : Tendsto (fun j => mass G n (σ j)) atTop (𝓝 P.length))
    {A : ℕ→Type*}
    (old : ∀ j,A j→Space (scaledSegments (tree (σ j)) (root (σ j)) (n (σ j))))
    (limit : ∀ j,A j→Space P.segments)
    (ontoOld : ∀ j,Function.Surjective (old j)) (onto : ∀ j,Function.Surjective (limit j))
    {err : ℕ→ℝ} (en : ∀ j,0≤err j) (converge : Tendsto err atTop (𝓝 0))
    (distort : ∀ j a b,|dist (old j a) (old j b)-dist (limit j a) (limit j b)|≤err j) :
    PieceLimit G tree root n P σ := by
  classical
  let N (j : ℕ) := n (σ j)
  let R (j : ℕ) := scaledSegments (tree (σ j)) (root (σ j)) (N j)
  letI : Nonempty (Space P.segments) := ⟨vertex _ P.root⟩
  letI : ∀ j,Nonempty (Space (R j)) := fun j => ⟨vertex _ (root (σ j))⟩
  have fine : Tendsto (fun j => 1/(N j:ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat.comp grow
  have late : ∀ᶠ j in atTop,4≤N j := tendsto_atTop.mp grow 4
  refine ⟨ls,?_,?_,?_,?_,?_⟩
  · intro b bp gain law
    obtain ⟨η,ηp,forward⟩ := eventual_gain (fun j => space_geometry (R j)) old limit ontoOld
      en converge ls distort bp gain law
    refine ⟨η,ηp,forward.and (eventual_deficit forward (fun j => vertex (R j)))⟩
  · intro k s
    exact convergent_marks (fun j => tree (σ j)) (fun j => root (σ j)) N old limit onto converge fine distort s
  · intro l mark
    obtain ⟨τ,inc,v,h⟩ := subsequence_of_marks old limit ontoOld converge distort
      (fun j i => vertex (R j) (mark j i))
    refine ⟨τ,inc,v,fun i l => ?_⟩
    have eqn (j : ℕ) : dist (vertex (R (τ j)) (mark (τ j) i)) (vertex (R (τ j)) (mark (τ j) l))=
        ((G (σ (τ j))).dist (mark (τ j) i) (mark (τ j) l):ℝ)/n (σ (τ j)) :=
      scaled_vertex_dist (tree _) (root _) (n _) _ _
    exact (h i l).congr (fun j => eqn j)
  · rintro l size ⟨tip,apart⟩ ε ep e1
    exact eventually_packing (fun j => tree (σ j)) (fun j => root (σ j)) N old limit onto converge fine
      distort l (size ▸ ls) tip apart ep e1
  · rintro nn ⟨φ⟩ ε ep e1
    exact eventually_interval (fun j => tree (σ j)) (fun j => root (σ j)) N old limit ontoOld onto en
      converge late distort nn ls φ ep e1

/-- Bounded leaves and normalized length give a positive-weight limit
with uniform coefficient stability, vertex packings, interval models
and simultaneous convergence of all prescribed finite landmarks. -/
theorem compactness_with_transfer [∀ i,Nontrivial (V i)] (growth : Tendsto n atTop atTop)
    (L : ℕ) (leaves : ∀ i,leafCount (G i)≤L) {A : ℝ} (length : ∀ i,mass G n i≤A) :
    ∃ P : Model,Fintype.card P.V+2≤2*L ∧ ∃ σ : ℕ→ℕ,StrictMono σ ∧ PieceLimit G tree root n P σ := by
  classical
  let w (j : ℕ) := fun _ : Sym2 (V j) => 1/(n j:ℝ)
  have wn (j : ℕ) (e) (_ : e∈(G j).edgeSet) : 0≤w j e := by dsimp [w]; positivity
  have len (j : ℕ) : (∑ e∈(G j).edgeFinset,w j e)=mass G n j := by
    simp only [w,mass,sum_const,nsmul_eq_mul,mul_one_div]
  obtain ⟨P,card,σ,mono,ls,err,en,converge,k,_,old,limit,ontoOld,onto,distort⟩ :=
    BoundedTreeLimit.compactness G tree root w wn L leaves (fun j => (len j).trans_le (length j))
  simp only [len] at ls
  exact ⟨P,card,σ,mono,pieceLimit_of_coordinates G tree root n (growth.comp mono.tendsto_atTop)
    ls old (fun _ => limit) ontoOld (fun _ => onto) en converge distort⟩

/-- If the ordinary deficits tend to zero, every proposed strict
improvement on the limit is contradicted by a finite demand. -/
theorem witnesses_of_vanishing_deficit {P : Model} {σ : ℕ→ℕ} (C : PieceLimit G tree root n P σ)
    (sharp : Tendsto (fun j => mass G n (σ j)-
      coefficient (vertex (scaledSegments (tree (σ j)) (root (σ j)) (n (σ j))))) atTop (𝓝 0))
    {b : ℝ} (bp : 0<b) (less : b<P.length) :
    ∃ k,∃ site : Fin k→Space P.segments,∃ w : Fin k→ℝ,(∀ x,0≤w x) ∧ demandMass w=1 ∧
      J (metricConcentration site w) 0 1<1/b := by
  by_contra! all
  have floor : UniformFloor (Space P.segments) (1/b) := fun k s w nn unit => all k s w nn unit
  obtain ⟨η,ep,up⟩ := C.strict b bp less floor
  have impossible := up.and (sharp.eventually_lt_const ep)
  obtain ⟨i,h⟩ := impossible.exists
  exact (not_lt_of_ge h.1.2) h.2

end GraphBurning.LimitTransport
