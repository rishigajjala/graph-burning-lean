import BurningCoreCoordinates
import BurningBoundedTreeLimit

open SimpleGraph Finset Filter
open GraphBurning.MetricRealization GraphBurning.LinearStarBudget
open scoped Classical Topology

namespace GraphBurning

/-- An unweighted finite tree in units of its local radius budget. -/
structure NormalizedTree where
  V : Type
  [finite : Fintype V]
  G : SimpleGraph V
  tree : G.IsTree
  root : V
  P : ℕ
  positive : 0 < P

attribute [instance] NormalizedTree.finite

namespace NormalizedTree

noncomputable abbrev segments (Q : NormalizedTree) := scaledSegments Q.tree Q.root Q.P
noncomputable abbrev length (Q : NormalizedTree) : ℝ := (Q.G.edgeFinset.card:ℝ)/Q.P
noncomputable abbrev mesh (Q : NormalizedTree) : ℝ := 1/(Q.P:ℝ)
noncomputable def deficit (Q : NormalizedTree) : ℝ :=
  Q.length-coefficient (vertex Q.segments)

theorem enough_edges (Q : NormalizedTree) (long : 2 ≤ Q.length) :
    2*Q.P ≤ Q.G.edgeFinset.card := by
  have h := (le_div_iff₀ (Nat.cast_pos.mpr Q.positive : (0:ℝ)<Q.P)).1 long
  exact_mod_cast h

theorem deficit_nonneg (Q : NormalizedTree) (long : 2 ≤ Q.length) : 0 ≤ Q.deficit :=
  sub_nonneg.mpr (coefficient_of_normalized_tree Q.tree Q.root Q.positive
    (Q.enough_edges long)).2.1

/-- A sequence of nearly sharp pieces of bounded normalized length
converges in length and through full metric correspondences on a
subsequence. All lengths and all original continuum points are retained
in this limit assertion. -/
theorem compactness_of_small_deficit (Q : ℕ → NormalizedTree) {H A : ℝ}
    (H4 : 4 ≤ H) (lower : ∀ j, H ≤ (Q j).length) (upper : ∀ j, (Q j).length ≤ A)
    (defLim : Tendsto (fun j => (Q j).deficit) atTop (𝓝 0))
    (meshLim : Tendsto (fun j => (Q j).mesh) atTop (𝓝 0)) :
    ∃ M : BoundedTreeLimit.Model, H ≤ M.length ∧ M.length ≤ A ∧
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto (fun j => (Q (σ j)).length) atTop (𝓝 M.length) ∧
      ∃ e : ℕ → ℝ, (∀ j, 0 ≤ e j) ∧ Tendsto e atTop (𝓝 0) ∧
        ∃ D : ℕ → Type, ∃ old : ∀ j, D j → Space (Q (σ j)).segments,
        ∃ lim : ∀ j, D j → Space M.segments,
        (∀ j, Function.Surjective (old j)) ∧ (∀ j, Function.Surjective (lim j)) ∧
        ∀ j x y, |dist (old j x) (old j y)-dist (lim j x) (lim j y)| ≤ e j := by
  let eps (j : ℕ) := (Q j).deficit+1/((j:ℝ)+1)
  have epsLim : Tendsto eps atTop (𝓝 0) := by
    simpa only [add_zero] using defLim.add tendsto_one_div_add_atTop_nhds_zero_nat
  have epsn (j : ℕ) : 0 ≤ eps j :=
    add_nonneg ((Q j).deficit_nonneg (by linarith only [H4,lower j])) (by positivity)
  have An : 0 ≤ A := by linarith only [lower 0,upper 0,H4]
  have errLim : Tendsto (fun j => 2*A^2*eps j) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := 2*A^2)).mul epsLim
  obtain ⟨J,small⟩ := eventually_atTop.1 ((epsLim.eventually_le_const
    (by norm_num : (0:ℝ)<1/16)).and (errLim.eventually_le_const zero_lt_one))
  let sh (j : ℕ) := j+J
  have shmono : StrictMono sh := fun _ _ h => Nat.add_lt_add_right h _
  let N := max 2 ⌈4*A⌉₊
  have nmin : 2 ≤ N := le_max_left _ _
  have many (j : ℕ) : 4*(Q j).length ≤ (N:ℝ) := calc
    _ ≤ 4*A := by linarith only [upper j]
    _ ≤ (⌈4*A⌉₊:ℝ) := Nat.le_ceil _
    _ ≤ (N:ℝ) := by exact_mod_cast (le_max_right 2 ⌈4*A⌉₊)
  have core (j : ℕ) := leaf_core_of_small_deficit (Q (sh j)).tree (Q (sh j)).root
    (Q (sh j)).positive nmin (H4.trans (lower _)) (many _) (show 0 < 1/((sh j:ℝ)+1) by positivity)
    (small (sh j) (by dsimp [sh]; omega)).1
  choose C cost loss using core
  let l (j : ℕ) : ℝ := ((C j).T.edgeFinset.card:ℝ)/(Q (sh j)).P
  let z (j : ℕ) : ℝ := ((C j).rounds:ℝ)/(Q (sh j)).P
  have zn (j : ℕ) : 0 ≤ z j := by positivity
  have slack (j : ℕ) : 0 ≤ (Q (sh j)).length-l j := by
    have h : l j+z j ≤ (Q (sh j)).length := cost j
    linarith only [h,zn j]
  have upperLoss (j : ℕ) : (Q (sh j)).length-l j ≤ 2*A^2*eps (sh j) := by
    apply (loss j).trans
    have a2 : (Q (sh j)).length^2 ≤ A^2 := by
      have pos : 0 ≤ (Q (sh j)).length := by positivity
      gcongr
      exact upper _
    change 2*(Q (sh j)).length^2*eps (sh j) ≤ 2*A^2*eps (sh j)
    gcongr
    exact epsn _
  have losslim : Tendsto (fun j => (Q (sh j)).length-l j) atTop (𝓝 0) :=
    squeeze_zero slack upperLoss (errLim.comp shmono.tendsto_atTop)
  have zlim : Tendsto z atTop (𝓝 0) := squeeze_zero zn (fun j => by
    have h : l j+z j ≤ (Q (sh j)).length := cost j
    linarith only [h]) losslim
  let W (j : ℕ) := (C j).W
  let G (j : ℕ) := (C j).T
  letI : ∀ j, Fintype (W j) := fun j => (C j).finite
  letI : ∀ j, Fintype (G j).edgeSet := fun j => inferInstance
  have lpos (j : ℕ) : 0 < l j := by
    have h := (upperLoss j).trans (small (sh j) (by dsimp [sh]; omega)).2
    linarith only [h,H4,lower (sh j)]
  letI : ∀ j, Nontrivial (W j) := fun j => Fintype.one_lt_card_iff_nontrivial.mp (by
    have edges := (C j).tree.card_edgeFinset
    have pos : 0 < ((C j).T.edgeFinset.card:ℝ) := by
      by_contra! h
      exact (lpos j).not_ge (div_nonpos_of_nonpos_of_nonneg h (by positivity))
    have natpos : 0 < (C j).T.edgeFinset.card := by exact_mod_cast pos
    change 1 < Fintype.card (C j).W
    omega)
  let root (j : ℕ) : W j := Classical.choice (C j).tree.connected.nonempty
  let w (j : ℕ) (_ : Sym2 (W j)) := (Q (sh j)).mesh
  have wn (j e) (_ : e ∈ (G j).edgeSet) : 0 ≤ w j e := by dsimp [w]; positivity
  have lenEq (j : ℕ) : (∑ e ∈ (G j).edgeFinset, w j e) = l j := by
    simp [w,l,G,div_eq_mul_inv]
  have cutUpper (j : ℕ) : (∑ e ∈ (G j).edgeFinset, w j e) ≤ A := by
    rw [lenEq]
    linarith only [slack j,upper (sh j)]
  obtain ⟨M,_,σ,mono,clim,e,en,elim,n,_,point,target,onto,ontoT,compare⟩ :=
    BoundedTreeLimit.compactness G (fun j => (C j).tree) root w wn N (fun j => (C j).few) cutUpper
  let tau := sh ∘ σ
  have corelim : Tendsto (fun j => l (σ j)) atTop (𝓝 M.length) := by
    convert clim using 1
    funext j
    exact (lenEq (σ j)).symm
  have origlim : Tendsto (fun j => (Q (tau j)).length) atTop (𝓝 M.length) := by
    have both := corelim.add (losslim.comp mono.tendsto_atTop)
    rw [add_zero] at both
    convert both using 1
    funext j
    change (Q (sh (σ j))).length = l (σ j) + ((Q (sh (σ j))).length-l (σ j))
    ring
  let r (j : ℕ) := z (σ j)+(Q (tau j)).mesh
  have rn (j : ℕ) : 0 ≤ r j := add_nonneg (zn _) (by positivity)
  have rlim : Tendsto r atTop (𝓝 0) := by
    have h := (zlim.comp mono.tendsto_atTop).add (meshLim.comp (shmono.comp mono).tendsto_atTop)
    rw [add_zero] at h
    convert h using 1
    funext j
    rfl
  have lift (j : ℕ) := (C (σ j)).realization (Q (tau j)).tree (Q (tau j)).root
    (root (σ j)) (P := (Q (tau j)).P)
  choose embed iso _ near using lift
  have glued (j : ℕ) := lift_core_coordinates (embed j) (iso j) (point j) (onto j) target ontoT
    (rn j) (near j) (compare j)
  choose D old lim oldSurj limSurj distBound using glued
  exact ⟨M,ge_of_tendsto' origlim (fun j => lower (tau j)),
    le_of_tendsto' origlim (fun j => upper (tau j)),tau,shmono.comp mono,origlim,
    (fun j => e j+2*r j),fun j => by positivity [en j,rn j],
    (by simpa only [add_zero,mul_zero] using elim.add ((tendsto_const_nhds (x := (2:ℝ))).mul rlim)),
    D,old,lim,oldSurj,limSurj,distBound⟩

end NormalizedTree
end GraphBurning

#print axioms GraphBurning.NormalizedTree.compactness_of_small_deficit
