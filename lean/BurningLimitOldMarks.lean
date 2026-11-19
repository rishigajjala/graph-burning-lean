import BurningLimitLandmarks

namespace GraphBurning.LimitTransport

open SimpleGraph Finset Filter
open scoped Classical Topology

/-- Conversely, any moving finite tuple on the original pieces has a
subsequence of corresponding limit points. This applies to designated
old vertices which move into the interior of a limiting edge. -/
theorem subsequence_of_marks {I Y : Type*} {A : ℕ→Type*} [Fintype I] [MetricSpace Y] [CompactSpace Y]
    {X : ℕ→Type*} [∀ j,PseudoMetricSpace (X j)] (old : ∀ j,A j→X j) (limit : ∀ j,A j→Y)
    (onto : ∀ j,Function.Surjective (old j)) {err : ℕ→ℝ} (conv : Tendsto err atTop (𝓝 0))
    (distort : ∀ j a b,|dist (old j a) (old j b)-dist (limit j a) (limit j b)|≤err j)
    (s : ∀ j,I→X j) :
    ∃ τ : ℕ→ℕ,StrictMono τ ∧ ∃ v : I→Y, ∀ i l,
      Tendsto (fun j => dist (s (τ j) i) (s (τ j) l)) atTop (𝓝 (dist (v i) (v l))) := by
  classical
  choose c repr using fun j i => onto j (s j i)
  let moved (j : ℕ) (i : I) := limit j (c j i)
  obtain ⟨v,τ,inc,h⟩ := CompactSpace.tendsto_subseq moved
  refine ⟨τ,inc,v,fun i l => ?_⟩
  have atSite (i : I) : Tendsto (fun j => moved (τ j) i) atTop (𝓝 (v i)) :=
    ((continuous_apply i).tendsto v).comp h
  have pair := (atSite i).dist (atSite l)
  have err0 := conv.comp inc.tendsto_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun j => dist (moved (τ j) i) (moved (τ j) l)-err (τ j))
    (h := fun j => dist (moved (τ j) i) (moved (τ j) l)+err (τ j))
    (by simpa using pair.sub err0) (by simpa using pair.add err0)
  · filter_upwards with j
    have p := (abs_le.mp (distort (τ j) (c (τ j) i) (c (τ j) l))).1
    rw [repr,repr] at p
    dsimp [moved]; linarith
  · filter_upwards with j
    have p := (abs_le.mp (distort (τ j) (c (τ j) i) (c (τ j) l))).2
    rw [repr,repr] at p
    dsimp [moved]; linarith

end GraphBurning.LimitTransport
