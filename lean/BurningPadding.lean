import BurningAssembly
import Mathlib.Data.Fintype.EquivFin

namespace GraphBurningProbe

open SimpleGraph

/-- Mapping every ball center along a surjective graph homomorphism
pushes a burning cover of a connected graph down to the target. -/
theorem burnsWithin_of_surjective_hom {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (hsurj : Function.Surjective f) (hconn : G.Connected) {k : ℕ}
    (hcover : BurnsWithin G k) : BurnsWithin H k := by
  obtain ⟨c, hc⟩ := hcover
  refine ⟨fun i => f (c i), ?_⟩
  intro w
  obtain ⟨v, rfl⟩ := hsurj w
  obtain ⟨i, hi⟩ := hc v
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist (c i) v
  refine ⟨i, (SimpleGraph.dist_le (p.map f)).trans ?_⟩
  simpa only [SimpleGraph.Walk.length_map, hp] using hi

/-- Give a larger vertex set all the edges allowed by a retraction to a
nontrivial connected graph. Its section copy is connected, and every
other vertex reaches that copy in two steps via a neighbor of its image. -/
theorem connected_comap_of_section {V W : Type*} [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) (ι : V → W) (r : W → V) (hret : Function.LeftInverse r ι) :
    (G.comap r).Connected := by
  have hr (v : V) : r (ι v) = v := hret v
  let inc : G →g G.comap r :=
    ⟨ι, fun {a b} hab => by simpa only [SimpleGraph.comap_adj, hr] using hab⟩
  have toSection (x : W) : (G.comap r).Reachable x (ι (r x)) := by
    have hmem : r x ∈ G.support := by rw [hG.preconnected.support_eq_univ]; trivial
    obtain ⟨w, hw⟩ := hmem
    change G.Adj (r x) w at hw
    have hfirst : (G.comap r).Adj x (ι w) := by
      simpa only [SimpleGraph.comap_adj, hr] using hw
    have hsecond : (G.comap r).Adj (ι w) (ι (r x)) := by
      simpa only [SimpleGraph.comap_adj, hr] using hw.symm
    exact hfirst.reachable.trans hsecond.reachable
  letI : Nonempty W := Nonempty.map ι hG.nonempty
  apply SimpleGraph.Connected.mk
  intro x y
  have hmid : (G.comap r).Reachable (ι (r x)) (ι (r y)) :=
    (hG (r x) (r y)).map inc
  exact (toSection x).trans (hmid.trans (toSection y).symm)

/-- A counterexample tree can be padded to the square of its burning
parameter. The padded tree is a spanning tree of the pullback graph.
A cover would push down to a cover of the original tree. -/
theorem pad_square_counterexample (V : Type*) [Fintype V] (T : SimpleGraph V)
    (ht : T.IsTree) (hbad : ¬ BurnsWithin T (ceilSqrt (Fintype.card V))) :
    ∃ ℓ, SquareTreeCounterexample (ceilSqrt (Fintype.card V)) ℓ := by
  classical
  letI : Nonempty V := ht.connected.nonempty
  rcases subsingleton_or_nontrivial V with hs | hn
  · letI : Subsingleton V := hs
    have h1 : Fintype.card V = 1 := by
      have hle := Fintype.card_le_one_iff_subsingleton.mpr hs
      have hpos : 0 < Fintype.card V := Fintype.card_pos
      omega
    exfalso
    apply hbad
    rw [h1]
    change BurnsWithin T 1
    refine ⟨fun _ => Classical.arbitrary V, fun v => ⟨0, ?_⟩⟩
    rw [Subsingleton.elim (Classical.arbitrary V) v]
    simp
  · letI : Nontrivial V := hn
    let M := ceilSqrt (Fintype.card V)
    have horder : Fintype.card V ≤ M ^ 2 := ceilSqrt_le_iff.mp le_rfl
    obtain ⟨ι⟩ : Nonempty (V ↪ Fin (M * M)) :=
      Function.Embedding.nonempty_of_card_le (by simpa [pow_two] using horder)
    let r := Function.invFun (ι : V → Fin (M * M))
    have hret : Function.LeftInverse r ι := Function.leftInverse_invFun ι.injective
    have hconn := connected_comap_of_section ht.connected ι r hret
    obtain ⟨S, hsub, htree⟩ := hconn.exists_isTree_le
    refine ⟨leafCount S, S, htree, rfl, ?_⟩
    intro hcover
    let f : S →g T := (SimpleGraph.Hom.comap r T).comp (.ofLE hsub)
    exact hbad (burnsWithin_of_surjective_hom f hret.surjective htree.connected hcover)

universe u

/-- After padding, three remaining inputs suffice to derive the paper's
large-order graph bound: bounded leaves, leaf-preserving descent, and
the bound above the leaf threshold for square-order trees. -/
theorem sufficientlyLargeGraphBound_of_leaf_inputs
    (hfew : ∀ L, ∃ N, ∀ M ℓ, N ≤ M → ℓ ≤ L → ¬ SquareTreeCounterexample M ℓ)
    (hshorten : ∀ M ℓ, SquareTreeCounterexample M ℓ → 4 * ℓ ≤ M →
      ∃ m < M, SquareTreeCounterexample m ℓ)
    (hmany : ∃ K, ∀ M ℓ, K ≤ M → M < 4 * ℓ → ¬ SquareTreeCounterexample M ℓ) :
    SufficientlyLargeGraphBound.{u} :=
  sufficientlyLargeGraphBound_of_square_inputs pad_square_counterexample hfew hshorten hmany

end GraphBurningProbe
