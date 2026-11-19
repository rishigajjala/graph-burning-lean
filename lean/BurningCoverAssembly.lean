import SpanningTreeReduction

namespace GraphBurningProbe

open SimpleGraph

universe u w

/-- Subsets that cover all vertices can use local covers independently
    if their sets of permitted radius labels are pairwise disjoint. -/
theorem burnsWithin_of_piece_covers {V : Type u} {I : Type w} [Nonempty V]
    {G : SimpleGraph V} {M : ℕ} (pieces : I → Set V) (labels : I → Set (Fin M))
    (hpieces : ∀ x : V, ∃ i, x ∈ pieces i)
    (disjoint : Pairwise fun i j => Disjoint (labels i) (labels j))
    (localCovers : ∀ i, ∃ centers : labels i → V,
      ∀ x ∈ pieces i, ∃ r : labels i, G.dist (centers r) x ≤ r.val.val) :
    BurnsWithin G M := by
  classical
  let localCenters (i : I) := Classical.choose (localCovers i)
  let centers (r : Fin M) : V :=
    if h : ∃ i, r ∈ labels i then
      localCenters (Classical.choose h) ⟨r, Classical.choose_spec h⟩
    else Classical.arbitrary V
  refine ⟨centers, fun x => ?_⟩
  obtain ⟨i, hi⟩ := hpieces x
  obtain ⟨r, hr⟩ := Classical.choose_spec (localCovers i) x hi
  have he : ∃ j, r.val ∈ labels j := ⟨i,r.property⟩
  have heq : Classical.choose he = i := by
    by_contra hne
    exact Set.disjoint_left.mp (disjoint hne) (Classical.choose_spec he) r.property
  refine ⟨r.val, ?_⟩
  simp only [centers, dif_pos he]
  have applyLocal (j : I) (hj : j = i) (hm : r.val ∈ labels j) :
      G.dist (localCenters j ⟨r.val, hm⟩) x ≤ r.val.val := by
    subst j
    exact hr
  exact applyLocal _ heq (Classical.choose_spec he)

/-- Increasing the radii by h covers every vertex within distance h
    of a vertex already covered. -/
theorem enlarge_cover {V : Type u} {G : SimpleGraph V} (conn : G.Connected)
    {I : Type w} (r : I → ℕ) (centers : I → V) (S : Set V) (h : ℕ)
    (covered : ∀ y ∈ S, ∃ i, G.dist (centers i) y ≤ r i)
    (nearby : ∀ x, ∃ y ∈ S, G.dist y x ≤ h) :
    ∀ x, ∃ i, G.dist (centers i) x ≤ r i + h := by
  intro x
  obtain ⟨y, hy, hdist⟩ := nearby x
  obtain ⟨i, hi⟩ := covered y hy
  exact ⟨i, (conn.dist_triangle).trans (Nat.add_le_add hi hdist)⟩

#print axioms burnsWithin_of_piece_covers
#print axioms enlarge_cover

end GraphBurningProbe
