import BurningAttachedPath
import BurningLeafThreshold
import BurningOddPartition
import BurningCoverAssembly

namespace GraphBurningProbe

open SimpleGraph Finset

/-- A connected bounded part with a path attached at its first vertex. -/
structure AttachedPathPiece {V : Type*} (G : SimpleGraph V) where
  core : Finset V
  connected : (G.induce (↑core : Set V)).Connected
  length : ℕ
  positive : 0 < length
  path : Fin length → V
  consecutive : ∀ i j, i.val+1=j.val → G.Adj (path i) (path j)
  root : core
  link : G.Adj root.val (path ⟨0,positive⟩)

namespace AttachedPathPiece

variable {V : Type*} {G : SimpleGraph V}

def vertices (P : AttachedPathPiece G) : Set V := ↑P.core ∪ Set.range P.path

def order (P : AttachedPathPiece G) : ℕ := P.core.card + P.length

end AttachedPathPiece

/-- A family of long paths with bounded connected parts at their ends can
    use distinct burning radii when their total order is a square. -/
theorem burnsWithin_of_long_attached_paths (p h : ℕ) :
    ∃ K, ∀ {V : Type*} {G : SimpleGraph V} (pieces : Fin (p+1) → AttachedPathPiece G)
      (M : ℕ), (∀ i, (pieces i).core.card ≤ h) → (∀ i, K ≤ (pieces i).order) →
      (∑ i, (pieces i).order) = M^2 → (∀ v : V, ∃ i, v ∈ (pieces i).vertices) →
      BurnsWithin G M := by
  classical
  obtain ⟨L, partition⟩ := long_path_odd_partition p
  refine ⟨max L (h^2+1), ?_⟩
  intro V G pieces M small long total every
  obtain ⟨color, exactCap⟩ := partition M (fun i => (pieces i).order)
    (fun i => (le_max_left _ _).trans (long i)) total
  let radii (i : Fin (p+1)) := (range M).filter (fun j => color j = i)
  let labels (i : Fin (p+1)) : Set (Fin M) := {j | color j.val = i}
  letI : Nonempty V := ⟨(pieces 0).root.val⟩
  have separate : Pairwise (fun i j => Disjoint (labels i) (labels j)) := by
    intro i j different
    apply Set.disjoint_left.mpr
    intro r ri rj
    exact different (ri.symm.trans rj)
  apply burnsWithin_of_piece_covers (fun i => (pieces i).vertices) labels every separate
  intro i
  let P := pieces i
  have cap : ∑ r ∈ radii i, (2*r+1) = P.order := by
    rw [show radii i = (range M).filter (fun j => color j = i) from rfl, sum_filter]
    exact exactCap i
  have excess : h^2 < ∑ r ∈ radii i, (2*r+1) := by
    rw [cap]
    exact lt_of_lt_of_le (Nat.lt_succ_self _) ((le_max_right _ _).trans (long i))
  obtain ⟨r, hr, hrh⟩ := exists_large_radius_for_capacity (radii i) h excess
  obtain ⟨c, onCore, onPath⟩ := cover_attached_path_with_labels P.core P.connected
    P.positive P.path P.consecutive P.root P.link (radii i) hr ((small i).trans hrh) cap.ge
  let toRadius (r : labels i) : radii i :=
    ⟨r.val.val, mem_filter.mpr ⟨mem_range.mpr r.val.isLt,r.property⟩⟩
  let fromRadius (r : radii i) : labels i :=
    ⟨⟨r.val, mem_range.mp (mem_filter.mp r.property).1⟩,(mem_filter.mp r.property).2⟩
  refine ⟨fun r => c (toRadius r), fun x hx => ?_⟩
  have localCover : ∃ r : radii i, G.dist (c r) x ≤ r.val := by
    change x ∈ (↑P.core : Set V) ∪ Set.range P.path at hx
    rcases hx with hcore | ⟨j, rfl⟩
    · exact onCore x hcore
    · exact onPath j
  obtain ⟨r, hits⟩ := localCover
  exact ⟨fromRadius r, hits⟩

#print axioms burnsWithin_of_long_attached_paths


/-- The reserve can be chosen uniformly over a bounded number of pieces. -/
theorem burnsWithin_of_bounded_number_long_attached_paths (P h : ℕ) :
    ∃ K, ∀ p ≤ P, ∀ {V : Type*} {G : SimpleGraph V}
      (pieces : Fin (p+1) → AttachedPathPiece G) (M : ℕ),
      (∀ i, (pieces i).core.card ≤ h) → (∀ i, K ≤ (pieces i).order) →
      (∑ i, (pieces i).order) = M^2 → (∀ v : V, ∃ i, v ∈ (pieces i).vertices) →
      BurnsWithin G M := by
  classical
  choose need good using (fun p : Fin (P+1) => burnsWithin_of_long_attached_paths p.val h)
  refine ⟨(univ : Finset (Fin (P+1))).sup need, ?_⟩
  intro p hp V G pieces M small long total every
  let i : Fin (P+1) := ⟨p, by omega⟩
  exact good i pieces M small (fun j => (le_sup (f := need) (mem_univ i)).trans (long j)) total every

#print axioms burnsWithin_of_bounded_number_long_attached_paths

end GraphBurningProbe
