import SpanningTreeReduction
import Mathlib.Data.Finset.Max

namespace GraphBurningProbe

/-- Coordinate of a point measured from the chosen end of a path. -/
def pathOffset (left : Bool) (length t : ℕ) : ℕ :=
  if left then t else length - t

/-- Distance data obtained when an edge between two sides of a tree is
replaced by a path of `length` edges. The map `point` is used only at
coordinates between zero and `length`. The depth of an old vertex is
its distance to the endpoint on its own side. -/
structure EdgeReplacement {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (length : ℕ) where
  incl : V → W
  side : V → Bool
  depth : V → ℕ
  point : ℕ → W
  vertices : ∀ w, (∃ v, incl v = w) ∨ ∃ t, 0 < t ∧ t < length ∧ point t = w
  sameSide : ∀ v w, side v = side w → H.dist (incl v) (incl w) ≤ G.dist v w
  viaEnd : ∀ v w, side v = side w → H.dist (incl v) (incl w) ≤ depth v + depth w
  across : ∀ v w, side v ≠ side w → depth v + 1 + depth w ≤ G.dist v w
  toPath : ∀ v t, t ≤ length → H.dist (incl v) (point t) ≤ depth v + pathOffset (side v) length t
  alongPath : ∀ u t, u ≤ length → t ≤ length → H.dist (point u) (point t) ≤ (u-t) + (t-u)

private theorem walk_coord_dist {W : Type*} {H : SimpleGraph W} {a b : W}
    (P : H.Walk a b) (i j : ℕ) :
    H.dist (P.getVert i) (P.getVert j) ≤ (i - j) + (j - i) := by
  have forward (x y : ℕ) (hxy : x ≤ y) :
      H.dist (P.getVert x) (P.getVert y) ≤ y - x := by
    have h := SimpleGraph.dist_le ((P.drop x).take (y-x))
    rw [SimpleGraph.Walk.take_length, SimpleGraph.Walk.drop_getVert,
        Nat.add_sub_of_le hxy] at h
    exact h.trans (min_le_left _ _)
  rcases le_total i j with h | h
  · simpa [Nat.sub_eq_zero_of_le h] using forward i j h
  · rw [SimpleGraph.dist_comm]
    simpa [Nat.sub_eq_zero_of_le h] using forward j i h

/-- An actual replacement walk supplies the coordinate estimates in
`EdgeReplacement`. It suffices to cover the new vertex set by the old
vertices and the walk, preserve same-side distances, bound distances
to the two endpoints, and separate the two sides in the old graph. -/
def EdgeReplacement.ofWalk {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (conn : H.Connected) (incl : V → W) (side : V → Bool) (depth : V → ℕ)
    (a b : V) (P : H.Walk (incl a) (incl b))
    (covers : ∀ w, (∃ v, incl v = w) ∨ w ∈ P.support)
    (same : ∀ v w, side v = side w → H.dist (incl v) (incl w) ≤ G.dist v w)
    (sep : ∀ v w, side v ≠ side w → depth v + 1 + depth w ≤ G.dist v w)
    (ends : ∀ v, H.dist (incl v) (if side v then incl a else incl b) ≤ depth v) :
    EdgeReplacement G H P.length where
  incl := incl
  side := side
  depth := depth
  point := P.getVert
  sameSide := same
  across := sep
  vertices w := by
    rcases covers w with hold | hmem
    · exact Or.inl hold
    obtain ⟨t, hpoint, ht⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hmem
    by_cases hzero : t = 0
    · exact Or.inl ⟨a, by simpa [hzero] using hpoint⟩
    by_cases hlast : t = P.length
    · exact Or.inl ⟨b, by simpa [hlast] using hpoint⟩
    exact Or.inr ⟨t, by omega, by omega, hpoint⟩
  viaEnd v w hside := by
    let e := if side v then incl a else incl b
    have h₁ : H.dist (incl v) e ≤ depth v := ends v
    have h₂ : H.dist e (incl w) ≤ depth w := by
      rw [SimpleGraph.dist_comm]
      simpa [e, hside] using ends w
    exact conn.dist_triangle.trans (Nat.add_le_add h₁ h₂)
  toPath v t ht := by
    cases hs : side v with
    | true =>
      have hd : H.dist (incl v) (incl a) ≤ depth v := by simpa [hs] using ends v
      have ht' : H.dist (incl a) (P.getVert t) ≤ t := by
        simpa using walk_coord_dist P 0 t
      simpa [hs, pathOffset] using conn.dist_triangle.trans (Nat.add_le_add hd ht')
    | false =>
      have hd : H.dist (incl v) (incl b) ≤ depth v := by simpa [hs] using ends v
      have ht' : H.dist (incl b) (P.getVert t) ≤ P.length - t := by
        simpa [Nat.sub_eq_zero_of_le ht] using walk_coord_dist P P.length t
      simpa [hs, pathOffset] using conn.dist_triangle.trans (Nat.add_le_add hd ht')
  alongPath i j _ _ := walk_coord_dist P i j

/-- Replacing one edge by a path of length `2M` extends a burning cover
in `M-1` rounds to one in `M` rounds. The theorem uses the explicit
distance data in `EdgeReplacement`. -/
theorem burnsWithin_edgeReplacement {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {M : ℕ} (hM : 2 ≤ M) (X : EdgeReplacement G H (2*M))
    (hcover : BurnsWithin G (M-1)) : BurnsWithin H M := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k, M = k+2 := ⟨M-2, by omega⟩
  change BurnsWithin G (k+1) at hcover
  obtain ⟨c, hc⟩ := hcover
  let excess (i : Fin (k+1)) := i.val - X.depth (c i)
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ excess Finset.univ_nonempty
  let p := excess j
  let s := X.side (c j)
  let L := 2*(k+2)
  let pos := pathOffset s L (k+2+p)
  have hp : p ≤ k := by
    dsimp [p, excess]
    have := j.isLt
    omega
  have hpos : pos ≤ L := by
    dsimp [pos, pathOffset, L]
    split <;> omega
  have hmax (i : Fin (k+1)) : excess i ≤ p := hj i (Finset.mem_univ _)
  have hdepth (hp' : 0 < p) : X.depth (c j) + p = j.val := by
    dsimp [p, excess] at *
    omega
  let centers : Fin (k+2) → W := Fin.lastCases (X.point pos) (fun i => X.incl (c i))
  refine ⟨centers, fun w => ?_⟩
  have oldBall (i : Fin (k+1)) (h : H.dist (X.incl (c i)) w ≤ i.val) :
      ∃ z : Fin (k+2), H.dist (centers z) w ≤ z.val :=
    ⟨i.castSucc, by simpa [centers] using h⟩
  have newBall (h : H.dist (X.point pos) w ≤ k+1) :
      ∃ z : Fin (k+2), H.dist (centers z) w ≤ z.val :=
    ⟨Fin.last _, by simpa [centers] using h⟩
  rcases X.vertices w with ⟨v, rfl⟩ | ⟨t, ht, htL, rfl⟩
  · obtain ⟨i, hi⟩ := hc v
    by_cases hside : X.side (c i) = X.side v
    · exact oldBall i ((X.sameSide _ _ hside).trans hi)
    have hcross := (X.across _ _ hside).trans hi
    have hiMax := hmax i
    change i.val - X.depth (c i) ≤ p at hiMax
    have hv : X.depth v + 1 ≤ p := by omega
    by_cases hvside : X.side v = s
    · apply oldBall j
      have hvia := X.viaEnd (c j) v hvside.symm
      have hreach := hdepth (by omega)
      omega
    · apply newBall
      rw [SimpleGraph.dist_comm]
      have hpath := X.toPath v pos hpos
      have hoff : pathOffset (X.side v) L pos = L - (k+2+p) := by
        cases hs : s <;> cases hvs : X.side v <;>
          simp_all [pos, pathOffset, L]
      rw [hoff] at hpath
      dsimp [L] at hpath
      omega
  · let u := pathOffset s L t
    have hu : 0 < u := by
      cases hs : s <;> simp [u, hs, pathOffset, L] <;> omega
    by_cases hlow : u ≤ p
    · apply oldBall j
      have hpath := X.toPath (c j) t htL.le
      change H.dist (X.incl (c j)) (X.point t) ≤ X.depth (c j) + u at hpath
      have hreach := hdepth (by omega)
      omega
    · apply newBall
      have hpath := X.alongPath pos t hpos htL.le
      apply hpath.trans
      cases hs : s <;> simp [u, pos, hs, pathOffset, L] at hlow ⊢ <;> omega

end GraphBurningProbe
