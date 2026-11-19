import BurningTwoBalls
import BurningPathPacking

namespace GraphBurningProbe

open SimpleGraph Finset

private theorem hom_dist_le_of_reachable {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G →g H) {u v : V}
    (reachable : G.Reachable u v) : H.dist (f u) (f v) ≤ G.dist u v := by
  obtain ⟨w, len⟩ := reachable.exists_walk_length_eq_dist
  simpa only [Walk.length_map,len] using SimpleGraph.dist_le (w.map f)

/-- A connected graph with at most 2r+1 vertices has a radius-r center. -/
theorem center_of_small_connected_graph {V : Type*} [Fintype V] {G : SimpleGraph V}
    (conn : G.Connected) (r : ℕ) (small : Fintype.card V ≤ 2*r+1) :
    ∃ c : V, ∀ x : V, G.dist c x ≤ r := by
  obtain ⟨T, hTG, hT⟩ := conn.exists_isTree_le
  have pair (x : V) (_ : x ∈ (univ : Finset V)) (y : V) (_ : y ∈ (univ : Finset V)) :
      T.dist x y ≤ 2*r := by
    obtain ⟨p,hp,len⟩ := hT.connected.exists_path_of_dist x y
    have bound := hp.length_lt
    omega
  obtain ⟨c, cover⟩ := GraphBurning.exists_center_of_pair_distance hT r pair
  exact ⟨c, fun x => (SimpleGraph.Reachable.dist_anti hTG (hT.connected c x)).trans
    (cover x (mem_univ x))⟩

private def prefixImage {V : Type*} (C : Finset V) {l k : ℕ} (hk : k ≤ l)
    (path : Fin l → V) (x : Sum (↑C) (Fin k)) : V :=
  match x with
  | .inl a => a.val
  | .inr i => path (Fin.castLE hk i)

/-- First put a connected part and an initial segment of its attached path
    into one ball. The bound is on the order of the two pieces combined. -/
private theorem cover_connected_prefix {V : Type*} {G : SimpleGraph V} (C : Finset V)
    (Cconn : (G.induce (↑C : Set V)).Connected)
    {l k r : ℕ} (kpos : 0 < k) (hk : k ≤ l)
    (path : Fin l → V)
    (step : ∀ (i j : Fin l), i.val+1 = j.val → G.Adj (path i) (path j))
    (root : C) (link : G.Adj root.val (path ⟨0, lt_of_lt_of_le kpos hk⟩))
    (small : C.card+k ≤ 2*r+1) :
    ∃ c : V, (∀ x ∈ C, G.dist c x ≤ r) ∧
      ∀ i : Fin k, G.dist c (path (Fin.castLE hk i)) ≤ r := by
  classical
  let img := prefixImage C hk path
  let H := G.comap img
  let left : G.induce (↑C : Set V) →g H :=
    ⟨Sum.inl, fun {_ _} h => h⟩
  let right : pathGraph k →g H :=
    ⟨Sum.inr, fun {i j} h => by
      rcases pathGraph_adj.mp h with h | h
      · exact step _ _ h
      · exact (step _ _ h).symm⟩
  let first : Fin k := ⟨0,kpos⟩
  have bridge : H.Adj (Sum.inl root) (Sum.inr first) := link
  have reach (v : Sum (↑C) (Fin k)) : H.Reachable (.inl root) v := by
    cases v with
    | inl x => exact (Cconn root x).map left
    | inr i => exact bridge.reachable.trans ((pathGraph_preconnected k first i).map right)
  letI : Nonempty (Sum (↑C) (Fin k)) := ⟨.inl root⟩
  have connected : H.Connected := ⟨fun u v => (reach u).symm.trans (reach v)⟩
  have card : Fintype.card (Sum (↑C) (Fin k)) ≤ 2*r+1 := by simpa using small
  obtain ⟨c,hit⟩ := center_of_small_connected_graph connected r card
  let f : H →g G := SimpleGraph.Hom.comap img G
  refine ⟨img c, ?_, ?_⟩
  · intro x hx
    let v : Sum (↑C) (Fin k) := .inl ⟨x,hx⟩
    exact (hom_dist_le_of_reachable f (connected c v)).trans (hit v)
  · intro i
    exact (hom_dist_le_of_reachable f (connected c (.inr i))).trans (hit (.inr i))

/-- A sufficiently large assigned radius can absorb a bounded connected part
    at the end of a path. All other radii cover the remaining path. -/
theorem cover_attached_path_with_labels {V : Type*} {G : SimpleGraph V}
    (C : Finset V) (Cconn : (G.induce (↑C : Set V)).Connected)
    {l : ℕ} (positive : 0 < l) (path : Fin l → V)
    (step : ∀ (i j : Fin l), i.val+1 = j.val → G.Adj (path i) (path j))
    (root : C) (link : G.Adj root.val (path ⟨0,positive⟩))
    (S : Finset ℕ) {r : ℕ} (hr : r ∈ S) (big : C.card ≤ r)
    (enough : C.card+l ≤ ∑ j ∈ S, (2*j+1)) :
    ∃ c : S → V, (∀ x ∈ C, ∃ j : S, G.dist (c j) x ≤ j.val) ∧
      ∀ i : Fin l, ∃ j : S, G.dist (c j) (path i) ≤ j.val := by
  classical
  let k := min l (2*r+1-C.card)
  have hkl : k ≤ l := min_le_left _ _
  have kpos : 0 < k := by dsimp [k]; omega
  have small : C.card+k ≤ 2*r+1 := by dsimp [k]; omega
  obtain ⟨head, onC, onPrefix⟩ :=
    cover_connected_prefix C Cconn kpos hkl path step root link small
  have ht : l-k ≤ ∑ j ∈ S.erase r, (2*j+1) := by
    have hsplit := sum_erase_add S (fun j => 2*j+1) hr
    dsimp [k]
    omega
  let tailMap (i : Fin (l-k)) : V := path ⟨k+i.val, by have := i.isLt; omega⟩
  let tailHom : pathGraph (l-k) →g G :=
    ⟨tailMap, fun {i j} h => by
      rcases pathGraph_adj.mp h with h | h
      · exact step _ _ (by change k+i.val+1 = k+j.val; omega)
      · exact (step _ _ (by change k+j.val+1 = k+i.val; omega)).symm⟩
  have tCover : ∃ c : S.erase r → V,
      ∀ i : Fin (l-k), ∃ j : S.erase r, G.dist (c j) (tailMap i) ≤ j.val := by
    by_cases hTail : 0 < l-k
    · obtain ⟨center, cover⟩ := path_cover_by_finset hTail (S.erase r) ht
      refine ⟨fun j => tailMap (center j), fun i => ?_⟩
      obtain ⟨j,hj⟩ := cover i
      exact ⟨j,(hom_dist_le_of_reachable tailHom
        (pathGraph_preconnected _ (center j) i)).trans hj⟩
    · exact ⟨fun _ => head, fun i => by have := i.isLt; omega⟩
  obtain ⟨tailCenter, onTail⟩ := tCover
  let center (j : S) : V :=
    if hj : j.val = r then head else tailCenter ⟨j.val, mem_erase.mpr ⟨hj,j.property⟩⟩
  refine ⟨center, ?_, ?_⟩
  · intro x hx
    exact ⟨⟨r,hr⟩, by simpa [center] using onC x hx⟩
  · intro i
    by_cases hi : i.val < k
    · let i' : Fin k := ⟨i.val,hi⟩
      have same : Fin.castLE hkl i' = i := Fin.ext rfl
      exact ⟨⟨r,hr⟩, by simpa [center,same] using onPrefix i'⟩
    · let j : Fin (l-k) := ⟨i.val-k, by have := i.isLt; omega⟩
      have same : tailMap j = path i := by
        apply congrArg path
        apply Fin.ext
        change k+(i.val-k) = i.val
        omega
      obtain ⟨a, ha⟩ := onTail j
      obtain ⟨ane,aS⟩ := mem_erase.mp a.property
      exact ⟨⟨a.val,aS⟩, by simpa [center,ane,same] using ha⟩

#print axioms cover_attached_path_with_labels

end GraphBurningProbe
