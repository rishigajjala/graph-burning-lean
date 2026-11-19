import BurningPath
import Mathlib.Tactic.Linarith

namespace GraphBurningProbe
open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- A nonempty list of successive vertices, indexed by its positions. -/
structure SpineList (G : SimpleGraph V) where
  order : ℕ
  pos : 0 < order
  vertex : Fin order → V
  step : ∀ i j : Fin order, i.val + 1 = j.val → G.Adj (vertex i) (vertex j)

namespace SpineList

/-- A walk gives a spine list in its usual vertex order. -/
def ofWalk {u v : V} (P : G.Walk u v) : SpineList G where
  order := P.length+1
  pos := by omega
  vertex := fun i => P.getVert i.val
  step := by
    intro i j h
    rw [← h]
    exact P.adj_getVert_succ (by have := j.isLt; omega)

@[simp] theorem ofWalk_order {u v : V} (P : G.Walk u v) : (ofWalk P).order = P.length+1 := rfl

@[simp] theorem ofWalk_vertex {u v : V} (P : G.Walk u v) (i : Fin (P.length+1)) :
    (ofWalk P).vertex i = P.getVert i.val := rfl

theorem exists_ofWalk_vertex_of_mem_support {u v x : V} {P : G.Walk u v} (hx : x ∈ P.support) :
    ∃ i : Fin (ofWalk P).order, (ofWalk P).vertex i = x := by
  obtain ⟨j,hj,hle⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hx
  exact ⟨⟨j, Nat.lt_succ_of_le hle⟩, hj⟩

/-- The segment after deleting an initial interval. -/
private def drop (S : SpineList G) (d : ℕ) (hd : d < S.order) : SpineList G where
  order := S.order - d
  pos := by omega
  vertex := fun i => S.vertex ⟨d+i.val, by have := i.isLt; omega⟩
  step := fun i j h => S.step _ _ (by change d+i.val+1=d+j.val; omega)

/-- One center of radius r covers the first 2r+1 positions, or the
whole list if it is shorter. -/
private theorem cover_front (S : SpineList G) (r : ℕ) : ∃ c : V, ∀ i : Fin S.order,
    i.val < 2*r+1 → G.dist c (S.vertex i) ≤ r := by
  let j : Fin S.order := ⟨min r (S.order - 1), by have := S.pos; omega⟩
  let f : pathGraph S.order →g G := ⟨S.vertex, fun {a b} h => by
    rcases pathGraph_adj.mp h with h | h
    · exact S.step _ _ h
    · exact (S.step _ _ h).symm⟩
  refine ⟨S.vertex j, fun i hi => ?_⟩
  obtain ⟨P, hP⟩ := (pathGraph_preconnected S.order j i).exists_walk_length_eq_dist
  have lo := SimpleGraph.dist_le (P.map f)
  rw [SimpleGraph.Walk.length_map, hP] at lo
  apply lo.trans
  apply (path_dist_le_iff j i).mpr
  change min r (S.order-1) ≤ i.val+r ∧ i.val ≤ min r (S.order-1)+r
  have := i.isLt
  omega

def totalOrder (paths : List (SpineList G)) : ℕ := (paths.map SpineList.order).sum

private def Covered (paths : List (SpineList G)) (m : ℕ) : Prop :=
  ∃ c : Fin m → V, ∀ S ∈ paths, ∀ i : Fin S.order, ∃ j : Fin m, G.dist (c j) (S.vertex i) ≤ j.val

private theorem covered_nil [Nonempty V] (m : ℕ) : Covered (G := G) [] m :=
  ⟨fun _ => Classical.choice inferInstance, by simp⟩

/-- If the total order is at most k², the balls with labels below
k+q−1 suffice for q nonempty lists. Consume the largest label first. -/
private theorem greedy [Nonempty V] (m : ℕ) (paths : List (SpineList G)) (k : ℕ)
    (hs : totalOrder paths ≤ k*k) (hq : k+paths.length ≤ m+1) : Covered paths m := by
  induction m generalizing paths k with
  | zero =>
    cases paths with
    | nil => exact covered_nil 0
    | cons S rest =>
      have hs' : S.order + totalOrder rest ≤ k*k := hs
      simp only [List.length_cons] at hq
      have hk : k = 0 := by omega
      rw [hk] at hs'
      have := S.pos
      omega
  | succ m ih =>
    cases paths with
    | nil => exact covered_nil _
    | cons S rest =>
      have ht : S.order + totalOrder rest ≤ k*k := hs
      simp only [List.length_cons] at hq
      obtain ⟨c,hc⟩ := S.cover_front m
      by_cases small : S.order ≤ 2*m+1
      · obtain ⟨b,hb⟩ := ih rest k (by omega) (by omega)
        refine ⟨Fin.lastCases c b, ?_⟩
        intro T hT i
        rcases List.mem_cons.mp hT with rfl | hT
        · exact ⟨Fin.last m, by simpa using hc i (by have := i.isLt; omega)⟩
        · obtain ⟨j,hj⟩ := hb T hT i
          exact ⟨j.castSucc, by simpa using hj⟩
      · let d := 2*m+1
        have hd : d < S.order := Nat.lt_of_not_ge small
        let T := S.drop d hd
        have hk : k ≠ 0 := by rintro rfl; simp at ht; omega
        obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
        have hs' : totalOrder (T::rest) ≤ a*a := by
          change S.order - (2*m+1) + totalOrder rest ≤ a*a
          simp only [Nat.succ_mul, Nat.mul_succ] at ht
          omega
        obtain ⟨b,hb⟩ := ih (T::rest) a hs' (by simp; omega)
        refine ⟨Fin.lastCases c b, ?_⟩
        intro U hU i
        rcases List.mem_cons.mp hU with hU | hU
        · subst U
          by_cases front : i.val < d
          · exact ⟨Fin.last m, by simpa using hc i front⟩
          · let z : Fin T.order := ⟨i.val - d, by change i.val-d < S.order-d; have := i.isLt; omega⟩
            obtain ⟨j,hj⟩ := hb T (by simp) z
            have eqv : T.vertex z = S.vertex i := by
              apply congrArg S.vertex
              apply Fin.ext
              change d + (i.val-d) = i.val
              omega
            rw [eqv] at hj
            exact ⟨j.castSucc, by simpa using hj⟩
        · obtain ⟨j,hj⟩ := hb U (List.mem_cons_of_mem _ hU) i
          exact ⟨j.castSucc, by simpa using hj⟩

/-- If the h-neighborhoods of q paths cover a connected graph, it burns
in at most h+ceil(sqrt(N))+q−1 rounds, where N is their total order. -/
theorem burnsWithin_neighborhood (conn : G.Connected) (paths : List (SpineList G)) (h : ℕ)
    (near : ∀ v : V, ∃ S ∈ paths, ∃ i : Fin S.order, G.dist (S.vertex i) v ≤ h) :
    BurnsWithin G (h + ceilSqrt (totalOrder paths) + paths.length - 1) := by
  classical
  letI : Nonempty V := conn.nonempty
  let k := ceilSqrt (totalOrder paths)
  let m := k + paths.length - 1
  have hp : paths ≠ [] := by
    intro eqn
    obtain ⟨_,hS,_⟩ := near (Classical.choice conn.nonempty)
    simp [eqn] at hS
  have positive : 0 < paths.length := List.length_pos_iff.mpr hp
  obtain ⟨c,hc⟩ := greedy m paths k
    (by simpa [k,pow_two] using (ceilSqrt_le_iff.mp (le_refl (ceilSqrt (totalOrder paths)))))
    (by dsimp [m]; omega)
  have count : h + ceilSqrt (totalOrder paths) + paths.length - 1 = m+h := by dsimp [m,k]; omega
  rw [count]
  let center (j : Fin (m+h)) := if hj : h ≤ j.val then c ⟨j.val-h, by have := j.isLt; omega⟩
    else Classical.choice conn.nonempty
  refine ⟨center, fun v => ?_⟩
  obtain ⟨S,hS,i,hi⟩ := near v
  obtain ⟨j,hj⟩ := hc S hS i
  let t : Fin (m+h) := ⟨j.val+h, by have := j.isLt; omega⟩
  have eqc : center t = c j := by simp [center,t]
  have tri : G.dist (c j) v ≤ G.dist (c j) (S.vertex i) + G.dist (S.vertex i) v := conn.dist_triangle
  exact ⟨t, by rw [eqc]; change G.dist (c j) v ≤ j.val+h; omega⟩

/-- Covers extend to a larger number of rounds by keeping the old radius labels. -/
theorem burnsWithin_of_le_rounds [Nonempty V] {k m : ℕ} (hkm : k ≤ m) (hk : BurnsWithin G k) :
    BurnsWithin G m := by
  classical
  obtain ⟨c,hc⟩ := hk
  let center (j : Fin m) := if hj : j.val < k then c ⟨j.val,hj⟩ else Classical.choice inferInstance
  refine ⟨center, fun v => ?_⟩
  obtain ⟨i,hi⟩ := hc v
  exact ⟨i.castLE hkm, by simpa [center,i.isLt] using hi⟩

/-- Explicit integer bounds for the short-total-diameter case with rho = 10⁻⁶.
Here D is the sum of the path lengths in edges, and q counts the paths. -/
theorem short_diameter_rounds {D q h M : ℕ} (hM : 2000000 ≤ M) (hq : 0 < q)
    (hD : 1000000 * D ≤ 999999 * (M*M))
    (hh : 1000000000 * h ≤ M) (hc : 1000000000 * (q-1) ≤ 3*M) :
    h + ceilSqrt (D+q) + q - 1 ≤ M := by
  let e := h+q-1
  have he : 1000000000*e ≤ 4*M := by dsimp [e]; omega
  have heM : e ≤ M := by omega
  have hqM : q ≤ M := by omega
  have heprod := Nat.mul_le_mul_right M he
  have hMprod := Nat.mul_le_mul_right M hM
  have hbudget : D+q+2*M*e ≤ M*M := by nlinarith only [hD, heprod, hMprod, hqM]
  have hsquare : D+q ≤ (M-e)^2 := by
    generalize hv : M-e = b
    have heq : M = b+e := by omega
    rw [heq] at hbudget
    nlinarith only [hbudget]
  have hk := ceilSqrt_le_iff.mpr hsquare
  dsimp [e] at *
  omega

/-- The short-total-diameter branch burns within M rounds under the
integer forms of the sparse decomposition bounds. -/
theorem burnsWithin_of_short_diameter (conn : G.Connected) (paths : List (SpineList G))
    {h D M : ℕ} (near : ∀ v : V, ∃ S ∈ paths, ∃ i : Fin S.order, G.dist (S.vertex i) v ≤ h)
    (hsum : totalOrder paths = D + paths.length) (hM : 2000000 ≤ M)
    (hD : 1000000 * D ≤ 999999 * (M*M)) (hh : 1000000000 * h ≤ M)
    (hc : 1000000000 * (paths.length-1) ≤ 3*M) : BurnsWithin G M := by
  letI : Nonempty V := conn.nonempty
  have hq : 0 < paths.length := by
    apply List.length_pos_iff.mpr
    intro hn
    obtain ⟨_,hS,_⟩ := near (Classical.choice conn.nonempty)
    simp [hn] at hS
  apply burnsWithin_of_le_rounds _ (burnsWithin_neighborhood conn paths h near)
  rw [hsum]
  exact short_diameter_rounds hM hq hD hh hc

end SpineList
end GraphBurningProbe
