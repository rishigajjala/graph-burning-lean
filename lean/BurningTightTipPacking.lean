import BurningBalancedFirstPiece
import BurningMixedStarSchedule

namespace GraphBurning.IntegerStar

open SimpleGraph Finset GraphBurningProbe
variable {V W : Type*} {T : SimpleGraph V} {G : SimpleGraph W}

/-- At the sharp order bound, separated tips partition a tree into
paths with connected inner endpoints. The resulting tree has a
radius-R main ball and distinct auxiliary labels from 0 through w−1. -/
theorem separated_tips_first_row [Fintype V] (tree : T.IsTree) (conn : G.Connected)
    (embed : T →g G) {w R : ℕ} (several : 0<w) (tip : Fin (w+1) → V)
    (sep : ∀ i j, i≠j → 2*R < T.dist (tip i) (tip j))
    (order : Fintype.card V ≤ (w+1)*(R+1)) : RowCover G (Set.range embed) R 0 w := by
  classical
  have other (i : Fin (w+1)) : ∃ j : Fin (w+1), i≠j := by
    by_cases zero : i=0
    · exact ⟨⟨1,by omega⟩,by rw [zero]; exact fun h => by have := congrArg Fin.val h; simp at this⟩
    · exact ⟨0,zero⟩
  choose partner different using other
  have route (i : Fin (w+1)) := tree.connected.exists_path_of_dist (tip i) (tip (partner i))
  choose path simple length using route
  have long (i : Fin (w+1)) : R ≤ (path i).length := by
    have h := sep i (partner i) (different i)
    rw [length]
    omega
  let point (i : Fin (w+1)) (k : Fin (R+1)) := (path i).getVert k
  have depth (i : Fin (w+1)) (k : Fin (R+1)) : T.dist (tip i) (point i k) = k.val := by
    have h := long i
    simpa [point] using GraphBurning.distance_getVert_of_le tree (simple i) (Nat.zero_le k.val)
      (show k.val ≤ (path i).length by omega)
  let f (a : Fin (w+1) × Fin (R+1)) := point a.1 a.2
  have inj : Function.Injective f := by
    rintro ⟨i,k⟩ ⟨j,l⟩ eq
    change point i k = point j l at eq
    have same : i=j := by
      by_contra ne
      have far := sep i j ne
      have h : T.dist (tip i) (tip j) ≤ T.dist (tip i) (point i k) + T.dist (point i k) (tip j) :=
        tree.connected.dist_triangle
      rw [depth,eq,T.dist_comm (u := point j l) (v := tip j),depth] at h
      omega
    subst j
    have h : k=l := Fin.ext ((depth i k).symm.trans ((congrArg (T.dist (tip i)) eq).trans (depth i l)))
    rw [h]
  have surj : Function.Surjective f := (inj.bijective_of_nat_card_le (by
    simpa only [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fin] using order)).2
  let e := Equiv.ofBijective f ⟨inj,surj⟩
  let last : Fin (R+1) := Fin.last R
  let endpoint (i : Fin (w+1)) := point i last
  let C := T.comap endpoint
  let inc : C →g T := ⟨endpoint, fun h => h⟩
  have incInj : Function.Injective inc := by
    intro i j h
    exact congrArg Prod.fst (inj (show f (i,last)=f (j,last) from h))
  let owner (x : V) := (e.symm x).1
  have owner_point (i : Fin (w+1)) (k : Fin (R+1)) : owner (point i k)=i := by
    change (e.symm (e (i,k))).1 = i
    rw [e.symm_apply_apply]
  have crossing (i j : Fin (w+1)) (k l : Fin (R+1))
      (edge : T.Adj (point i k) (point j l)) (ne : i≠j) : k=last ∧ l=last := by
    have far := sep i j ne
    have left : T.dist (tip i) (tip j) ≤ T.dist (tip i) (point i k)+T.dist (point i k) (tip j) :=
      tree.connected.dist_triangle
    have right : T.dist (point i k) (tip j) ≤ T.dist (point i k) (point j l)+T.dist (point j l) (tip j) :=
      tree.connected.dist_triangle
    rw [depth] at left
    rw [(SimpleGraph.dist_eq_one_iff_adj.mpr edge),T.dist_comm (u := point j l) (v := tip j),depth] at right
    exact ⟨Fin.ext (show k.val=R by omega),Fin.ext (show l.val=R by omega)⟩
  have edgeStep {x y : V} (h : T.Adj x y) : C.Reachable (owner x) (owner y) := by
    obtain ⟨⟨i,k⟩,rfl⟩ := surj x
    obtain ⟨⟨j,l⟩,rfl⟩ := surj y
    change C.Reachable (owner (point i k)) (owner (point j l))
    rw [owner_point,owner_point]
    by_cases same : i=j
    · rw [same]
    · obtain ⟨rfl,rfl⟩ := crossing i j k l h same
      exact (show C.Adj i j from h).reachable
  have lift {x y : V} (p : T.Walk x y) : C.Reachable (owner x) (owner y) := by
    induction p with
    | nil => exact .refl _
    | cons h _ ih => exact (edgeStep h).trans ih
  have connected : C.Connected := (connected_iff_exists_forall_reachable _).mpr ⟨0,fun i => by
    obtain ⟨p⟩ := tree.connected (endpoint 0) (endpoint i)
    simpa only [endpoint,owner_point] using lift p⟩
  have coreTree : C.IsTree := ⟨connected,tree.isAcyclic.comap inc incInj⟩
  let pendant (i : Fin (w+1)) := ((path i).take R).reverse.map embed
  refine core_with_pendant_paths_row coreTree conn 0 (embed.comp inc) (by simp)
    (fun i => embed (tip i)) pendant (fun i => ?_) (Set.range embed) ?_
  · change (((path i).take R).reverse.map embed).length ≤ R
    simp [Walk.take_length]
  · rintro _ ⟨x,rfl⟩
    obtain ⟨⟨i,k⟩,rfl⟩ := surj x
    refine ⟨i,?_⟩
    have inside : point i k ∈ ((path i).take R).support := by
      have h := ((path i).take R).getVert_mem_support k
      simpa [Walk.take_getVert,point,min_eq_right (show k.val≤R by omega)] using h
    change embed (point i k) ∈ (((path i).take R).reverse.map embed).support
    rw [Walk.support_map]
    exact List.mem_map_of_mem (f := (embed : V → W))
      (show point i k ∈ ((path i).take R).reverse.support by simpa using inside)

/-- The balanced distinct-label schedule applies directly to a first
piece whose far tips attain the order bound. No path decomposition is
an input. -/
theorem burns_balanced_of_separated_tips [Fintype V] (tree : T.IsTree) (conn : G.Connected)
    (embed : T →g G) (S : ℕ → Set W) (w : ℕ → ℕ) {q M : ℕ} (qpos : 0<q)
    (covers : ∀ x, ∃ i : Fin q, x ∈ S i)
    (many : ∀ i<q, 2 ≤ w i) (arms : usedBefore (fun i => w i+1) q=M)
    (piece : S 0 ⊆ Set.range embed) (tip : Fin (w 0+1) → V)
    (sep : ∀ i j, i≠j → 2*(M-1) < T.dist (tip i) (tip j))
    (order : Fintype.card V ≤ (w 0+1)*M)
    (tail : ∀ (i : ℕ), i < q → 0 < i → HomogeneousAt G (S i) (w i) M ∨
      ∃ t, RegularAt G (S i) (w i) M (i+1) t ∧ 3*t+1 ≤ i) : BurnsWithin G M := by
  apply burns_mixed_balanced conn S w covers many arms _ tail
  have enough := many 0 qpos
  have total := (usedBefore_arms w q).symm.trans arms
  have pos : M-1+1=M := by omega
  have cap : Fintype.card V ≤ (w 0+1)*((M-1)+1) := by rwa [pos]
  obtain ⟨c,aux,hit⟩ := separated_tips_first_row tree conn embed (by omega) tip sep cap
  exact ⟨c,aux,fun x hx => hit x (piece hx)⟩

end GraphBurning.IntegerStar
