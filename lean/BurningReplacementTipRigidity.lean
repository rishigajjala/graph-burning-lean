import BurningExceptionalCover

namespace GraphBurning.StarExtraction

open SimpleGraph Finset GraphBurning.ExceptionalCover
variable {V : Type*} {T : SimpleGraph V}

private theorem tree_order [Fintype V] (tree : T.IsTree) : T.edgeSet.ncard+1=Fintype.card V := by
  classical
  letI := Fintype.ofFinite T.edgeSet
  rw [←T.coe_edgeFinset,Set.ncard_coe_finset]
  exact tree.card_edgeFinset

private theorem clear_of_arms (tree : T.IsTree) {P : Finset V} {K : ℕ}
    (sep : ∀ x∈P, ∀ y∈P, x≠y → 2*K ≤ T.dist x y)
    {x z : V} (hx : x∈P) (level : T.dist x z=K) : ∀ y∈P, K ≤ T.dist y z := by
  intro y hy
  by_cases eq : y=x
  · simp [eq,level]
  · have far := sep y hy x hx eq
    have tri : T.dist y x ≤ T.dist y z+T.dist z x := tree.connected.dist_triangle
    rw [T.dist_comm (u := z) (v := x),level] at tri
    omega

private theorem interior_embedding [Fintype V] (tree : T.IsTree) {P : Finset V} {K : ℕ}
    (two : 2≤P.card) (pos : 0<K) (sep : ∀ x∈P, ∀ y∈P, x≠y → 2*K≤T.dist x y) :
    ∃ f : (P × Fin K) ↪ V, ∀ x k, T.dist x.val (f (x,k))=k.val := by
  have h := packed_coordinates tree (R := K-1) two
    (fun x hx y hy ne => by have far := sep x hx y hy ne; omega)
  rwa [show K-1+1=K by omega] at h

private theorem append_hub {P : Finset V} {K : ℕ} (f : (P × Fin K) ↪ V)
    (level : ∀ x k, T.dist x.val (f (x,k))=k.val)
    {hub : V} (clear : ∀ x∈P, K ≤ T.dist x hub) :
    Function.Injective (Sum.elim f (fun _ : Unit => hub)) := by
  intro a b eq
  rcases a with ⟨x,k⟩ | ⟨⟩ <;> rcases b with ⟨y,l⟩ | ⟨⟩
  · exact congrArg Sum.inl (f.injective eq)
  · have h := level x k
    have same : f (x,k)=hub := eq
    rw [same] at h
    have c := clear _ x.property
    omega
  · have h := level y l
    have same : hub=f (y,l) := eq
    rw [←same] at h
    have c := clear _ y.property
    omega
  · rfl

private theorem exists_clear_vertex (tree : T.IsTree) {P : Finset V} {K : ℕ}
    (two : 2≤P.card) (sep : ∀ x∈P, ∀ y∈P, x≠y → 2*K≤T.dist x y) :
    ∃ hub, ∀ y∈P, K≤T.dist y hub := by
  obtain ⟨x,hx,y,hy,ne⟩ := Finset.one_lt_card.mp (show 1<P.card by omega)
  obtain ⟨p,hp,len⟩ := tree.connected.exists_path_of_dist x y
  have far := sep x hx y hy ne
  exact ⟨p.getVert K,clear_of_arms tree sep hx (by
    simpa using GraphBurning.distance_getVert_of_le tree hp (Nat.zero_le K) (show K≤p.length by omega))⟩

/-- Distances at least 2K between p tips require pK edges. In addition
to the p disjoint length-(K−1) paths there is a vertex outside all of
their interiors. -/
theorem separated_edges [Fintype V] (tree : T.IsTree) {P : Finset V} {K : ℕ} (two : 2≤P.card)
    (pos : 0<K) (sep : ∀ x∈P, ∀ y∈P, x≠y → 2*K≤T.dist x y) : P.card*K ≤ T.edgeSet.ncard := by
  obtain ⟨f,level⟩ := interior_embedding tree two pos sep
  obtain ⟨hub,clear⟩ := exists_clear_vertex tree two sep
  have lower := Fintype.card_le_of_injective _ (append_hub f level clear)
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,Fintype.card_unit] at lower
  have order := tree_order tree
  omega

/-- At equality all separated tips are exactly K edges from a common
hub. Their simple tip-to-hub paths cover the whole tree. -/
theorem equality_star [Fintype V] (tree : T.IsTree) {P : Finset V} {K : ℕ} (two : 2≤P.card)
    (pos : 0<K) (sep : ∀ x∈P, ∀ y∈P, x≠y → 2*K≤T.dist x y) (tight : T.edgeSet.ncard≤P.card*K) :
    ∃ hub : V, ∃ path : ∀ x : P, T.Walk x.val hub,
      (∀ x, (path x).IsPath ∧ (path x).length=K) ∧ ∀ v, ∃ x, v ∈ (path x).support := by
  classical
  obtain ⟨f,level⟩ := interior_embedding tree two pos sep
  obtain ⟨hub,clear⟩ := exists_clear_vertex tree two sep
  have size : Nat.card V ≤ Nat.card ((P × Fin K) ⊕ Unit) := by
    have order := tree_order tree
    simp only [Nat.card_eq_fintype_card,Fintype.card_sum,Fintype.card_prod,Fintype.card_coe,
      Fintype.card_fin,Fintype.card_unit]
    omega
  have unique (v : V) (outside : ∀ x∈P, K≤T.dist x v) : v=hub := by
    obtain ⟨⟨x,k⟩|⟨⟩,eq⟩ := ((append_hub f level clear).bijective_of_nat_card_le size).2 v
    · change f (x,k)=v at eq
      have h := level x k
      rw [eq] at h
      have c := outside _ x.property
      omega
    · exact eq.symm
  choose path simple len using fun x : P => tree.connected.exists_path_of_dist x.val hub
  have length (x : P) : (path x).length=K := by
    have lower := clear _ x.property
    have atK : T.dist x ((path x).getVert K)=K := by
      simpa using GraphBurning.distance_getVert_of_le tree (simple x) (Nat.zero_le K)
        (show K≤(path x).length by rw [len]; exact lower)
    have atHub := unique _ (clear_of_arms tree sep x.property atK)
    rw [atHub] at atK
    exact (len x).trans atK
  let v (a : P × Fin K) := (path a.1).getVert a.2
  have depth (x : P) (k : Fin K) : T.dist x (v (x,k))=k.val := by
    simpa [v] using GraphBurning.distance_getVert_of_le tree (simple x) (Nat.zero_le k.val)
      (show k.val ≤ (path x).length by rw [length]; omega)
  have inj : Function.Injective v := by
    rintro ⟨x,k⟩ ⟨y,l⟩ same
    have eq : x=y := by
      by_contra ne
      have far := sep x x.property y y.property (fun h => ne (Subtype.ext h))
      have h : T.dist x y ≤ T.dist x (v (x,k))+T.dist (v (x,k)) y := tree.connected.dist_triangle
      rw [depth,same,T.dist_comm (u := v (y,l)) (v := y.val),depth] at h
      omega
    subst y
    have h := (depth x k).symm.trans ((congrArg (T.dist x.val) same).trans (depth x l))
    rw [show k=l from Fin.ext h]
  let g : (P × Fin K) ↪ V := ⟨v,inj⟩
  refine ⟨hub,path,fun x => ⟨simple x,length x⟩,fun w => ?_⟩
  obtain ⟨⟨x,k⟩|⟨⟩,eq⟩ := ((append_hub g depth clear).bijective_of_nat_card_le size).2 w
  · exact ⟨x,eq ▸ (path x).getVert_mem_support k⟩
  · obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0<P.card by omega)
    exact ⟨⟨x,hx⟩,eq ▸ (path ⟨x,hx⟩).end_mem_support⟩

/-- Below pK edges some pair of the p indexed marked vertices has
distance at most 2K−1. -/
theorem short_pair_of_deficit {I : Type*} [Fintype I] [Fintype V] (tree : T.IsTree)
    (tip : I → V) {K : ℕ} (two : 2≤Fintype.card I) (pos : 0<K) (deficit : T.edgeSet.ncard<Fintype.card I*K) :
    ∃ i j, i≠j ∧ T.dist (tip i) (tip j)≤2*K-1 := by
  classical
  by_contra! missing
  have sep (i j : I) (ne : i≠j) : 2*K≤T.dist (tip i) (tip j) := by
    have h := missing i j ne
    omega
  have inj : Function.Injective tip := by
    intro i j eq
    by_contra ne
    have h := sep i j ne
    rw [eq,T.dist_self] at h
    omega
  let P := univ.image tip
  have count : P.card=Fintype.card I := by simp [P,card_image_of_injective _ inj]
  have lower := separated_edges tree (P := P) (K := K) (by omega) pos (by
    intro x hx y hy ne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    apply sep i j
    exact fun eq => ne (congrArg tip eq))
  rw [count] at lower
  omega

end GraphBurning.StarExtraction
