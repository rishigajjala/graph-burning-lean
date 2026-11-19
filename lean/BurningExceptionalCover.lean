import BurningRootedLimbBalls

namespace GraphBurning.ExceptionalCover

open SimpleGraph Finset GraphBurningProbe RootedLimb
variable {V : Type*} {T : SimpleGraph V}

/-- Cover the part of a deepest vertex's 2R-ball consisting of vertices
no deeper than it. A single R-ball centered toward the root suffices. -/
theorem deepest_ball (tree : T.IsTree) (root x : V) (R : ℕ) :
    ∃ c : V, ∀ y, T.dist root y ≤ T.dist root x → T.dist x y ≤ 2*R → T.dist c y ≤ R := by
  obtain ⟨p,hp,length⟩ := tree.connected.exists_path_of_dist root x
  by_cases short : T.dist root x ≤ R
  · exact ⟨root,fun y hy _ => hy.trans short⟩
  let k := p.length-R
  refine ⟨p.getVert k,fun y hy near => ball_on_path tree hp (Nat.sub_le _ _) ?_ ?_⟩
  · dsimp [k]; omega
  · rw [T.dist_comm (u := y) (v := x)]
    dsimp [k]; omega

/-- Greedy covering gives as many pairwise separated demand vertices
as selected centers. -/
theorem covering_and_packing (tree : T.IsTree) (S : Finset V) (R : ℕ) :
    ∃ C P : Finset V, P ⊆ S ∧ C.card ≤ P.card ∧
      (∀ x∈S, ∃ c∈C, T.dist c x ≤ R) ∧
      ∀ x∈P, ∀ y∈P, x≠y → 2*R<T.dist x y := by
  classical
  let root : V := Classical.choice tree.connected.nonempty
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases members : S.Nonempty
    · obtain ⟨x,hx,maximal⟩ := S.exists_max_image (T.dist root) members
      obtain ⟨c,shrink⟩ := deepest_ball tree root x R
      let Q := S.filter fun y => 2*R<T.dist x y
      have sub : Q ⊆ S := filter_subset _ _
      have noX : x∉Q := by simp [Q]
      have strict : Q ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun eq => noX (eq ▸ hx)⟩
      obtain ⟨D,P,pIn,counts,hit,sep⟩ := ih Q strict
      have fresh : x∉P := fun h => noX (pIn h)
      refine ⟨insert c D,insert x P,insert_subset_iff.mpr ⟨hx,pIn.trans sub⟩,?_,?_,?_⟩
      · rw [card_insert_of_notMem fresh]
        exact (card_insert_le ..).trans (by omega)
      · intro y hy
        by_cases near : T.dist x y ≤ 2*R
        · exact ⟨c,mem_insert_self ..,shrink y (maximal y hy) near⟩
        · obtain ⟨a,ha,covered⟩ := hit y (mem_filter.mpr ⟨hy,by omega⟩)
          exact ⟨a,mem_insert_of_mem ha,covered⟩
      · intro a ha b hb ne
        rcases mem_insert.mp ha with rfl|hPa
        · rcases mem_insert.mp hb with rfl|hPb
          · exact (ne rfl).elim
          · exact (mem_filter.mp (pIn hPb)).2
        · rcases mem_insert.mp hb with rfl|hPb
          · rw [T.dist_comm]
            exact (mem_filter.mp (pIn hPa)).2
          · exact sep a hPa b hPb ne
    · rw [Finset.not_nonempty_iff_eq_empty.mp members]
      exact ⟨∅,∅,by simp⟩

/-- Any equal-radius cover needs a distinct center for each member of
a family with pairwise distances greater than twice the radius. -/
theorem packing_le_cover (tree : T.IsTree) {S P C : Finset V} {R : ℕ}
    (sub : P ⊆ S) (sep : ∀ x∈P, ∀ y∈P, x≠y → 2*R<T.dist x y)
    (hit : ∀ x∈S, ∃ c∈C, T.dist c x ≤ R) : P.card ≤ C.card := by
  choose f fIn fHit using fun x : P => hit x.val (sub x.property)
  let g (x : P) : C := ⟨f x,fIn x⟩
  have inj : Function.Injective g := by
    intro x y eq
    apply Subtype.ext
    by_contra ne
    have far := sep x x.property y y.property ne
    have same : f x=f y := congrArg Subtype.val eq
    have h : T.dist x y ≤ T.dist x (f x)+T.dist (f x) y := tree.connected.dist_triangle
    rw [T.dist_comm (u := x.val) (v := f x),same] at h
    have left := fHit x
    rw [same] at left
    have right := fHit y
    omega
  simpa using Fintype.card_le_of_injective g inj

/-- The minimum number of vertex-centered balls covering the tree. -/
noncomputable def number [Fintype V] (T : SimpleGraph V) (R : ℕ) : ℕ :=
  Nat.find (show ∃ n : ℕ, ∃ C : Finset V, C.card=n ∧ ∀ x, ∃ c∈C, T.dist c x ≤ R from
    ⟨Fintype.card V,univ,card_univ,fun x => ⟨x,mem_univ _,by simp⟩⟩)

theorem exact_cover [Fintype V] (T : SimpleGraph V) (R : ℕ) :
    ∃ C : Finset V, C.card=number T R ∧ ∀ x, ∃ c∈C, T.dist c x ≤ R := by
  classical
  unfold number
  exact Nat.find_spec (p := fun n => ∃ C : Finset V, C.card=n ∧ ∀ x, ∃ c∈C, T.dist c x ≤ R) _

theorem number_le [Fintype V] (T : SimpleGraph V) (R : ℕ) (C : Finset V)
    (hit : ∀ x, ∃ c∈C, T.dist c x ≤ R) : number T R ≤ C.card :=
  Nat.find_min' _ ⟨C,rfl,hit⟩

/-- A minimum cover has a dual certificate of the same size consisting
of pairwise separated vertices of the tree. -/
theorem exact_packing [Fintype V] (tree : T.IsTree) (R : ℕ) :
    ∃ P : Finset V, P.card=number T R ∧ ∀ x∈P, ∀ y∈P, x≠y → 2*R<T.dist x y := by
  obtain ⟨C,P,sub,budget,hit,sep⟩ := covering_and_packing tree univ R
  obtain ⟨best,size,cover⟩ := exact_cover T R
  have upper := packing_le_cover (S := univ) tree sub sep (C := best) (fun x _ => cover x)
  have lower := number_le T R C (fun x => hit x (mem_univ _))
  exact ⟨P,by omega,sep⟩

/-- The initial R+1 vertices of the paths from each packed tip toward
a different tip are disjoint, including their inner endpoints. -/
theorem packed_coordinates [Fintype V] (tree : T.IsTree) {R : ℕ} {P : Finset V} (two : 2≤P.card)
    (sep : ∀ x∈P, ∀ y∈P, x≠y → 2*R<T.dist x y) : ∃ f : (P × Fin (R+1)) ↪ V, ∀ x k, T.dist x.val (f (x,k))=k.val := by
  classical
  have many : 1 < Fintype.card P := by rw [Fintype.card_coe]; omega
  letI : Nontrivial P := Fintype.one_lt_card_iff_nontrivial.mp many
  choose other ne using (fun x : P => exists_ne x)
  choose p hp len using (fun x : P => tree.connected.exists_path_of_dist x.val (other x).val)
  have far (x : P) : 2*R < (p x).length := by
    rw [len]
    exact sep x x.property (other x) (other x).property (fun eq => ne x (Subtype.ext eq.symm))
  let v (x : P) (k : Fin (R+1)) := (p x).getVert k
  have depth (x : P) (k : Fin (R+1)) : T.dist x (v x k)=k.val := by
    have room := far x
    simpa [v] using GraphBurning.distance_getVert_of_le tree (hp x) (Nat.zero_le k.val)
      (show k.val ≤ (p x).length by omega)
  let f (a : P × Fin (R+1)) := v a.1 a.2
  have inj : Function.Injective f := by
    rintro ⟨x,k⟩ ⟨y,l⟩ same
    change v x k=v y l at same
    have eq : x=y := by
      by_contra neq
      have apart := sep x x.property y y.property (fun h => neq (Subtype.ext h))
      have h : T.dist x y ≤ T.dist x (v x k)+T.dist (v x k) y := tree.connected.dist_triangle
      rw [depth,same,T.dist_comm (u := v y l) (v := y.val),depth] at h
      omega
    subst y
    have pEq : k=l := Fin.ext ((depth x k).symm.trans ((congrArg (T.dist x.val) same).trans (depth x l)))
    rw [pEq]
  exact ⟨⟨f,inj⟩,depth⟩

theorem packing_order [Fintype V] (tree : T.IsTree) {R : ℕ} {P : Finset V} (two : 2≤P.card)
    (sep : ∀ x∈P, ∀ y∈P, x≠y → 2*R<T.dist x y) : P.card*(R+1) ≤ Fintype.card V := by
  obtain ⟨f,_⟩ := packed_coordinates tree two sep
  simpa using Fintype.card_le_of_injective f f.injective

/-- E+1 ≥ e(R+1) whenever two or more equal-radius balls are needed.
This gives the manuscript's exceptional-length lower bound and a
finite upper bound on e from the same packing certificate. -/
theorem number_mul_le_edges [Fintype V] (tree : T.IsTree) {R : ℕ} (two : 2≤number T R) :
    number T R*(R+1) ≤ T.edgeSet.ncard+1 := by
  classical
  obtain ⟨P,size,sep⟩ := exact_packing tree R
  have order := packing_order tree (size ▸ two) sep
  letI := Fintype.ofFinite T.edgeSet
  have count : T.edgeSet.ncard+1=Fintype.card V := by
    rw [← T.coe_edgeFinset,Set.ncard_coe_finset]
    exact tree.card_edgeFinset
  rwa [size,← count] at order

/-- A tree of at most kR edges needs at most max(1,k) radius-R balls. -/
theorem number_bounded [Fintype V] (tree : T.IsTree) {R k : ℕ} (positive : 0<R)
    (small : T.edgeSet.ncard ≤ k*R) : number T R ≤ max 1 k := by
  by_cases few : number T R ≤ 1
  · exact few.trans (le_max_left _ _)
  · have h := number_mul_le_edges tree (show 2≤number T R by omega)
    rw [Nat.mul_succ] at h
    have cap : number T R*R ≤ k*R := by omega
    exact (Nat.le_of_mul_le_mul_right cap positive).trans (le_max_right _ _)

/-- For a piece at least R edges long, every ball in a minimum cover
accounts for R distinct edges in this numerical bound. -/
theorem number_mul_radius_le_edges [Fintype V] (tree : T.IsTree) {R : ℕ}
    (long : R≤T.edgeSet.ncard) : number T R*R ≤ T.edgeSet.ncard := by
  by_cases few : number T R≤1
  · exact (Nat.mul_le_mul_right R few).trans (by simpa using long)
  · have h := number_mul_le_edges tree (show 2≤number T R by omega)
    rw [Nat.mul_succ] at h
    omega

/-- Minimum equal-radius covers of genuine exceptional trees give the
distinct descending labels required by the integer schedule. The
number of labels is exactly the sum of the local covering numbers. -/
theorem exceptional_blocks {J W : Type*} [Fintype J]
    {G : SimpleGraph W} {A : J → Type*} [∀ j, Fintype (A j)] (U : ∀ j, SimpleGraph (A j))
    (tree : ∀ j, (U j).IsTree) (f : ∀ j, U j →g G) {M N u e : ℕ}
    (count : ∑ j, number (U j) (M-u)=e) (room : N+e ≤ u) :
    ∃ X : ℕ → Set W, (∀ j a, ∃ k : Fin e, f j a ∈ X k.val) ∧
      ∀ k<e, ∃ c : W, ∀ x∈X k, G.dist c x ≤ M-(N+k+1) := by
  classical
  let R := M-u
  choose C size cover using fun j => exact_cover (U j) R
  let I := (j : J) × (C j : Type _)
  let bij : I ≃ Fin e := Fintype.equivFinOfCardEq (by
    change Fintype.card ((j : J) × (C j : Type _))=e
    simpa only [Fintype.card_sigma,Fintype.card_coe,size] using count)
  let center (k : Fin e) := f (bij.symm k).1 (bij.symm k).2.val
  let X (k : ℕ) := {x : W | ∃ i : Fin e, i.val=k ∧ G.dist (center i) x ≤ R}
  refine ⟨X,?_,?_⟩
  · intro j a
    obtain ⟨c,hc,h⟩ := cover j a
    let i : I := ⟨j,c,hc⟩
    refine ⟨bij i,bij i,rfl,?_⟩
    change G.dist (f (bij.symm (bij i)).1 (bij.symm (bij i)).2.val) (f j a) ≤ R
    rw [bij.symm_apply_apply]
    obtain ⟨p,_,len⟩ := (tree j).connected.exists_path_of_dist c a
    exact (SimpleGraph.dist_le (p.map (f j))).trans ((by rw [Walk.length_map,len] : (p.map (f j)).length ≤
      (U j).dist c a).trans h)
  · intro k hk
    refine ⟨center ⟨k,hk⟩,?_⟩
    rintro x ⟨i,hi,h⟩
    have eq : (⟨k,hk⟩ : Fin e)=i := Fin.ext hi.symm
    rw [eq]
    exact h.trans (by dsimp [R]; omega)

/-- A family of long exceptional pieces with e minimum balls has total
edge count at least eR. -/
theorem exceptional_total_length {J : Type*} [Fintype J]
    {A : J → Type*} [∀ j, Fintype (A j)] (U : ∀ j, SimpleGraph (A j))
    (tree : ∀ j, (U j).IsTree) (R : ℕ) (long : ∀ j, R≤(U j).edgeSet.ncard) :
    (∑ j, number (U j) R)*R ≤ ∑ j, (U j).edgeSet.ncard := by
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ => number_mul_radius_le_edges (tree j) (long j)


end GraphBurning.ExceptionalCover
