import BurningLeafPruning
import BurningRemainderOneBall
import BurningTreePieces

namespace GraphBurningProbe.Remainder

open SimpleGraph Finset
open scoped Classical

/-- Allocate disjoint label sets. A choice for item i may depend on every previously
assigned label. The cost bounds are used only to control how many labels it must avoid. -/
theorem choose_disjoint_labels {I : Type*} (s : Finset I) (old : Finset ℕ) (budget : ℕ)
    (cost : I → ℕ) (P : I → Finset ℕ → Prop)
    (space : old.card + ∑ i ∈ s, cost i ≤ budget)
    (can : ∀ i ∈ s, ∀ used : Finset ℕ, used.card + cost i ≤ budget →
      ∃ F : Finset ℕ, Disjoint used F ∧ F.card ≤ cost i ∧ P i F) :
    ∃ F : I → Finset ℕ, (s : Set I).PairwiseDisjoint F ∧
      ∀ i ∈ s, Disjoint old (F i) ∧ (F i).card ≤ cost i ∧ P i (F i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => ∅, by simp, by simp⟩
  | @insert i s hi ih =>
    rw [sum_insert hi] at space
    obtain ⟨F,disj,spec⟩ := ih (by omega)
      (fun j hj => can j (mem_insert_of_mem hj))
    let used := old ∪ s.biUnion F
    have enough : used.card + cost i ≤ budget := by
      have a := Finset.card_union_le old (s.biUnion F)
      have b : (s.biUnion F).card ≤ ∑ j ∈ s, cost j :=
        card_biUnion_le.trans (sum_le_sum (fun j hj => (spec j hj).2.1))
      dsimp [used]; omega
    obtain ⟨C,avoid,len,good⟩ := can i (mem_insert_self ..) used enough
    let new (j : I) := if j = i then C else F j
    have agree {j : I} (hj : j ∈ s) : new j = F j := by
      change (if j=i then C else F j) = F j
      exact if_neg (fun h : j = i => hi (h ▸ hj))
    have sep (j : I) (hj : j ∈ s) : Disjoint C (F j) := by
      apply Finset.disjoint_left.mpr
      intro k hk hF
      exact Finset.disjoint_left.mp avoid (mem_union_right _ (mem_biUnion.mpr ⟨j,hj,hF⟩)) hk
    refine ⟨new,?_,?_⟩
    · intro x hx y hy ne
      change Disjoint (new x) (new y)
      by_cases ex : x=i
      · subst x
        have hy' := (mem_insert.mp hy).resolve_left ne.symm
        rw [agree hy']
        simpa only [new,if_pos rfl] using sep y hy'
      have hx' := (mem_insert.mp hx).resolve_left ex
      by_cases ey : y=i
      · subst y
        rw [agree hx']
        simpa only [new,if_pos rfl] using (sep x hx').symm
      have hy' := (mem_insert.mp hy).resolve_left ey
      rw [agree hx',agree hy']
      exact disj hx' hy' ne
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · have oldSub : old ⊆ used := Finset.subset_union_left
        simpa only [new,if_pos rfl] using And.intro (avoid.mono_left oldSub) ⟨len,good⟩
      · rw [agree hj]; exact spec j hj

/-- A label set supplies one center per label, and leaves a prescribed number of radius
units unused at every covered vertex. -/
def Covers {V : Type*} (G : SimpleGraph V) (targets : Set V) (labels : Finset ℕ) (slack : ℕ) :=
  ∃ center : ℕ → V, ∀ x ∈ targets, ∃ k ∈ labels, G.dist (center k) x + slack ≤ k

private theorem join_covers {V I : Type*} {G : SimpleGraph V} [Nonempty V]
    (s : Finset I) (T : I → Set V) (R : I → Finset ℕ) (slack : ℕ)
    (separate : (s : Set I).PairwiseDisjoint R) (covers : ∀ i ∈ s, Covers G (T i) (R i) slack) :
    Covers G (⋃ i ∈ s, T i) (s.biUnion R) slack := by
  classical
  let center (i : I) (hi : i ∈ s) := (covers i hi).choose
  let data (k : ℕ) := ∃ i, i ∈ s ∧ k ∈ R i
  let common (k : ℕ) : V := if hk : data k then center hk.choose hk.choose_spec.1 k
    else Classical.choice inferInstance
  refine ⟨common,?_⟩
  intro x hx
  obtain ⟨i,hi,hx⟩ := Set.mem_iUnion₂.mp hx
  obtain ⟨k,hk,bound⟩ := (covers i hi).choose_spec x hx
  have has : data k := ⟨i,hi,hk⟩
  have same : has.choose = i := by
    by_contra ne
    exact Finset.disjoint_left.mp (separate has.choose_spec.1 hi ne) has.choose_spec.2 hk
  refine ⟨k,mem_biUnion.mpr ⟨i,hi,hk⟩,?_⟩
  dsimp only [common]
  rw [dif_pos has]
  subst i
  exact bound

private theorem hom_dist_le {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (conn : G.Connected) (x y : V) : H.dist (f x) (f y) ≤ G.dist x y := by
  obtain ⟨p,length⟩ := (conn x y).exists_walk_length_eq_dist
  simpa only [Walk.length_map,length] using SimpleGraph.dist_le (p.map f)

def Valid (M : ℕ) (R : Finset ℕ) : Prop := ∀ k ∈ R, 1 ≤ k ∧ k ≤ M/2 ∧ k%8 ≠ 0

noncomputable def capacity (R : Finset ℕ) : ℕ := ∑ k ∈ R, (2*k+1)

/-- Choose a pair of labels and centers for a connected edge piece in its ambient tree. -/
private theorem piece_labels {V : Type*} [Fintype V] {G : SimpleGraph V}
    {T : Finset (Sym2 V)} (sub : (T : Set (Sym2 V)) ⊆ G.edgeSet)
    (tree : ((TreePieces.edgeGraph T).induce (TreePieces.endpoints T)).IsTree)
    {M : ℕ} (hM : 1024 ≤ M) (lo : (M+7)/8 ≤ T.card) (hi : T.card ≤ 3*((M+7)/8)-2)
    (used : Finset ℕ) (few : 512*used.card < M) :
    ∃ R : Finset ℕ, Disjoint used R ∧ R.card ≤ 2 ∧ Valid M R ∧
      capacity R ≤ T.card+6 ∧ Covers G (TreePieces.endpoints T) R 1 := by
  classical
  let H := (TreePieces.edgeGraph T).induce (TreePieces.endpoints T)
  letI := Fintype.ofFinite (TreePieces.endpoints T)
  have edgeCount : H.edgeSet.ncard = T.card := TreePieces.endpoint_edge_count T sub
  obtain ⟨r,s,c,d,less,rm,sm,rd,sd,ru,su,cap,cover⟩ :=
    GraphBurning.two_balls_avoiding_labels (T := H) tree hM (by omega) (by omega) used few
  let f : H →g G :=
    { toFun := Subtype.val
      map_rel' := fun h => G.mem_edgeSet.mp (sub ((fromEdgeSet_adj _).mp h).1) }
  have diff : r+1 ≠ s+1 := by omega
  refine ⟨{r+1,s+1},Finset.disjoint_left.mpr (by
    intro k hk h; rcases mem_insert.mp h with rfl | h
    · exact ru hk
    · exact su (mem_singleton.mp h ▸ hk)),(card_pair diff).le,?_,?_,?_⟩
  · intro k hk
    rcases mem_insert.mp hk with rfl | hk
    · exact ⟨by omega,rm,rd⟩
    · obtain rfl := mem_singleton.mp hk
      exact ⟨by omega,sm,sd⟩
  · rw [capacity,sum_pair diff,← edgeCount]
    exact cap
  · refine ⟨fun k => if k = r+1 then c.val else d.val,?_⟩
    intro x hx
    rcases cover ⟨x,hx⟩ with h | h
    · have shorter := hom_dist_le f tree.connected c ⟨x,hx⟩
      change G.dist c.val x ≤ H.dist c ⟨x,hx⟩ at shorter
      refine ⟨r+1,by simp,?_⟩
      simpa using Nat.add_le_add_right (shorter.trans h) 1
    · have shorter := hom_dist_le f tree.connected d ⟨x,hx⟩
      refine ⟨s+1,by simp,?_⟩
      simp only [if_neg diff.symm]
      exact Nat.add_le_add_right (shorter.trans h) 1

/-- For a large retained component, place one pair of labels on each tree piece. -/
theorem large_tree_labels {V : Type*} [Fintype V] {G : SimpleGraph V} (tree : G.IsTree)
    {M b : ℕ} (hM : 1024 ≤ M) (large : M/2 ≤ G.edgeSet.ncard) (limit : 512*b < M)
    (used : Finset ℕ) (space : used.card + 2*(G.edgeSet.ncard/((M+7)/8)) ≤ b) :
    ∃ R : Finset ℕ, Disjoint used R ∧ R.card ≤ 2*(G.edgeSet.ncard/((M+7)/8)) ∧
      Valid M R ∧ capacity R ≤ G.edgeSet.ncard + 6*(G.edgeSet.ncard/((M+7)/8)) ∧
      Covers G Set.univ R 1 := by
  classical
  letI := Fintype.ofFinite G.edgeSet
  letI : Nonempty V := tree.connected.nonempty
  let a := (M+7)/8
  let E := G.edgeSet.ncard
  have edgeCount : G.edgeFinset.card = E := by dsimp [E]; rw [← G.coe_edgeFinset,Set.ncard_coe_finset]
  obtain ⟨parts,unionEdges,separate,part⟩ := TreePieces.partition_tree_edges tree a (by dsimp [a];omega)
    (by dsimp [a]; dsimp [E] at edgeCount; omega)
  have sumEdges : (∑ T ∈ parts, T.card) = E := calc
    _ = (parts.biUnion id).card := (card_biUnion separate).symm
    _ = E := unionEdges ▸ edgeCount
  have blocks : parts.card ≤ E/a := by
    apply (Nat.le_div_iff_mul_le (by dsimp [a];omega)).mpr
    calc
      _ = ∑ _T ∈ parts, a := by simp
      _ ≤ ∑ T ∈ parts, T.card := sum_le_sum (fun T hT => (part T hT).1)
      _ = E := sumEdges
  let P (T : Finset (Sym2 V)) (F : Finset ℕ) := Valid M F ∧ capacity F ≤ T.card+6 ∧
    Covers G (TreePieces.endpoints T) F 1
  obtain ⟨F,pairwise,spec⟩ := choose_disjoint_labels parts used b (fun _ => 2) P (by
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id]
    change used.card + 2*(E/a) ≤ b at space
    omega) (by
    intro T hT taken cap
    have sub : (T : Set (Sym2 V)) ⊆ G.edgeSet := by
      intro z hz
      apply G.mem_edgeFinset.mp
      rw [← unionEdges]
      exact mem_biUnion.mpr ⟨T,hT,hz⟩
    obtain ⟨lo,hi,treeT⟩ := part T hT
    exact piece_labels sub treeT hM lo hi taken (by omega))
  let R := parts.biUnion F
  have count : R.card ≤ 2*(E/a) := calc
    _ ≤ ∑ T ∈ parts, (F T).card := card_biUnion_le
    _ ≤ ∑ _ ∈ parts, 2 := sum_le_sum (fun T h => (spec T h).2.1)
    _ ≤ 2*(E/a) := by simp; omega
  have allVertices : (⋃ T ∈ parts, TreePieces.endpoints T) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    have edgesExist : G.edgeFinset.Nonempty := card_pos.mp (by dsimp [E] at edgeCount;omega)
    obtain ⟨e,he⟩ := edgesExist
    induction e using Sym2.inductionOn with
    | hf u v =>
      have uv := G.mem_edgeSet.mp (G.mem_edgeFinset.mp he)
      letI : Nontrivial V := ⟨⟨u,v,uv.ne⟩⟩
      obtain ⟨y,hy⟩ := G.degree_pos_iff_nonempty.mp (tree.preconnected.degree_pos_of_nontrivial x)
      have mem : s(x,y) ∈ parts.biUnion id := unionEdges ▸ G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr hy)
      obtain ⟨T,hT,hit⟩ := mem_biUnion.mp mem
      exact Set.mem_iUnion₂.mpr ⟨T,hT,⟨s(x,y),hit,Sym2.mem_mk_left x y⟩⟩
  refine ⟨R,?_,count,?_,?_,?_⟩
  · apply Finset.disjoint_left.mpr
    intro k hk hkR
    obtain ⟨T,hT,hit⟩ := mem_biUnion.mp hkR
    exact Finset.disjoint_left.mp (spec T hT).1 hk hit
  · intro k hk
    obtain ⟨T,hT,hit⟩ := mem_biUnion.mp hk
    exact (spec T hT).2.2.1 k hit
  · change (∑ k ∈ parts.biUnion F, (2*k+1)) ≤ E+6*(E/a)
    rw [sum_biUnion pairwise]
    calc
      _ ≤ ∑ T ∈ parts, (T.card+6) := sum_le_sum (fun T h => (spec T h).2.2.2.1)
      _ ≤ _ := by rw [sum_add_distrib,sumEdges]; simp; omega
  · rw [← allVertices]
    exact join_covers parts TreePieces.endpoints F 1 pairwise (fun T h => (spec T h).2.2.2.2)

/-- Restore the pruned leaves using the unit of unused radius kept at every vertex. -/
private theorem restore {V : Type*} [Fintype V] {G : SimpleGraph V} (tree : G.IsTree)
    (big : 2 ≤ G.edgeSet.ncard) {R : Finset ℕ} {M : ℕ} (valid : Valid M R) (cover : Covers (prunedTree G) Set.univ R 1) :
    Covers G Set.univ R 0 := by
  obtain ⟨center,covered⟩ := cover
  have cov (y : nonLeafVertices G) : ∃ i : R, (prunedTree G).dist (center i.val) y ≤ i.val-1 := by
    obtain ⟨k,hk,dist⟩ := covered y trivial
    refine ⟨⟨k,hk⟩,?_⟩
    change (prunedTree G).dist (center k) y ≤ k-1
    omega
  have extended := cover_of_prunedTree tree big (fun i : R => center i.val) (fun i => i.val-1) cov
  refine ⟨fun k => (center k).val,?_⟩
  intro x _
  obtain ⟨i,hi⟩ := extended x
  refine ⟨i.val,i.property,?_⟩
  change G.dist (center i.val).val x + 0 ≤ i.val
  have pos := (valid i.val i.property).1
  omega

/-- A tree with at least 2M edges, with the cost of restoring its leaves included. -/
theorem component_labels {V : Type*} [Fintype V] {G : SimpleGraph V} (tree : G.IsTree)
    {M b : ℕ} (hM : 1024 ≤ M) (size : 2*M ≤ G.edgeSet.ncard) (limit : 512*b < M)
    (used : Finset ℕ) (space : used.card + (2*(G.edgeSet.ncard/((M+7)/8))+1) ≤ b) :
    ∃ R : Finset ℕ, Disjoint used R ∧ R.card ≤ 2*(G.edgeSet.ncard/((M+7)/8))+1 ∧
      Valid M R ∧ 12*capacity R+11*leafCount G ≤
        12*G.edgeSet.ncard+72*(G.edgeSet.ncard/((M+7)/8))+24 ∧ Covers G Set.univ R 0 := by
  classical
  letI := Fintype.ofFinite (nonLeafVertices G)
  have big : 2 ≤ G.edgeSet.ncard := by omega
  have core := prunedTree_isTree tree big
  have prune := prunedTree_edge_count tree big
  have divle := Nat.div_le_div_right (c := (M+7)/8)
    (show (prunedTree G).edgeSet.ncard ≤ G.edgeSet.ncard by omega)
  by_cases large : M/2 ≤ (prunedTree G).edgeSet.ncard
  · obtain ⟨R,dj,card,valid,cap,cov⟩ := large_tree_labels core hM large limit used (by omega)
    exact ⟨R,dj,by omega,valid,by omega,restore tree big valid cov⟩
  · obtain ⟨k,c,pos,leM,mod8,unused,cap,cover⟩ :=
      GraphBurning.one_ball_avoiding_labels core hM (by omega) used (by omega)
    have valid : Valid M {k} := by
      intro j hj
      obtain rfl := mem_singleton.mp hj
      exact ⟨pos,leM,mod8⟩
    have cov : Covers (prunedTree G) Set.univ {k} 1 :=
      ⟨fun _ => c,fun x _ => ⟨k,mem_singleton_self _,cover x⟩⟩
    refine ⟨{k},?_,by simp,valid,?_,restore tree big valid cov⟩
    · exact Finset.disjoint_left.mpr (fun _ h hk => unused (mem_singleton.mp hk ▸ h))
    · simp only [capacity,sum_singleton]
      omega

/-- A small forest whose components each have at least 2M edges admits a cover with
distinct positive radii up to M/2, avoiding multiples of eight. Across all components
the capacity saves eleven twelfths of the original leaf count, up to 50λM. -/
theorem sparse_remainder_cover {I : Type*} [Fintype I] {V : I → Type*} [∀ i, Fintype (V i)]
    (G : ∀ i, SimpleGraph (V i)) (tree : ∀ i, (G i).IsTree) (M : ℕ) (hM : 1024 ≤ M)
    (density : ℝ) (small : density ≤ 1/10000)
    (total : ((∑ i, (G i).edgeSet.ncard : ℕ) : ℝ) ≤ density*(M : ℝ)^2)
    (large : ∀ i, 2*M ≤ (G i).edgeSet.ncard) :
    ∃ R : I → Finset ℕ, (Set.univ : Set I).PairwiseDisjoint R ∧
      (∀ i, Valid M (R i) ∧ Covers (G i) Set.univ (R i) 0) ∧
      ((∑ i, capacity (R i) : ℕ) : ℝ) ≤ ((∑ i, (G i).edgeSet.ncard : ℕ) : ℝ) -
        (11/12:ℝ)*((∑ i, leafCount (G i) : ℕ) : ℝ) + 50*density*M := by
  classical
  let a := (M+7)/8
  let E (i : I) := (G i).edgeSet.ncard
  let L := ∑ i, E i
  let q (i : I) := E i / a
  let Q := ∑ i, q i
  let n := Fintype.card I
  let budget := 2*Q+n
  have smallBlocks : Q*a ≤ L := by
    dsimp only [Q,q,L]
    rw [sum_mul]
    exact sum_le_sum (fun i _ => Nat.div_mul_le_self (E i) a)
  have qM : Q*M ≤ 8*L := by
    have aM : M ≤ 8*a := by dsimp [a]; omega
    have h := Nat.mul_le_mul_left Q aM
    nlinarith only [h,smallBlocks]
  have nM : n*(2*M) ≤ L := calc
    _ = ∑ _ : I, 2*M := by simp [n]
    _ ≤ L := sum_le_sum (fun i _ => large i)
  have budgetM : budget*M ≤ 17*L := by
    dsimp only [budget]
    nlinarith only [qM,nM,Nat.zero_le L]
  have realM : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  change (L : ℝ) ≤ density*(M : ℝ)^2 at total
  have tight : 10000*(L : ℝ) ≤ (M : ℝ)^2 := by
    have h := mul_le_mul_of_nonneg_right small (sq_nonneg (M : ℝ))
    linarith
  have limit : 512*budget < M := by
    by_contra! fail
    have bound : M*M ≤ 8704*L := by
      have h := Nat.mul_le_mul_right M fail
      nlinarith only [h,budgetM]
    have casted : (M : ℝ)*M ≤ 8704*(L : ℝ) := by exact_mod_cast bound
    nlinarith [sq_pos_of_pos realM]
  let need (i : I) := 2*q i+1
  let P (i : I) (R : Finset ℕ) := Valid M R ∧
    12*capacity R+11*leafCount (G i) ≤ 12*E i+72*q i+24 ∧ Covers (G i) Set.univ R 0
  have space : (∅ : Finset ℕ).card + ∑ i, need i ≤ budget := by
    simp [need,budget,Q,n,sum_add_distrib,mul_sum]
  obtain ⟨R,separate,spec⟩ := choose_disjoint_labels univ ∅ budget need P space (by
    intro i _ used avail
    exact component_labels (tree i) hM (large i) limit used avail)
  have good (i : I) : P i (R i) := (spec i (mem_univ i)).2.2
  refine ⟨R,by simpa using separate,fun i => ⟨(good i).1,(good i).2.2⟩,?_⟩
  have cBound := sum_le_sum (s := (univ : Finset I)) (fun i _ => (good i).2.1)
  have cap : 12*(∑ i, capacity (R i))+11*(∑ i, leafCount (G i)) ≤ 12*L+72*Q+24*n := by
    simpa only [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,
      Nat.mul_comm (Fintype.card I) 24,L,Q,n] using cBound
  have realCap : 12*((∑ i, capacity (R i) : ℕ) : ℝ) + 11*((∑ i, leafCount (G i) : ℕ) : ℝ)
      ≤ 12*(L : ℝ)+72*(Q : ℝ)+24*(n : ℝ) := by exact_mod_cast cap
  have errorNat : (6*Q+2*n)*M ≤ 49*L := by nlinarith only [qM,nM]
  have realError : (6*(Q : ℝ)+2*(n : ℝ))*(M : ℝ) ≤ 49*(L : ℝ) := by exact_mod_cast errorNat
  have error : 6*(Q : ℝ)+2*(n : ℝ) ≤ 50*density*M := by
    apply (mul_le_mul_iff_left₀ realM).mp
    have massNonneg : 0 ≤ density*(M : ℝ)^2 := (Nat.cast_nonneg L).trans total
    nlinarith only [realError,total,massNonneg]
  change _ ≤ (L : ℝ) - _ + _
  linarith

end GraphBurningProbe.Remainder
