import BurningTreeCut
import BurningPadding

namespace GraphBurningProbe
open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {I : Set V}

/-- Delete the interior vertices and join the retained endpoints by an edge. -/
def shortenChain (G : SimpleGraph V) (I : Set V) (a b : ↥(Iᶜ)) : SimpleGraph ↥(Iᶜ) :=
  G.induce Iᶜ ⊔ SimpleGraph.edge a b

variable {a b : ↥(Iᶜ)}

theorem shortenChain_adj_ends (hne : a ≠ b) : (shortenChain G I a b).Adj a b :=
  Or.inr ((SimpleGraph.edge_adj ..).mpr ⟨Or.inl ⟨rfl, rfl⟩, hne⟩)

/-- Deleting the added edge leaves a graph included in the original tree. -/
def shortenChainCutHom (G : SimpleGraph V) (I : Set V) (a b : ↥(Iᶜ)) :
    cutForest (shortenChain G I a b) a b →g G where
  toFun := Subtype.val
  map_rel' := by
    intro x y h
    obtain ⟨hxy, hn⟩ := SimpleGraph.deleteEdges_adj.mp h
    rcases hxy with hold | hnew
    · exact hold
    · have he := ((SimpleGraph.adj_edge a b).mp hnew).1
      exact (hn (Set.mem_singleton_iff.mpr he.symm)).elim

private def chainInclusion (G : SimpleGraph V) (I : Set V) : G.induce Iᶜ →g G where
  toFun := Subtype.val
  map_rel' := fun h => h

/-- A simple path through a deleted vertex separates its endpoints in the induced forest. -/
theorem chainEnds_separated (ht : G.IsTree) (P : G.Walk a.val b.val) (hP : P.IsPath)
    (hdel : ∃ x ∈ I, x ∈ P.support) : ¬ (G.induce Iᶜ).Reachable a b := by
  rintro hr
  obtain ⟨Q, hQ⟩ := hr.exists_isPath
  let f := chainInclusion G I
  have hs : (Q.map f).IsPath := hQ.map (f := f) Subtype.val_injective
  have eqn : Q.map f = P := (ht.existsUnique_path _ _).unique hs hP
  obtain ⟨x, hxI, hxP⟩ := hdel
  have hxQ : x ∈ (Q.map f).support := eqn ▸ hxP
  rw [SimpleGraph.Walk.support_map, List.mem_map] at hxQ
  obtain ⟨y, _, rfl⟩ := hxQ
  exact y.property hxI

/-- If only the endpoints have neighbors in the deleted set, contraction keeps the graph connected. -/
theorem shortenChain_connected (hc : G.Connected) (hne : a ≠ b)
    (attach : ∀ x ∈ I, ∀ y : ↥(Iᶜ), G.Adj x y.val → y = a ∨ y = b) :
    (shortenChain G I a b).Connected := by
  classical
  let T := shortenChain G I a b
  let f (x : V) : ↥(Iᶜ) := if hx : x ∉ I then ⟨x, hx⟩ else a
  have fdel {x : V} (hx : x ∈ I) : f x = a := by simp [f, hx]
  have fkeep (x : ↥(Iᶜ)) : f x.val = x := by
    have hx : x.val ∉ I := x.property
    simp [f, hx]
  have reachEnd (y : ↥(Iᶜ)) (h : y = a ∨ y = b) : T.Reachable a y := by
    rcases h with rfl | rfl
    · exact .rfl
    · exact (shortenChain_adj_ends hne).reachable
  have step {x y : V} (h : G.Adj x y) : T.Reachable (f x) (f y) := by
    by_cases hx : x ∈ I
    · rw [fdel hx]
      by_cases hy : y ∈ I
      · rw [fdel hy]
      · let z : ↥(Iᶜ) := ⟨y, hy⟩
        rw [show f y = z from fkeep z]
        exact reachEnd z (attach x hx z h)
    · let z : ↥(Iᶜ) := ⟨x, hx⟩
      rw [show f x = z from fkeep z]
      by_cases hy : y ∈ I
      · rw [fdel hy]
        exact (reachEnd z (attach y hy z h.symm)).symm
      · let w : ↥(Iᶜ) := ⟨y, hy⟩
        rw [show f y = w from fkeep w]
        exact (show T.Adj z w from Or.inl h).reachable
  have reach {x y : V} (R : G.Walk x y) : T.Reachable (f x) (f y) := by
    induction R with
    | nil => exact .rfl
    | cons h _ ih => exact (step h).trans ih
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).2
  refine ⟨a, fun w => ?_⟩
  obtain ⟨R⟩ := hc.preconnected a.val w.val
  simpa only [fkeep] using reach R

/-- Shortening a simple path in a tree gives another tree when all attachments lie at its ends. -/
theorem shortenChain_isTree (ht : G.IsTree) (hne : a ≠ b)
    (P : G.Walk a.val b.val) (hP : P.IsPath) (hdel : ∃ x ∈ I, x ∈ P.support)
    (attach : ∀ x ∈ I, ∀ y : ↥(Iᶜ), G.Adj x y.val → y = a ∨ y = b) :
    (shortenChain G I a b).IsTree :=
  ⟨shortenChain_connected ht.connected hne attach,
    SimpleGraph.IsAcyclic.sup_edge_of_not_reachable (chainEnds_separated ht P hP hdel)
      (ht.isAcyclic.induce Iᶜ)⟩

/-- A counterexample descends under shortening a path of length twice the burning parameter. -/
theorem not_burnsWithin_shortenChain {M : ℕ} (hM : 2 ≤ M) (ht : G.IsTree) (hne : a ≠ b)
    (P : G.Walk a.val b.val) (hP : P.IsPath) (hLen : P.length = 2 * M)
    (hdel : ∃ x ∈ I, x ∈ P.support) (hsub : ∀ x ∈ I, x ∈ P.support)
    (attach : ∀ x ∈ I, ∀ y : ↥(Iᶜ), G.Adj x y.val → y = a ∨ y = b)
    (hbad : ¬ BurnsWithin G M) : ¬ BurnsWithin (shortenChain G I a b) (M-1) := by
  intro hcover
  apply hbad
  apply burnsWithin_insert_walk_at_tree_edge (shortenChain_isTree ht hne P hP hdel attach)
    (shortenChain_adj_ends hne) ht.connected (shortenChainCutHom G I a b) P hM hLen _ hcover
  intro w
  by_cases hw : w ∈ I
  · exact Or.inr (hsub w hw)
  · exact Or.inl ⟨⟨w, hw⟩, rfl⟩

variable {u v : V}

/-- All vertices of the path other than its endpoints. -/
def chainInterior (P : G.Walk u v) : Set V := {x | x ∈ P.support ∧ x ≠ u ∧ x ≠ v}

def chainStart (P : G.Walk u v) : ↥((chainInterior P)ᶜ) := ⟨u, fun hx => hx.2.1 rfl⟩
def chainEnd (P : G.Walk u v) : ↥((chainInterior P)ᶜ) := ⟨v, fun hx => hx.2.2 rfl⟩

theorem chainInterior_ncard (P : G.Walk u v) (hP : P.IsPath) (hne : u ≠ v) :
    (chainInterior P).ncard + 1 = P.length := by
  classical
  let S := P.support.toFinset
  have heq : chainInterior P = (↑((S.erase u).erase v) : Set V) := by
    ext x
    simp [S, chainInterior, and_comm, and_left_comm, and_assoc]
  have hu : u ∈ S := List.mem_toFinset.mpr P.start_mem_support
  have hv : v ∈ S.erase u := Finset.mem_erase.mpr ⟨hne.symm, List.mem_toFinset.mpr P.end_mem_support⟩
  have hcard : S.card = P.length + 1 :=
    (List.toFinset_card_of_nodup hP.support_nodup).trans P.length_support
  have hp := Finset.card_pos.mpr (show (S.erase u).Nonempty from ⟨v, hv⟩)
  rw [Finset.card_erase_of_mem hu] at hp
  rw [heq, Set.ncard_coe_finset, Finset.card_erase_of_mem hv, Finset.card_erase_of_mem hu]
  omega

theorem shortenChain_square_order [Finite V] {M : ℕ} (hM : 2 ≤ M)
    (P : G.Walk u v) (hP : P.IsPath) (hne : u ≠ v) (hLen : P.length = 2*M)
    (hord : Nat.card V = M*M) :
    Nat.card ↥((chainInterior P)ᶜ) = (M-1)*(M-1) := by
  have hcard := chainInterior_ncard P hP hne
  have hp := Set.ncard_add_ncard_compl (chainInterior P)
  change (chainInterior P).ncard + Nat.card ↥((chainInterior P)ᶜ) = Nat.card V at hp
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
  simp only [Nat.succ_sub_one, Nat.succ_mul, Nat.mul_succ] at *
  omega

/-- At an internal vertex of degree two, both neighbors belong to the path subgraph. -/
theorem chainInterior_neighbors [Finite V] (P : G.Walk u v) (hP : P.IsPath)
    {x : V} (hx : x ∈ chainInterior P) (htwo : (G.neighborSet x).ncard = 2) :
    P.toSubgraph.neighborSet x = G.neighborSet x := by
  obtain ⟨i, hi, hle⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hx.1
  have hpos : i ≠ 0 := by
    rintro rfl
    exact hx.2.1 (hi.symm.trans P.getVert_zero)
  have hlt : i < P.length := by
    apply lt_of_le_of_ne hle
    rintro rfl
    exact hx.2.2 (hi.symm.trans P.getVert_length)
  have hcard := hP.ncard_neighborSet_toSubgraph_internal_eq_two hpos hlt
  rw [hi] at hcard
  exact Set.eq_of_subset_of_ncard_le (fun _ h => P.toSubgraph.adj_sub h) (by omega)

/-- In a bare path only its endpoints have neighbors outside its interior. -/
theorem chainInterior_attachments [Finite V] (P : G.Walk u v) (hP : P.IsPath)
    (bare : ∀ x ∈ chainInterior P, (G.neighborSet x).ncard = 2)
    (x : V) (hx : x ∈ chainInterior P) (y : ↥((chainInterior P)ᶜ)) (hxy : G.Adj x y.val) :
    y = chainStart P ∨ y = chainEnd P := by
  have hy : y.val ∈ P.toSubgraph.neighborSet x := (chainInterior_neighbors P hP hx (bare x hx)) ▸ hxy
  have hyP := P.mem_verts_toSubgraph.mp (P.toSubgraph.edge_vert (P.toSubgraph.symm.symm _ _ hy))
  by_cases h₀ : y.val = u
  · exact Or.inl (Subtype.ext h₀)
  · right
    apply Subtype.ext
    by_contra h₁
    exact y.property ⟨hyP, h₀, h₁⟩

theorem not_burnsWithin_shorten_bare_path [Finite V] {M : ℕ} (hM : 2 ≤ M)
    (ht : G.IsTree) (P : G.Walk u v) (hP : P.IsPath) (hne : u ≠ v) (hLen : P.length = 2*M)
    (bare : ∀ x ∈ chainInterior P, (G.neighborSet x).ncard = 2) (hbad : ¬ BurnsWithin G M) :
    ¬ BurnsWithin (shortenChain G (chainInterior P) (chainStart P) (chainEnd P)) (M-1) := by
  have hn : (chainInterior P).Nonempty := by
    rw [← Set.ncard_pos]
    have := chainInterior_ncard P hP hne
    omega
  obtain ⟨x, hx⟩ := hn
  exact not_burnsWithin_shortenChain hM ht (fun eqn => hne (congrArg Subtype.val eqn))
    P hP hLen ⟨x, hx, hx.1⟩ (fun _ hw => hw.1) (chainInterior_attachments P hP bare) hbad

private theorem unique_adj_shorten_end (hne : a ≠ b) (hno : ¬ G.Adj a.val b.val)
    {z : V} (hz : z ∈ I) (haz : G.Adj a.val z)
    (only : ∀ t ∈ I, G.Adj a.val t → t = z) :
    (∃! y, (shortenChain G I a b).Adj a y) ↔ ∃! y, G.Adj a.val y := by
  have hab : (shortenChain G I a b).Adj a b := shortenChain_adj_ends hne
  constructor
  · intro h
    refine ⟨z, haz, fun y hay => ?_⟩
    by_cases hy : y ∈ I
    · exact only y hy hay
    · let w : ↥(Iᶜ) := ⟨y, hy⟩
      have eqn : w = b := h.unique (Or.inl hay) hab
      exact (hno (show G.Adj a.val b.val from (congrArg Subtype.val eqn) ▸ hay)).elim
  · intro h
    refine ⟨b, hab, fun y hy => ?_⟩
    rcases hy with old | new
    · have eqn : y.val = z := h.unique old haz
      exact (y.property (eqn ▸ hz)).elim
    · rcases ((SimpleGraph.edge_adj ..).mp new).1 with h' | h'
      · exact h'.2
      · exact (hne h'.1).elim

private theorem unique_adj_shorten_other (x : ↥(Iᶜ)) (ha : x ≠ a) (hb : x ≠ b)
    (attach : ∀ t ∈ I, ∀ y : ↥(Iᶜ), G.Adj t y.val → y = a ∨ y = b) :
    (∃! y, (shortenChain G I a b).Adj x y) ↔ ∃! y, G.Adj x.val y := by
  have keep {y : V} (h : G.Adj x.val y) : y ∉ I :=
    fun hy => (attach y hy x h.symm).elim ha hb
  have old {y : ↥(Iᶜ)} (h : (shortenChain G I a b).Adj x y) : G.Adj x.val y.val := by
    rcases h with h | h
    · exact h
    · rcases ((SimpleGraph.edge_adj ..).mp h).1 with h | h
      · exact (ha h.1).elim
      · exact (hb h.1).elim
  constructor
  · rintro ⟨y, hy, ho⟩
    refine ⟨y.val, old hy, fun z hz => ?_⟩
    let w : ↥(Iᶜ) := ⟨z, keep hz⟩
    exact congrArg Subtype.val (ho w (Or.inl hz))
  · rintro ⟨y, hy, ho⟩
    refine ⟨⟨y, keep hy⟩, Or.inl hy, fun z hz => ?_⟩
    exact Subtype.ext (ho z.val (old hz))

private theorem chainInterior_first_neighbor [Finite V] (P : G.Walk u v) (hP : P.IsPath)
    (hlen : 2 ≤ P.length) (bare : ∀ x ∈ chainInterior P, (G.neighborSet x).ncard = 2) :
    ∃ z ∈ chainInterior P, G.Adj u z ∧ ∀ t ∈ chainInterior P, G.Adj u t → t = z := by
  have hn : ¬ P.Nil := SimpleGraph.Walk.not_nil_iff_lt_length.mpr (by omega)
  have h1 : 1 ≤ P.length := by omega
  refine ⟨P.snd, ⟨SimpleGraph.Walk.mem_support_iff_exists_getVert.mpr ⟨1, rfl, h1⟩,
    fun h => (by omega : (1 : ℕ) ≠ 0) ((hP.getVert_eq_start_iff h1).mp h),
    fun h => (by omega : (1 : ℕ) ≠ P.length) ((hP.getVert_eq_end_iff h1).mp h)⟩,
    P.toSubgraph.adj_sub (P.toSubgraph_adj_snd hn), ?_⟩
  intro t ht hadj
  have hs : u ∈ P.toSubgraph.neighborSet t :=
    (chainInterior_neighbors P hP ht (bare t ht)) ▸ hadj.symm
  have hm : t ∈ P.toSubgraph.neighborSet u := P.toSubgraph.symm.symm _ _ hs
  rwa [hP.neighborSet_toSubgraph_startpoint hn, Set.mem_singleton_iff] at hm

private theorem chainInterior_reverse (P : G.Walk u v) :
    chainInterior P.reverse = chainInterior P := by
  ext x
  simp [chainInterior, and_comm, and_assoc]

theorem unique_adj_shorten_bare_path [Finite V] (ht : G.IsTree) (P : G.Walk u v)
    (hP : P.IsPath) (hne : u ≠ v) (hlen : 2 ≤ P.length)
    (bare : ∀ x ∈ chainInterior P, (G.neighborSet x).ncard = 2)
    (x : ↥((chainInterior P)ᶜ)) :
    (∃! y, (shortenChain G (chainInterior P) (chainStart P) (chainEnd P)).Adj x y) ↔
      ∃! y, G.Adj x.val y := by
  have hval : chainStart P ≠ chainEnd P := fun h => hne (congrArg Subtype.val h)
  have hno : ¬ G.Adj u v := by
    intro h
    have eqn := (ht.existsUnique_path u v).unique hP (SimpleGraph.Walk.IsPath.of_adj h)
    have hc : P.length = 1 := congrArg SimpleGraph.Walk.length eqn
    omega
  by_cases ha : x = chainStart P
  · subst x
    obtain ⟨z, hz, haz, only⟩ := chainInterior_first_neighbor P hP hlen bare
    exact unique_adj_shorten_end hval hno hz haz only
  by_cases hb : x = chainEnd P
  · subst x
    have br : ∀ t ∈ chainInterior P.reverse, (G.neighborSet t).ncard = 2 := by
      simpa only [chainInterior_reverse] using bare
    obtain ⟨z, hz, haz, only⟩ :=
      chainInterior_first_neighbor P.reverse hP.reverse (by simpa using hlen) br
    rw [chainInterior_reverse] at hz only
    have hsym : shortenChain G (chainInterior P) (chainStart P) (chainEnd P) =
        shortenChain G (chainInterior P) (chainEnd P) (chainStart P) := by
      simp only [shortenChain, SimpleGraph.edge_comm]
    rw [hsym]
    exact unique_adj_shorten_end hval.symm (fun h => hno h.symm) hz haz only
  exact unique_adj_shorten_other x ha hb (chainInterior_attachments P hP bare)

private theorem leafCount_card_unique {W : Type*} [Fintype W] (T : SimpleGraph W) :
    leafCount T = Nat.card {x : W // ∃! y, T.Adj x y} := by
  classical
  simp only [leafCount, Nat.card_eq_fintype_card, Fintype.card_subtype,
    SimpleGraph.degree_eq_one_iff_existsUnique_adj]

/-- The shortening preserves the total number of leaves, including leaves that are endpoints. -/
theorem leafCount_shorten_bare_path [Fintype V] (ht : G.IsTree) (P : G.Walk u v)
    [Fintype ↥((chainInterior P)ᶜ)] (hP : P.IsPath) (hne : u ≠ v) (hlen : 2 ≤ P.length)
    (bare : ∀ x ∈ chainInterior P, (G.neighborSet x).ncard = 2) :
    leafCount (shortenChain G (chainInterior P) (chainStart P) (chainEnd P)) = leafCount G := by
  classical
  let T := shortenChain G (chainInterior P) (chainStart P) (chainEnd P)
  let f (x : {w // ∃! y, T.Adj w y}) : {w // ∃! y, G.Adj w y} :=
    ⟨x.val.val, (unique_adj_shorten_bare_path ht P hP hne hlen bare x.val).mp x.property⟩
  have inj : Function.Injective f := by
    intro x y eqn
    have eqv : (f x).val = (f y).val := congrArg Subtype.val eqn
    exact Subtype.ext (Subtype.ext eqv)
  have surj : Function.Surjective f := by
    intro x
    have hkeep : x.val ∉ chainInterior P := by
      intro hx
      have h₂ := bare x.val hx
      change Nat.card (G.neighborSet x.val) = 2 at h₂
      rw [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree] at h₂
      have h₁ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr x.property
      omega
    let w : ↥((chainInterior P)ᶜ) := ⟨x.val, hkeep⟩
    exact ⟨⟨w, (unique_adj_shorten_bare_path ht P hP hne hlen bare w).mpr x.property⟩, rfl⟩
  rw [leafCount_card_unique, leafCount_card_unique]
  exact Nat.card_congr (Equiv.ofBijective f ⟨inj, surj⟩)

private theorem leafCount_iso {W : Type*} [Fintype V] [Fintype W]
    {H : SimpleGraph W} (e : G ≃g H) : leafCount G = leafCount H := by
  classical
  rw [leafCount_card_unique, leafCount_card_unique]
  apply Nat.card_congr
  apply e.toEquiv.subtypeEquiv
  intro x
  rw [← SimpleGraph.degree_eq_one_iff_existsUnique_adj,
    ← SimpleGraph.degree_eq_one_iff_existsUnique_adj]
  change G.degree x = 1 ↔ H.degree (e x) = 1
  rw [e.degree_eq]

/-- A square-order counterexample containing a bare path of length twice its
burning parameter yields a square-order counterexample one round smaller with
the very same number of leaves. -/
theorem square_counterexample_of_bare_path [Fintype V] {M : ℕ} (hM : 2 ≤ M)
    (ht : G.IsTree) (hord : Nat.card V = M*M) (P : G.Walk u v) (hP : P.IsPath)
    (hne : u ≠ v) (hLen : P.length = 2*M)
    (bare : ∀ x ∈ chainInterior P, (G.neighborSet x).ncard = 2)
    (hbad : ¬ BurnsWithin G M) : SquareTreeCounterexample (M-1) (leafCount G) := by
  classical
  let T := shortenChain G (chainInterior P) (chainStart P) (chainEnd P)
  have hN : Fintype.card ↥((chainInterior P)ᶜ) = (M-1)*(M-1) := by
    rw [← Nat.card_eq_fintype_card]
    exact shortenChain_square_order hM P hP hne hLen hord
  have hn : (chainInterior P).Nonempty := by
    rw [← Set.ncard_pos]
    have := chainInterior_ncard P hP hne
    omega
  obtain ⟨x, hx⟩ := hn
  have hT : T.IsTree :=
    shortenChain_isTree ht (fun eqn => hne (congrArg Subtype.val eqn)) P hP
      ⟨x, hx, hx.1⟩ (chainInterior_attachments P hP bare)
  let e := T.overFinIso hN
  refine ⟨T.overFin hN, e.isTree_iff.mp hT, (leafCount_iso e).symm.trans ?_, ?_⟩
  · exact leafCount_shorten_bare_path ht P hP hne (by omega) bare
  · intro hcover
    apply not_burnsWithin_shorten_bare_path hM ht P hP hne hLen bare hbad
    exact burnsWithin_of_surjective_hom e.symm.toHom e.symm.surjective
      (e.isTree_iff.mp hT).connected hcover

end GraphBurningProbe
