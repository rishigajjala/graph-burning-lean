import BurningChainSkeleton

namespace GraphBurningProbe
open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- A maximal path through degree-two vertices. The endpoints have degree other than two. -/
structure TerminalPath (G : SimpleGraph V) where
  start : V
  finish : V
  walk : G.Walk start finish
  path : walk.IsPath
  distinct : start ≠ finish
  start_terminal : (G.neighborSet start).ncard ≠ 2
  finish_terminal : (G.neighborSet finish).ncard ≠ 2
  bare : ∀ x ∈ chainInterior walk, (G.neighborSet x).ncard = 2

/-- Extending an edge in both directions gives a maximal path containing that edge. -/
theorem exists_terminalPath_of_adj [Fintype V] (ht : G.IsTree) {u v : V} (huv : G.Adj u v) :
    ∃ C : TerminalPath G, s(u,v) ∈ C.walk.edges := by
  obtain ⟨t, ht', R, hR, bareR⟩ :=
    exists_terminal_extension ht huv.toWalk (SimpleGraph.Walk.IsPath.of_adj huv)
  let A := huv.toWalk.append R
  obtain ⟨s, hs', S, hS, bareS⟩ := exists_terminal_extension ht A.reverse hR.reverse
  let W := A.reverse.append S
  have inW : s(u,v) ∈ W.edges := by
    simp [W, A, SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_reverse]
  have hne : t ≠ s := by
    intro heq
    have hpos : 0 < W.length := by
      simp [W, A]
    have hi := (hS.getVert_eq_start_iff (i := W.length) (le_refl _)).mp
      (W.getVert_length.trans heq.symm)
    omega
  refine ⟨⟨t, s, W, hS, hne, ht', hs', ?_⟩, inW⟩
  intro w hw
  have hmem := (SimpleGraph.Walk.mem_support_append_iff A.reverse S).mp hw.1
  rcases hmem with h | h
  · have h' : w ∈ A.support := by simpa using h
    change w ∈ u :: R.support at h'
    rcases List.mem_cons.mp h' with rfl | h'
    · exact bareS _ S.start_mem_support hw.2.2
    · exact bareR _ h' hw.2.1
  · exact bareS _ h hw.2.2

namespace TerminalPath

/-- At a vertex of degree two, if one incident edge belongs to a maximal
path then every incident edge belongs to it. -/
theorem edge_step [Finite V] (C : TerminalPath G) {x y z : V}
    (hx : (G.neighborSet x).ncard = 2) (hz : G.Adj x z)
    (he : s(y,x) ∈ C.walk.edges) : s(x,z) ∈ C.walk.edges := by
  have hi : x ∈ chainInterior C.walk := ⟨C.walk.snd_mem_support_of_mem_edges he,
    fun h => C.start_terminal (h ▸ hx), fun h => C.finish_terminal (h ▸ hx)⟩
  have hh : z ∈ C.walk.toSubgraph.neighborSet x :=
    (chainInterior_neighbors C.walk C.path hi hx) ▸ hz
  exact SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.mp hh

private def indexedEdge (C : TerminalPath G) (i : ℕ) :=
  s(C.walk.getVert i, C.walk.getVert (i+1))

private theorem indexedEdge_mem [Finite V] (C D : TerminalPath G) {i : ℕ}
    (hi : i+1 < D.walk.length) :
    D.indexedEdge i ∈ C.walk.edges ↔ D.indexedEdge (i+1) ∈ C.walk.edges := by
  let x := D.walk.getVert (i+1)
  have hx : x ∈ chainInterior D.walk := ⟨D.walk.getVert_mem_support _,
    fun h => (by omega : i+1 ≠ 0) ((D.path.getVert_eq_start_iff hi.le).mp h),
    fun h => hi.ne ((D.path.getVert_eq_end_iff hi.le).mp h)⟩
  have hdegree := D.bare x hx
  have hr := D.walk.adj_getVert_succ hi
  have hl := D.walk.adj_getVert_succ (show i < D.walk.length by omega)
  constructor
  · exact C.edge_step hdegree hr
  · intro h
    rw [indexedEdge, Sym2.eq_swap] at h
    rw [indexedEdge, Sym2.eq_swap]
    exact C.edge_step hdegree hl.symm h

private theorem indexedEdge_mem_iff_first [Finite V] (C D : TerminalPath G) (i : ℕ)
    (hi : i < D.walk.length) :
    D.indexedEdge i ∈ C.walk.edges ↔ D.indexedEdge 0 ∈ C.walk.edges := by
  induction i with
  | zero => rfl
  | succ i ih => exact (C.indexedEdge_mem D hi).symm.trans (ih (by omega))

private theorem index_of_edge_mem (D : TerminalPath G) (e : Sym2 V) (he : e ∈ D.walk.edges) :
    ∃ i < D.walk.length, D.indexedEdge i = e := by
  induction e using Sym2.inductionOn with
  | hf x y =>
    obtain ⟨i, hi, hlt⟩ := (D.walk.toSubgraph_adj_iff).mp
      (SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.mpr he)
    exact ⟨i, hlt, hi⟩

/-- An edge common to two maximal paths forces their edge sets to agree. -/
theorem common_edge_same_edges [Finite V] (C D : TerminalPath G) {e : Sym2 V}
    (hC : e ∈ C.walk.edges) (hD : e ∈ D.walk.edges) : C.walk.edgeSet = D.walk.edgeSet := by
  have incl (A B : TerminalPath G) (hA : e ∈ A.walk.edges) (hB : e ∈ B.walk.edges) :
      A.walk.edgeSet ⊆ B.walk.edgeSet := by
    intro f hf
    obtain ⟨i, hi, ei⟩ := A.index_of_edge_mem e hA
    obtain ⟨j, hj, ej⟩ := A.index_of_edge_mem f hf
    rw [← ei] at hB
    rw [← ej]
    exact (B.indexedEdge_mem_iff_first A j hj).mpr ((B.indexedEdge_mem_iff_first A i hi).mp hB)
  exact Set.Subset.antisymm (incl C D hC hD) (incl D C hD hC)

private theorem terminal_endpoint_of_mem (D : TerminalPath G) {x y : V}
    (hx : (G.neighborSet x).ncard ≠ 2) (he : s(x,y) ∈ D.walk.edges) :
    x = D.start ∨ x = D.finish := by
  by_cases h : x = D.start
  · exact Or.inl h
  · right
    by_contra hf
    exact hx (D.bare x ⟨D.walk.fst_mem_support_of_mem_edges he, h, hf⟩)

private theorem supports_eq_of_ends {u v u' v' : V} (ht : G.IsTree)
    (P : G.Walk u v) (Q : G.Walk u' v') (hP : P.IsPath) (hQ : Q.IsPath)
    (hu : u = u') (hv : v = v') : P.support = Q.support := by
  subst u'
  subst v'
  exact congrArg SimpleGraph.Walk.support ((ht.existsUnique_path u v).unique hP hQ)

/-- Equal edge sets identify the paths themselves up to reversal. -/
theorem same_support_or_reverse (ht : G.IsTree) (C D : TerminalPath G)
    (heq : C.walk.edgeSet = D.walk.edgeSet) :
    C.walk.support = D.walk.support ∨ C.walk.support = D.walk.reverse.support := by
  have hn := SimpleGraph.Walk.not_nil_of_ne C.distinct (p := C.walk)
  have inc (e : Sym2 V) (h : e ∈ C.walk.edges) : e ∈ D.walk.edges :=
    (show e ∈ D.walk.edgeSet from heq ▸ h)
  have hs := D.terminal_endpoint_of_mem C.start_terminal
    (inc _ (SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.mp (C.walk.toSubgraph_adj_snd hn)))
  have hf := D.terminal_endpoint_of_mem C.finish_terminal
    (inc _ (SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.mp
      (C.walk.toSubgraph.symm.symm _ _ (C.walk.toSubgraph_adj_penultimate hn))))
  rcases hs with h₁ | h₁ <;> rcases hf with h₂ | h₂
  · exact (C.distinct (h₁.trans h₂.symm)).elim
  · exact Or.inl (supports_eq_of_ends ht C.walk D.walk C.path D.path h₁ h₂)
  · exact Or.inr (supports_eq_of_ends ht C.walk D.walk.reverse C.path D.path.reverse h₁ h₂)
  · exact (C.distinct (h₁.trans h₂.symm)).elim

/-- A common internal vertex determines the same path up to reversal. -/
theorem common_interior_same_path [Finite V] (ht : G.IsTree) (C D : TerminalPath G)
    {x : V} (hxC : x ∈ chainInterior C.walk) (hxD : x ∈ chainInterior D.walk) :
    C.walk.support = D.walk.support ∨ C.walk.support = D.walk.reverse.support := by
  have hdeg := C.bare x hxC
  have hn : (G.neighborSet x).Nonempty := by
    rw [← Set.ncard_pos]
    omega
  obtain ⟨y, hxy⟩ := hn
  have incident (A : TerminalPath G) (ha : x ∈ chainInterior A.walk) :
      s(x,y) ∈ A.walk.edges := by
    have h : y ∈ A.walk.toSubgraph.neighborSet x :=
      (chainInterior_neighbors A.walk A.path ha hdeg) ▸ hxy
    exact SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.mp h
  exact C.same_support_or_reverse ht D (C.common_edge_same_edges D (incident C hxC) (incident D hxD))

/-- The edge sets of the maximal paths, forgetting orientation. -/
def edgeClasses (G : SimpleGraph V) : Set (Set (Sym2 V)) :=
  {E | ∃ C : TerminalPath G, C.walk.edgeSet = E}

/-- The maximal paths partition the edges of a finite tree. -/
theorem existsUnique_class_of_edge [Fintype V] (ht : G.IsTree) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    ∃! E, E ∈ edgeClasses G ∧ e ∈ E := by
  induction e using Sym2.inductionOn with
  | hf x y =>
    obtain ⟨C, hc⟩ := exists_terminalPath_of_adj ht (G.mem_edgeSet.mp he)
    refine ⟨C.walk.edgeSet, ⟨⟨C, rfl⟩, hc⟩, ?_⟩
    rintro E ⟨⟨D, rfl⟩, hd⟩
    exact D.common_edge_same_edges C hd hc

/-- Choose either orientation of the unique path in an edge class. -/
noncomputable def representative (E : ↥(edgeClasses G)) : TerminalPath G := E.property.choose

theorem representative_edges (E : ↥(edgeClasses G)) : (representative E).walk.edgeSet = E.val :=
  E.property.choose_spec

private theorem edgeSets_eq_of_ends {u v u' v' : V} (ht : G.IsTree)
    (P : G.Walk u v) (Q : G.Walk u' v') (hP : P.IsPath) (hQ : Q.IsPath)
    (hu : u = u') (hv : v = v') : P.edgeSet = Q.edgeSet := by
  subst u'
  subst v'
  exact congrArg SimpleGraph.Walk.edgeSet ((ht.existsUnique_path u v).unique hP hQ)

/-- For boundedly many leaves, boundedly many maximal paths suffice.
An ordered pair of terminal endpoints identifies a chosen representative. -/
theorem edgeClasses_card_le [Fintype V] [Nontrivial V] (ht : G.IsTree) :
    Nat.card ↥(edgeClasses G) ≤ (2 * leafCount G)^2 := by
  classical
  let T := {x : V // (G.neighborSet x).ncard ≠ 2}
  let f (E : ↥(edgeClasses G)) : T × T :=
    (⟨(representative E).start, (representative E).start_terminal⟩,
     ⟨(representative E).finish, (representative E).finish_terminal⟩)
  have inj : Function.Injective f := by
    intro E F eqn
    have hl := congrArg (fun z : T × T => z.1.val) eqn
    have hr := congrArg (fun z : T × T => z.2.val) eqn
    apply Subtype.ext
    rw [← representative_edges E, ← representative_edges F]
    exact edgeSets_eq_of_ends ht _ _ (representative E).path (representative F).path hl hr
  have hsize := Nat.card_le_card_of_injective f inj
  rw [Nat.card_prod] at hsize
  have hc : Nat.card T ≤ 2 * leafCount G := (Nat.le_add_right _ 2).trans (chain_terminal_count ht)
  rw [pow_two]
  exact hsize.trans (Nat.mul_le_mul hc hc)

/-- Summing the lengths of the maximal paths counts each original edge once. -/
theorem sum_class_lengths [Fintype V] [Fintype ↥(edgeClasses G)] (ht : G.IsTree) :
    ∑ E : ↥(edgeClasses G), (representative E).walk.length = Nat.card G.edgeSet := by
  classical
  let flatten (p : Σ E : ↥(edgeClasses G), ↥E.val) : G.edgeSet :=
    ⟨p.2.val, (representative p.1).walk.edges_subset_edgeSet
      (show p.2.val ∈ (representative p.1).walk.edgeSet from by rw [representative_edges]; exact p.2.property)⟩
  have inj : Function.Injective flatten := by
    rintro ⟨E, e⟩ ⟨F, f⟩ hp
    have same : e.val = f.val := congrArg Subtype.val hp
    have he : e.val ∈ G.edgeSet := (flatten ⟨E,e⟩).property
    have hF : e.val ∈ F.val := same ▸ f.property
    have eqEF : E = F := Subtype.ext ((existsUnique_class_of_edge ht he).unique
      ⟨E.property,e.property⟩ ⟨F.property,hF⟩)
    subst F
    exact congrArg (fun z : ↥E.val => (⟨E, z⟩ : Σ F : ↥(edgeClasses G), ↥F.val)) (Subtype.ext same)
  have surj : Function.Surjective flatten := by
    intro e
    obtain ⟨E, ⟨hc, he⟩, _⟩ := existsUnique_class_of_edge ht e.property
    exact ⟨⟨⟨E, hc⟩, ⟨e.val, he⟩⟩, rfl⟩
  have eqn := Nat.card_congr (Equiv.ofBijective flatten ⟨inj,surj⟩)
  rw [Nat.card_sigma] at eqn
  refine Eq.trans (Finset.sum_congr rfl (fun E _ => ?_)) eqn
  let C := representative E
  change C.walk.length = E.val.ncard
  rw [← representative_edges E]
  change C.walk.length = C.walk.edgeSet.ncard
  rw [← C.walk.coe_edges_toFinset, Set.ncard_coe_finset, List.toFinset_card_of_nodup C.path.isTrail.edges_nodup,
    SimpleGraph.Walk.length_edges]

end TerminalPath
end GraphBurningProbe
