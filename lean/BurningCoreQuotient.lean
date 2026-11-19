import BurningTerminalPaths
import BurningChainLayout

namespace GraphBurningProbe.TerminalPath
open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- Vertices strictly inside one of the selected long maximal paths. -/
def longDeleted (long : ↥(edgeClasses G) → Prop) : Set V :=
  {x | ∃ E, long E ∧ x ∈ chainInterior (representative E).walk}

abbrev coreForest (long : ↥(edgeClasses G) → Prop) := G.induce (longDeleted long)ᶜ
abbrev Core (long : ↥(edgeClasses G) → Prop) := (coreForest long).ConnectedComponent

theorem terminal_retained (long : ↥(edgeClasses G) → Prop) {x : V}
    (hx : (G.neighborSet x).ncard ≠ 2) : x ∉ longDeleted long := by
  rintro ⟨E, _, hE⟩
  exact hx ((representative E).bare x hE)

noncomputable def startCore (long : ↥(edgeClasses G) → Prop) (E : ↥(edgeClasses G)) : Core long :=
  (coreForest long).connectedComponentMk
    ⟨(representative E).start, terminal_retained long (representative E).start_terminal⟩

noncomputable def finishCore (long : ↥(edgeClasses G) → Prop) (E : ↥(edgeClasses G)) : Core long :=
  (coreForest long).connectedComponentMk
    ⟨(representative E).finish, terminal_retained long (representative E).finish_terminal⟩

/-- Two distinct retained components are adjacent when a long maximal path joins them. -/
def coreQuotient (long : ↥(edgeClasses G) → Prop) : SimpleGraph (Core long) where
  Adj a b := a ≠ b ∧ ∃ E, long E ∧
    ((startCore long E = a ∧ finishCore long E = b) ∨
     (startCore long E = b ∧ finishCore long E = a))
  symm := ⟨by
    rintro a b ⟨hne, E, hE, h⟩
    exact ⟨hne.symm, E, hE, h.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem eq_class_of_common_interior [Finite V] {E F : ↥(edgeClasses G)} {x : V}
    (hE : x ∈ chainInterior (representative E).walk)
    (hF : x ∈ chainInterior (representative F).walk) : E = F := by
  have hd := (representative E).bare x hE
  have hn : (G.neighborSet x).Nonempty := by rw [← Set.ncard_pos]; omega
  obtain ⟨y, hy⟩ := hn
  have edge (C : TerminalPath G) (hc : x ∈ chainInterior C.walk) : s(x,y) ∈ C.walk.edges := by
    have h : y ∈ C.walk.toSubgraph.neighborSet x := (chainInterior_neighbors C.walk C.path hc hd) ▸ hy
    exact SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.mp h
  apply Subtype.ext
  rw [← representative_edges E, ← representative_edges F]
  exact (representative E).common_edge_same_edges _ (edge _ hE) (edge _ hF)

/-- Every vertex of a short chain is retained. -/
theorem short_path_retained [Finite V] (long : ↥(edgeClasses G) → Prop) {E : ↥(edgeClasses G)}
    (hshort : ¬ long E) {x : V} (hx : x ∈ (representative E).walk.support) : x ∉ longDeleted long := by
  intro hd
  obtain ⟨F, hF, hh⟩ := hd
  by_cases hs : x = (representative E).start
  · exact terminal_retained long (representative E).start_terminal (hs ▸ ⟨F,hF,hh⟩)
  by_cases hf : x = (representative E).finish
  · exact terminal_retained long (representative E).finish_terminal (hf ▸ ⟨F,hF,hh⟩)
  have eqn : E = F := eq_class_of_common_interior ⟨hx, hs, hf⟩ hh
  exact hshort (eqn ▸ hF)

/-- Project retained vertices to their component and send long-path interiors to the component
of the chosen initial endpoint. -/
noncomputable def projectCore (long : ↥(edgeClasses G) → Prop) (x : V) : Core long := by
  classical
  exact if h : x ∈ longDeleted long then startCore long h.choose
    else (coreForest long).connectedComponentMk ⟨x,h⟩

theorem projectCore_retained (long : ↥(edgeClasses G) → Prop) (x : V) (hx : x ∉ longDeleted long) :
    projectCore long x = (coreForest long).connectedComponentMk ⟨x,hx⟩ := by
  classical
  simp [projectCore, hx]

theorem projectCore_interior [Finite V] (long : ↥(edgeClasses G) → Prop)
    {E : ↥(edgeClasses G)} (hE : long E) {x : V} (hx : x ∈ chainInterior (representative E).walk) :
    projectCore long x = startCore long E := by
  classical
  have hd : x ∈ longDeleted long := ⟨E,hE,hx⟩
  have he := eq_class_of_common_interior hd.choose_spec.2 hx
  simp [projectCore, hd, he]

theorem projectCore_on_long_path [Finite V] (long : ↥(edgeClasses G) → Prop)
    {E : ↥(edgeClasses G)} (hE : long E) {x : V} (hx : x ∈ (representative E).walk.support) :
    projectCore long x = startCore long E ∨ projectCore long x = finishCore long E := by
  by_cases hs : x = (representative E).start
  · subst x
    exact Or.inl (projectCore_retained long _ (terminal_retained long (representative E).start_terminal))
  by_cases hf : x = (representative E).finish
  · subst x
    exact Or.inr (projectCore_retained long _ (terminal_retained long (representative E).finish_terminal))
  exact Or.inl (projectCore_interior long hE ⟨hx, hs, hf⟩)

theorem coreQuotient_connected [Fintype V] (ht : G.IsTree) (long : ↥(edgeClasses G) → Prop) :
    (coreQuotient long).Connected := by
  apply connected_of_surjective_edge_or_eq ht.connected (projectCore long)
  · intro C
    exact ConnectedComponent.ind (fun x => ⟨x.val, projectCore_retained long _ x.property⟩) C
  · intro x y hxy
    obtain ⟨E, ⟨hC, he⟩, _⟩ := existsUnique_class_of_edge ht (G.mem_edgeSet.mpr hxy)
    let C : ↥(edgeClasses G) := ⟨E,hC⟩
    have hc : s(x,y) ∈ (representative C).walk.edgeSet := by rw [representative_edges]; exact he
    have hx := (representative C).walk.fst_mem_support_of_mem_edges hc
    have hy := (representative C).walk.snd_mem_support_of_mem_edges hc
    by_cases hlong : long C
    · by_cases hsame : projectCore long x = projectCore long y
      · exact Or.inl hsame
      · right
        refine ⟨hsame, C, hlong, ?_⟩
        rcases projectCore_on_long_path long hlong hx with h | h <;>
          rcases projectCore_on_long_path long hlong hy with h' | h'
        · exact (hsame (h.trans h'.symm)).elim
        · exact Or.inl ⟨h.symm,h'.symm⟩
        · exact Or.inr ⟨h'.symm,h.symm⟩
        · exact (hsame (h.trans h'.symm)).elim
    · left
      rw [projectCore_retained long x (short_path_retained long hlong hx),
        projectCore_retained long y (short_path_retained long hlong hy)]
      exact ConnectedComponent.connectedComponentMk_eq_of_adj (G := coreForest long) hxy

/-- A long chain with at least one internal vertex joins distinct retained components. -/
theorem long_end_cores_ne [Fintype V] (ht : G.IsTree) (long : ↥(edgeClasses G) → Prop)
    {E : ↥(edgeClasses G)} (hE : long E) (hlen : 2 ≤ (representative E).walk.length) :
    startCore long E ≠ finishCore long E := by
  let C := representative E
  have hn : (chainInterior C.walk).Nonempty := by
    rw [← Set.ncard_pos]
    have := chainInterior_ncard C.walk C.path C.distinct
    change 2 ≤ C.walk.length at hlen
    omega
  obtain ⟨x, hx⟩ := hn
  let u : ↥((longDeleted long)ᶜ) := ⟨C.start, terminal_retained long C.start_terminal⟩
  let v : ↥((longDeleted long)ᶜ) := ⟨C.finish, terminal_retained long C.finish_terminal⟩
  have sep := chainEnds_separated (a := u) (b := v) ht C.walk C.path
    ⟨x, ⟨E, hE, hx⟩, hx.1⟩
  exact fun heq => sep (ConnectedComponent.exact heq)

private theorem cut_separates_path_ends (ht : G.IsTree) {u v a z : V} (P : G.Walk u v)
    (hp : P.IsPath) (he : s(a,z) ∈ P.edges) : ¬ (cutForest G a z).Reachable u v := by
  intro hr
  obtain ⟨R, hR⟩ := hr.exists_isPath
  let inc := G.deleteEdges_le ({s(a,z)} : Set (Sym2 V))
  have eqn := (ht.existsUnique_path u v).unique (hR.mapLe inc) hp
  rw [← eqn, SimpleGraph.Walk.edges_mapLe_eq_edges] at he
  have hem := R.edges_subset_edgeSet he
  rw [SimpleGraph.edgeSet_deleteEdges] at hem
  exact hem.2 (Set.mem_singleton _)

private def retainedIntoCut (long : ↥(edgeClasses G) → Prop) (a z : V) (hz : z ∈ longDeleted long) :
    coreForest long →g cutForest G a z where
  toFun := Subtype.val
  map_rel' := by
    intro x y hxy
    refine SimpleGraph.deleteEdges_adj.mpr ⟨hxy, ?_⟩
    intro he
    rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp he) with h | h
    · exact y.property (h.2 ▸ hz)
    · exact x.property (h.1 ▸ hz)

/-- Cutting the first edge of a long chain separates its endpoint components.
Every other maximal path has its endpoints on the same side of this cut. -/
theorem exists_separating_core_coloring [Fintype V] (ht : G.IsTree)
    (long : ↥(edgeClasses G) → Prop) {E : ↥(edgeClasses G)} (hE : long E)
    (hlen : 2 ≤ (representative E).walk.length) :
    ∃ col : Core long → Bool, col (startCore long E) ≠ col (finishCore long E) ∧
      ∀ F ≠ E, col (startCore long F) = col (finishCore long F) := by
  classical
  let C := representative E
  let P := C.walk
  have h1 : 1 ≤ P.length := by change 2 ≤ P.length at hlen; omega
  have h2 : 1 < P.length := hlen
  have hdel : P.snd ∈ longDeleted long :=
    ⟨E,hE, P.getVert_mem_support 1,
      fun h => (by decide : (1 : ℕ) ≠ 0) ((C.path.getVert_eq_start_iff h1).mp h),
      fun h => h2.ne ((C.path.getVert_eq_end_iff h1).mp h)⟩
  have he := SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.mp
    (P.toSubgraph_adj_snd (SimpleGraph.Walk.not_nil_of_ne C.distinct))
  let D := cutForest G C.start P.snd
  let label (K : Core long) : D.ConnectedComponent := K.map (retainedIntoCut long C.start P.snd hdel)
  have sep : label (startCore long E) ≠ label (finishCore long E) := by
    intro h
    exact cut_separates_path_ends ht P C.path he (ConnectedComponent.exact h)
  let col (K : Core long) := decide (label K = label (startCore long E))
  refine ⟨col, by simp [col, Ne.symm sep], ?_⟩
  intro F hne
  have hf : s(C.start,P.snd) ∉ (representative F).walk.edges := by
    intro hin
    apply hne
    apply Subtype.ext
    rw [← representative_edges F, ← representative_edges E]
    exact (representative F).common_edge_same_edges C hin he
  have hr := ((representative F).walk.toDeleteEdge _ hf).reachable
  have hl : label (startCore long F) = label (finishCore long F) := ConnectedComponent.sound hr
  simp only [col, hl]

theorem coreQuotient_adj_iff (long : ↥(edgeClasses G) → Prop) {A B : Core long} :
    (coreQuotient long).Adj A B ↔ A ≠ B ∧ ∃ E, long E ∧
      s(startCore long E, finishCore long E) = s(A,B) := by
  simp only [coreQuotient, Sym2.eq_iff]

/-- No two different long paths connect the same pair of core components. -/
theorem long_connector_unique [Fintype V] (ht : G.IsTree) (long : ↥(edgeClasses G) → Prop)
    {E F : ↥(edgeClasses G)} (hE : long E) (hlen : 2 ≤ (representative E).walk.length)
    (heq : s(startCore long E,finishCore long E) = s(startCore long F,finishCore long F)) : E = F := by
  by_contra hn
  obtain ⟨col, hcol, other⟩ := exists_separating_core_coloring ht long hE hlen
  have hsame := other F (fun eqn => hn eqn.symm)
  rcases Sym2.eq_iff.mp heq with h | h
  · exact hcol ((congrArg col h.1).trans (hsame.trans (congrArg col h.2).symm))
  · exact hcol ((congrArg col h.1).trans (hsame.symm.trans (congrArg col h.2).symm))

/-- When every selected path has an interior vertex, the graph of core components is a tree. -/
theorem coreQuotient_isTree [Fintype V] (ht : G.IsTree) (long : ↥(edgeClasses G) → Prop)
    (hlen : ∀ E, long E → 2 ≤ (representative E).walk.length) : (coreQuotient long).IsTree := by
  refine ⟨coreQuotient_connected ht long, SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mpr ?_⟩
  intro a b hab
  obtain ⟨_, E, hE, hpair⟩ := (coreQuotient_adj_iff long).mp hab
  obtain ⟨col, sep, other⟩ := exists_separating_core_coloring ht long hE (hlen E hE)
  have hsep : col a ≠ col b := by
    rcases Sym2.eq_iff.mp hpair with h | h
    · simpa only [h.1, h.2] using sep
    · simpa only [h.1, h.2] using Ne.symm sep
  let D := cutForest (coreQuotient long) a b
  have step {x y : Core long} (hxy : D.Adj x y) : col x = col y := by
    obtain ⟨adj, hne⟩ := SimpleGraph.deleteEdges_adj.mp hxy
    obtain ⟨_, F, _, hF⟩ := (coreQuotient_adj_iff long).mp adj
    have hf : F ≠ E := by
      rintro rfl
      exact hne (Set.mem_singleton_iff.mpr (hF.symm.trans hpair))
    have eqn := other F hf
    rcases Sym2.eq_iff.mp hF with h | h
    · simpa only [h.1, h.2] using eqn
    · simpa only [h.1, h.2] using eqn.symm
  have constant {x y : Core long} (R : D.Walk x y) : col x = col y := by
    induction R with
    | nil => rfl
    | cons h _ ih => exact (step h).trans ih
  apply SimpleGraph.isBridge_iff.mpr
  rintro ⟨R⟩
  exact hsep (constant R)

/-- Long path classes are in bijection with the edges of the quotient tree. -/
noncomputable def longClassEdgeEquiv [Fintype V] (ht : G.IsTree) (long : ↥(edgeClasses G) → Prop)
    (hlen : ∀ E, long E → 2 ≤ (representative E).walk.length) :
    {E : ↥(edgeClasses G) // long E} ≃ ↥(coreQuotient long).edgeSet := by
  let f (E : {E : ↥(edgeClasses G) // long E}) : ↥(coreQuotient long).edgeSet :=
    ⟨s(startCore long E.val,finishCore long E.val), (coreQuotient long).mem_edgeSet.mpr
      ((coreQuotient_adj_iff long).mpr
        ⟨long_end_cores_ne ht long E.property (hlen E.val E.property), E.val, E.property, rfl⟩)⟩
  apply Equiv.ofBijective f
  constructor
  · intro E F heq
    exact Subtype.ext (long_connector_unique ht long E.property (hlen E.val E.property)
      (congrArg Subtype.val heq))
  · rintro ⟨e,he⟩
    induction e using Sym2.inductionOn with
    | hf a b =>
      obtain ⟨_, E, hE, hpair⟩ :=
        (coreQuotient_adj_iff long).mp ((coreQuotient long).mem_edgeSet.mp he)
      exact ⟨⟨E,hE⟩, Subtype.ext hpair⟩

@[simp] theorem longClassEdgeEquiv_val [Fintype V] (ht : G.IsTree) (long : ↥(edgeClasses G) → Prop)
    (hlen : ∀ E, long E → 2 ≤ (representative E).walk.length) (E : {E : ↥(edgeClasses G) // long E}) :
    (longClassEdgeEquiv ht long hlen E).val = s(startCore long E.val,finishCore long E.val) := rfl

end GraphBurningProbe.TerminalPath
