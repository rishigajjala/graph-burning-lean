import BurningCoreAccounting
import BurningChainLayout
import BurningLeafThreshold
import BurningCoreQuotient
import BurningTerminalPaths
import BurningOrientedPaths

namespace GraphBurningProbe.TerminalPath

open SimpleGraph Finset

variable {V : Type*} {G : SimpleGraph V}

private def interiorPath (C : TerminalPath G) :
    Fin (C.walk.length-1) → V := fun i => C.walk.getVert (i.val+1)

private theorem interiorPath_steps (C : TerminalPath G) :
    ∀ i j, i.val+1=j.val → G.Adj (interiorPath C i) (interiorPath C j) := by
  intro i j eq
  have hi := i.isLt
  have hj := j.isLt
  unfold interiorPath
  rw [← eq]
  exact C.walk.adj_getVert_succ (by omega)

private theorem interiorPath_range (C : TerminalPath G) :
    Set.range (interiorPath C) = chainInterior C.walk := by
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    have hi := i.isLt
    let p := C.walk
    have hl : i.val+1 < p.length := by dsimp [p]; omega
    refine ⟨p.getVert_mem_support _,?_,?_⟩
    · intro he
      have eq := C.path.getVert_injOn (by show i.val+1 ≤ p.length; omega)
        (by show 0 ≤ p.length; omega) (he.trans p.getVert_zero.symm)
      omega
    · intro he
      have eq := C.path.getVert_injOn (by show i.val+1 ≤ p.length; omega)
        (by show p.length ≤ p.length; omega) (he.trans p.getVert_length.symm)
      omega
  · rintro ⟨hs,notStart,notFinish⟩
    obtain ⟨i,hi,hiLen⟩ := Walk.mem_support_iff_exists_getVert.mp hs
    have iPos : 0 < i := by
      by_contra! nonpos
      obtain rfl : i=0 := by omega
      exact notStart (hi.symm.trans C.walk.getVert_zero)
    have iBeforeEnd : i < C.walk.length := by
      by_contra! endPos
      have eq : i = C.walk.length := by omega
      rw [eq] at hi
      exact notFinish (hi.symm.trans C.walk.getVert_length)
    refine ⟨⟨i-1,by omega⟩,?_⟩
    simpa [interiorPath,show i-1+1=i by omega] using hi

private theorem interiorPath_start (C : TerminalPath G) (hlen : 2 ≤ C.walk.length) :
    G.Adj C.start (interiorPath C ⟨0,by omega⟩) := by
  simpa [interiorPath] using C.walk.adj_getVert_succ (i := 0) (by omega)

private theorem interiorPath_finish (C : TerminalPath G) (hlen : 2 ≤ C.walk.length) :
    G.Adj C.finish (interiorPath C ⟨C.walk.length-1-1,by omega⟩) := by
  have last := C.walk.adj_getVert_succ (i := C.walk.length-1) (by omega)
  rw [show C.walk.length-1+1=C.walk.length by omega, C.walk.getVert_length] at last
  simpa [interiorPath,show C.walk.length-1-1+1=C.walk.length-1 by omega] using last.symm


/-- A square-order tree with any fixed bound on its number of leaves
    burns in the target number of rounds once its order is large enough. -/
theorem square_counterexample_has_unbounded_leaves :
    ∀ L, ∃ N, ∀ M ℓ, N ≤ M → ℓ ≤ L → ¬ SquareTreeCounterexample M ℓ := by
  classical
  intro L
  let q := (2*L)^2
  choose reserve canCover using (fun h : ℕ => burnsWithin_of_long_chain_arrangement q h)
  let need (h : ℕ) := max 1 (reserve h)
  obtain ⟨N, threshold⟩ := separate_chains_of_few_leaves L need
  refine ⟨N+2, ?_⟩
  intro M ℓ large leafBound
  rintro ⟨T, tree, count, bad⟩
  have Mpos : 0 < M := by omega
  have Mle : M ≤ M*M := Nat.le_mul_of_pos_right _ Mpos
  have Mlarge : 1 < M*M := by omega
  letI : Nontrivial (Fin (M*M)) :=
    ⟨⟨⟨0,by omega⟩,⟨1,Mlarge⟩,by intro eq; have := congrArg Fin.val eq; simp at this⟩⟩
  have leaves : leafCount T ≤ L := count.symm ▸ leafBound
  obtain ⟨s, separation, E₀, long₀⟩ := threshold tree leaves (by simpa using (show N ≤ M*M by omega))
  let h := 1+q*s
  let long (E : ↥(edgeClasses T)) := s < (representative E).walk.length
  have reserves {E : ↥(edgeClasses T)} (hE : long E) :
      need h ≤ ((representative E).walk.length-1)/2 ∧
      need h ≤ ((representative E).walk.length-1) -
        ((representative E).walk.length-1)/2 :=
    ((separation E).resolve_left (not_le.mpr hE)).2
  have hlen (E : ↥(edgeClasses T)) (hE : long E) : 2 ≤ (representative E).walk.length := by
    have hhalf := (reserves hE).1
    have one : 1 ≤ need h := le_max_left _ _
    omega
  let Q := coreQuotient long
  have qtree : Q.IsTree := coreQuotient_isTree tree long hlen
  let eqE := longClassEdgeEquiv tree long hlen
  letI : Fintype ↥(edgeClasses T) := Fintype.ofFinite _
  letI : Fintype (Core long) := Fintype.ofFinite _
  letI : Fintype Q.edgeSet := Fintype.ofFinite _
  have nclasses : Fintype.card ↥(edgeClasses T) ≤ q := by
    rw [← Nat.card_eq_fintype_card]
    exact (edgeClasses_card_le tree).trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 leaves) 2)
  have edgeBound : Fintype.card Q.edgeSet ≤ q := by
    rw [← Fintype.card_congr eqE]
    exact (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans nclasses
  let pathClass (e : Q.edgeSet) := eqE.symm e
  let n (e : Q.edgeSet) := (representative (pathClass e).val).walk.length-1
  let chain (e : Q.edgeSet) := chainInterior (representative (pathClass e).val).walk
  have pair (e : Q.edgeSet) :
      s(startCore long (pathClass e).val, finishCore long (pathClass e).val) = e.val := by
    change (eqE (eqE.symm e)).val = e.val
    rw [eqE.apply_symm_apply]
  have rootMem (E : ↥(edgeClasses T)) :
      (representative E).start ∈ coreVertices long (startCore long E) :=
    (mem_coreVertices long _ _).mpr ⟨terminal_retained long (representative E).start_terminal,rfl⟩
  have lastMem (E : ↥(edgeClasses T)) :
      (representative E).finish ∈ coreVertices long (finishCore long E) :=
    (mem_coreVertices long _ _).mpr ⟨terminal_retained long (representative E).finish_terminal,rfl⟩
  have whole_existence (e : Q.edgeSet) (i : Core long) (hi : i ∈ e.val) :
      ∃ P : AttachedPathPiece T, P.core = coreVertices long i ∧ P.length = n e ∧
        Set.range P.path = chain e := by
    let E := (pathClass e).val
    let C := representative E
    have length : 2 ≤ C.walk.length := hlen E (pathClass e).property
    rw [← pair e,Sym2.mem_iff] at hi
    rcases hi with rfl | rfl
    · obtain ⟨P,hP,hn,hr⟩ := whole_attached_path_of_endpoint
        (coreVertices long (startCore long E)) (coreVertices_connected long _)
        (show 0 < C.walk.length-1 by omega) (interiorPath C) (interiorPath_steps C)
        ⟨C.start,rootMem E⟩ (Or.inl (interiorPath_start C length))
      exact ⟨P,hP,hn,hr.trans (interiorPath_range C)⟩
    · obtain ⟨P,hP,hn,hr⟩ := whole_attached_path_of_endpoint
        (coreVertices long (finishCore long E)) (coreVertices_connected long _)
        (show 0 < C.walk.length-1 by omega) (interiorPath C) (interiorPath_steps C)
        ⟨C.finish,lastMem E⟩ (Or.inr (interiorPath_finish C length))
      exact ⟨P,hP,hn,hr.trans (interiorPath_range C)⟩
  choose whole spec using whole_existence
  let a := startCore long E₀
  let b := finishCore long E₀
  have e₀ : Q.Adj a b := (coreQuotient_adj_iff long).mpr
    ⟨long_end_cores_ne tree long long₀ (hlen E₀ long₀),E₀,long₀,rfl⟩
  have equalEdge : (⟨s(a,b),e₀⟩ : Q.edgeSet) = eqE ⟨E₀,long₀⟩ := by
    apply Subtype.ext
    rfl
  let C₀ := representative E₀
  let m := C₀.walk.length-1
  have len₀ : 2 ≤ C₀.walk.length := hlen E₀ long₀
  have leftLen : need h ≤ m/2 := (reserves long₀).1
  have rightLen : need h ≤ m-m/2 := (reserves long₀).2
  have positive : 1 ≤ need h := le_max_left _ _
  obtain ⟨left,right,leftCore,rightCore,leftSize,rightSize,splitRange,_⟩ :=
    split_attached_path_at (coreVertices long a) (coreVertices long b)
      (coreVertices_connected long a) (coreVertices_connected long b)
      ⟨C₀.start,rootMem E₀⟩ ⟨C₀.finish,lastMem E₀⟩ (interiorPath C₀) (interiorPath_steps C₀)
      (k := m/2) (by omega) (by omega) (interiorPath_start C₀ len₀) (interiorPath_finish C₀ len₀)
  have splitSize : left.length + right.length = n ⟨s(a,b),e₀⟩ := by
    rw [equalEdge]
    change left.length + right.length = (representative (eqE.symm (eqE ⟨E₀,long₀⟩)).val).walk.length-1
    rw [eqE.symm_apply_apply]
    change left.length + right.length = m
    have sizes : left.length = m/2 ∧ right.length = m-m/2 := ⟨leftSize,rightSize⟩
    omega
  have splitPath : Set.range left.path ∪ Set.range right.path = chain ⟨s(a,b),e₀⟩ := by
    rw [equalEdge]
    change _ = chainInterior (representative (eqE.symm (eqE ⟨E₀,long₀⟩)).val).walk
    rw [eqE.symm_apply_apply]
    exact splitRange.trans (interiorPath_range C₀)
  have small (i : Core long) : (coreVertices long i).card ≤ h :=
    coreVertices_card_le_threshold tree leaves s hlen i
  have longEnough (e : Q.edgeSet) : reserve h ≤ n e := by
    have half := (reserves (pathClass e).property).1
    have hr : reserve h ≤ need h := le_max_right _ _
    dsimp [n]
    omega
  have exactOrder : (∑ i, (coreVertices long i).card) + (∑ e, n e) = M^2 := by
    have sumLen : (∑ e, n e) = ∑ E : {E : ↥(edgeClasses T) // long E},
        ((representative E.val).walk.length - 1) := by
      symm
      calc
        (∑ E : {E : ↥(edgeClasses T) // long E}, ((representative E.val).walk.length - 1)) =
            ∑ E, n (eqE E) := by
          apply sum_congr rfl
          intro E _
          dsimp only [n, pathClass]
          rw [eqE.symm_apply_apply]
        _ = _ := eqE.sum_comp n
    rw [sumLen]
    simpa only [Nat.card_eq_fintype_card, Fintype.card_fin, pow_two] using
      coreVertices_partition_order_subtype (G := T) long
  have every (v : Fin (M*M)) : (∃ i, v ∈ coreVertices long i) ∨ (∃ e, v ∈ chain e) := by
    by_cases removed : v ∈ longDeleted long
    · obtain ⟨E,hE,hv⟩ := removed
      refine Or.inr ⟨eqE ⟨E,hE⟩,?_⟩
      change v ∈ chainInterior (representative (eqE.symm (eqE ⟨E,hE⟩)).val).walk
      rwa [eqE.symm_apply_apply]
    · exact Or.inl ⟨(coreForest long).connectedComponentMk ⟨v,removed⟩,
        (mem_coreVertices long _ _).mpr ⟨removed,rfl⟩⟩
  exact bad (canCover h qtree edgeBound e₀ (coreVertices long) chain n whole spec left right
    leftCore rightCore splitSize splitPath small longEnough
    ((le_max_right _ _).trans (leftLen.trans_eq leftSize.symm))
    ((le_max_right _ _).trans (rightLen.trans_eq rightSize.symm)) M exactOrder every)

#print axioms square_counterexample_has_unbounded_leaves

end GraphBurningProbe.TerminalPath
