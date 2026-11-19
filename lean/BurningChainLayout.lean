import BurningBoundedLeafCover
import BurningRootedEdges
import Mathlib.Algebra.BigOperators.Option

namespace GraphBurningProbe

open SimpleGraph Finset

/-- A rooted indexing of the cores: the root corresponds to no edge, and
    every other core corresponds to its edge towards the root. -/
private theorem rooted_cores {I : Type*} [Fintype I] {Q : SimpleGraph I}
    (tree : Q.IsTree) (root : I) :
    ∃ index : Option Q.edgeSet ≃ I, index none = root ∧
      ∀ e : Q.edgeSet, index (some e) ≠ root ∧ index (some e) ∈ e.val := by
  classical
  obtain ⟨f, incident⟩ := rooted_tree_vertex_edge_equiv tree root
  let owner : Option Q.edgeSet → I
    | none => root
    | some e => (f.symm e).val
  have inj : Function.Injective owner := by
    intro x y eq
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some e => exact ((f.symm e).property eq.symm).elim
    | some e =>
      cases y with
      | none => exact ((f.symm e).property eq).elim
      | some g => exact congrArg some (f.symm.injective (Subtype.ext eq))
  have onto : Function.Surjective owner := by
    intro v
    by_cases h : v = root
    · exact ⟨none,h.symm⟩
    · exact ⟨some (f ⟨v,h⟩), congrArg Subtype.val (f.symm_apply_apply ⟨v,h⟩)⟩
  refine ⟨Equiv.ofBijective owner ⟨inj,onto⟩, rfl, fun e => ?_⟩
  exact ⟨(f.symm e).property, by simpa using incident (f.symm e)⟩

/-- Turn a long-chain quotient into the attached paths used in the covering
    theorem. Each chain belongs to one incident core, except for one chain
    split between the root and the other endpoint of that chain. -/
theorem burnsWithin_of_long_chain_arrangement (P h : ℕ) :
    ∃ K, ∀ {I V : Type*} [Fintype I] {Q : SimpleGraph I} {G : SimpleGraph V}
      (_ : Q.IsTree) [Fintype Q.edgeSet] (_ : Fintype.card Q.edgeSet ≤ P)
      {root other : I} (edge : Q.Adj root other)
      (cores : I → Finset V) (chain : Q.edgeSet → Set V) (len : Q.edgeSet → ℕ)
      (whole : ∀ e : Q.edgeSet, ∀ i ∈ e.val, AttachedPathPiece G)
      (_ : ∀ e i (hi : i ∈ e.val), (whole e i hi).core = cores i ∧
        (whole e i hi).length = len e ∧ Set.range (whole e i hi).path = chain e)
      (left right : AttachedPathPiece G)
      (_ : left.core = cores root) (_ : right.core = cores other)
      (_ : left.length + right.length = len ⟨s(root,other),edge⟩)
      (_ : Set.range left.path ∪ Set.range right.path = chain ⟨s(root,other),edge⟩)
      (_ : ∀ i, (cores i).card ≤ h) (_ : ∀ e, K ≤ len e)
      (_ : K ≤ left.length) (_ : K ≤ right.length) (M : ℕ)
      (_ : (∑ i, (cores i).card) + (∑ e, len e) = M^2)
      (_ : ∀ v : V, (∃ i, v ∈ cores i) ∨ (∃ e, v ∈ chain e)),
      BurnsWithin G M := by
  classical
  obtain ⟨K, cover⟩ := burnsWithin_of_bounded_number_long_attached_paths P h
  refine ⟨K, ?_⟩
  intro I V _ Q G tree _ numEdges root other edge cores chain len whole whole_spec
    left right leftCore rightCore split_len split_range small long longLeft longRight M total every
  obtain ⟨owner,rootOwner,owners⟩ := rooted_cores tree root
  let splitEdge : Q.edgeSet := ⟨s(root,other),edge⟩
  have otherOwner : owner (some splitEdge) = other :=
    (Sym2.mem_iff.mp (owners splitEdge).2).resolve_left (owners splitEdge).1
  let keep (e : Q.edgeSet) := whole e (owner (some e)) (owners e).2
  have kept (e : Q.edgeSet) : (keep e).core = cores (owner (some e)) ∧
      (keep e).length = len e ∧ Set.range (keep e).path = chain e :=
    whole_spec e _ _
  let pieces : Option Q.edgeSet → AttachedPathPiece G
    | none => left
    | some e => if e = splitEdge then right else keep e
  have core (i : Option Q.edgeSet) : (pieces i).core = cores (owner i) := by
    cases i with
    | none => simpa [pieces,rootOwner] using leftCore
    | some e =>
      by_cases h : e = splitEdge
      · subst e
        simpa [pieces,otherOwner] using rightCore
      · simpa [pieces,h] using (kept e).1
  have enough (i : Option Q.edgeSet) : K ≤ (pieces i).order := by
    have hl : K ≤ (pieces i).length := by
      cases i with
      | none => exact longLeft
      | some e =>
        by_cases h : e = splitEdge
        · simp [pieces,h,longRight]
        · simpa [pieces,h,(kept e).2.1] using long e
    exact hl.trans (Nat.le_add_left ..)
  have size' : (∑ i, (pieces i).order) = M^2 := by
    have coreSum : (∑ i, (pieces i).core.card) = ∑ i, (cores i).card := by
      simp only [core]
      exact owner.sum_comp (fun i => (cores i).card)
    have split_sum (e : Q.edgeSet) :
        (pieces (some e)).length + (if e = splitEdge then left.length else 0) = len e := by
      by_cases h : e = splitEdge
      · subst e
        simpa [pieces,Nat.add_comm] using split_len
      · simp [pieces,h,(kept e).2.1]
    have lengthSum : (∑ i, (pieces i).length) = ∑ e, len e := by
      rw [Fintype.sum_option]
      change left.length + (∑ e : Q.edgeSet, (pieces (some e)).length) = _
      rw [add_comm, ← (show (∑ e : Q.edgeSet, if e = splitEdge then left.length else 0) =
        left.length by simp), ← sum_add_distrib]
      exact sum_congr rfl (fun e _ => split_sum e)
    simpa only [AttachedPathPiece.order, sum_add_distrib,coreSum,lengthSum] using total
  have covers (v : V) : ∃ i, v ∈ (pieces i).vertices := by
    rcases every v with ⟨i,hi⟩ | ⟨e,he⟩
    · refine ⟨owner.symm i, Or.inl ?_⟩
      simpa [core] using hi
    · by_cases hs : e = splitEdge
      · subst e
        rw [← split_range] at he
        rcases he with hl | hr
        · exact ⟨none, Or.inr hl⟩
        · refine ⟨some splitEdge, Or.inr ?_⟩
          have matchPiece : pieces (some splitEdge) = right := by simp [pieces]
          change v ∈ Set.range (pieces (some splitEdge)).path
          rw [congrArg (fun P : AttachedPathPiece G => Set.range P.path) matchPiece]
          exact hr
      · refine ⟨some e, Or.inr ?_⟩
        have matchPiece : pieces (some e) = keep e := by simp [pieces,hs]
        change v ∈ Set.range (pieces (some e)).path
        rw [congrArg (fun P : AttachedPathPiece G => Set.range P.path) matchPiece, (kept e).2.2]
        exact he
  let p := Fintype.card Q.edgeSet
  let equiv : Option Q.edgeSet ≃ Fin (p+1) := Fintype.equivFinOfCardEq (by simp [p])
  let indexed (i : Fin (p+1)) := pieces (equiv.symm i)
  have indexedTotal : (∑ i, (indexed i).order) = M^2 :=
    (equiv.symm.sum_comp fun i => (pieces i).order).trans size'
  apply cover p numEdges indexed M (fun i => ?_) (fun i => enough (equiv.symm i)) indexedTotal
    (fun v => ?_)
  · change (pieces (equiv.symm i)).core.card ≤ h
    rw [core]; exact small _
  · obtain ⟨i,hi⟩ := covers v
    exact ⟨equiv i, by simpa [indexed] using hi⟩

#print axioms burnsWithin_of_long_chain_arrangement


/-- A map taking each edge either to an edge or to one vertex sends a
    walk to a reachability witness. Such maps can contract a connected
    part or all but one edge of a long chain. -/
theorem reachable_of_edge_or_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : V → W) (edge : ∀ ⦃u v⦄, G.Adj u v → f u = f v ∨ H.Adj (f u) (f v))
    {u v : V} (reachable : G.Reachable u v) : H.Reachable (f u) (f v) := by
  obtain ⟨w⟩ := reachable
  induction w with
  | nil => exact .refl _
  | cons adj _ ih =>
    rcases edge adj with e | h
    · exact e ▸ ih
    · exact h.reachable.trans ih

theorem connected_of_surjective_edge_or_eq {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W}
    (conn : G.Connected) (f : V → W) (onto : Function.Surjective f)
    (edge : ∀ ⦃u v⦄, G.Adj u v → f u = f v ∨ H.Adj (f u) (f v)) : H.Connected := by
  letI : Nonempty W := Nonempty.map f conn.nonempty
  refine ⟨fun x y => ?_⟩
  obtain ⟨u,rfl⟩ := onto x
  obtain ⟨v,rfl⟩ := onto y
  exact reachable_of_edge_or_eq f edge (conn u v)

#print axioms connected_of_surjective_edge_or_eq

end GraphBurningProbe
