import BurningTreeCut
import Mathlib.Tactic

namespace GraphBurningProbe.TreePieces

open SimpleGraph Finset
open scoped Classical
variable {V : Type*}

def edgeGraph (E : Finset (Sym2 V)) : SimpleGraph V := fromEdgeSet (E : Set (Sym2 V))

/-- Each endpoint of every edge is reachable from the root along edges of the piece. -/
def Rooted (r : V) (E : Finset (Sym2 V)) : Prop :=
  ∀ ⦃x y : V⦄, s(x,y) ∈ E → (edgeGraph E).Reachable r x

private theorem graph_mono {E F : Finset (Sym2 V)} (h : E ⊆ F) : edgeGraph E ≤ edgeGraph F := by
  intro x y hxy
  obtain ⟨he,ne⟩ := (fromEdgeSet_adj _).mp hxy
  exact (fromEdgeSet_adj _).mpr ⟨h he,ne⟩

/-- The edges in the component containing r. -/
noncomputable def componentEdges [Finite V] (H : SimpleGraph V) (r : V) : Finset (Sym2 V) := by
  classical
  letI := Fintype.ofFinite H.edgeSet
  exact H.edgeFinset.filter (fun e => ∃ x ∈ e, H.Reachable r x)

private theorem mem_componentEdges [Finite V] (H : SimpleGraph V) (r x y : V) :
    s(x,y) ∈ componentEdges H r ↔ H.Adj x y ∧ H.Reachable r x := by
  classical
  letI := Fintype.ofFinite H.edgeSet
  constructor
  · intro h
    obtain ⟨he,z,hz,hr⟩ := mem_filter.mp h
    have xy := H.mem_edgeSet.mp ((H.mem_edgeFinset).mp he)
    refine ⟨xy, ?_⟩
    rcases Sym2.mem_iff.mp hz with rfl | rfl
    · exact hr
    · exact hr.trans xy.reachable.symm
  · rintro ⟨he,hr⟩
    exact mem_filter.mpr ⟨H.mem_edgeFinset.mpr (H.mem_edgeSet.mpr he),
      x,Sym2.mem_mk_left _ _,hr⟩

private theorem rooted_componentEdges [Finite V] (H : SimpleGraph V) (r : V) :
    Rooted r (componentEdges H r) := by
  intro x y he
  obtain ⟨p⟩ := ((mem_componentEdges H r x y).mp he).2
  refine ⟨p.transfer _ ?_⟩
  intro e hp
  induction e using Sym2.inductionOn with
  | hf a b =>
    have ab := H.mem_edgeSet.mp (p.edges_subset_edgeSet hp)
    have reach : H.Reachable r a := ⟨p.takeUntil a (p.fst_mem_support_of_mem_edges hp)⟩
    exact (fromEdgeSet_adj _).mpr ⟨(mem_componentEdges _ _ _ _).mpr ⟨ab,reach⟩,ab.ne⟩

private theorem cut_reachable_of_reachable {H : SimpleGraph V} {a b x : V} (hab : H.Adj a b)
    (reach : H.Reachable a x) :
    (H.deleteEdges {s(a,b)}).Reachable a x ∨ (H.deleteEdges {s(a,b)}).Reachable b x := by
  classical
  obtain ⟨p,hp⟩ := reach.symm.exists_isPath
  by_cases he : s(a,b) ∈ p.edges
  · have hb := p.snd_mem_support_of_mem_edges he
    let q := p.takeUntil b hb
    have ha : a ∉ q.support := Walk.endpoint_notMem_support_takeUntil hp hb hab.ne
    have avoid : s(a,b) ∉ q.edges := fun h => ha (q.fst_mem_support_of_mem_edges h)
    exact Or.inr ⟨(q.toDeleteEdges {s(a,b)} (by grind)).reverse⟩
  · exact Or.inl ⟨(p.toDeleteEdges {s(a,b)} (by grind)).reverse⟩

/-- Splitting at an edge touching the root gives a rooted finite edge set on each side. -/
theorem split_root_edge [Finite V] {G : SimpleGraph V} (tree : G.IsTree) {E : Finset (Sym2 V)}
    (sub : (E : Set (Sym2 V)) ⊆ G.edgeSet) {r : V} (rooted : Rooted r E) (nonempty : E.Nonempty) :
    ∃ v : V, ∃ A B : Finset (Sym2 V), s(r,v) ∈ E ∧ r ≠ v ∧
      E = insert s(r,v) (A ∪ B) ∧ Disjoint A B ∧ s(r,v) ∉ A ∧ s(r,v) ∉ B ∧
      Rooted r A ∧ Rooted v B := by
  classical
  let H := edgeGraph E
  have incident : ∃ v, H.Adj r v := by
    obtain ⟨e,he⟩ := nonempty
    induction e using Sym2.inductionOn with
    | hf x y =>
      have xy := G.mem_edgeSet.mp (sub he)
      by_cases eq : r = x
      · subst x
        exact ⟨y,(fromEdgeSet_adj _).mpr ⟨he,xy.ne⟩⟩
      obtain ⟨p⟩ := rooted he
      cases p with
      | nil => exact (eq rfl).elim
      | cons h _ => exact ⟨_,h⟩
  obtain ⟨v,rv⟩ := incident
  let e := s(r,v)
  let F := H.deleteEdges {e}
  let A := componentEdges F r
  let B := componentEdges F v
  have he : e ∈ E := ((fromEdgeSet_adj _).mp rv).1
  have le : H ≤ G := fun _ _ h => G.mem_edgeSet.mp (sub ((fromEdgeSet_adj _).mp h).1)
  have apart : ¬ F.Reachable r v :=
    isBridge_iff.mp (((isAcyclic_iff_forall_adj_isBridge.mp tree.isAcyclic) (le rv)).anti le)
  have cut {x y : V} (hxy : F.Adj x y) : s(x,y) ∈ E ∧ s(x,y) ≠ e :=
    ⟨((fromEdgeSet_adj _).mp (deleteEdges_adj.mp hxy).1).1, (deleteEdges_adj.mp hxy).2⟩
  have neA : e ∉ A := fun h => (cut ((mem_componentEdges F r r v).mp h).1).2 rfl
  have neB : e ∉ B := fun h => (cut ((mem_componentEdges F v r v).mp h).1).2 rfl
  refine ⟨v,A,B,he,rv.ne,?_,?_,neA,neB,rooted_componentEdges F r,rooted_componentEdges F v⟩
  · ext z
    induction z using Sym2.inductionOn with
    | hf x y =>
      constructor
      · intro hz
        by_cases same : s(x,y) = e
        · exact mem_insert.mpr (Or.inl same)
        have xy : H.Adj x y := (fromEdgeSet_adj _).mpr ⟨hz,(G.mem_edgeSet.mp (sub hz)).ne⟩
        have inF : F.Adj x y := deleteEdges_adj.mpr ⟨xy,same⟩
        apply mem_insert_of_mem
        rcases cut_reachable_of_reachable rv (rooted hz) with left | right
        · exact mem_union_left _ ((mem_componentEdges F r x y).mpr ⟨inF,left⟩)
        · exact mem_union_right _ ((mem_componentEdges F v x y).mpr ⟨inF,right⟩)
      · intro hz
        rcases mem_insert.mp hz with h | h
        · exact h ▸ he
        rcases mem_union.mp h with h | h
        · exact (cut ((mem_componentEdges F r x y).mp h).1).1
        · exact (cut ((mem_componentEdges F v x y).mp h).1).1
  · apply Finset.disjoint_left.mpr
    intro z
    induction z using Sym2.inductionOn with
    | hf x y =>
      intro hA hB
      exact apart (((mem_componentEdges F r x y).mp hA).2.trans
        ((mem_componentEdges F v x y).mp hB).2.symm)

private theorem join_rooted {r v : V} (ne : r ≠ v) {A B : Finset (Sym2 V)}
    (hA : Rooted r A) (hB : Rooted v B) : Rooted r (insert s(r,v) (A ∪ B)) := by
  let C := insert s(r,v) (A ∪ B)
  have subA : A ⊆ C := fun _ h => mem_insert_of_mem (mem_union_left _ h)
  have subB : B ⊆ C := fun _ h => mem_insert_of_mem (mem_union_right _ h)
  have bridge : (edgeGraph C).Adj r v := (fromEdgeSet_adj _).mpr ⟨mem_insert_self ..,ne⟩
  intro x y hxy
  rcases mem_insert.mp hxy with eq | h
  · rcases Sym2.eq_iff.mp eq with eq | eq
    · rw [eq.1]
    · change (edgeGraph C).Reachable r x
      rw [eq.1]
      exact bridge.reachable
  · rcases mem_union.mp h with h | h
    · exact (hA h).mono (graph_mono subA)
    · exact bridge.reachable.trans ((hB h).mono (graph_mono subB))

/-- Indicator and multiplicity of an edge in a list of pieces. -/
private noncomputable def hit (z : Sym2 V) (E : Finset (Sym2 V)) : ℕ := if z ∈ E then 1 else 0
private noncomputable def mult (z : Sym2 V) (ps : List (Finset (Sym2 V))) : ℕ := (ps.map (hit z)).sum

private theorem hit_join {A B : Finset (Sym2 V)} {e : Sym2 V} (disj : Disjoint A B)
    (na : e ∉ A) (nb : e ∉ B) (z : Sym2 V) :
    hit z (insert e (A ∪ B)) = hit z {e} + hit z A + hit z B := by
  by_cases he : z=e
  · subst z; simp [hit,na,nb]
  by_cases ha : z ∈ A
  · have hb := Finset.disjoint_left.mp disj ha
    simp [hit,he,ha,hb]
  · simp [hit,he,ha]

private def Good (a : ℕ) (E : Finset (Sym2 V)) :=
  a ≤ E.card ∧ E.card ≤ 2*a-1 ∧ ∃ r, Rooted r E

private structure Partial (r : V) (a : ℕ) (E : Finset (Sym2 V)) where
  rest : Finset (Sym2 V)
  pieces : List (Finset (Sym2 V))
  small : rest.card < a
  rooted : Rooted r rest
  good : ∀ T ∈ pieces, Good a T
  counts : ∀ z, hit z rest + mult z pieces = hit z E
  anchor : pieces ≠ [] → ∃ T ∈ pieces, Rooted r (rest ∪ T)

private theorem rest_subset {r : V} {a : ℕ} {E : Finset (Sym2 V)} (p : Partial r a E) :
    p.rest ⊆ E := by
  intro z hz
  by_contra hn
  have h := p.counts z
  simp [hit,hz,hn] at h

private theorem combine {r v : V} {a : ℕ} {A B : Finset (Sym2 V)}
    (ne : r ≠ v) (disj : Disjoint A B) (na : s(r,v) ∉ A) (nb : s(r,v) ∉ B)
    (p : Partial r a A) (q : Partial v a B) :
    Nonempty (Partial r a (insert s(r,v) (A ∪ B))) := by
  let e := s(r,v)
  let C := insert e (p.rest ∪ q.rest)
  let ps := p.pieces ++ q.pieces
  have da : e ∉ p.rest := fun h => na (rest_subset p h)
  have db : e ∉ q.rest := fun h => nb (rest_subset q h)
  have dj : Disjoint p.rest q.rest := disj.mono (rest_subset p) (rest_subset q)
  have rC : Rooted r C := join_rooted ne p.rooted q.rooted
  have cap : C.card ≤ 2*a-1 := by
    have card : C.card = p.rest.card+q.rest.card+1 := by
      rw [show C = insert e (p.rest ∪ q.rest) by rfl,card_insert_of_notMem (by simp [da,db]),
        card_union_of_disjoint dj]
    have := p.small
    have := q.small
    omega
  have good : ∀ T ∈ ps, Good a T := by
    intro T ht
    exact (List.mem_append.mp ht).elim (p.good T) (q.good T)
  have counts (z : Sym2 V) : hit z C + mult z ps = hit z (insert e (A ∪ B)) := by
    have h := p.counts z
    have h' := q.counts z
    have hC : hit z C = hit z {e} + hit z p.rest + hit z q.rest := hit_join dj da db z
    rw [hit_join disj na nb, hC]
    simp only [e,ps,mult,List.map_append,List.sum_append] at *
    omega
  by_cases large : a ≤ C.card
  · refine ⟨⟨∅,C::ps,?_,?_,?_,?_,?_⟩⟩
    · have := p.small
      simp; omega
    · intro x y he; simp at he
    · intro T ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact ⟨large,cap,r,rC⟩
      · exact good T ht
    · intro z
      simpa [hit,mult] using counts z
    · intro _
      exact ⟨C,List.mem_cons_self,by simpa using rC⟩
  · refine ⟨⟨C,ps,by omega,rC,good,counts,?_⟩⟩
    intro hasPiece
    by_cases left : p.pieces = []
    · have right : q.pieces ≠ [] := by simpa [ps,left] using hasPiece
      obtain ⟨T,hT,joined⟩ := q.anchor right
      refine ⟨T,List.mem_append_right _ hT,?_⟩
      have eqn : C ∪ T = insert e (p.rest ∪ (q.rest ∪ T)) := by ext; simp [C]
      rw [eqn]
      exact join_rooted ne p.rooted joined
    · obtain ⟨T,hT,joined⟩ := p.anchor left
      refine ⟨T,List.mem_append_left _ hT,?_⟩
      have eqn : C ∪ T = insert e ((p.rest ∪ T) ∪ q.rest) := by
        ext; simp [C,or_assoc,or_left_comm,or_comm]
      rw [eqn]
      exact join_rooted ne joined q.rooted

private theorem make_partial [Finite V] {G : SimpleGraph V} (tree : G.IsTree)
    (a : ℕ) (ha : 0 < a) (r : V) (E : Finset (Sym2 V)) (sub : (E : Set (Sym2 V)) ⊆ G.edgeSet)
    (rooted : Rooted r E) : Nonempty (Partial r a E) := by
  induction hn : E.card using Nat.strong_induction_on generalizing r E with
  | h n ih =>
    by_cases em : E = ∅
    · subst E
      refine ⟨⟨∅,[],by simpa using ha,rooted,by simp,?_,by simp⟩⟩
      intro z; simp [mult]
    · obtain ⟨v,A,B,he,ne,parts,disj,na,nb,rA,rB⟩ := split_root_edge tree sub rooted
        (nonempty_iff_ne_empty.mpr em)
      have order : A.card+B.card+1=n := by
        rw [parts,card_insert_of_notMem (by simp [na,nb]),card_union_of_disjoint disj] at hn
        exact hn
      have subA : (A : Set (Sym2 V)) ⊆ G.edgeSet :=
        fun z hz => sub (parts ▸ mem_insert_of_mem (mem_union_left _ hz))
      have subB : (B : Set (Sym2 V)) ⊆ G.edgeSet :=
        fun z hz => sub (parts ▸ mem_insert_of_mem (mem_union_right _ hz))
      obtain ⟨p⟩ := ih A.card (by omega) r A subA rA rfl
      obtain ⟨q⟩ := ih B.card (by omega) v B subB rB rfl
      rw [parts]
      exact combine ne disj na nb p q

private theorem mult_pos {z : Sym2 V} {ps : List (Finset (Sym2 V))} :
    0 < mult z ps ↔ ∃ T ∈ ps, z ∈ T := by
  induction ps with
  | nil => simp [mult]
  | cons T ts ih =>
    change 0 < hit z T + mult z ts ↔ _
    by_cases h : z ∈ T <;> simp [ih,hit,h,List.mem_cons,or_and_right,exists_or]

private theorem erase_counts {T : Finset (Sym2 V)} {ps : List (Finset (Sym2 V))}
    (h : T ∈ ps) (z : Sym2 V) : hit z T + mult z (ps.erase T) = mult z ps := by
  simpa [mult] using ((List.perm_cons_erase h).map (hit z)).sum_eq.symm

private theorem finish_partial {r : V} {a : ℕ} {E : Finset (Sym2 V)}
    (p : Partial r a E) (large : a ≤ E.card) :
    ∃ ps : List (Finset (Sym2 V)), (∀ z, mult z ps = hit z E) ∧
      ∀ T ∈ ps, a ≤ T.card ∧ T.card ≤ 3*a-2 ∧ ∃ u, Rooted u T := by
  have nonempty : p.pieces ≠ [] := by
    intro emp
    have eqn : p.rest = E := by
      ext z
      have h := p.counts z
      by_cases hr : z ∈ p.rest <;> by_cases he : z ∈ E <;> simp_all [mult,hit]
    exact (Nat.not_lt_of_ge large) (eqn ▸ p.small)
  obtain ⟨T,hT,joined⟩ := p.anchor nonempty
  refine ⟨(p.rest ∪ T)::p.pieces.erase T,?_,?_⟩
  · intro z
    change hit z (p.rest ∪ T) + mult z (p.pieces.erase T) = hit z E
    have eqn := p.counts z
    have et := erase_counts hT z
    by_cases hr : z ∈ p.rest <;> by_cases ht : z ∈ T <;> by_cases he : z ∈ E <;>
      simp only [hit,mem_union,hr,ht,he,or_self,if_true,if_false,or_false,or_true] at eqn et ⊢ <;> omega
  · intro U hU
    rcases List.mem_cons.mp hU with rfl | hU
    · have good := p.good T hT
      have ha := p.small
      exact ⟨good.1.trans (card_le_card Finset.subset_union_right),by
        have h := card_union_le p.rest T
        have := good.2.1
        omega,r,joined⟩
    · obtain ⟨lo,hi,r',rooted⟩ := p.good U (List.mem_of_mem_erase hU)
      exact ⟨lo,by have := p.small; omega,r',rooted⟩

/-- The vertices incident with a selected edge set. -/
def endpoints (E : Finset (Sym2 V)) : Set V := {x | ∃ e ∈ E, x ∈ e}

private theorem reach_endpoint {E : Finset (Sym2 V)} {r x : V} (rooted : Rooted r E)
    (hx : x ∈ endpoints E) : (edgeGraph E).Reachable r x := by
  obtain ⟨e,he,hx⟩ := hx
  obtain ⟨y,rfl⟩ := Sym2.mem_iff_exists.mp hx
  exact rooted he

private theorem walk_endpoints {E : Finset (Sym2 V)} {x y : V} (p : (edgeGraph E).Walk x y)
    (last : y ∈ endpoints E) : ∀ z ∈ p.support, z ∈ endpoints E := by
  induction p with
  | nil => simpa using last
  | @cons u v w edge q ih =>
    rintro z hz
    rcases List.mem_cons.mp hz with rfl | ht
    · exact ⟨s(z,v),((fromEdgeSet_adj _).mp edge).1, Sym2.mem_mk_left _ _⟩
    · exact ih last _ ht

/-- Restricting a nonempty rooted edge set to its incident vertices gives a connected graph. -/
theorem connected_endpoints {E : Finset (Sym2 V)} {r : V} (rooted : Rooted r E)
    (nonempty : E.Nonempty) : ((edgeGraph E).induce (endpoints E)).Connected := by
  obtain ⟨e,he⟩ := nonempty
  induction e using Sym2.inductionOn with
  | hf x y =>
    let z : endpoints E := ⟨x,⟨s(x,y),he,Sym2.mem_mk_left _ _⟩⟩
    apply (connected_iff_exists_forall_reachable _).mpr
    refine ⟨z,?_⟩
    intro w
    obtain ⟨p⟩ := (reach_endpoint rooted z.property).symm.trans (reach_endpoint rooted w.property)
    exact ⟨p.induce _ (walk_endpoints p w.property)⟩

/-- Restriction to the incident vertices preserves precisely the selected original edges. -/
theorem endpoint_edge_count {G : SimpleGraph V} (E : Finset (Sym2 V))
    (sub : (E : Set (Sym2 V)) ⊆ G.edgeSet) :
    Nat.card (((edgeGraph E).induce (endpoints E)).edgeSet) = E.card := by
  let H := (edgeGraph E).induce (endpoints E)
  let f : H →g edgeGraph E := { toFun := Subtype.val, map_rel' := fun h => h }
  let project (e : H.edgeSet) : E :=
    ⟨Sym2.map f e.val, by
      obtain ⟨z,hz⟩ := e
      induction z using Sym2.inductionOn with
      | hf x y =>
        exact ((fromEdgeSet_adj _).mp (H.mem_edgeSet.mp hz)).1⟩
  have inj : Function.Injective project := by
    intro e d eqn
    have raw := congrArg Subtype.val eqn
    exact Subtype.ext (Sym2.map.injective (f := (f : _ → _)) Subtype.val_injective raw)
  have onto : Function.Surjective project := by
    rintro ⟨z,hz⟩
    induction z using Sym2.inductionOn with
    | hf x y =>
      let X : endpoints E := ⟨x,⟨s(x,y),hz,Sym2.mem_mk_left _ _⟩⟩
      let Y : endpoints E := ⟨y,⟨s(x,y),hz,Sym2.mem_mk_right _ _⟩⟩
      have xy : H.Adj X Y := (fromEdgeSet_adj _).mpr ⟨hz,(G.mem_edgeSet.mp (sub hz)).ne⟩
      exact ⟨⟨s(X,Y),H.mem_edgeSet.mpr xy⟩,rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective project ⟨inj,onto⟩)).trans (by simp)

/-- A finite tree with at least a edges admits an edge partition into subtrees with between
a and 3a-2 edges. The subtrees may meet at vertices. -/
theorem partition_tree_edges [Finite V] {G : SimpleGraph V} [Fintype G.edgeSet]
    (tree : G.IsTree) (a : ℕ) (ha : 0 < a) (enough : a ≤ G.edgeFinset.card) :
    ∃ pieces : Finset (Finset (Sym2 V)), pieces.biUnion id = G.edgeFinset ∧
      (pieces : Set (Finset (Sym2 V))).PairwiseDisjoint id ∧
      ∀ T ∈ pieces, a ≤ T.card ∧ T.card ≤ 3*a-2 ∧
        ((edgeGraph T).induce (endpoints T)).IsTree := by
  classical
  let r : V := Classical.choice tree.connected.nonempty
  have graphEq : edgeGraph G.edgeFinset = G := by
    rw [edgeGraph,SimpleGraph.coe_edgeFinset,fromEdgeSet_edgeSet]
  have root : Rooted r G.edgeFinset := by
    intro x y _
    rw [graphEq]
    exact tree.connected r x
  obtain ⟨p⟩ := make_partial tree a ha r G.edgeFinset (by simp) root
  obtain ⟨ps,counts,good⟩ := finish_partial p enough
  refine ⟨ps.toFinset,?_,?_,?_⟩
  · ext z
    simp only [mem_biUnion,List.mem_toFinset,id_eq]
    rw [← mult_pos,counts]
    by_cases h : z ∈ G.edgeFinset <;> simp [hit,h]
  · intro S hS T hT ne
    apply Finset.disjoint_left.mpr
    intro z hs ht
    change z ∈ S at hs
    change z ∈ T at ht
    have hs' := List.mem_toFinset.mp hS
    have ht' : T ∈ ps.erase S := (List.mem_erase_of_ne ne.symm).mpr (List.mem_toFinset.mp hT)
    have other : 0 < mult z (ps.erase S) := mult_pos.mpr ⟨T,ht',ht⟩
    have h := erase_counts hs' z
    rw [counts] at h
    by_cases hz : z ∈ G.edgeFinset <;> simp [hit,hs,hz] at h
    omega
  · intro T hT
    obtain ⟨lo,hi,r',rooted⟩ := good T (List.mem_toFinset.mp hT)
    have sub : edgeGraph T ≤ G := by
      intro x y xy
      have hitT := ((fromEdgeSet_adj _).mp xy).1
      have pos : 0 < mult s(x,y) ps := mult_pos.mpr ⟨T,List.mem_toFinset.mp hT,hitT⟩
      rw [counts] at pos
      apply G.mem_edgeSet.mp
      by_contra no
      have absent : s(x,y) ∉ G.edgeFinset := fun h => no (G.mem_edgeFinset.mp h)
      simp [hit,absent] at pos
    exact ⟨lo,hi,connected_endpoints rooted (card_pos.mp (ha.trans_le lo)),
      (IsAcyclic.anti sub tree.isAcyclic).induce _⟩

end GraphBurningProbe.TreePieces
