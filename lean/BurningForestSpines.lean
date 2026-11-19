import BurningMarkedSpines
import BurningShortDiameter

namespace GraphBurningProbe

open SimpleGraph Finset
open scoped BigOperators

/-- Subdivide and trim a family of marked paths, charging every mark and
    every input path at most once to the number of segments. -/
theorem trim_marked_path_family {I : Type*} [Fintype I] (M : ℕ) (Mpos : 0 < M)
    (length : I → ℕ) (marks : I → Finset ℕ)
    (within : ∀ i x, x ∈ marks i → x ≤ length i) :
    ∃ (n : I → ℕ) (keep : ∀ i, Finset (Fin (n i)))
        (left right : ∀ i, Fin (n i) → ℕ),
      (∀ i, n i ≤ (marks i).card+1) ∧
      (∀ i j, j ∈ keep i → 2*M ≤ left i j ∧ left i j+20*M ≤ right i j ∧
        right i j+2*M ≤ length i) ∧
      (∀ i j k, j ∈ keep i → k ∈ keep i → j < k → right i j+4*M ≤ left i k) ∧
      (∀ i j x, j ∈ keep i → x ∈ marks i → x ≤ left i j-2*M ∨ right i j+2*M ≤ x) ∧
      (∑ i, (keep i).card) ≤ (∑ i, (marks i).card) + Fintype.card I ∧
      (∑ i, length i) ≤ (∑ i, ∑ j ∈ keep i, (right i j-left i j)) +
        (24*M)*((∑ i, (marks i).card)+Fintype.card I) := by
  classical
  choose n nBound keep left right range separate avoids loss using
    fun i => trim_marked_path (length i) M Mpos (marks i) (within i)
  have all : (∑ i, n i) ≤ (∑ i, (marks i).card)+Fintype.card I := by
    simpa only [sum_add_distrib, sum_const, smul_eq_mul, mul_one, card_univ] using
      (sum_le_sum (fun i _ => nBound i) : (∑ i, n i) ≤ ∑ i, ((marks i).card+1))
  refine ⟨n, keep, left, right, nBound, ?_, ?_, ?_, ?_, ?_⟩
  · exact range
  · exact fun i j k hj hk h => separate i j hj k hk h
  · exact fun i j x hj hx => avoids i j hj x hx
  · have keepBound (i : I) : (keep i).card ≤ n i := by
      simpa only [Fintype.card_fin] using card_le_univ (keep i)
    exact (sum_le_sum (fun i _ => keepBound i)).trans all
  · calc
      _ ≤ ∑ i, ((∑ j ∈ keep i, (right i j-left i j)) + 24*M*n i) :=
        sum_le_sum (fun i _ => loss i)
      _ = (∑ i, ∑ j ∈ keep i, (right i j-left i j)) +(24*M)*(∑ i, n i) := by
        rw [sum_add_distrib, mul_sum]
      _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ all) _

/-- Project the endpoints of the removed edges onto the selected paths.
    A vertex contributes a mark to its own component only. -/
noncomputable def projectedCutMarks {V : Type*} (G : SimpleGraph V) (cut : Finset (Sym2 V))
    (pos : V → ℕ) (C : (G.deleteEdges (↑cut : Set (Sym2 V))).ConnectedComponent) : Finset ℕ := by
  classical
  exact ((cut.biUnion Sym2.toFinset).filter fun v => (G.deleteEdges ↑cut).connectedComponentMk v = C).image pos

theorem mem_projectedCutMarks {V : Type*} (G : SimpleGraph V) (cut : Finset (Sym2 V))
    (pos : V → ℕ) (C : (G.deleteEdges (↑cut : Set (Sym2 V))).ConnectedComponent) (x : ℕ) :
    x ∈ projectedCutMarks G cut pos C ↔
      ∃ v e, e ∈ cut ∧ v ∈ e ∧ (G.deleteEdges ↑cut).connectedComponentMk v = C ∧ pos v = x := by
  classical
  unfold projectedCutMarks
  simp only [mem_image, mem_filter, mem_biUnion, Sym2.mem_toFinset]
  aesop

theorem projectedCutMarks_sum_le {V : Type*} (G : SimpleGraph V) (cut : Finset (Sym2 V))
    (pos : V → ℕ) [Fintype (G.deleteEdges (↑cut : Set (Sym2 V))).ConnectedComponent] :
    (∑ C, (projectedCutMarks G cut pos C).card) ≤ 2*cut.card := by
  classical
  let ends := cut.biUnion Sym2.toFinset
  let component := (G.deleteEdges (↑cut : Set (Sym2 V))).connectedComponentMk
  calc
    _ ≤ ∑ C, (ends.filter fun v => component v = C).card :=
      sum_le_sum fun C _ => card_image_le
    _ = ends.card := by
      simpa using sum_card_fiberwise_eq_card_filter ends univ component
    _ ≤ ∑ e ∈ cut, e.toFinset.card := card_biUnion_le
    _ ≤ ∑ _ ∈ cut, 2 := sum_le_sum fun e _ => by
      rw [Sym2.card_toFinset]
      split <;> decide
    _ = _ := by simp [mul_comm]

#print axioms trim_marked_path_family
#print axioms projectedCutMarks_sum_le


abbrev CutComponent {V : Type*} (G : SimpleGraph V) (cut : Finset (Sym2 V)) :=
  (G.deleteEdges (↑cut : Set (Sym2 V))).ConnectedComponent

/-- Diameter paths, projection coordinates and the retained portions. -/
structure SparseSpineLayout {V : Type*} (G : SimpleGraph V) (cut : Finset (Sym2 V)) (M h : ℕ) where
  a : ∀ C : CutComponent G cut, C
  b : ∀ C : CutComponent G cut, C
  path : ∀ C : CutComponent G cut, C.toSimpleGraph.Walk (a C) (b C)
  isPath : ∀ C, (path C).IsPath
  length : ∀ C : CutComponent G cut, (path C).length = C.toSimpleGraph.diam
  projection : ∀ C : CutComponent G cut, C → ℕ
  projection_le : ∀ C x, projection C x ≤ (path C).length
  projection_dist : ∀ (C : CutComponent G cut) x, C.toSimpleGraph.dist x ((path C).getVert (projection C x)) ≤ h
  projection_gate : ∀ (C : CutComponent G cut) x, ∀ y ∈ (path C).support,
    C.toSimpleGraph.dist x y =
      C.toSimpleGraph.dist x ((path C).getVert (projection C x)) +
      C.toSimpleGraph.dist ((path C).getVert (projection C x)) y
  n : CutComponent G cut → ℕ
  kept : ∀ C, Finset (Fin (n C))
  left : ∀ C, Fin (n C) → ℕ
  right : ∀ C, Fin (n C) → ℕ
  within : ∀ C i, i ∈ kept C →
    2*M ≤ left C i ∧ left C i+20*M ≤ right C i ∧ right C i+2*M ≤ (path C).length
  disjoint : ∀ C i j, i ∈ kept C → j ∈ kept C → i < j → right C i+4*M ≤ left C j
  avoids : ∀ C i, i ∈ kept C → ∀ (e : Sym2 V), e ∈ cut → ∀ x : C, (x : V) ∈ e →
    projection C x ≤ left C i-2*M ∨ right C i+2*M ≤ projection C x

namespace SparseSpineLayout

variable {V : Type*} [Finite V] {G : SimpleGraph V} {cut : Finset (Sym2 V)} {M h : ℕ}

noncomputable def count (L : SparseSpineLayout G cut M h) : ℕ :=
  letI : Fintype (CutComponent G cut) := Fintype.ofFinite _
  ∑ C, (L.kept C).card

noncomputable def totalLength (L : SparseSpineLayout G cut M h) : ℕ :=
  letI : Fintype (CutComponent G cut) := Fintype.ofFinite _
  ∑ C, ∑ i ∈ L.kept C, (L.right C i-L.left C i)

end SparseSpineLayout

/-- A counterexample with a small packing of long tripods has a small
    collection of long spines carrying almost all the square-order edge
    budget. Each end has an unmarked segment of length 2M next to it. -/
theorem sparse_spine_layout_of_counterexample {V : Type*} [Finite V] {G : SimpleGraph V}
    (tree : G.IsTree) (M h ν : ℕ) (large : 1000000000 ≤ M)
    (smallHeight : 1000000000*h ≤ M) (smallPacking : 1000000000*ν ≤ M)
    (packing : ∀ k (T : Fin k → GraphBurning.Tripod G (h+1)),
      Pairwise (fun i j => Disjoint (T i).edgeSet (T j).edgeSet) → k ≤ ν)
    (bad : ¬ BurnsWithin G M) :
    ∃ cut : Finset (Sym2 V), (↑cut : Set (Sym2 V)) ⊆ G.edgeSet ∧ cut.card ≤ 3*ν ∧
      ∃ layout : SparseSpineLayout G cut M h,
        0 < layout.count ∧ layout.count ≤ 9*ν+1 ∧ 100000000*layout.count ≤ M ∧
        999998*(M*M) < 1000000*layout.totalLength := by
  classical
  obtain ⟨cut, sub, smallCut, longTotal, cover⟩ :=
    long_forest_diameters_of_counterexample tree M h ν (by omega) smallHeight smallPacking packing bad
  let H := G.deleteEdges (↑cut : Set (Sym2 V))
  let I := CutComponent G cut
  letI : Fintype I := Fintype.ofFinite I
  choose a b p hp len near using cover
  let ctree (C : I) : C.toSimpleGraph.IsTree :=
    (tree.isAcyclic.comap (Hom.ofLE (G.deleteEdges_le _)) Function.injective_id).isTree_connectedComponent C
  let project (C : I) (x : C) := GraphBurning.pathProjection (ctree C) (p C) x
  have coordExists (C : I) (x : C) :=
    Walk.mem_support_iff_exists_getVert.mp (project C x).onPath
  choose coord coordEq coordBound using coordExists
  have gate (C : I) (x : C) (y : C) (hy : y ∈ (p C).support) :
      C.toSimpleGraph.dist x y =
        C.toSimpleGraph.dist x ((p C).getVert (coord C x)) +
        C.toSimpleGraph.dist ((p C).getVert (coord C x)) y := by
    have f := (project C x).distance (ctree C) (hp C) hy
    have g := (project C x).distance (ctree C) (hp C) (project C x).onPath
    rw [C.toSimpleGraph.dist_self, Nat.add_zero] at g
    rw [coordEq, g]
    exact f
  have close (C : I) (x : C) :
      C.toSimpleGraph.dist x ((p C).getVert (coord C x)) ≤ h := by
    obtain ⟨y,hy,dist⟩ := near C x
    have gc := gate C x y hy
    omega
  let pos (v : V) := coord (H.connectedComponentMk v) ⟨v,ConnectedComponent.connectedComponentMk_mem⟩
  have pos_eq (C : I) (x : C) : pos (x : V) = coord C x := by
    obtain ⟨v,hv⟩ := x
    have he : H.connectedComponentMk v = C := hv
    cases he
    rfl
  let marks := projectedCutMarks G cut pos
  have within (C : I) (r : ℕ) (hr : r ∈ marks C) : r ≤ (p C).length := by
    obtain ⟨v, _, _, _, hC, hpos⟩ := (mem_projectedCutMarks G cut pos C r).mp hr
    change H.connectedComponentMk v = C at hC
    have projBound := coordBound (H.connectedComponentMk v) ⟨v,ConnectedComponent.connectedComponentMk_mem⟩
    rw [← hpos, ← hC]
    exact projBound

  obtain ⟨n, keep, left, right, _, pathRange, sep, avoid, num, loss⟩ :=
    trim_marked_path_family M (by omega) (fun C : I => (p C).length) marks within
  let layout : SparseSpineLayout G cut M h :=
    ⟨a,b,p,hp,len,coord,coordBound,close,gate,n,keep,left,right,pathRange,sep,
      fun C i hi e he x hx => by
        have hC : H.connectedComponentMk (x : V) = C := x.property
        have hm : coord C x ∈ marks C := (mem_projectedCutMarks G cut pos C _).mpr
          ⟨(x : V),e,he,hx,hC,pos_eq C x⟩
        exact avoid C i (coord C x) hi hm⟩
  have cBound : Fintype.card I ≤ cut.card+1 := by
    rw [← Nat.card_eq_fintype_card]
    exact card_components_deleteEdges_le tree.connected cut
  have mBound : (∑ C, (marks C).card) ≤ 2*cut.card := projectedCutMarks_sum_le G cut pos
  have both : (∑ C, (marks C).card)+Fintype.card I ≤ 9*ν+1 := by omega
  have few : layout.count ≤ 9*ν+1 := num.trans both
  have cost : 100000000*((∑ C, (marks C).card)+Fintype.card I) ≤ M := by omega
  have bound : forestDiameterSum G cut ≤ layout.totalLength+24*M*((∑ C, (marks C).card)+Fintype.card I) := by
    simpa only [forestDiameterSum, SparseSpineLayout.totalLength, layout, len] using loss
  have long : 999998*(M*M) < 1000000*layout.totalLength := by
    have scaled := Nat.mul_le_mul_left M cost
    nlinarith
  have countPos : 0 < layout.count := by
    by_contra! empty
    have each (C : I) : (keep C).card = 0 := by
      have := single_le_sum (f := fun C : I => (keep C).card) (fun _ _ => Nat.zero_le _) (mem_univ C)
      change (∑ C, (keep C).card) ≤ 0 at empty
      omega
    have none (C : I) : keep C = ∅ := card_eq_zero.mp (each C)
    have zero : layout.totalLength = 0 := by simp [SparseSpineLayout.totalLength,layout,none]
    omega
  exact ⟨cut, sub, smallCut, layout, countPos, few, by omega, long⟩

#print axioms sparse_spine_layout_of_counterexample

end GraphBurningProbe
