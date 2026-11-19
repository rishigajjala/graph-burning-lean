import BurningChainShortening

namespace GraphBurningProbe
open SimpleGraph Finset
open scoped BigOperators

variable {V : Type*} {G : SimpleGraph V}

/-- Leaves and vertices of degree at least three together account for at
most twice the number of leaves minus two in a nontrivial tree. -/
theorem chain_terminal_count [Fintype V] [Nontrivial V] (ht : G.IsTree) :
    Nat.card {v : V // (G.neighborSet v).ncard ≠ 2} + 2 ≤ 2 * leafCount G := by
  classical
  have hd (v : V) : (G.neighborSet v).ncard = G.degree v := by
    change Nat.card (G.neighborSet v) = _
    rw [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree]
  have localBound (v : V) :
      2 + (if G.degree v ≠ 2 then 1 else 0) ≤ G.degree v + (if G.degree v = 1 then 2 else 0) := by
    have := ht.preconnected.degree_pos_of_nontrivial v
    split <;> split <;> omega
  have hsum := sum_le_sum (s := (univ : Finset V)) (fun v _ => localBound v)
  rw [sum_add_distrib, sum_add_distrib, G.sum_degrees_eq_twice_card_edges] at hsum
  have hterm : (∑ v : V, if G.degree v ≠ 2 then 1 else 0) =
      Nat.card {v : V // (G.neighborSet v).ncard ≠ 2} := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, hd]
    rw [← sum_filter]
    simp
  have hleaf : (∑ v : V, if G.degree v = 1 then 2 else 0) = 2 * leafCount G := by
    rw [← sum_filter]
    simp [leafCount, Nat.mul_comm]
  rw [hterm, hleaf, sum_const, card_univ, smul_eq_mul] at hsum
  have he := ht.card_edgeFinset
  omega

/-- A neighbor of the last vertex already on a simple path in a tree is its predecessor. -/
theorem supported_endpoint_neighbor {r x y : V} (ht : G.IsTree) (P : G.Walk r x)
    (hP : P.IsPath) (hxy : G.Adj x y) (hy : y ∈ P.support) : y = P.penultimate := by
  classical
  have hout := SimpleGraph.Walk.endpoint_notMem_support_takeUntil hP hy hxy.ne
  have hs := (hP.takeUntil hy).concat hout hxy.symm
  have eqn := (ht.existsUnique_path r x).unique hs hP
  rw [← eqn, SimpleGraph.Walk.penultimate_concat]

theorem exists_forward_neighbor [Finite V] {r x : V} (ht : G.IsTree) (P : G.Walk r x)
    (hP : P.IsPath) (hdeg : (G.neighborSet x).ncard = 2) :
    ∃ y, G.Adj x y ∧ y ∉ P.support := by
  classical
  by_contra! hn
  have hs : G.neighborSet x ⊆ {P.penultimate} := fun y hy =>
    supported_endpoint_neighbor ht P hP hy (hn y hy)
  have hc := Set.ncard_le_ncard hs
  simp only [Set.ncard_singleton] at hc
  omega

/-- Extending a rooted path forward through degree-two vertices always
ends at a leaf or a branch vertex. -/
theorem exists_terminal_extension [Fintype V] {r x : V} (ht : G.IsTree)
    (P : G.Walk r x) (hP : P.IsPath) :
    ∃ t, (G.neighborSet t).ncard ≠ 2 ∧ ∃ R : G.Walk x t, (P.append R).IsPath ∧
      ∀ w ∈ R.support, w ≠ t → (G.neighborSet w).ncard = 2 := by
  classical
  by_cases hdeg : (G.neighborSet x).ncard = 2
  · obtain ⟨y, hxy, hy⟩ := exists_forward_neighbor ht P hP hdeg
    have hext := hP.concat hy hxy
    obtain ⟨t, ht', R, hR, hbare⟩ := exists_terminal_extension ht (P.concat hxy) hext
    refine ⟨t, ht', .cons hxy R, ?_, ?_⟩
    · simpa only [SimpleGraph.Walk.concat_append] using hR
    · intro w hw hwt
      rcases List.mem_cons.mp hw with rfl | hw
      · exact hdeg
      · exact hbare w hw hwt
  · exact ⟨x, hdeg, .nil, by simpa using hP, by simp⟩
termination_by Fintype.card V - P.length
decreasing_by
  have hsize := hext.support_nodup.length_le_card
  rw [SimpleGraph.Walk.length_support, SimpleGraph.Walk.length_concat] at hsize
  rw [SimpleGraph.Walk.length_concat]
  omega

/-- A simple path all of whose internal vertices have degree two. -/
def HasBarePath (G : SimpleGraph V) (L : ℕ) : Prop :=
  ∃ (u v : V) (P : G.Walk u v), P.IsPath ∧ u ≠ v ∧ P.length = L ∧
    ∀ x ∈ chainInterior P, (G.neighborSet x).ncard = 2

theorem bare_path_of_long_extension {u t : V} {L : ℕ} (hL : 0 < L)
    (R : G.Walk u t) (hR : R.IsPath) (hle : L ≤ R.length)
    (bare : ∀ w ∈ R.support, w ≠ t → (G.neighborSet w).ncard = 2) : HasBarePath G L := by
  refine ⟨u, R.getVert L, R.take L, hR.take L, ?_, ?_, ?_⟩
  · intro heq
    have := (hR.getVert_eq_start_iff hle).mp heq.symm
    omega
  · rw [SimpleGraph.Walk.take_length, inf_eq_left.mpr hle]
  · intro w hw
    have hmem := hw.1
    rw [SimpleGraph.Walk.support_take] at hmem
    refine bare w (List.mem_of_mem_take hmem) ?_
    intro heq
    obtain ⟨i, hi, hiL⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hw.1
    rw [SimpleGraph.Walk.take_getVert] at hi
    have hj : L ⊓ i ≤ R.length := (inf_le_left : L ⊓ i ≤ L).trans hle
    have hi' := (hR.getVert_eq_end_iff hj).mp (hi.trans heq)
    have hLt : L = R.length := le_antisymm hle (hi' ▸ (inf_le_left : L ⊓ i ≤ L))
    exact hw.2.2 (heq.trans (hLt ▸ R.getVert_length.symm))

/-- In the absence of a bare path of length L, assign each vertex the
next leaf or branch vertex below it, and its distance up from that
terminal along the unique rooted path. These two data determine the vertex. -/
theorem card_le_terminals_mul_of_no_bare_path [Fintype V] {L : ℕ} (hL : 0 < L)
    (ht : G.IsTree) (hno : ¬ HasBarePath G L) :
    Nat.card V ≤ Nat.card {t : V // (G.neighborSet t).ncard ≠ 2} * L := by
  classical
  obtain ⟨r⟩ := ht.connected.nonempty
  choose Q hQ using ht.connected.exists_isPath r
  have hex (x : V) : ∃ t, (G.neighborSet t).ncard ≠ 2 ∧ ∃ R : G.Walk x t,
      ((Q x).append R).IsPath ∧ R.length < L := by
    obtain ⟨t, hterm, R, hR, hbare⟩ := exists_terminal_extension ht (Q x) (hQ x)
    refine ⟨t, hterm, R, hR, ?_⟩
    exact lt_of_not_ge fun hl => hno (bare_path_of_long_extension hL R hR.of_append_right hl hbare)
  choose t hterm R hgood hlen using hex
  let f (x : V) : {w : V // (G.neighborSet w).ncard ≠ 2} × Fin L :=
    (⟨t x, hterm x⟩, ⟨(R x).length, hlen x⟩)
  let recover (p : {w : V // (G.neighborSet w).ncard ≠ 2} × Fin L) :=
    (Q p.1.val).getVert ((Q p.1.val).length - p.2.val)
  have inv : Function.LeftInverse recover f := by
    intro x
    change (Q (t x)).getVert ((Q (t x)).length - (R x).length) = x
    have eqn := (ht.existsUnique_path r (t x)).unique (hQ (t x)) (hgood x)
    rw [eqn]
    simp [SimpleGraph.Walk.getVert_append]
  have hc := Nat.card_le_card_of_injective f inv.injective
  simpa only [Nat.card_prod, Nat.card_fin] using hc

/-- A square-order tree with at most one fourth as many leaves as the
burning parameter contains a bare path of twice that parameter. -/
theorem exists_bare_path_of_few_leaves [Fintype V] [Nontrivial V] {M : ℕ}
    (hM : 2 ≤ M) (ht : G.IsTree) (hord : Nat.card V = M*M)
    (hfew : 4 * leafCount G ≤ M) : HasBarePath G (2*M) := by
  by_contra hn
  have hc := card_le_terminals_mul_of_no_bare_path (by omega : 0 < 2*M) ht hn
  have hterm := chain_terminal_count ht
  have hgap : 2 * Nat.card {t : V // (G.neighborSet t).ncard ≠ 2} < M := by omega
  have hmul := Nat.mul_lt_mul_of_pos_right hgap (by omega : 0 < M)
  rw [hord] at hc
  exact hmul.not_ge (by simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hc)

/-- The leaf-preserving descent premise in the minimum-counterexample
argument, with no supplied path, decomposition, or lower bound on M. -/
theorem square_counterexample_shortens (M ℓ : ℕ) (hbad : SquareTreeCounterexample M ℓ)
    (hle : 4 * ℓ ≤ M) : ∃ m < M, SquareTreeCounterexample m ℓ := by
  obtain ⟨G, ht, hleaf, hfail⟩ := hbad
  have hM : 2 ≤ M := by
    by_contra! hs
    have hm : M = 0 ∨ M = 1 := by omega
    rcases hm with rfl | rfl
    · obtain ⟨v⟩ := ht.connected.nonempty
      exact Fin.elim0 v
    · apply hfail
      refine ⟨fun _ => 0, fun v => ⟨0, ?_⟩⟩
      have eqn : (0 : Fin (1*1)) = v := by apply Fin.ext; omega
      simp [eqn]
  letI : Nontrivial (Fin (M*M)) := Fin.nontrivial_iff_two_le.mpr
    ((by omega : 2 ≤ 2*2).trans (Nat.mul_le_mul hM hM))
  have hsize : Nat.card (Fin (M*M)) = M*M := Nat.card_fin _
  obtain ⟨u, v, P, hP, hne, hlen, hbare⟩ :=
    exists_bare_path_of_few_leaves hM ht hsize (by simpa only [hleaf] using hle)
  refine ⟨M-1, by omega, ?_⟩
  rw [← hleaf]
  exact square_counterexample_of_bare_path hM ht hsize P hP hne hlen hbare hfail

end GraphBurningProbe
