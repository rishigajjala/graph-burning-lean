import BurningSparseTargets
import BurningSparseRowCover
import BurningSparseRemainderBridge
import BurningAttachmentAccounting

namespace GraphBurningProbe.SparseSpineLayout

open SimpleGraph Finset
open AssignedRows InitialBlocks
open scoped BigOperators

variable {V : Type*} {G : SimpleGraph V} {cut : Finset (Sym2 V)} {M h : ℕ}

theorem sum_spine_orders [Finite V] (L : SparseSpineLayout G cut M h) :
    (∑ s : L.SpineIndex, (L.right s.1 s.2-L.left s.1 s.2+1)) = L.totalLength+L.count := by
  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, card_univ, L.spineIndex_card]
  congr 1
  letI : Fintype (CutComponent G cut) := Fintype.ofFinite _
  change (∑ s : Σ C : CutComponent G cut, ↥(L.kept C), (L.right s.1 s.2-L.left s.1 s.2)) =
    L.totalLength
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro C _
  rw [Finset.univ_eq_attach]
  exact sum_attach (L.kept C) (fun i => L.right C i-L.left C i)

/-- If the total attached edge length pays for the uniform radius
    reduction, the actual sparse decomposition has an M-round cover. -/
theorem burnsWithin_of_large_attachments [Fintype V] (L : SparseSpineLayout G cut M h)
    (tree : G.IsTree) (large : 2000000 ≤ M) (order : Fintype.card V = M*M)
    (qpos : 0 < L.count) (few : 100000000*L.count ≤ M)
    (long : 999998*(M*M) < 1000000*L.totalLength)
    (height : 1000000000*h ≤ M) (leaves : M < 4*leafCount G)
    (big : 3*(h*M) ≤ L.attachedEdges.ncard) : BurnsWithin G M := by
  classical
  letI : Fintype L.remainderVertices := Fintype.ofFinite _
  obtain ⟨R,remCenter,remValid,remCovers,surplus⟩ :=
    L.remainder_cover_and_surplus tree (by omega) order qpos long
  let A := (range M \ R).filter fun r => h ≤ r
  have usable (r : ℕ) (hr : r ∈ A) : h ≤ r ∧ r < M :=
    ⟨(mem_filter.mp hr).2,mem_range.mp (mem_sdiff.mp (mem_filter.mp hr).1).1⟩
  have unused (r : ℕ) (hr : r ∈ A) : r ∉ R :=
    (mem_sdiff.mp (mem_filter.mp hr).1).2
  have eligible : pairLabels M ⊆ A := by
    intro r hr
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hr
    have b := SpinePairs.radius_bounds_and_capacity large height ha
    have le : h ≤ 8*a := by omega
    have no : 8*a ∉ R := fun hit => (remValid _ hit).2.2 (by omega)
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_range.mpr (by omega),no⟩,le⟩
  have loss : labelCapacity (range M \ R) ≤ (∑ r ∈ A, capacity h r) + 2*(h*M) :=
    uniform_reduction_capacity_loss M h sdiff_subset
  have leafBound : leafCount G ≤ L.attachedEdges.ncard + leafCount L.remainderGraph + 2*L.count := by
    have sameLeaf (i j : Fintype L.remainderVertices) :
        @leafCount _ i L.remainderGraph = @leafCount _ j L.remainderGraph := by
      rw [Subsingleton.elim i j]
    have h₁ : leafCount G ≤ leafCount L.remainderGraph +
        (∑ A : L.AttachmentIndex, L.attachmentLeaves tree A) + 2*L.count :=
      (L.leaf_count_le_remainder_attachments_endpoints tree).trans_eq
        (congrArg (fun x => x + (∑ A : L.AttachmentIndex, L.attachmentLeaves tree A) + 2*L.count)
          (sameLeaf _ _))
    have h₂ := L.sum_attachment_leaves_le tree
    omega
  have budget : L.totalLength+L.count+32*L.count ≤ ∑ r ∈ A, capacity h r :=
    large_attached_branch_surplus few leaves leafBound (le_refl _) surplus big loss
  let spines : Fin L.count ≃ L.SpineIndex := (Fintype.equivFinOfCardEq L.spineIndex_card).symm
  let need (i : Fin L.count) := L.right (spines i).1 (spines i).2 -
    L.left (spines i).1 (spines i).2+1
  have orderSum : (∑ i, need i) = L.totalLength+L.count :=
    (spines.sum_comp (fun t => L.right t.1 t.2-L.left t.1 t.2+1)).trans L.sum_spine_orders
  obtain ⟨target,P,ht⟩ := exists_spine_plan A need large height qpos (by omega) eligible usable
    (fun i => by
      have frame := L.within (spines i).1 (spines i).2 (spines i).2.property
      dsimp [need]
      omega)
    (by rw [orderSum]; exact budget)
  let rows := P.deterministicLabels
  obtain ⟨inj,assigned⟩ := row_labels_injective_of_accounted A rows P.deterministicLabels_accounted
  have membership (i : Fin L.count) (r : ℕ) (hr : r ∈ rows i) : r ∈ A := by
    obtain ⟨k,hk⟩ := List.mem_iff_get.mp hr
    have this := assigned ⟨i,k⟩
    simpa only [hk] using this
  have cap (i : Fin L.count) : need i ≤ pathCapacity ((rows i).map fun r => r-h) := by
    have b := P.deterministicLabels_capacity i
    change (target i.val : ℤ)-16 ≤ pathCapacity ((rows i).map fun r => r-h) at b
    have a := ht i
    omega
  have each (i : Fin L.count) :=
    L.cover_spine_with_reduced_row tree (spines i).1 (spines i).2 (spines i).2.property
      (rows i) (fun r hr => (usable r (membership i r hr)).1) (cap i)
  choose centers covers using each

  let I := Σ i : Fin L.count, Fin (rows i).length
  let label : R ⊕ I → ℕ
    | .inl r => r.val
    | .inr t => (rows t.1).get t.2
  let center : R ⊕ I → V
    | .inl r => remCenter r
    | .inr t => centers t.1 t.2
  have label_injective : Function.Injective label := by
    intro x y eq
    rcases x with r | t <;> rcases y with s | u
    · exact congrArg Sum.inl (Subtype.ext eq)
    · change r.val = (rows u.1).get u.2 at eq
      have h : (rows u.1).get u.2 ∈ R := by rw [← eq]; exact r.property
      exact ((unused _ (assigned u)) h).elim
    · change (rows t.1).get t.2 = s.val at eq
      have h : (rows t.1).get t.2 ∈ R := by rw [eq]; exact s.property
      exact ((unused _ (assigned t)) h).elim
    · exact congrArg Sum.inr (inj eq)
  have label_bound (x : R ⊕ I) : label x < M := by
    rcases x with r | t
    · have b := (remValid r.val r.property).2.1
      change r.val < M
      omega
    · exact (usable _ (assigned t)).2
  apply burnsWithin_of_injective_ball_cover tree.connected M label center label_injective label_bound
  intro x
  by_cases kept : x ∈ L.remainderVertices
  · obtain ⟨r,hr⟩ := remCovers x kept
    exact ⟨Sum.inl r,hr⟩
  · obtain ⟨B,⟨v,eq⟩,_⟩ := L.unique_attachment_of_not_remainder kept
    let i := spines.symm B.1
    have isSpine : spines i = B.1 := spines.apply_symm_apply B.1
    have cover := covers i
    rw [isSpine] at cover
    have dist := mem_Ioo.mp B.2.property
    obtain ⟨j,hj⟩ := cover v.val (by rw [v.property]; exact dist.1.le)
      (by rw [v.property]; exact dist.2.le)
    exact ⟨Sum.inr ⟨i,j⟩,eq ▸ hj⟩

#print axioms sum_spine_orders
#print axioms burnsWithin_of_large_attachments

end GraphBurningProbe.SparseSpineLayout
