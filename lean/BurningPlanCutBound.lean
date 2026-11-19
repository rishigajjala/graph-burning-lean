import BurningRealizedBlocks

namespace GraphBurningProbe.AssignedRows.Plan
open Finset SpinePairs InitialBlocks SpineCuts

variable {A : Finset ℕ} {M z q : ℕ} {target : ℕ → ℕ}

noncomputable def positions (H : Plan A M z q target) (large : 2000000 ≤ M) (shift : 1000000000*z ≤ M)
    (bound : ∀ r ∈ A, r < M) (i : Fin q) : List (Positioned H i) :=
  ((slice H.ordinaryList H.cut i.val).attach.map (fun b =>
    H.ordinaryPosition large shift bound i b.val (List.mem_of_mem_take (List.mem_of_mem_drop b.prop)))) ++
    [H.lowerPosition large shift i,H.upperPosition large shift i]

noncomputable def arrangement (H : Plan A M z q target) (large : 2000000 ≤ M) (shift : 1000000000*z ≤ M)
    (bound : ∀ r ∈ A, r < M) (i : Fin q) (o : ↥H.pool → Bool) : Arrangement ↥H.pool M := by
  let ps := H.positions large shift bound i
  let get (k : ℕ) := if h : k < ps.length then ps[k].pattern else .fixed []
  let first : ↥H.pool := ⟨repOf M (H.member i.val 0),H.slot_free i 0 (Or.inl rfl)⟩
  apply Arrangement.ofEligible large shift H.pool H.pool_subset first ps.length get (H.adjusted i o)
  · intro k hk
    simpa only [get,dif_pos hk] using ps[k].spacing
  · intro k hk j hj hj'
    simp only [get,dif_pos hk] at hj
    exact ps[k].other j hj (congrArg Subtype.val hj')
  · intro k hk
    simp only [get,dif_pos hk]
    generalize ps[k] = C
    obtain ⟨b,l,hw,sp,hs,ho⟩ := C
    cases b <;> exact hs

private theorem run_fold {α : Type*} (a : Arrangement α M) (π : Equiv.Perm α) {β : Type*}
    (xs : List β) (f : β → CutBlock α) (blocks : ∀ k (hk : k<xs.length), a.block k = f xs[k])
    (k : ℕ) (hk : k≤xs.length) :
    a.run π k = (xs.take k).flatMap (fun b => (f b).pieces (fun j => a.len j (π j))) := by
  induction k with
  | zero => simp [Arrangement.run]
  | succ k ih =>
    have h : k < xs.length := by omega
    rw [Arrangement.run,ih (by omega),List.take_succ_eq_append_getElem h,blocks k h]
    simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]

noncomputable def interiorLabels (H : Plan A M z q target) (i : Fin q) :=
  ordinaryEntries M H.reassign (slice H.ordinaryList H.cut i.val) ++
    [8*incoming H.active H.member i.val,8*partner M (H.member i.val 1),
     8*outgoing H.active H.member i.val,8*partner M (H.member i.val 2)]

theorem positions_realize (H : Plan A M z q target) (large : 2000000 ≤ M) (shift : 1000000000*z ≤ M)
    (bound : ∀ r ∈ A, r < M) (i : Fin q) (p : H.Outcome) :
    (H.positions large shift bound i).flatMap (fun b => b.pattern.pieces (H.small i p)) =
      H.physical p (H.interiorLabels i) := by
  let row := slice H.ordinaryList H.cut i.val
  let f (b : {b // b ∈ row}) := H.ordinaryPosition large shift bound i b.val
    (List.mem_of_mem_take (List.mem_of_mem_drop b.prop))
  let g (b : Block) := H.physical p ((b.reassign H.reassign).entries M)
  have he : (fun b : {b // b ∈ row} => (f b).pattern.pieces (H.small i p)) = g ∘ Subtype.val := by
    funext b
    exact H.ordinary_realizes large shift bound i p b.val _
  have ord : (row.attach.map f).flatMap (fun b => b.pattern.pieces (H.small i p)) =
      H.physical p (ordinaryEntries M H.reassign row) := by
    rw [List.flatMap_map]
    change row.attach.flatMap (fun b => (f b).pattern.pieces (H.small i p)) = _
    rw [he]
    simp only [Function.comp_def]
    rw [← List.flatMap_map Subtype.val g row.attach, List.attach_map_subtype_val]
    simp only [g,physical,ordinaryEntries,List.map_flatMap]
  change ((row.attach.map f) ++ [_,_]).flatMap _ = _
  rw [List.flatMap_append,ord]
  simp [H.lower_realizes large shift i p,H.upper_realizes large shift i p,interiorLabels,physical,row]

theorem intervals_realize (H : Plan A M z q target) (large : 2000000 ≤ M) (shift : 1000000000*z ≤ M)
    (bound : ∀ r ∈ A, r < M) (i : Fin q) (p : H.Outcome) :
    (H.arrangement large shift bound i p.1).intervals p.2 = (H.randomRow p i.val).map (capacity z) := by
  let a := H.arrangement large shift bound i p.1
  let ps := H.positions large shift bound i
  have he (k : ℕ) (hk : k < ps.length) : a.block k = ps[k].pattern := by
    change (if h : k < ps.length then ps[k].pattern else .fixed []) = _
    simp [hk]
  have run := run_fold a p.2 ps (fun b => b.pattern) he ps.length (le_refl _)
  rw [List.take_length] at run
  change a.run p.2 a.n = ps.flatMap (fun b => b.pattern.pieces (H.small i p)) at run
  rw [H.positions_realize large shift bound i p] at run
  let j : ↥H.pool := ⟨repOf M (H.member i.val 0),H.slot_free i 0 (Or.inl rfl)⟩
  have hp := H.physical_pair large shift i p (H.placed i 0).1 (j := j) rfl
    (H.adjusted_reserved i 0 p.1 rfl)
  have sep : capacity z (H.relabel p (8*H.member i.val 0)) = H.small i p j ∧
      capacity z (H.relabel p (8*partner M (H.member i.val 0))) = pairCapacity M z - H.small i p j := by
    simpa [physical] using hp
  change (H.small i p j :: a.run p.2 a.n) ++ [pairCapacity M z-H.small i p j] = _
  rw [run,← sep.2,← sep.1]
  simp [randomRow,rowLabels,physical,interiorLabels,List.append_assoc]

def RowCut (z : ℕ) (row : List ℕ) (x : ℕ) : Prop :=
  0 < x ∧ x < (row.map (capacity z)).sum ∧ Arrangement.Boundary (row.map (capacity z)) x

theorem row_cut_bound (H : Plan A M z q target) (large : 2000000 ≤ M) (shift : 1000000000*z ≤ M)
    (bound : ∀ r ∈ A, r < M) (i : Fin q) (x : ℕ)
    [DecidablePred (fun p : H.Outcome => RowCut z (H.randomRow p i.val) x)] :
    M*(univ.filter (fun p : H.Outcome => RowCut z (H.randomRow p i.val) x)).card ≤
      100000*Fintype.card H.Outcome := by
  classical
  let a := H.arrangement large shift bound i
  have enough : M ≤ 24*(Fintype.card ↥H.pool-1) := by simpa using H.enough
  have he := Arrangement.actualCut_bound a x (by omega) enough
  have same (p : H.Outcome) : (a p.1).ActualCut p.2 x ↔ RowCut z (H.randomRow p i.val) x := by
    unfold Arrangement.ActualCut RowCut
    rw [H.intervals_realize large shift bound i p]
  have eqn : (univ.filter (fun p : H.Outcome => RowCut z (H.randomRow p i.val) x)) =
      (univ.filter (fun p : H.Outcome => (a p.1).ActualCut p.2 x)) := by
    ext p
    simp only [mem_filter,mem_univ,true_and]
    exact (same p).symm
  rw [eqn]
  exact he
  
end GraphBurningProbe.AssignedRows.Plan
