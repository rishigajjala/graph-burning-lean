import BurningCutRepair
import Mathlib.Logic.Equiv.Fintype

namespace GraphBurningProbe.AssignedRows
open Finset
open SpinePairs SpineAllocation InitialBlocks

/-- Extend an assignment of distinct prescribed positions to distinct prescribed
values to a permutation of the whole pool. -/
theorem extend_positions {I R : Type*} [Finite I] [Finite R] (source dest : I ↪ R) :
    ∃ p : Equiv.Perm R, ∀ i, p (source i) = dest i := by
  classical
  letI := Fintype.ofFinite I
  let e := source.toEquivRange.symm.trans dest.toEquivRange
  refine ⟨e.extendSubtype, fun i => ?_⟩
  rw [e.extendSubtype_apply_of_mem _ (show source i ∈ Set.range source from ⟨i,rfl⟩)]
  change dest (source.toEquivRange.symm ⟨source i,_⟩) = dest i
  exact congrArg dest (source.toEquivRange.symm_apply_apply i)

def repOf (M r : ℕ) := min r (partner M r)

theorem repOf_mem {M r : ℕ} (h : r ∈ labels M) : repOf M r ∈ representatives M := by
  have hp := partner_mem h
  have hr := mem_labels.mp h
  have hs := mem_labels.mp hp
  unfold repOf partner at *
  apply mem_Ico.mpr
  unfold lower
  omega

theorem repOf_in_pair (M r : ℕ) : repOf M r ∈ pair M r := by
  simp only [pair,mem_insert,mem_singleton,repOf]
  omega

theorem repOf_id {M r : ℕ} (hr : r ∈ representatives M) : repOf M r = r := by
  have h := (mem_Ico.mp hr).2
  unfold repOf partner
  omega

theorem repOf_weight {M r : ℕ} (w : ℕ → ℕ) (hr : r ∈ labels M) :
    pairWeight M w (repOf M r) = w (8*r)+w (8*partner M r) := by
  by_cases h : r ≤ partner M r
  · simp [repOf,min_eq_left h,pairWeight]
  · simp [repOf,min_eq_right (by omega : partner M r ≤ r),pairWeight,partner_partner hr,Nat.add_comm]

/-- At active boundary b, side false is the outgoing position of the row b-1,
and side true the incoming position of the row b. The third position (index zero)
of every row is left free for its two endpoints. -/
def boundarySlot {q : ℕ} (active : Finset ℕ) (interior : ∀ b ∈ active, 0 < b ∧ b < q)
    (p : ↥active × Bool) : Fin q × Fin 3 :=
  if p.2 then (⟨p.1.val, (interior _ p.1.prop).2⟩, 1)
  else (⟨p.1.val-1, by have := interior _ p.1.prop; omega⟩, 2)

theorem boundarySlot_injective {q : ℕ} (active : Finset ℕ) (interior : ∀ b ∈ active, 0 < b ∧ b < q) :
    Function.Injective (boundarySlot active interior) := by
  rintro ⟨a,s⟩ ⟨b,t⟩ eqn
  have he := congrArg (fun z : Fin q × Fin 3 => z.1.val) eqn
  have hf := congrArg (fun z : Fin q × Fin 3 => z.2.val) eqn
  have ha := interior a.val a.prop
  have hb := interior b.val b.prop
  cases s <;> cases t
  · apply congrArg (fun t => (t,false))
    apply Subtype.ext
    change a.val-1 = b.val-1 at he
    omega
  · change (2 : ℕ) = 1 at hf
    omega
  · change (1 : ℕ) = 2 at hf
    omega
  · apply congrArg (fun t => (t,true))
    exact Subtype.ext he

/-- Choose the original exchanged coordinate on each side. A positive transfer
places the smaller label on the left before the exchange. -/
def coordinate (d : ℤ) (high low : ℕ) (right : Bool) : ℕ :=
  if 0 ≤ d then (if right then high else low) else (if right then low else high)

theorem coordinate_mem {M high low : ℕ} (d : ℤ) (right : Bool)
    (hh : high ∈ labels M) (hl : low ∈ labels M) : coordinate d high low right ∈ labels M := by
  unfold coordinate
  split_ifs <;> assumption

theorem paired_coordinate_injective {M : ℕ} (active : Finset ℕ) (d : ℕ → ℤ)
    (high low : ℕ → ℕ)
    (own : ∀ i ∈ active, Disjoint (pair M (high i)) (pair M (low i)))
    (other : ∀ i ∈ active, ∀ j ∈ active, i ≠ j →
       Disjoint (pair M (high i) ∪ pair M (low i)) (pair M (high j) ∪ pair M (low j))) :
    Function.Injective (fun p : ↥active × Bool =>
      repOf M (coordinate (d p.1.val) (high p.1.val) (low p.1.val) p.2)) := by
  intro p r eqn
  have hit (a : ↥active × Bool) :
      repOf M (coordinate (d a.1.val) (high a.1.val) (low a.1.val) a.2) ∈
      pair M (high a.1.val) ∪ pair M (low a.1.val) := by
    unfold coordinate
    split_ifs <;> first | exact mem_union_left _ (repOf_in_pair ..) | exact mem_union_right _ (repOf_in_pair ..)
  change repOf M (coordinate _ _ _ p.2) = repOf M (coordinate _ _ _ r.2) at eqn
  have same : p.1 = r.1 := by
    apply Subtype.ext
    by_contra hn
    exact disjoint_left.mp (other _ p.1.prop _ r.1.prop hn) (hit p) (by rw [eqn]; exact hit r)
  rcases p with ⟨a,s⟩
  rcases r with ⟨b,t⟩
  change a = b at same
  subst b
  by_cases he : s = t
  · subst t; rfl
  have hd := disjoint_left.mp (own _ a.prop)
  cases s <;> cases t <;> simp_all only [not_true_eq_false,not_false_eq_true,Prod.mk.injEq,
    true_and,Bool.false_eq_true,Bool.true_eq_false]
  all_goals
    exfalso
    dsimp [coordinate] at eqn
    split at eqn <;> exact hd (repOf_in_pair M _) (eqn ▸ repOf_in_pair M _)

/-- Put the two prescribed pairs in the reserved positions of every nonzero boundary.
The permutation also labels all remaining positions, and the chosen first member
of each pair singles out exactly the original label requested by the switch. -/
theorem prescribe_reserved {M q : ℕ} (R : Finset ℕ) (hR : R ⊆ representatives M)
    (tag : (Fin q × Fin 3) ≃ ↥R) (active : Finset ℕ)
    (interior : ∀ b ∈ active, 0 < b ∧ b < q)
    (d : ℕ → ℤ) (high low : ℕ → ℕ)
    (eligible : ∀ i ∈ active, high i ∈ labels M ∧ low i ∈ labels M)
    (own : ∀ i ∈ active, Disjoint (pair M (high i)) (pair M (low i)))
    (other : ∀ i ∈ active, ∀ j ∈ active, i ≠ j →
       Disjoint (pair M (high i) ∪ pair M (low i)) (pair M (high j) ∪ pair M (low j))) :
    ∃ f : ℕ → ℕ, Set.BijOn f ↑(representatives M) ↑(representatives M) ∧
      ∃ coord : ℕ → Fin 3 → ℕ,
        (∀ (i : Fin q) k, coord i.val k ∈ labels M ∧
          repOf M (coord i.val k) = f (tag (i,k)).val) ∧
        (∀ b ∈ active, ∀ side : Bool,
          (if side then coord b 1 else coord (b-1) 2) = coordinate (d b) (high b) (low b) side) := by
  classical
  let old (x : Fin q × Fin 3) : ↥(representatives M) := ⟨(tag x).val, hR (tag x).prop⟩
  have ho : Function.Injective old := by
    intro a b heq
    have hv : (old a).val = (old b).val := congrArg Subtype.val heq
    exact tag.injective (Subtype.ext hv)
  let I := ↥active × Bool
  let whereAt := boundarySlot active interior
  let pick (p : I) := coordinate (d p.1.val) (high p.1.val) (low p.1.val) p.2
  have ep (p : I) : pick p ∈ labels M :=
    coordinate_mem _ _ (eligible _ p.1.prop).1 (eligible _ p.1.prop).2
  let src : I ↪ ↥(representatives M) := ⟨fun p => old (whereAt p), ho.comp (boundarySlot_injective ..)⟩
  let dst : I ↪ ↥(representatives M) := ⟨fun p => ⟨repOf M (pick p), repOf_mem (ep p)⟩,
    fun _ _ heq => paired_coordinate_injective active d high low own other (congrArg Subtype.val heq)⟩
  obtain ⟨σ,hσ⟩ := extend_positions src dst
  let f (r : ℕ) := if h : r ∈ representatives M then (σ ⟨r,h⟩).val else r
  have app (r : ↥(representatives M)) : f r.val = (σ r).val := by simp [f,r.prop]
  have perm : Set.BijOn f ↑(representatives M) ↑(representatives M) := by
    constructor
    · intro r hr
      rw [show f r = (σ ⟨r,hr⟩).val from app ⟨r,hr⟩]
      exact (σ ⟨r,hr⟩).prop
    constructor
    · intro r hr t ht heq
      have he : σ ⟨r,hr⟩ = σ ⟨t,ht⟩ := Subtype.ext ((app ⟨r,hr⟩).symm.trans (heq.trans (app ⟨t,ht⟩)))
      exact congrArg Subtype.val (σ.injective he)
    · intro t ht
      let r := σ.symm ⟨t,ht⟩
      exact ⟨r.val,r.prop,(app r).trans (congrArg Subtype.val (σ.apply_symm_apply _))⟩
  let g (s : Fin q × Fin 3) := if h : ∃ p : I, whereAt p = s then pick h.choose else (σ (old s)).val
  have selected (p : I) : g (whereAt p) = pick p := by
    have ex : ∃ t : I, whereAt t = whereAt p := ⟨p,rfl⟩
    simp only [g,dif_pos ex]
    exact congrArg pick (boundarySlot_injective active interior ex.choose_spec)
  have data (s : Fin q × Fin 3) : g s ∈ labels M ∧ repOf M (g s) = f (tag s).val := by
    rw [show f (tag s).val = (σ (old s)).val from app (old s)]
    by_cases h : ∃ p : I, whereAt p = s
    · obtain ⟨p,rfl⟩ := h
      rw [selected]
      exact ⟨ep p, (congrArg Subtype.val (hσ p)).symm⟩
    · simp only [g,dif_neg h]
      exact ⟨representative_mem_labels (σ (old s)).prop, repOf_id (σ (old s)).prop⟩
  let C (i : ℕ) (k : Fin 3) := if h : i < q then g (⟨i,h⟩,k) else 0
  refine ⟨f,perm,C,fun i k => ?_,?_⟩
  · simpa only [C,dif_pos i.isLt] using data (i,k)
  · intro b hb side
    have h₁ := interior b hb
    have h₂ : b-1 < q := by omega
    have hs := selected (⟨b,hb⟩,side)
    cases side <;> simpa [C,whereAt,boundarySlot,pick,h₁.2,h₂] using hs

/-- Interval labels belonging to the consecutive ordinary blocks assigned to row i. -/
def slice {α : Type*} (blocks : List α) (cut : ℕ → ℕ) (i : ℕ) :=
  (blocks.take (cut (i+1))).drop (cut i)

def ordinaryEntries (M : ℕ) (f : ℕ → ℕ) (row : List Block) :=
  row.flatMap (fun b => (b.reassign f).entries M)

def incoming (active : Finset ℕ) (c : ℕ → Fin 3 → ℕ) (i : ℕ) :=
  if i ∈ active then c (i-1) 2 else c i 1

def outgoing (active : Finset ℕ) (c : ℕ → Fin 3 → ℕ) (i : ℕ) :=
  if i+1 ∈ active then c (i+1) 1 else c i 2

/-- Actual original labels of all the intervals on a spine: the two intervals
of its endpoint pair are at opposite ends, and the two other reserved pairs
incorporate the switches from its neighboring boundaries. -/
def rowLabels (M : ℕ) (active : Finset ℕ) (c : ℕ → Fin 3 → ℕ) (f : ℕ → ℕ)
    (blocks : List Block) (cut : ℕ → ℕ) (i : ℕ) :=
  [8*c i 0] ++ ordinaryEntries M f (slice blocks cut i) ++
    [8*incoming active c i,8*partner M (c i 1),8*outgoing active c i,
     8*partner M (c i 2),8*partner M (c i 0)]

def transfer (active : Finset ℕ) (c : ℕ → Fin 3 → ℕ) (w : ℕ → ℕ) (b : ℕ) : ℤ :=
  if b ∈ active then (w (8*c b 1) : ℤ) - w (8*c (b-1) 2) else 0

def weight (w : ℕ → ℕ) (xs : List ℕ) : ℤ := ((xs.map w).sum : ℕ)

/-- The change in any label weight is exactly the incoming transfer at the
right boundary minus the outgoing transfer at the left boundary. -/
theorem rowLabels_weight (M : ℕ) (active : Finset ℕ) (c : ℕ → Fin 3 → ℕ) (f : ℕ → ℕ)
    (blocks : List Block) (cut : ℕ → ℕ) (w : ℕ → ℕ) (i : ℕ) :
    weight w (rowLabels M active c f blocks cut i) =
      weight w (ordinaryEntries M f (slice blocks cut i)) + pairWeight M w (c i 0) +
      pairWeight M w (c i 1) + pairWeight M w (c i 2) +
      transfer active c w (i+1) - transfer active c w i := by
  by_cases hi : i ∈ active <;> by_cases hn : i+1 ∈ active <;>
    simp [rowLabels,weight,pairWeight,incoming,outgoing,transfer,hi,hn] <;> ring

theorem signed_transfer {M z : ℕ} (active : Finset ℕ) (c : ℕ → Fin 3 → ℕ)
    (d : ℕ → ℤ) (high low : ℕ → ℕ)
    (elig : ∀ b ∈ active, high b ∈ labels M ∧ low b ∈ labels M)
    (diff : ∀ b ∈ active, high b = low b + (d b).natAbs)
    (picked : ∀ b ∈ active, ∀ side : Bool, (if side then c b 1 else c (b-1) 2) =
      coordinate (d b) (high b) (low b) side)
    (large : 2000000 ≤ M) (shift : 1000000000*z ≤ M) (b : ℕ) (zero : b ∉ active → d b = 0) :
    transfer active c (capacity z) b = 16*d b := by
  by_cases hb : b ∈ active
  · have h₁ := picked b hb true
    have h₂ := picked b hb false
    have caps := (exchange_correction large shift (elig b hb).1 (elig b hb).2 (diff b hb)).1
    simp only [transfer,if_pos hb]
    change ((2*(8*c b 1-z)+1 : ℕ) : ℤ) - (2*(8*c (b-1) 2-z)+1 : ℕ) = _
    cases he : d b with
    | ofNat t =>
      simp [coordinate,he] at h₁ h₂
      rw [h₁,h₂]
      simp [he] at caps
      change _ = 16*(t : ℤ)
      omega
    | negSucc t =>
      simp [coordinate,he] at h₁ h₂
      rw [h₁,h₂]
      simp [he] at caps
      omega
  · simp [transfer,hb,zero hb]

private theorem weighted_ordinary (M : ℕ) (f w : ℕ → ℕ) (row : List Block) :
    weight w (ordinaryEntries M f row) = (((row.map (fun b => (b.reassign f).weight M w)).sum : ℕ) : ℤ) := by
  induction row with
  | nil => rfl
  | cons h t ih =>
    simp [weight, ordinaryEntries, Block.weight] at ih ⊢
    omega

private theorem slice_sum {α : Type*} (xs : List α) (k : ℕ → ℕ) (f : α → ℕ) (i : ℕ)
    (hle : k i ≤ k (i+1)) :
    ((((slice xs k i).map f).sum : ℕ) : ℤ) =
      ((((xs.take (k (i+1))).map f).sum : ℕ) : ℤ) - (((xs.take (k i)).map f).sum : ℕ) := by
  have he := congrArg (fun row => (row.map f).sum) (List.take_append_drop (k i) (xs.take (k (i+1))))
  simp only [List.map_append,List.sum_append,List.take_take,Nat.min_eq_left hle] at he
  unfold slice
  omega

/-- Across all rows the two transfers at each internal join cancel. -/
theorem total_weights (M q : ℕ) (active : Finset ℕ) (h₀ : 0 ∉ active) (h₁ : q ∉ active)
    (c : ℕ → Fin 3 → ℕ) (f : ℕ → ℕ) (blocks : List Block) (cut : ℕ → ℕ)
    (start : cut 0 = 0) (finish : cut q = blocks.length)
    (mono : ∀ i < q, cut i ≤ cut (i+1)) (w : ℕ → ℕ) :
    (∑ i ∈ range q, weight w (rowLabels M active c f blocks cut i)) =
      weight w (ordinaryEntries M f blocks) + ∑ i ∈ range q,
        ((pairWeight M w (c i 0) : ℤ) + pairWeight M w (c i 1) + pairWeight M w (c i 2)) := by
  let pre (i : ℕ) : ℤ := ( ((blocks.take (cut i)).map (fun b => (b.reassign f).weight M w)).sum : ℕ)
  let toll := transfer active c w
  have row (i) (hi : i < q) : weight w (rowLabels M active c f blocks cut i) =
      ((pre (i+1)+toll (i+1)) - (pre i+toll i)) +
      ((pairWeight M w (c i 0) : ℤ) + pairWeight M w (c i 1) + pairWeight M w (c i 2)) := by
    rw [rowLabels_weight,weighted_ordinary,slice_sum blocks cut _ i (mono i hi)]
    dsimp [pre,toll]
    ring
  rw [sum_congr rfl (fun i hi => row i (mem_range.mp hi)),sum_add_distrib,
    sum_range_sub (fun i => pre i + toll i),weighted_ordinary]
  simp only [pre,toll,transfer,h₀,h₁,if_false,finish,start,List.take_length,List.take_zero,
    List.map_nil,List.sum_nil,Nat.cast_zero,add_zero,sub_zero]

/-- Summing the base pairs over the three positions of every row counts
precisely the relabeled reserves. -/
private theorem sum_reserved {M q : ℕ} (R : Finset ℕ) (tag : (Fin q × Fin 3) ≃ ↥R)
    (c : ℕ → Fin 3 → ℕ) (f w : ℕ → ℕ)
    (h : ∀ (i : Fin q) k, c i.val k ∈ labels M ∧ repOf M (c i.val k) = f (tag (i,k)).val) :
    (∑ i ∈ range q, ((pairWeight M w (c i 0) : ℤ) + pairWeight M w (c i 1) + pairWeight M w (c i 2))) =
      ((∑ r ∈ R, pairWeight M w (f r) : ℕ) : ℤ) := by
  have base (i : Fin q) (k : Fin 3) : pairWeight M w (c i.val k) = pairWeight M w (f (tag (i,k)).val) := by
    rw [← (h i k).2, repOf_weight w (h i k).1]
    rfl
  push_cast
  rw [← Fin.sum_univ_eq_sum_range]
  calc
    _ = ∑ i : Fin q, ∑ k : Fin 3, (pairWeight M w (f (tag (i,k)).val) : ℤ) := by
      apply sum_congr rfl
      intro i _
      rw [Fin.sum_univ_three,base i 0,base i 1,base i 2]
    _ = ∑ r : ↥R, (pairWeight M w (f r.val) : ℤ) := by
      exact (Fintype.sum_prod_type (fun x : Fin q × Fin 3 => (pairWeight M w (f (tag x).val) : ℤ))).symm.trans
        (tag.sum_comp (fun r => (pairWeight M w (f r.val) : ℤ)))
    _ = _ := Finset.sum_coe_sort R (fun r => (pairWeight M w (f r) : ℤ))

/-- Label multiplicities for the concrete assembled rows, including end
pairs, exchanged labels, and ordinary blocks. -/
theorem rowLabels_accounted {M z q : ℕ} (A R : Finset ℕ) (attach f : ℕ → ℕ)
    (tag : (Fin q × Fin 3) ≃ ↥R) (active : Finset ℕ) (h₀ : 0 ∉ active) (h₁ : q ∉ active)
    (c : ℕ → Fin 3 → ℕ) (cut : ℕ → ℕ)
    (start : cut 0 = 0) (finish : cut q = (blockList A M z R attach).length)
    (mono : ∀ i < q, cut i ≤ cut (i+1)) (eligible : pairLabels M ⊆ A)
    (hR : R ⊆ representatives M) (inj : Set.InjOn attach ↑(tiny A M z))
    (hattach : ∀ t ∈ tiny A M z, attach t ∈ representatives M \ R)
    (perm : Set.BijOn f ↑(representatives M) ↑(representatives M))
    (placed : ∀ (i : Fin q) k, c i.val k ∈ labels M ∧ repOf M (c i.val k) = f (tag (i,k)).val)
    (w : ℕ → ℕ) :
    (∑ i ∈ range q, weight w (rowLabels M active c f (blockList A M z R attach) cut i)) =
      ((∑ r ∈ A, w r : ℕ) : ℤ) := by
  rw [total_weights M q active h₀ h₁ c f _ cut start finish mono, sum_reserved R tag c f w placed,
    weighted_ordinary]
  exact_mod_cast reassign_all_label_weights A M z R attach f w eligible hR inj hattach perm

private theorem ordinary_capacity {M z : ℕ} (A R : Finset ℕ) (attach f : ℕ → ℕ) (cut : ℕ → ℕ)
    (large : 2000000 ≤ M) (shift : 1000000000*z ≤ M)
    (perm : Set.BijOn f ↑(representatives M) ↑(representatives M))
    (hattach : ∀ t ∈ tiny A M z, attach t ∈ representatives M \ R) (i : ℕ) :
    weight (capacity z) (ordinaryEntries M f (slice (blockList A M z R attach) cut i)) =
      (((slice ((blockList A M z R attach).map (Block.weight M (capacity z))) cut i).sum : ℕ) : ℤ) := by
  let bs := blockList A M z R attach
  rw [weighted_ordinary]
  have eqmap : (slice bs cut i).map (fun b => (b.reassign f).weight M (capacity z)) =
      (slice bs cut i).map (Block.weight M (capacity z)) := by
    apply List.map_congr_left
    intro b hb
    exact reassign_block_capacity R attach f large shift (fun _ hr => perm.mapsTo hr) hattach
      (List.mem_of_mem_take (List.mem_of_mem_drop hb))
  change (((List.map _ (slice bs cut i)).sum : ℕ) : ℤ) = _
  rw [eqmap]
  simp [slice,bs]

/-- The physically fixed representatives after all nonzero boundary switches. -/
def fixedReps (M : ℕ) (active : Finset ℕ) (c : ℕ → Fin 3 → ℕ) :=
  (active.image (fun b => repOf M (c (b-1) 2))) ∪ (active.image (fun b => repOf M (c b 1)))

theorem fixedReps_card (M : ℕ) (active : Finset ℕ) (c : ℕ → Fin 3 → ℕ) :
    (fixedReps M active c).card ≤ 2*active.card := by
  have h₁ := card_image_le (s := active) (f := fun b => repOf M (c (b-1) 2))
  have h₂ := card_image_le (s := active) (f := fun b => repOf M (c b 1))
  exact (card_union_le ..).trans (by omega)

/-- A realized row allocation keeps its creation data accessible for subsequently
randomizing the nonfixed pairs. -/
structure Plan (A : Finset ℕ) (M z q : ℕ) (target : ℕ → ℕ) where
  reserve : Finset ℕ
  subset : reserve ⊆ representatives M
  tag : (Fin q × Fin 3) ≃ ↥reserve
  attach : ℕ → ℕ
  attach_inj : Set.InjOn attach ↑(tiny A M z)
  attached : ∀ t ∈ tiny A M z, attach t ∈ representatives M \ reserve
  reassign : ℕ → ℕ
  perm : Set.BijOn reassign ↑(representatives M) ↑(representatives M)
  member : ℕ → Fin 3 → ℕ
  placed : ∀ (i : Fin q) k, member i.val k ∈ labels M ∧
    repOf M (member i.val k) = reassign (tag (i,k)).val
  active : Finset ℕ
  internal : ∀ b ∈ active, 0 < b ∧ b < q
  cut : ℕ → ℕ
  first : cut 0 = 0
  last : cut q = (blockList A M z reserve attach).length
  ordered : ∀ i < q, cut i < cut (i+1)
  exact_labels : ∀ w : ℕ → ℕ,
    (∑ i ∈ range q, weight w (rowLabels M active member reassign (blockList A M z reserve attach) cut i)) =
      ((∑ r ∈ A, w r : ℕ) : ℤ)
  accuracy : ∀ i < q, |weight (capacity z) (rowLabels M active member reassign
    (blockList A M z reserve attach) cut i) - target i| ≤ 16
  enough : M ≤ 24*((representatives M \ fixedReps M active member).card-1)

theorem plan_nonempty (A : Finset ℕ) {M z q : ℕ} (target : ℕ → ℕ)
    (large : 2000000 ≤ M) (shift : 1000000000*z ≤ M) (hq : 40000*q ≤ M)
    (eligible : pairLabels M ⊆ A) (available : ∀ r ∈ A, z ≤ r ∧ r < M)
    (space : ∀ i < q, 3*pairCapacity M z + (203*M)/100 < target i)
    (total : (∑ i ∈ range q, target i) = ∑ r ∈ A, capacity z r) :
    Nonempty (Plan A M z q target) := by
  classical
  obtain ⟨R,hR,cardR,attach,inj,hat,bounds,sumCaps⟩ := exists_initial_blocks A large shift hq eligible available
  let bs := blockList A M z R attach
  let caps := bs.map (Block.weight M (capacity z))
  let P := pairCapacity M z
  let B := 203*M/100
  let pre := residualTarget P target
  let d (b : ℕ) := correctionUnits caps (pre b)
  let active := exchangeBoundaries caps q pre
  let cut (b : ℕ) := nearestCut caps (pre b)
  have hb' (v : ℕ) (hv : v ∈ caps) : 0 < v ∧ v ≤ B := by
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hv
    obtain ⟨h₁,h₂⟩ := bounds b hb
    dsimp [B]; omega
  have pos := fun v hv => (hb' v hv).1
  have hb := fun v hv => (hb' v hv).2
  have tot : (∑ i ∈ range q, target i) = caps.sum+q*(3*P) := total.trans sumCaps.symm
  have he : pre q = caps.sum := by
    have hs := residualTarget_total P q target (fun i hi => by have := space i hi; dsimp [P]; omega)
    change pre q + q*(3*P) = _ at hs
    omega
  obtain ⟨start,finish,ordered,accurate,_⟩ := allocate_fixed_blocks caps q P B target pos hb space tot
  have internal : ∀ b ∈ active, 0 < b ∧ b < q := fun b h =>
    ⟨(mem_filter.mp h).2.1,mem_range.mp (mem_filter.mp h).1⟩
  have ain : active ⊆ range q := filter_subset _ _
  have htag : Fintype.card (Fin q × Fin 3) = Fintype.card ↥R := by simp [cardR,Nat.mul_comm]
  let tag := Fintype.equivOfCardEq htag
  have ps (r : ℕ) : (pair M r).card ≤ 2 := (card_insert_le r {partner M r}).trans (by simp)
  obtain ⟨hi,lo,hv,hdis⟩ := select_cumulative_swaps caps q M B pre (labels M) (pair M) ps
    (by omega) (by dsimp [B]; omega) hb
    (fun i hi => he ▸ residualTarget_monotone P target hi.le) hq
    (fun _ hd bd u hu => exists_exchange large hd bd u hu)
  have elig (b) (h : b∈active) := And.intro (hv b h).2.1 (hv b h).2.2.1
  obtain ⟨f,perm,c,placed,pick⟩ := prescribe_reserved R hR tag active internal d hi lo elig
    (fun b h => (hv b h).2.2.2) hdis
  have zeroAt (b : ℕ) (h : b ≤ q) (hn : b ∉ active) : d b = 0 := by
    by_cases h₀ : b = 0
    · subst b; simpa only [d,pre,residualTarget_zero] using correctionUnits_zero caps pos
    by_cases hq' : b = q
    · subst b; simpa only [d,he] using correctionUnits_total caps
    · by_contra hh
      exact hn (mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,hh⟩)
  have changeAt (b : ℕ) (h : b ≤ q) : transfer active c (capacity z) b = 16*d b :=
    signed_transfer active c d hi lo elig (fun b hb => (hv b hb).1) pick large shift b (zeroAt b h)
  have first : cut 0 = 0 := start
  have last : cut q = bs.length := by simpa only [cut, caps,List.length_map] using finish
  have hacc (i : ℕ) (hi' : i < q) : weight (capacity z) (rowLabels M active c f bs cut i) =
      rowCapacity caps P (pre i) (pre (i+1)) := by
    rw [rowLabels_weight,ordinary_capacity A R attach f cut large shift perm hat]
    have pw (k : Fin 3) : pairWeight M (capacity z) (c i k) = P :=
      (radius_bounds_and_capacity large shift (placed ⟨i,hi'⟩ k).1).2.2
    rw [pw,pw,pw,changeAt _ (by omega),changeAt _ hi'.le,
      rowCapacity_from_blocks caps (residualTarget_monotone P target (Nat.le_succ i))]
    change (((rowBlocks caps (pre i) (pre (i+1))).sum : ℕ) : ℤ) + _ + _ + _ + _ - _ =
      (((rowBlocks caps (pre i) (pre (i+1))).sum : ℕ) : ℤ) + (3:ℤ)*P + 16*d (i+1) - 16*d i
    ring
  have cardA : active.card ≤ q := (card_le_card ain).trans_eq (card_range q)
  refine ⟨⟨R,hR,tag,attach,inj,hat,f,perm,c,placed,active,internal,cut,first,last,ordered,?_,?_,?_⟩⟩
  · exact rowLabels_accounted A R attach f tag active (fun h => (internal _ h).1.false)
      (fun h => (internal _ h).2.false) c cut first last (fun i hi => (ordered i hi).le)
      eligible hR inj hat perm placed
  · intro i hi
    exact (hacc i hi) ▸ accurate i hi
  · apply SpineCuts.remaining_pairs_enough large hq
    exact (fixedReps_card M active c).trans (by omega)

end GraphBurningProbe.AssignedRows
