import BurningCutPlacement
import Mathlib.Tactic.IntervalCases

namespace GraphBurningProbe.SpineCuts
open Finset

/-- A fixed list of interval lengths, or a free complementary pair followed
by an ordinary interval of length `extra`. Zero extra length means no extra interval. -/
inductive CutBlock (α : Type*) where
  | fixed (pieces : List ℕ)
  | free (slot : α) (pairLength extra : ℕ)

namespace CutBlock
variable {α : Type*}

def width : CutBlock α → ℕ
  | .fixed l => l.sum
  | .free _ P extra => P + extra

def pieces (small : α → ℕ) : CutBlock α → List ℕ
  | .fixed l => l
  | .free j P extra => [small j,P-small j] ++ (if extra=0 then [] else [extra])

def marks : CutBlock α → Finset ℕ
  | .fixed l => (range (l.length+1)).image (fun i => (l.take i).sum)
  | .free _ P extra => {0,P,P+extra}

def slot : CutBlock α → Option α
  | .fixed _ => none
  | .free j _ _ => some j

def Valid (B : CutBlock α) (small : α → ℕ) : Prop :=
  match B with
  | .fixed l => l.length ≤ 3
  | .free j P _ => 0 < small j ∧ small j < P

theorem pieces_sum {B : CutBlock α} {small : α → ℕ} (h : B.Valid small) :
    (B.pieces small).sum = B.width := by
  cases B with
  | fixed l => rfl
  | free j P extra =>
    change 0 < small j ∧ small j < P at h
    by_cases he : extra = 0 <;> simp [pieces,width,he] <;> omega

theorem marks_card {B : CutBlock α} {small : α → ℕ} (h : B.Valid small) : B.marks.card ≤ 4 := by
  cases B with
  | fixed l =>
    change l.length ≤ 3 at h
    exact (card_image_le).trans (by rw [card_range]; omega)
  | free j P e =>
    have h₁ := card_insert_le 0 ({P,P+e} : Finset ℕ)
    have h₂ := card_insert_le P ({P+e} : Finset ℕ)
    simp only [card_singleton] at h₂
    change ({0,P,P+e} : Finset ℕ).card ≤ 4
    omega

theorem mark_le_width {B : CutBlock α} {y : ℕ} (h : y ∈ B.marks) : y ≤ B.width := by
  cases B with
  | fixed l =>
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    have hs := congrArg List.sum (List.take_append_drop j l)
    simp only [List.sum_append] at hs
    change _ ≤ l.sum
    omega
  | free j P e =>
    simp only [marks,mem_insert,mem_singleton] at h
    change y ≤ P+e
    omega

/-- Every prefix boundary of an actual block list is fixed or is the single
cut after the first interval of a free pair. -/
theorem prefix_cut {B : CutBlock α} {small : α → ℕ} (h : B.Valid small) {k : ℕ}
    (hk : k ≤ (B.pieces small).length) :
    let d := ((B.pieces small).take k).sum
    d ∈ B.marks ∨ ∃ j, B.slot = some j ∧ 0 < d ∧ d < B.width ∧ d = small j := by
  cases B with
  | fixed l => exact Or.inl (mem_image.mpr ⟨k, mem_range.mpr (by change k ≤ l.length at hk; omega), rfl⟩)
  | free j P e =>
    change 0 < small j ∧ small j < P at h
    by_cases he : e = 0
    · subst e
      simp [pieces] at hk
      interval_cases k <;> simp [pieces,marks,slot,width] <;> omega
    · simp [pieces,he] at hk
      interval_cases k <;> simp [pieces,marks,slot,width,he] <;> omega

end CutBlock

/-- Concrete spine assembly with the first complementary pair separated to its ends. -/
structure Arrangement (α : Type*) (M : ℕ) where
  first : α
  n : ℕ
  block : ℕ → CutBlock α
  edgePairSize : ℕ
  len : α → α → ℕ
  injective : ∀ j, Function.Injective (len j)
  front : ∀ a, len first a ≤ 2*M
  first_short : ∀ a, 0 < len first a ∧ len first a < edgePairSize
  size : ∀ i < n, M ≤ 500*(block i).width
  other : ∀ i < n, ∀ j, (block i).slot = some j → j ≠ first
  valid : ∀ i < n, ∀ π : Equiv.Perm α, (block i).Valid (fun j => len j (π j))

namespace Arrangement
variable {α : Type*} {M : ℕ}

def start (A : Arrangement α M) : ℕ → ℕ
  | 0 => 0
  | i+1 => A.start i + (A.block i).width

def run (A : Arrangement α M) (π : Equiv.Perm α) : ℕ → List ℕ
  | 0 => []
  | i+1 => A.run π i ++ (A.block i).pieces (fun j => A.len j (π j))

def intervals (A : Arrangement α M) (π : Equiv.Perm α) : List ℕ :=
  let f := A.len A.first (π A.first)
  (f :: A.run π A.n) ++ [A.edgePairSize-f]

theorem run_sum (A : Arrangement α M) (π : Equiv.Perm α) {p : ℕ} (hp : p ≤ A.n) :
    (A.run π p).sum = A.start p := by
  induction p with
  | zero => rfl
  | succ i ih =>
    rw [run, List.sum_append, ih (by omega), CutBlock.pieces_sum (A.valid i (by omega) π)]
    rfl

def placement (A : Arrangement α M) : Placement α M where
  first := A.first
  initial := A.len A.first
  initial_inj := A.injective _
  initial_le := A.front
  n := A.n
  start := A.start
  monotone := monotone_nat_of_le_succ (fun i => by change A.start i ≤ A.start i + _; omega)
  spacing := fun i hi => by change M+500*A.start i ≤ 500*(A.start i+(A.block i).width); have := A.size i hi; omega
  marks := fun i => ((A.block i).marks).image (fun d => A.start i + d)
  inside := by
    intro i hi y hy
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hy
    change A.start i ≤ A.start i+d ∧ A.start i+d ≤ A.start i+(A.block i).width
    have := CutBlock.mark_le_width hd
    omega
  few := fun i hi => card_image_le.trans (CutBlock.marks_card (A.valid i hi (Equiv.refl α)))
  slot := fun i => (A.block i).slot
  distinct := A.other
  innerLength := fun i a => match (A.block i).slot with
    | none => 0
    | some j => A.len j a
  inner_inj := by
    intro i hi j hj
    simp only [hj]
    exact A.injective j

/-- A coordinate obtained by taking a prefix of the ordered interval lengths. -/
def Boundary (xs : List ℕ) (x : ℕ) : Prop := ∃ k ≤ xs.length, (xs.take k).sum = x

private theorem boundary_append {xs ys : List ℕ} {x : ℕ} (h : Boundary (xs++ys) x) :
    Boundary xs x ∨ ∃ d, Boundary ys d ∧ x = xs.sum+d := by
  obtain ⟨k,hk,e⟩ := h
  by_cases hl : k ≤ xs.length
  · left
    exact ⟨k,hl,by simpa only [List.take_append_of_le_length hl] using e⟩
  · right
    refine ⟨(ys.take (k-xs.length)).sum, ⟨k-xs.length, by simp at hk; omega, rfl⟩, ?_⟩
    rw [List.take_append, List.take_of_length_le (by omega : xs.length ≤ k), List.sum_append] at e
    exact e.symm

private theorem run_boundary (A : Arrangement α M) (π : Equiv.Perm α) {p x : ℕ}
    (hp : p ≤ A.n) (h : Boundary (A.run π p) x) :
    x = 0 ∨ ∃ i < p, ∃ d, Boundary ((A.block i).pieces fun j => A.len j (π j)) d ∧ x = A.start i+d := by
  induction p generalizing x with
  | zero =>
    obtain ⟨k,_,e⟩ := h
    left; simpa [run] using e.symm
  | succ i ih =>
    rcases boundary_append (xs := A.run π i) h with h | ⟨d,hd,he⟩
    · rcases ih (by omega) h with he | ⟨j,hj,d,hd,he⟩
      · exact Or.inl he
      · exact Or.inr ⟨j,by omega,d,hd,he⟩
    · exact Or.inr ⟨i,by omega,d,hd,by simpa only [A.run_sum π (by omega : i ≤ A.n)] using he⟩

/-- Internal cuts in the actual concatenated list exclude its two exterior endpoints. -/
def ActualCut (A : Arrangement α M) (π : Equiv.Perm α) (x : ℕ) : Prop :=
  0 < x ∧ x < (A.intervals π).sum ∧ Boundary (A.intervals π) x

theorem actualCut_implies (A : Arrangement α M) (π : Equiv.Perm α) {x : ℕ}
    (h : A.ActualCut π x) : A.placement.Cut π x := by
  obtain ⟨hpos,hend,hb⟩ := h
  let f := A.len A.first (π A.first)
  let xs := A.run π A.n
  let t := A.edgePairSize-f
  have total : (A.intervals π).sum = (f+xs.sum)+t := by simp [intervals,f,xs,t,Nat.add_assoc]
  have sumXs : xs.sum = A.start A.n := A.run_sum π (le_refl _)
  have fixed (d : ℕ) (hf : x = f+d) (hin : d ∈ A.placement.offsets) : A.placement.Cut π x := by
    left
    change f ≤ x ∧ x-f ∈ A.placement.offsets
    rw [hf]
    simpa using hin
  rcases boundary_append (xs := f::xs) (ys := [t]) hb with hp | ⟨d,hd,e⟩
  · obtain ⟨k,hk,eqn⟩ := hp
    cases k with
    | zero => simp at eqn; omega
    | succ k =>
      have hd : Boundary xs (xs.take k).sum := ⟨k, by simpa using hk, rfl⟩
      have he : x = f + (xs.take k).sum := by simpa using eqn.symm
      rcases A.run_boundary π (le_refl A.n) hd with hz | ⟨i,hi,d,⟨j,hj,hv⟩,ho⟩
      · exact fixed 0 (by omega) (mem_union_left _ (mem_insert_self _ _))
      · have loc := CutBlock.prefix_cut (A.valid i hi π) hj
        rw [hv] at loc
        rcases loc with mark | ⟨slot,hslot,inl,inr,de⟩
        · apply fixed (A.start i+d) (by omega)
          exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_range.mpr hi,
            mem_image.mpr ⟨d,mark,rfl⟩⟩)
        · right
          refine ⟨i,hi,slot,hslot,?_,?_,?_⟩
          · change f+A.start i < x
            omega
          · change x < f+(A.start i+(A.block i).width)
            omega
          · change x = f+A.start i + (match (A.block i).slot with
              | none => 0 | some p => A.len p (π slot))
            simp [hslot]
            omega
  · obtain ⟨k,hk,eqn⟩ := hd
    change k ≤ 1 at hk
    have eqn' : x = (f+xs.sum)+d := by simpa using e
    interval_cases k
    · have hd : d = 0 := by simpa using eqn.symm
      apply fixed (A.start A.n) (by omega)
      exact mem_union_left _ (mem_insert_of_mem (mem_singleton_self _))
    · have hd : d = t := by simpa using eqn.symm
      omega

/-- The anti-concentration bound for literal internal boundaries in the concatenated intervals,
including arbitrary orientation choices and an independently uniform assignment of pairs. -/
theorem actualCut_bound {O : Type*} [Fintype O] [Fintype α] [DecidableEq α]
    (A : O → Arrangement α M) (x : ℕ) (hM : 0 < M)
    (enough : M ≤ 24*(Fintype.card α-1))
    [DecidablePred (fun p : O × Equiv.Perm α => (A p.1).ActualCut p.2 x)] :
    M*(univ.filter (fun p : O × Equiv.Perm α => (A p.1).ActualCut p.2 x)).card ≤
      100000*Fintype.card (O × Equiv.Perm α) := by
  classical
  apply le_trans _ (cut_bound_with_orientations (fun o => (A o).placement) x hM enough)
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro p hp
  exact mem_filter.mpr ⟨mem_univ _, (A p.1).actualCut_implies p.2 (mem_filter.mp hp).2⟩

/-- Either orientation of an eligible representative yields two intervals
whose capacities add to the common pair total. -/
theorem orientedLength_complement {M z r : ℕ} (large : 2000000 ≤ M)
    (shift : 1000000000*z ≤ M) (hr : r ∈ SpinePairs.representatives M) (rev : Bool) :
    orientedLength M z rev r + orientedLength M z (!rev) r = InitialBlocks.pairCapacity M z := by
  have he := InitialBlocks.pairWeight_capacity large shift hr
  cases rev with
  | false => exact he
  | true => simpa [orientedLength,InitialBlocks.pairWeight,Nat.add_comm] using he

/-- The previously chosen spine allocation supplies just the order, the distinguished
position, the positions of free pairs, and the lengths of the fixed intervals.
The injectivity and the size of the initial and internal intervals are then automatic. -/
def ofEligible {M z : ℕ} (large : 2000000 ≤ M) (shift : 1000000000*z ≤ M)
    (pool : Finset ℕ) (hp : pool ⊆ SpinePairs.representatives M) (first : ↥pool) (n : ℕ)
    (blocks : ℕ → CutBlock ↥pool) (orientation : ↥pool → Bool)
    (small : ∀ i < n, M ≤ 500*(blocks i).width)
    (separate : ∀ i < n, ∀ j, (blocks i).slot = some j → j ≠ first)
    (shape : ∀ i < n, match blocks i with
      | .fixed l => l.length ≤ 3
      | .free _ p _ => p = InitialBlocks.pairCapacity M z) : Arrangement ↥pool M := by
  let f (j a : ↥pool) := orientedLength M z (orientation j) a.val
  have bound (j a : ↥pool) : 0 < f j a ∧ f j a < InitialBlocks.pairCapacity M z := by
    have h₁ := (orientedLength_bounds large shift (orientation j) (hp a.property)).1
    have h₂ := (orientedLength_bounds large shift (!(orientation j)) (hp a.property)).1
    have hs := orientedLength_complement large shift (hp a.property) (orientation j)
    dsimp [f]
    omega
  refine ⟨first,n,blocks,InitialBlocks.pairCapacity M z,f,?_,?_,bound first,small,separate,?_⟩
  · intro j x y eqn
    exact Subtype.ext (orientedLength_injective large shift _ (hp x.property) (hp y.property) eqn)
  · intro a
    exact (orientedLength_bounds large shift _ (hp a.property)).2
  · intro i hi π
    have hh := shape i hi
    cases he : blocks i with
    | fixed l => simpa only [he,CutBlock.Valid] using hh
    | free j p e =>
      rw [he] at hh
      change p = InitialBlocks.pairCapacity M z at hh
      simpa only [CutBlock.Valid, hh] using bound j (π j)

end Arrangement
end GraphBurningProbe.SpineCuts
