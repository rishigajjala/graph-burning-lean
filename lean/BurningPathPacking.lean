import BurningPath
import Mathlib.Data.List.NodupEquivFin

namespace GraphBurningProbe

open SimpleGraph
open scoped BigOperators

/-- Total number of path vertices that the prescribed radius labels can cover. -/
def pathCapacity (radii : List ℕ) : ℕ :=
  (radii.map (fun r => 2 * r + 1)).sum

@[simp] theorem pathCapacity_nil : pathCapacity [] = 0 := rfl

@[simp] theorem pathCapacity_cons (r : ℕ) (rs : List ℕ) :
    pathCapacity (r :: rs) = 2 * r + 1 + pathCapacity rs := rfl

/-- Tile the interval of total capacity from right to left as the radius list is read. -/
def pathBlockStart : (radii : List ℕ) → Fin radii.length → ℕ
  | [] => Fin.elim0
  | _ :: rs => Fin.cases (pathCapacity rs) (pathBlockStart rs)

/-- The half-open integer interval assigned to a single occurrence of a radius. -/
def InPathBlock (radii : List ℕ) (i : Fin radii.length) (x : ℕ) : Prop :=
  pathBlockStart radii i ≤ x ∧ x < pathBlockStart radii i + 2 * radii.get i + 1

@[simp] private theorem inPathBlock_zero (r : ℕ) (rs : List ℕ) (x : ℕ) :
    InPathBlock (r :: rs) 0 x ↔
      pathCapacity rs ≤ x ∧ x < pathCapacity rs + 2 * r + 1 := Iff.rfl

@[simp] private theorem inPathBlock_succ (r : ℕ) (rs : List ℕ) (i : Fin rs.length) (x : ℕ) :
    InPathBlock (r :: rs) i.succ x ↔ InPathBlock rs i x := Iff.rfl

theorem pathBlock_end_le_capacity (radii : List ℕ) (i : Fin radii.length) :
    pathBlockStart radii i + 2 * radii.get i + 1 ≤ pathCapacity radii := by
  induction radii with
  | nil => exact Fin.elim0 i
  | cons r rs ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · change pathCapacity rs + 2*r + 1 ≤ 2*r+1+pathCapacity rs
      omega
    · change pathBlockStart rs j + 2 * rs.get j + 1 ≤ 2*r+1+pathCapacity rs
      have := ih j
      omega

/-- Every integer coordinate less than the total capacity belongs to exactly one tile. -/
theorem existsUnique_pathBlock (radii : List ℕ) {x : ℕ} (hx : x < pathCapacity radii) :
    ∃! i : Fin radii.length, InPathBlock radii i x := by
  induction radii with
  | nil => simp at hx
  | cons r rs ih =>
    rw [pathCapacity_cons] at hx
    by_cases h : x < pathCapacity rs
    · obtain ⟨i, hi, unique⟩ := ih h
      refine ⟨i.succ, (inPathBlock_succ r rs i x).mpr hi, ?_⟩
      intro j
      refine Fin.cases ?_ (fun a => ?_) j
      · intro h₀
        have := ((inPathBlock_zero r rs x).mp h₀).1
        omega
      · intro ha
        exact congrArg Fin.succ (unique a ((inPathBlock_succ r rs a x).mp ha))
    · refine ⟨0, (inPathBlock_zero r rs x).mpr ⟨by omega, by omega⟩, ?_⟩
      intro j
      refine Fin.cases (fun _ => rfl) (fun a => ?_) j
      intro ha
      have lo := ((inPathBlock_succ r rs a x).mp ha).2
      have upper := pathBlock_end_le_capacity rs a
      omega

/-- A list supplies a separate center for each radius occurrence, including repetitions. -/
def CoversWithRadii {V : Type*} (G : SimpleGraph V) (radii : List ℕ) : Prop :=
  ∃ centers : Fin radii.length → V, ∀ v : V, ∃ i : Fin radii.length,
    G.dist (centers i) v ≤ radii.get i

/-- Clamp each tile midpoint to the path endpoint if the final tile overshoots. -/
theorem path_coversWithRadii_of_le_capacity {n : ℕ} (hn : 0 < n) (rs : List ℕ)
    (h : n ≤ pathCapacity rs) : CoversWithRadii (pathGraph n) rs := by
  let c (i : Fin rs.length) : Fin n :=
    ⟨min (pathBlockStart rs i + rs.get i) (n-1), by omega⟩
  refine ⟨c, ?_⟩
  intro v
  obtain ⟨i, hi, _⟩ := existsUnique_pathBlock rs (v.isLt.trans_le h)
  refine ⟨i, (path_dist_le_iff (c i) v).mpr ?_⟩
  obtain ⟨lo, hi⟩ := hi
  change min (pathBlockStart rs i + rs.get i) (n-1) ≤ v.val + rs.get i ∧
    v.val ≤ min (pathBlockStart rs i + rs.get i) (n-1) + rs.get i
  have hv := v.isLt
  omega

private theorem sum_indexed_capacity (rs : List ℕ) :
    (∑ i : Fin rs.length, (2 * rs.get i + 1)) = pathCapacity rs := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    change (∑ i : Fin (rs.length + 1), (2 * (r :: rs).get i + 1)) = _
    rw [Fin.sum_univ_succ]
    change 2*r + 1 + (∑ i : Fin rs.length, (2 * rs.get i + 1)) = _
    rw [ih, pathCapacity_cons]

/-- The vertex-count obstruction applies to every list, without assuming its radii are distinct. -/
theorem path_order_le_capacity {n : ℕ} {rs : List ℕ}
    (h : CoversWithRadii (pathGraph n) rs) : n ≤ pathCapacity rs := by
  classical
  obtain ⟨c, cover⟩ := h
  let I (i : Fin rs.length) := Finset.Icc ((c i).val - rs.get i) ((c i).val + rs.get i)
  have sub : Finset.range n ⊆ Finset.univ.biUnion I := by
    intro x hx
    let v : Fin n := ⟨x, Finset.mem_range.mp hx⟩
    obtain ⟨i, hi⟩ := cover v
    obtain ⟨h₁, h₂⟩ := (path_dist_le_iff (c i) v).mp hi
    change (c i).val ≤ x + rs.get i at h₁
    change x ≤ (c i).val + rs.get i at h₂
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_Icc.mpr ⟨by omega, h₂⟩⟩
  calc
    n = (Finset.range n).card := (Finset.card_range n).symm
    _ ≤ (Finset.univ.biUnion I).card := Finset.card_le_card sub
    _ ≤ ∑ i : Fin rs.length, (I i).card := Finset.card_biUnion_le
    _ ≤ ∑ i : Fin rs.length, (2 * rs.get i + 1) := by
      apply Finset.sum_le_sum
      intro i _
      simp only [I, Nat.card_Icc]
      omega
    _ = pathCapacity rs := sum_indexed_capacity rs

theorem path_coversWithRadii_iff {n : ℕ} (hn : 0 < n) (rs : List ℕ) :
    CoversWithRadii (pathGraph n) rs ↔ n ≤ pathCapacity rs :=
  ⟨path_order_le_capacity, path_coversWithRadii_of_le_capacity hn rs⟩


/-- At equality these same intervals are actual vertex balls of the prescribed radii,
    and each vertex of the path belongs to exactly one ball. -/
theorem path_exact_tiling (rs : List ℕ) {n : ℕ} (hn : pathCapacity rs = n) :
    ∃ c : Fin rs.length → Fin n,
      (∀ i (v : Fin n), (pathGraph n).dist (c i) v ≤ rs.get i ↔ InPathBlock rs i v.val) ∧
      ∀ v : Fin n, ∃! i, (pathGraph n).dist (c i) v ≤ rs.get i := by
  let c (i : Fin rs.length) : Fin n :=
    ⟨pathBlockStart rs i + rs.get i, by have := pathBlock_end_le_capacity rs i; omega⟩
  have block (i : Fin rs.length) (v : Fin n) :
      (pathGraph n).dist (c i) v ≤ rs.get i ↔ InPathBlock rs i v.val := by
    rw [path_dist_le_iff]
    change (_ + rs.get i ≤ v.val + _ ∧ v.val ≤ pathBlockStart rs i + _ + _) ↔
      (pathBlockStart rs i ≤ v.val ∧ v.val < pathBlockStart rs i + 2 * rs.get i + 1)
    omega
  refine ⟨c, block, ?_⟩
  intro v
  have hv : v.val < pathCapacity rs := by simpa only [hn] using v.isLt
  obtain ⟨i, hi, unique⟩ := existsUnique_pathBlock rs hv
  exact ⟨i, (block i v).mpr hi, fun j hj => unique j ((block j v).mp hj)⟩

/-- In the distinct-radius formulation, the center is indexed by the radius itself. -/
theorem path_cover_by_finset {n : ℕ} (hn : 0 < n) (S : Finset ℕ)
    (h : n ≤ ∑ r ∈ S, (2 * r + 1)) :
    ∃ c : S → Fin n, ∀ v : Fin n, ∃ r : S, (pathGraph n).dist (c r) v ≤ r.val := by
  classical
  have hcap : n ≤ pathCapacity S.toList := by simpa [pathCapacity] using h
  obtain ⟨c, cover⟩ := path_coversWithRadii_of_le_capacity hn S.toList hcap
  let e := S.nodup_toList.getEquiv S.toList
  let center (r : S) := c (e.symm ⟨r.val, Finset.mem_toList.mpr r.property⟩)
  refine ⟨center, fun v => ?_⟩
  obtain ⟨i, hi⟩ := cover v
  refine ⟨⟨(e i).val, Finset.mem_toList.mp (e i).property⟩, ?_⟩
  change (pathGraph n).dist (c (e.symm (e i))) v ≤ S.toList.get i
  rwa [e.symm_apply_apply]

end GraphBurningProbe
