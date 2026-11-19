import BurningAssignedRows
import BurningCoverAssembly

namespace GraphBurningProbe

open SimpleGraph Finset
open scoped BigOperators

/-- An injectively labeled cover by balls with labels below M is an
    M-round burning cover. -/
theorem burnsWithin_of_injective_ball_cover {V I : Type*} {G : SimpleGraph V}
    (conn : G.Connected) (M : ℕ) (label : I → ℕ) (center : I → V)
    (injective : Function.Injective label) (size : ∀ i, label i < M)
    (covers : ∀ x, ∃ i, G.dist (center i) x ≤ label i) : BurnsWithin G M := by
  classical
  let f (i : I) : Fin M := ⟨label i,size i⟩
  let c (r : Fin M) : V :=
    if h : ∃ i, f i = r then center (Classical.choose h) else Classical.choice conn.nonempty
  refine ⟨c,fun x => ?_⟩
  obtain ⟨i,hi⟩ := covers x
  refine ⟨f i,?_⟩
  have h : ∃ j, f j = f i := ⟨i,rfl⟩
  have eq : Classical.choose h = i := injective (congrArg Fin.val (Classical.choose_spec h))
  simpa only [c,dif_pos h,eq] using hi

/-- A finite ordered family of radius rows uses each label at most once
    if its weighted sums agree with those of the available finset. -/
theorem row_labels_injective_of_accounted {q : ℕ} (A : Finset ℕ) (rows : Fin q → List ℕ)
    (accounted : ∀ w : ℕ → ℕ, (∑ i, ((rows i).map w).sum) = ∑ r ∈ A, w r) :
    let label (x : Σ i : Fin q, Fin (rows i).length) := (rows x.1).get x.2
    Function.Injective label ∧ ∀ x, label x ∈ A := by
  classical
  let I := Σ i : Fin q, Fin (rows i).length
  let label (x : I) := (rows x.1).get x.2
  have total (w : ℕ → ℕ) : (∑ x : I, w (label x)) = ∑ r ∈ A, w r := by
    rw [← accounted w, Fintype.sum_sigma]
    apply sum_congr rfl
    intro i _
    change (∑ j : Fin (rows i).length, w ((rows i).get j)) = _
    rw [← List.sum_ofFn]
    have eq : List.ofFn (fun j : Fin (rows i).length => w ((rows i).get j)) = (rows i).map w := by
      change List.ofFn (w ∘ (rows i).get) = _
      rw [← List.map_ofFn,List.ofFn_get]
    rw [eq]
  have count (r : ℕ) :
      (univ.filter fun x : I => label x = r).card = (A.filter fun t => t = r).card := by
    simpa only [sum_boole,Nat.cast_id] using total (fun t => if t = r then 1 else 0)
  have countBound (r : ℕ) : (univ.filter fun x : I => label x = r).card ≤ 1 := by
    rw [count]
    exact card_le_one.mpr (fun _ hx _ hy => (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  refine ⟨fun x y he => ?_,fun x => ?_⟩
  · exact card_le_one.mp (countBound (label x))
      x (mem_filter.mpr ⟨mem_univ x,rfl⟩) y (mem_filter.mpr ⟨mem_univ y,he.symm⟩)
  · have h : 0 < (univ.filter fun y : I => label y = label x).card :=
      card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ x,rfl⟩⟩
    rw [count] at h
    obtain ⟨r,hr⟩ := card_pos.mp h
    obtain ⟨hit,eq⟩ := mem_filter.mp hr
    rw [eq] at hit
    exact hit

/-- Surplus can be assigned to one of the spines while keeping all their
    individual lower bounds. -/
theorem exists_spine_targets {q : ℕ} (qpos : 0 < q) (need : Fin q → ℕ) (S : ℕ)
    (budget : (∑ i, need i) ≤ S) :
    ∃ target : ℕ → ℕ, (∀ i : Fin q, need i ≤ target i.val) ∧
      (∑ i ∈ range q, target i) = S := by
  let spare := S - ∑ i, need i
  let target (i : ℕ) := if hi : i < q then need ⟨i,hi⟩+(if i = 0 then spare else 0) else 0
  have atIndex (i : Fin q) : target i.val = need i+(if i.val = 0 then spare else 0) := by
    simp [target,i.isLt]
  refine ⟨target,fun i => (Nat.le_add_right _ _).trans_eq (atIndex i).symm,?_⟩
  rw [← Fin.sum_univ_eq_sum_range, sum_congr rfl (fun i _ => atIndex i), sum_add_distrib]
  have one : (∑ i : Fin q, if i.val = 0 then spare else 0) = spare := by
    let zero : Fin q := ⟨0,qpos⟩
    rw [sum_eq_single zero]
    · simp [zero]
    · intro i _ ne
      exact if_neg fun eq => ne (Fin.ext eq)
    · simp
  rw [one]
  dsimp [spare]
  omega

#print axioms burnsWithin_of_injective_ball_cover
#print axioms row_labels_injective_of_accounted
#print axioms exists_spine_targets

end GraphBurningProbe
