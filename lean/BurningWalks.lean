import Lean.Elab.Tactic.Omega

namespace GraphBurning

universe u
variable {V : Type u} {R S : V → V → Prop}

inductive Walk (R : V → V → Prop) : Nat → V → V → Prop where
  | nil (x : V) : Walk R 0 x x
  | snoc {n : Nat} {x y z : V} : Walk R n x y → R y z → Walk R (n+1) x z

def Within (R : V → V → Prop) (r : Nat) (x y : V) : Prop :=
  ∃ n, n ≤ r ∧ Walk R n x y

def BurnsWithin (R : V → V → Prop) (k : Nat) : Prop :=
  ∃ centers : Fin k → V, ∀ v, ∃ i : Fin k, Within R i.val (centers i) v

theorem Walk.mono {n : Nat} {x y : V} (h : ∀ u v, R u v → S u v)
    (p : Walk R n x y) : Walk S n x y := by
  induction p with
  | nil => exact .nil _
  | snoc _ edge ih => exact .snoc ih (h _ _ edge)

theorem cover_mono {k : Nat} (h : ∀ u v, R u v → S u v)
    (cover : BurnsWithin R k) : BurnsWithin S k := by
  obtain ⟨centers, hit⟩ := cover
  refine ⟨centers, fun v => ?_⟩
  obtain ⟨i, n, hn, p⟩ := hit v
  exact ⟨i,n,hn,p.mono h⟩

private theorem Walk.prepend {n : Nat} {w x y : V} (edge : R w x)
    (p : Walk R n x y) : Walk R (n+1) w y := by
  induction p with
  | nil => exact .snoc (.nil _) edge
  | snoc _ last ih => exact .snoc (ih edge) last

theorem Walk.reverse {n : Nat} {x y : V} (symm : ∀ u v, R u v → R v u)
    (p : Walk R n x y) : Walk R n y x := by
  induction p with
  | nil => exact .nil _
  | snoc _ last ih => exact Walk.prepend (symm _ _ last) ih

private theorem walk_segment (w : Nat → V) {n : Nat}
    (edge : ∀ j, j < n → R (w j) (w (j+1))) (i d : Nat)
    (bound : i+d ≤ n) : Walk R d (w i) (w (i+d)) := by
  induction d with
  | zero => exact .nil _
  | succ d ih =>
    exact .snoc (ih (by omega)) (edge (i+d) (by omega))

/-- A walk of at most 2r steps has a visited vertex within r steps of every visit. -/
theorem walk_midpoint_covers (symm : ∀ u v, R u v → R v u) (w : Nat → V)
    {n r : Nat} (edge : ∀ j, j < n → R (w j) (w (j+1))) (hn : n ≤ 2*r) :
    ∃ m, m ≤ n ∧ ∀ j, j ≤ n → Within R r (w m) (w j) := by
  let m := min r n
  have hm : m ≤ n := Nat.min_le_right _ _
  have hmr : m ≤ r := Nat.min_le_left _ _
  refine ⟨m, hm, fun j hj => ?_⟩
  by_cases h : j ≤ m
  · have e : j + (m-j) = m := by omega
    have p := walk_segment w edge j (m-j) (by omega)
    rw [e] at p
    exact ⟨m-j, by omega, p.reverse symm⟩
  · have e : m + (j-m) = j := by omega
    have p := walk_segment w edge m (j-m) (by omega)
    rw [e] at p
    exact ⟨j-m, by dsimp [m]; omega, p⟩

#print axioms cover_mono
#print axioms walk_midpoint_covers
end GraphBurning
