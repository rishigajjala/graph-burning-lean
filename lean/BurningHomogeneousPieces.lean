import BurningIntegerStarSchedule

namespace GraphBurning.IntegerStar

open SimpleGraph Finset GraphBurningProbe RootedLimb
universe u
variable {V : Type u} {G : SimpleGraph V}

/-- A family of finite rooted limbs with the same hub in the ambient
graph. The first arm will be a limb of minimum height. -/
structure HubPiece (G : SimpleGraph V) where
  extra : ℕ
  Arm : Fin (extra+1) → Type u
  finite : ∀ j, Fintype (Arm j)
  graph : ∀ j, SimpleGraph (Arm j)
  tree : ∀ j, (graph j).IsTree
  root : ∀ j, Arm j
  attach : ∀ j, graph j →g G
  hub : V
  common : ∀ j, attach j (root j) = hub

namespace HubPiece

variable (P : HubPiece G)
instance (j : Fin (P.extra+1)) : Fintype (P.Arm j) := P.finite j

def support : Set V := {x | ∃ j y, P.attach j y = x}

def minimumFirst : Prop := ∀ j, branchHeight (P.graph 0) (P.root 0) ≤ branchHeight (P.graph j) (P.root j)

def bounded (K : ℕ) : Prop := ∀ j, (P.graph j).edgeSet.ncard ≤ K

private theorem mapBound (j : Fin (P.extra+1)) (x y : P.Arm j) :
    G.dist (P.attach j x) (P.attach j y) ≤ (P.graph j).dist x y := by
  obtain ⟨p,_,len⟩ := (P.tree j).connected.exists_path_of_dist x y
  simpa only [Walk.length_map,len] using SimpleGraph.dist_le (p.map (P.attach j))

theorem hub_covers {K R : ℕ} (size : P.bounded K) (enough : K ≤ R) :
    ∀ x ∈ P.support, G.dist P.hub x ≤ R := by
  rintro _ ⟨j,y,rfl⟩
  have h := P.mapBound j (P.root j) y
  rw [P.common] at h
  exact h.trans (((dist_le_branchHeight _ _ _).trans (branchHeight_le_edges (P.tree j) _)).trans
    ((size j).trans enough))

end HubPiece

/-- A row of the integer schedule with main radius R and n consecutive
auxiliary labels beginning at b. -/
def RowCover (G : SimpleGraph V) (S : Set V) (R b n : ℕ) : Prop :=
  ∃ c : V, ∃ aux : Fin n → V, ∀ x ∈ S, G.dist c x ≤ R ∨ ∃ j, G.dist (aux j) x ≤ b+j.val

/-- One distinguished vertex of a row can instead be covered by label zero. -/
def RowRepair (G : SimpleGraph V) (S : Set V) (R b n : ℕ) : Prop :=
  ∃ z c : V, ∃ aux : Fin n → V, ∀ x ∈ S, x=z ∨ G.dist c x ≤ R ∨ ∃ j, G.dist (aux j) x ≤ b+j.val

theorem HubPiece.row (P : HubPiece G) (conn : G.Connected) {K R b : ℕ}
    (minHeight : P.minimumFirst) (size : P.bounded K) (room : K ≤ 2*R)
    (firstLabel : K-R ≤ b) : RowCover G P.support R b P.extra := by
  obtain ⟨c,aux,_,main,cover⟩ := common_hub_cover conn P.graph P.tree P.root P.attach
    P.hub P.common 0 R minHeight ((size 0).trans room)
  refine ⟨c,fun j => aux j.succ,?_⟩
  rintro _ ⟨j,y,rfl⟩
  revert y
  refine Fin.cases (fun y => Or.inl (main y)) (fun k y => ?_) j
  rcases cover k.succ y with hit | hit
  · exact Or.inl hit
  · exact Or.inr ⟨k,hit.trans (by have bound := size k.succ; omega)⟩

theorem HubPiece.repaired_row (P : HubPiece G) (conn : G.Connected) {K R b : ℕ}
    (minHeight : P.minimumFirst) (size : P.bounded K) (room : K ≤ 2*R)
    (hasExtra : 0 < P.extra) (positive : 1 ≤ K-R) (firstLabel : K-R ≤ b+1) :
    RowRepair G P.support R b P.extra := by
  let k₀ : Fin P.extra := ⟨0,hasExtra⟩
  let j₀ := k₀.succ
  let H := branchHeight (P.graph 0) (P.root 0)
  obtain ⟨c,aux,shift,main,covers⟩ := common_hub_cover conn P.graph P.tree P.root P.attach
    P.hub P.common 0 R minHeight ((size 0).trans room)
  obtain ⟨c₀,z,repair⟩ := auxiliary_zero_repair (P.tree j₀) (P.root j₀)
    (R := R) (minHeight j₀) (size j₀) positive
  let aux' (k : Fin P.extra) := if k=k₀ then P.attach j₀ c₀ else aux k.succ
  refine ⟨P.attach j₀ z,c,aux',?_⟩
  rintro _ ⟨j,y,rfl⟩
  revert y
  refine Fin.cases (fun y => Or.inr (Or.inl (main y))) (fun k y => ?_) j
  by_cases special : k=k₀
  · subst k
    by_cases outside : R-(H-R) < (P.graph j₀).dist (P.root j₀) y
    · rcases repair y outside with h | rfl
      · refine Or.inr <| Or.inr ⟨k₀,?_⟩
        have h' := (P.mapBound j₀ c₀ y).trans h
        change G.dist (aux' k₀) (P.attach j₀ y) ≤ b+0
        rw [show aux' k₀ = P.attach j₀ c₀ by simp [aux'],Nat.add_zero]
        exact h'.trans (by omega)
      · exact Or.inl rfl
    · refine Or.inr <| Or.inl ?_
      have bound := P.mapBound j₀ (P.root j₀) y
      rw [P.common] at bound
      have short : H ≤ 2*R := (branchHeight_le_edges (P.tree 0) _).trans ((size 0).trans room)
      exact covered_through_hub conn shift (by omega) (bound.trans (by omega))
  · rcases covers k.succ y with h | h
    · exact Or.inr (Or.inl h)
    · refine Or.inr <| Or.inr ⟨k,?_⟩
      rw [show aux' k=aux k.succ by simp [aux',special]]
      have kpos : 0 < k.val := by
        by_contra! zero
        exact special (Fin.ext (show k.val=0 by omega))
      exact h.trans (by have bound := size k.succ; omega)

end GraphBurning.IntegerStar
