import BurningHomogeneousSchedule

namespace GraphBurning.IntegerStar

open SimpleGraph Finset GraphBurningProbe RootedLimb
universe u
variable {V : Type u} {G : SimpleGraph V}

/-- A piece whose finite rooted limbs attach to a small central set. -/
structure NearPiece (G : SimpleGraph V) where
  extra : ℕ
  Arm : Fin (extra+1) → Type u
  finite : ∀ j, Fintype (Arm j)
  graph : ∀ j, SimpleGraph (Arm j)
  tree : ∀ j, (graph j).IsTree
  root : ∀ j, Arm j
  attach : ∀ j, graph j →g G
  core : Set V
  rootCore : ∀ j, attach j (root j) ∈ core

namespace NearPiece

variable (P : NearPiece G)
instance (j : Fin (P.extra+1)) : Fintype (P.Arm j) := P.finite j

def support : Set V := P.core ∪ {x | ∃ j y, P.attach j y = x}

def regular (M t : ℕ) : Prop :=
  (∀ x ∈ P.core, G.dist (P.attach 0 (P.root 0)) x ≤ t) ∧
  (∀ j, (P.graph j).edgeSet.ncard ≤ M+t) ∧
  ∀ j, M ≤ branchHeight (P.graph j) (P.root j)+t

theorem row (conn : G.Connected) {M i t b : ℕ} (regular : P.regular M t)
    (rank : 2*i+2*t ≤ M) (budget : i+3*t ≤ b) :
    RowCover G P.support (M-i) b P.extra := by
  obtain ⟨c,aux,_,central,main,covers⟩ := near_star_cover conn P.graph P.tree P.root P.attach
    0 P.core rank P.rootCore regular.1 regular.2.1 regular.2.2
  refine ⟨c,fun k => aux k.succ,?_⟩
  intro x hx
  rcases hx with centralHit | ⟨j,y,rfl⟩
  · exact Or.inl (central x centralHit)
  · revert y
    refine Fin.cases (fun y => Or.inl (main y)) (fun k y => ?_) j
    rcases covers k.succ y with hit | hit
    · exact Or.inl hit
    · exact Or.inr ⟨k,hit.trans (by omega)⟩

end NearPiece

/-- A geometric homogeneous model covers the indicated vertices using
one main arm and w other arms, each with at most K edges. -/
def HomogeneousAt (G : SimpleGraph V) (S : Set V) (w K : ℕ) : Prop :=
  ∃ P : HubPiece G, P.extra=w ∧ S ⊆ P.support ∧ P.minimumFirst ∧ P.bounded K

/-- Geometric near-star data for a row of rank i with error t. -/
def RegularAt (G : SimpleGraph V) (S : Set V) (w M i t : ℕ) : Prop :=
  ∃ P : NearPiece G, P.extra=w ∧ S ⊆ P.support ∧ P.regular M t ∧ 2*i+2*t ≤ M

theorem HomogeneousAt.row {S : Set V} {w K R b : ℕ}
    (p : HomogeneousAt G S w K) (conn : G.Connected) (cap : K ≤ 2*R)
    (low : K-R ≤ b) : RowCover G S R b w := by
  obtain ⟨P,rfl,sub,minHeight,size⟩ := p
  obtain ⟨c,aux,cover⟩ := P.row conn minHeight size cap low
  exact ⟨c,aux,fun x hx => cover x (sub hx)⟩

theorem RegularAt.row {S : Set V} {w M i t b : ℕ}
    (p : RegularAt G S w M i t) (conn : G.Connected)
    (low : i+3*t ≤ b) : RowCover G S (M-i) b w := by
  obtain ⟨P,rfl,sub,regular,cap⟩ := p
  obtain ⟨c,aux,cover⟩ := P.row conn regular cap low
  exact ⟨c,aux,fun x hx => cover x (sub hx)⟩

/-- Positive excess with a homogeneous beginning and arbitrary
near-star pieces once the accumulated labels cover their errors. -/
theorem burns_mixed_positive (conn : G.Connected) (S : ℕ → Set V) (w : ℕ → ℕ)
    {q M a : ℕ} (apos : 0<a) (aq : a≤q)
    (covers : ∀ x, ∃ i : Fin q, x ∈ S i)
    (many : ∀ i<q, 2 ≤ w i) (arms : usedBefore (fun i => w i+1) q=M+a)
    (beginning : ∀ i<a, HomogeneousAt G (S i) (w i) (M-a))
    (tail : ∀ (i : ℕ), i < q → a ≤ i → HomogeneousAt G (S i) (w i) (M-a) ∨
      ∃ t, RegularAt G (S i) (w i) M (i+1) t ∧ 3*t+2*a ≤ i) : BurnsWithin G M := by
  let width := fun i => if i<a then 0 else w i
  have total := (usedBefore_arms w q).symm.trans arms
  have count := usedBefore_lower w 2 q many
  obtain ⟨saved,_⟩ := omitted_bounds w a q many
  change usedBefore width q+2*min a q ≤ usedBefore w q at saved
  rw [min_eq_left aq] at saved
  refine burns_of_piece_rows conn width S covers (low := 0) Fin.elim0 (start := 1) (by omega) (by omega) ?_
  intro i hi
  by_cases early : i<a
  · obtain ⟨P,_,sub,_,size⟩ := beginning i early
    have h := P.hub_covers size (show M-a ≤ M-(i+1) by omega)
    exact ⟨P.hub,fun _ => P.hub,fun x hx => Or.inr (Or.inl (h x (sub hx)))⟩
  · obtain ⟨_,growth⟩ := omitted_bounds w a i (fun j hj => many j (by omega))
    change 2*(i-a) ≤ usedBefore width i at growth
    have cover : RowCover G (S i) (M-(i+1)) (1+usedBefore width i) (w i) := by
      rcases tail i hi (by omega) with H | ⟨t,H,small⟩
      · exact H.row conn (by omega) (by omega)
      · exact H.row conn (by omega)
    obtain ⟨c,aux,hit⟩ := cover
    rw [show width i=w i by simp [width,early]]
    exact ⟨c,aux,fun x hx => Or.inr (hit x hx)⟩

/-- Negative excess with a radius-zero repair on the first homogeneous
piece and a mixed homogeneous and near-star tail. -/
theorem burns_mixed_negative (conn : G.Connected) (S : ℕ → Set V) (w : ℕ → ℕ)
    {q M d : ℕ} (dpos : 0<d) (qpos : 0<q)
    (covers : ∀ x, ∃ i : Fin q, x ∈ S i)
    (many : ∀ i<q, 2 ≤ w i) (arms : usedBefore (fun i => w i+1) q+d=M)
    (beginning : HomogeneousAt G (S 0) (w 0) (M+d))
    (tail : ∀ (i : ℕ), i < q → 0 < i → HomogeneousAt G (S i) (w i) (M+d) ∨
      ∃ t, RegularAt G (S i) (w i) M (i+1) t ∧ 3*t+1 ≤ d+i) : BurnsWithin G M := by
  have total : usedBefore w q+q+d=M := by rwa [← usedBefore_arms]
  have count := usedBefore_lower w 2 q many
  have first : RowRepair G (S 0) (M-(0+1)) d (w 0) := by
    obtain ⟨P,e,sub,minHeight,size⟩ := beginning
    have has := many 0 qpos
    obtain ⟨z,c,aux,cover⟩ := P.repaired_row conn minHeight size (by omega) (by omega)
      (show 1 ≤ M+d-(M-(0+1)) by omega) (show M+d-(M-(0+1)) ≤ d+1 by omega)
    rw [← e]
    exact ⟨z,c,aux,fun x hx => cover x (sub hx)⟩
  obtain ⟨z,c₀,aux₀,first⟩ := first
  refine burns_of_piece_rows conn w S covers (low := 1) (fun _ => z) (start := d) (by omega) (by omega) ?_
  intro i hi
  by_cases init : i=0
  · subst i
    refine ⟨c₀,aux₀,fun x hx => ?_⟩
    rcases first x hx with rfl | h
    · exact Or.inl ⟨0,by simp⟩
    · exact Or.inr (by simpa using h)
  · have grow := usedBefore_lower w 2 i (fun j hj => many j (by omega))
    have cover : RowCover G (S i) (M-(i+1)) (d+usedBefore w i) (w i) := by
      rcases tail i hi (by omega) with H | ⟨t,H,small⟩
      · exact H.row conn (by omega) (by omega)
      · exact H.row conn (by omega)
    obtain ⟨c,aux,h⟩ := cover
    exact ⟨c,aux,fun x hx => Or.inr (h x hx)⟩

/-- Balanced arm count. The special first piece uses auxiliary labels
starting at zero. Later pieces can use homogeneous or near-star geometry. -/
theorem burns_mixed_balanced (conn : G.Connected) (S : ℕ → Set V) (w : ℕ → ℕ)
    {q M : ℕ} (covers : ∀ x, ∃ i : Fin q, x ∈ S i)
    (many : ∀ i<q, 2 ≤ w i) (arms : usedBefore (fun i => w i+1) q=M)
    (first : RowCover G (S 0) (M-1) 0 (w 0))
    (tail : ∀ (i : ℕ), i < q → 0 < i → HomogeneousAt G (S i) (w i) M ∨
      ∃ t, RegularAt G (S i) (w i) M (i+1) t ∧ 3*t+1 ≤ i) : BurnsWithin G M := by
  have total := (usedBefore_arms w q).symm.trans arms
  have count := usedBefore_lower w 2 q many
  refine burns_of_piece_rows conn w S covers (low := 0) Fin.elim0 (start := 0) (by omega) (by omega) ?_
  intro i hi
  have grow := usedBefore_lower w 2 i (fun j hj => many j (by omega))
  have cover : RowCover G (S i) (M-(i+1)) (0+usedBefore w i) (w i) := by
    rcases Nat.eq_zero_or_pos i with rfl | pos
    · simpa using first
    · rcases tail i hi pos with H | ⟨t,H,small⟩
      · exact H.row conn (by omega) (by omega)
      · exact H.row conn (by omega)
  obtain ⟨c,aux,h⟩ := cover
  exact ⟨c,aux,fun x hx => Or.inr (h x hx)⟩

end GraphBurning.IntegerStar
