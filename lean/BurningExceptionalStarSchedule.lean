import BurningExceptionalCover
import BurningDirectShortPair

namespace GraphBurning.ExceptionalCover

open SimpleGraph Finset GraphBurningProbe GraphBurning.IntegerStar GraphBurning.RootedLimb
variable {V : Type*} {T : SimpleGraph V}

/-- A newly exceptional piece whose main ball covers its core and two
limbs needs at most p−1 equal-radius balls. This uses the actual piece
tree and the actual number of selected centers. -/
theorem two_limbs_save_ball [Fintype V] (P : NearPiece T)
    (two : 0<P.extra) (all : ∀ x, x∈P.support) (R : ℕ) (c : V)
    (core : ∀ x∈P.core, T.dist c x≤R)
    (pair : ∀ (j : Fin (P.extra+1)), j.val < 2 → ∀ x, T.dist c (P.attach j x)≤R)
    (small : ∀ j, (P.graph j).edgeSet.ncard ≤ 2*R) : number T R ≤ P.extra := by
  classical
  have chooseCenter (j : Fin (P.extra+1)) : ∃ a : V, ∀ x, T.dist a (P.attach j x)≤R := by
    obtain ⟨a,_,hit⟩ := main_center (P.tree j) (P.root j) R (small j)
    refine ⟨P.attach j a,fun x => ?_⟩
    obtain ⟨p,_,len⟩ := (P.tree j).connected.exists_path_of_dist a x
    have h := SimpleGraph.dist_le (p.map (P.attach j))
    rw [Walk.length_map,len] at h
    exact h.trans (hit x)
  choose a hit using chooseCenter
  let other (k : Fin (P.extra-1)) : Fin (P.extra+1) := ⟨k.val+2,by omega⟩
  let D := (univ : Finset (Fin (P.extra-1))).image (fun k => a (other k))
  have cover : ∀ x, ∃ z∈insert c D, T.dist z x≤R := by
    intro x
    rcases all x with h | ⟨j,y,rfl⟩
    · exact ⟨c,mem_insert_self ..,core _ h⟩
    by_cases selected : j.val<2
    · exact ⟨c,mem_insert_self ..,pair j selected y⟩
    · let k : Fin (P.extra-1) := ⟨j.val-2,by omega⟩
      have eq : other k=j := Fin.ext (by dsimp [other,k]; omega)
      refine ⟨a j,mem_insert_of_mem ?_,hit j y⟩
      exact mem_image.mpr ⟨k,mem_univ _,congrArg a eq⟩
  have card := card_image_le (s := (univ : Finset (Fin (P.extra-1)))) (f := fun k => a (other k))
  change D.card ≤ _ at card
  simp only [card_univ,Fintype.card_fin] at card
  exact (number_le T R _ cover).trans ((card_insert_le ..).trans (by omega))

/-- The newly exceptional pieces have an explicit linear surplus.
If their length is within M/4 below pM and a ball covers two limbs,
then E≥eM+3M/4, where e is the genuine equal-radius covering number. -/
theorem new_exception_strict [Fintype V] (P : NearPiece T)
    (two : 0<P.extra) (all : ∀ x, x∈P.support) {M R : ℕ} (c : V)
    (core : ∀ x∈P.core, T.dist c x≤R)
    (pair : ∀ (j : Fin (P.extra+1)), j.val < 2 → ∀ x, T.dist c (P.attach j x)≤R)
    (small : ∀ j, (P.graph j).edgeSet.ncard ≤ 2*R)
    (length : 4*((P.extra+1)*M) ≤ 4*T.edgeSet.ncard+M) :
    4*(number T R*M)+3*M ≤ 4*T.edgeSet.ncard := by
  have bound := two_limbs_save_ball P two all R c core pair small
  have scaled := Nat.mul_le_mul_right M bound
  rw [show (P.extra+1)*M=P.extra*M+M by simp [Nat.add_mul]] at length
  omega

/-- The short-pair alternative accepts a finite family of actual
exceptional trees. Minimum local covers produce their assigned labels
automatically whenever the global high-label allowance covers the
initial N ranks and all e exceptional balls. -/
theorem burns_short_pairs_with_exceptions {W J : Type*} [Fintype J] {G : SimpleGraph W}
    (conn : G.Connected) {A : J → Type*} [∀ j, Fintype (A j)] (U : ∀ j, SimpleGraph (A j))
    (tree : ∀ j, (U j).IsTree) (f : ∀ j, U j →g G)
    (S : ℕ → Set W) (w : ℕ → ℕ) {q M a unused N e shift : ℕ}
    (count : ∑ j, number (U j) (M-shift)=e) (allowance : N+e≤shift)
    (sign : a=0 ∨ unused=0) (aN : a≤N) (Nq : N≤q) (many : ∀ i<q, 2≤w i)
    (arms : usedBefore (fun i => w i+1) q+e+unused=M+a)
    (every : ∀ x, (∃ i : Fin q, x∈S i) ∨ ∃ j y, f j y=x)
    (initial : ∀ i<N, ∃ t, ShortPairAt G (S i) (w i) M (M+unused-a) t ∧
      2*(i+1)+3*t+1≤M ∧ 2+3*t+a≤unused+N)
    (regular : ∀ (i : ℕ), i < q → N ≤ i → ∃ t,
      RegularAt G (S i) (w i) M (i+e+1) t ∧ 3*t+a+e+1≤unused+i) : BurnsWithin G M := by
  obtain ⟨X,covered,labels⟩ := exceptional_blocks U tree f count allowance
  apply burns_short_pair_family conn S X w sign aN Nq many arms _ initial labels regular
  intro x
  rcases every x with h | ⟨j,y,rfl⟩
  · exact Or.inl h
  · exact Or.inr (covered j y)

end GraphBurning.ExceptionalCover
