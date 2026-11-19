import BurningExceptionalStarSchedule
import BurningStarErrorOrdering
import BurningStarSurplusSelection

namespace GraphBurning.StarExtraction

open SimpleGraph Finset GraphBurningProbe GraphBurning.IntegerStar GraphBurning.ExceptionalCover
variable {V : Type*} {G : SimpleGraph V}

/-- The geometric data of a regular piece before its main rank is
chosen. -/
def UnrankedRegular (G : SimpleGraph V) (S : Set V) (w M t : ℕ) : Prop :=
  ∃ P : NearPiece G, P.extra=w ∧ S ⊆ P.support ∧ P.regular M t

/-- Start with an unordered family and an error budget instead of a
ranked star schedule. Choose the initial N eligible pieces, sort the
others, find minimum covers of all exceptional trees, and assign every
radius in the common burning schedule. -/
theorem burns_of_unordered_short_pairs {I J : Type*} [Fintype I] [Nonempty I] [Fintype J]
    (conn : G.Connected) {A : J → Type*} [∀ j, Fintype (A j)] (U : ∀ j, SimpleGraph (A j))
    (trees : ∀ j, (U j).IsTree) (f : ∀ j, U j →g G)
    (S : I → Set V) (w t : I → ℕ) (eligible : Finset I) {N n M a unused e shift C : ℕ}
    (size : Fintype.card I=N+n) (enough : N≤eligible.card) (many : ∀ i, 2≤w i)
    (count : ∑ j, number (U j) (M-shift)=e) (allowance : N+e≤shift)
    (sign : a=0 ∨ unused=0) (aN : a≤N)
    (arms : (∑ i, (w i+1))+e+unused=M+a)
    (every : ∀ x, (∃ i, x∈S i) ∨ ∃ j y, f j y=x)
    (initial : ∀ i∈eligible, ShortPairAt G (S i) (w i) M (M+unused-a) (t i) ∧
      2*N+3*t i+1≤M ∧ 2+3*t i+a≤unused+N)
    (regular : ∀ i, UnrankedRegular G (S i) (w i) M (t i))
    (rank : ∀ i, 2*(N+n+e)+2*t i ≤ M)
    (totalError : ∑ i, t i ≤ C*n) (maxError : ∀ i, 6*t i≤n)
    (earlySpace : 6*C+(a+e+1)≤unused+N) : BurnsWithin G M := by
  classical
  obtain ⟨ord,head,margin⟩ := order_after_selection eligible t size enough totalError maxError earlySpace
  let pick (j : ℕ) := if h : j<N+n then ord ⟨j,h⟩ else Classical.choice (inferInstance : Nonempty I)
  have picked (j : Fin (N+n)) : pick j=ord j := by simp [pick,j.isLt]
  have armEq : usedBefore (fun j => w (pick j)+1) (N+n) = ∑ i, (w i+1) := by
    rw [usedBefore,← Fin.sum_univ_eq_sum_range]
    simpa only [picked] using ord.sum_comp (fun i => w i+1)
  refine burns_short_pairs_with_exceptions conn U trees f (fun j => S (pick j)) (fun j => w (pick j))
    count allowance sign aN (show N≤N+n by omega) (fun j _ => many _) (armEq ▸ arms) ?_ ?_ ?_
  · intro x
    rcases every x with ⟨i,hi⟩ | other
    · refine Or.inl ⟨ord.symm i,?_⟩
      rwa [picked,ord.apply_symm_apply]
    · exact Or.inr other
  · intro i hi
    let j : Fin N := ⟨i,hi⟩
    have eq : pick i=ord (Fin.castAdd n j) := picked (Fin.castAdd n j)
    have chosen := initial _ (head j)
    rw [←eq] at chosen
    exact ⟨t (pick i),chosen.1,by have h := chosen.2.1; omega,chosen.2.2⟩
  · intro i hi after
    let j : Fin n := ⟨i-N,by omega⟩
    have index : (Fin.natAdd N j).val=i := by dsimp [j]; omega
    have eq : pick i=ord (Fin.natAdd N j) := by rw [←index]; exact picked _
    have budget := margin j
    rw [←eq] at budget
    obtain ⟨P,width,sub,model⟩ := regular (pick i)
    refine ⟨t (pick i),⟨P,width,sub,model,?_⟩,?_⟩
    · have h := rank (pick i)
      omega
    · have pos : N+j.val=i := index
      omega

end GraphBurning.StarExtraction
