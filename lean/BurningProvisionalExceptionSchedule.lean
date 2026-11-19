import BurningGrowingRankPruning
import BurningUnorderedStarFamily

open Finset SimpleGraph GraphBurningProbe GraphBurning.IntegerStar
open scoped Classical

namespace GraphBurning.StarExtraction
variable {V : Type*} {G : SimpleGraph V}

private def padded (w : ℕ → ℕ) (N e j : ℕ) := if j<N then w j else if j<N+e then 0 else w (j-e)

private theorem padded_prefix (w : ℕ → ℕ) (N e j : ℕ) :
    usedBefore (padded w N e) j=usedBefore w (j-min e (j-N)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [usedBefore_succ,ih]
    by_cases a : j<N
    · have l : j-min e (j-N)=j := by omega
      have t : j+1-min e (j+1-N)=j+1 := by omega
      simp [l,padded,a]
    by_cases b : j<N+e
    · have t : j+1-min e (j+1-N)=j-min e (j-N) := by omega
      simp [t,padded,a,b]
    · have l : j-min e (j-N)=j-e := by omega
      have t : j+1-min e (j+1-N)=j-e+1 := by omega
      simp [l,t,padded,a,b]

/-- Insert e provisional exception rows after the first N ordinary main
balls. Every other label is assigned in the increasing-error order of
the remaining stars. An unused low prefix of size s absorbs their errors. -/
theorem burns_with_provisional_rows (conn : G.Connected) (S X : ℕ → Set V) (w t : ℕ → ℕ)
    {q e M N s : ℕ} (Nq : N≤q) (many : ∀ j<q,2≤w j)
    (room : s+usedBefore (fun i => w i+1) q+e≤M)
    (cover : ∀ x,(∃ i : Fin q,x∈S i) ∨ ∃ i : Fin e,x∈X i)
    (special : ∀ j<e,∃ c : V,∀ x∈X j,G.dist c x ≤ M-(N+e))
    (model : ∀ j<q,UnrankedRegular G (S j) (w j) M (t j))
    (rank : ∀ j<q,2*(q+e)+2*t j≤M)
    (early : ∀ j<N,3*t j+1≤s+j) (late : ∀ j<q,N≤j → 3*t j+e+1≤s+j) : BurnsWithin G M := by
  let width := padded w N e
  let parts (i : ℕ) := if i<N then S i else if i<N+e then X (i-N) else S (i-e)
  have pre (i : ℕ) : usedBefore width i=usedBefore w (i-min e (i-N)) := padded_prefix w N e i
  have total : usedBefore width (q+e)=usedBefore w q := by rw [pre]; congr 1; omega
  have all (x : V) : ∃ i : Fin (q+e),x∈parts i := by
    rcases cover x with ⟨i,hi⟩|⟨j,hj⟩
    · by_cases first : i.val<N
      · exact ⟨⟨i.val,by omega⟩,by simpa [parts,first] using hi⟩
      · have ne : ¬i.val+e<N := by omega
        have out : ¬i.val+e<N+e := by omega
        exact ⟨⟨i.val+e,by omega⟩,by simpa [parts,ne,out] using hi⟩
    · have ne : ¬N+j.val<N := by omega
      have inside : N+j.val<N+e := by omega
      exact ⟨⟨N+j.val,by omega⟩,by simpa [parts,ne,inside] using hj⟩
  have count := usedBefore_arms w q
  apply burns_of_piece_rows conn width parts all (early:=Fin.elim0) (start:=s) (by omega)
    (by rw [total]; omega)
  intro i hi
  suffices hit : RowCover G (parts i) (M-(i+1)) (s+usedBefore width i) (width i) by
    obtain ⟨c,aux,cov⟩ := hit
    exact ⟨c,aux,fun x hx => Or.inr (cov x hx)⟩
  by_cases head : i<N
  · obtain ⟨P,sz,sub,reg⟩ := model i (by omega)
    have lower := usedBefore_lower w 2 i (fun j hj => many j (by omega))
    have budget : usedBefore width i=usedBefore w i := by rw [pre]; congr 1; omega
    simp only [parts,head,width,padded,if_pos,budget]
    obtain ⟨c,aux,cov⟩ := P.row conn (i:=i+1) (b:=s+usedBefore w i) reg
      (by have h := rank i (by omega); omega) (by have h := early i head; omega)
    rw [←sz]
    exact ⟨c,aux,fun x hx => cov x (sub hx)⟩
  by_cases exc : i<N+e
  · obtain ⟨c,cov⟩ := special (i-N) (by omega)
    simp only [parts,head,exc,if_false,if_true,width,padded]
    exact ⟨c,Fin.elim0,fun x hx => Or.inl ((cov x hx).trans (by omega))⟩
  · obtain ⟨P,sz,sub,reg⟩ := model (i-e) (by omega)
    have lower := usedBefore_lower w 2 (i-e) (fun j hj => many j (by omega))
    have budget : usedBefore width i=usedBefore w (i-e) := by rw [pre]; congr 1; omega
    simp only [parts,head,exc,if_false,width,padded]
    obtain ⟨c,aux,cov⟩ := P.row conn (i:=i+1) (b:=s+usedBefore width i) reg
      (by have h := rank (i-e) (by omega); omega) (by have h := late (i-e) (by omega) (by omega); omega)
    rw [←sz]
    exact ⟨c,aux,fun x hx => cov x (sub hx)⟩

/-- An unordered set of remaining regular stars can absorb the exceptions
with a low prefix of 6C+1 unused labels, regardless of their number e.
At least e ordinary starts are required before the inserted block. -/
theorem burns_with_provisional_cover {I : Type*} [Fintype I] [Nonempty I] (conn : G.Connected)
    (S : I → Set V) (w t : I → ℕ) (X : ℕ → Set V) {e M N s C : ℕ}
    (Nq : N≤Fintype.card I) (many : ∀ j,2≤w j)
    (room : s+(∑ i,(w i+1))+e≤M)
    (cover : ∀ x,(∃ i,x∈S i) ∨ ∃ j : Fin e,x∈X j)
    (special : ∀ j<e,∃ c : V,∀ x∈X j,G.dist c x ≤ M-(N+e))
    (model : ∀ j,UnrankedRegular G (S j) (w j) M (t j))
    (rank : ∀ j,2*(Fintype.card I+e)+2*t j≤M)
    (sumError : ∑ j,t j≤C*Fintype.card I) (maxError : ∀ j,6*t j+2*e≤Fintype.card I)
    (space : 6*C+1≤s) (delay : e≤N) : BurnsWithin G M := by
  classical
  let q := Fintype.card I
  let e₀ := (Fintype.equivFin I).symm
  let ord := (Tuple.sort (t ∘ e₀)).trans e₀
  let pick (j : ℕ) := if h : j<q then ord ⟨j,h⟩ else Classical.choice (inferInstance : Nonempty I)
  have good (j : Fin q) : pick j=ord j := by simp [pick,j.isLt]
  have total : ∑ i : Fin q,t (ord i) ≤ C*q := (ord.sum_comp t).trans_le sumError
  have sorted : Monotone (fun i : Fin q => t (ord i)) := Tuple.monotone_sort (t ∘ e₀)
  have ar : usedBefore (fun j => w (pick j)+1) q=∑ i,(w i+1) := by
    rw [usedBefore,←Fin.sum_univ_eq_sum_range]
    simpa only [good] using ord.sum_comp (fun i => w i+1)
  have margin (j : ℕ) (inside : j<q) (d : ℕ) (de : d≤e) (dj : d≤j) :
      3*t (pick j)+d+1≤s+j := by
    by_cases first : 2*j≤q
    · let i : Fin q := ⟨j,inside⟩
      have val := first_half_error _ sorted total i first
      have eq : pick j=ord i := by simpa only [i] using good i
      rw [eq]
      omega
    · have small := maxError (pick j)
      change 6*t (pick j)+2*e≤q at small
      omega
  refine burns_with_provisional_rows conn (fun j => S (pick j)) X (fun j => w (pick j)) (fun j => t (pick j))
    Nq (fun j _ => many _) (ar ▸ room) ?_ special (fun j _ => model _) (fun j _ => rank _)
    (fun j hj => by simpa using margin j (by omega) 0 (Nat.zero_le _) (Nat.zero_le _))
    (fun j hj after => margin j hj e le_rfl (delay.trans after))
  intro x
  rcases cover x with ⟨i,hi⟩|h
  · exact Or.inl ⟨ord.symm i,by rwa [good,ord.apply_symm_apply]⟩
  · exact Or.inr h

#print axioms burns_with_provisional_cover
end GraphBurning.StarExtraction
