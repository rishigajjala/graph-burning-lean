import BurningMiddleCapacity

namespace GraphBurning.IntervalCover

open Finset

/-- A bound for the number of missing arms, independent of the number
of rounds. D measures the reciprocal linear density of non-main arms,
K the linear error in the outside length, and s the total label shift. -/
def missingLimit (D K s : ℕ) := K+2*D*(K+2*s)+s

theorem enough_middle_capacity {J : Type*} [Fintype J] {M p q m L e D K : ℕ}
    (positive : 0<M) (width : 2*q≤p) (missing : p+m=M)
    (density : M≤D*(p-2*q)) (enough : missingLimit D K (L+e)<m)
    (E h : J→ℕ) (outside : (∑ i,E i)≤(m+K)*M)
    (long : ∀ i,8*D*M≤E i) (defect : ∀ i,h i≤M) :
    (∑ i,(E i+h i+1+2*M)) ≤ ∑ r∈Ico (L+(p-q)) (M-(q+e)),(2*r+1) := by
  let N := Fintype.card J
  have count : 8*D*N≤m+K := by
    have a := sum_le_sum (s := univ) (fun i _ => long i)
    have len : N*(8*D*M)≤(m+K)*M := by simpa [N] using a.trans outside
    apply Nat.le_of_mul_le_mul_right _ positive
    calc (8*D*N)*M = N*(8*D*M) := by ring
         _ ≤ _ := len
  have threshold := enough
  unfold missingLimit at threshold
  have k : D*(K+2*(L+e)+4*N)≤m := by
    have eqn : 2*(D*(K+2*(L+e)+4*N))=2*D*(K+2*(L+e))+8*D*N := by ring
    omega
  have margin : (K+2*(L+e)+4*N)*M≤m*(p-2*q) := calc
    _ ≤ (K+2*(L+e)+4*N)*(D*(p-2*q)) := Nat.mul_le_mul_left _ density
    _ = D*(K+2*(L+e)+4*N)*(p-2*q) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ k
  have cap := middle_capacity width missing (show L+p+e≤M by omega)
  have total : (∑ i,(E i+h i+1+2*M)) ≤ (m+K)*M+4*N*M := by
    have per (i : J) : E i+h i+1+2*M≤E i+4*M := by have h := defect i; omega
    apply (sum_le_sum (s := univ) (fun i _ => per i)).trans
    rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
    change (∑ i,E i)+N*(4*M)≤_
    nlinarith only [outside]
  apply total.trans
  have calcEq : (m+K)*M+4*N*M+2*M*(L+e)=m*M+(K+2*(L+e)+4*N)*M := by ring
  rw [Nat.mul_add] at cap
  omega

end GraphBurning.IntervalCover
