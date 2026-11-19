import BurningOriginalExceptionGap

open SimpleGraph Finset GraphBurning.IntegerStar GraphBurning.GraphStarStability
open scoped Classical

namespace GraphBurning.ExceptionalCover
universe u

/-- Choose one positive error tolerance for all the finitely many potential
coarse star counts. It can be decreased to meet further scheduling bounds. -/
theorem uniform_coarse_scales (B : ℕ) : ∃ ε : ℝ,0<ε ∧ ε≤1 ∧
    ∀ p : ℕ,3≤p → p≤B → ∃ s : Scales (p:ℝ),50*((p:ℝ)+1)^2*ε≤s.error := by
  induction B with
  | zero => exact ⟨1,zero_lt_one,le_rfl,fun p hp le => by omega⟩
  | succ B ih =>
    obtain ⟨ε,ep,e1,all⟩ := ih
    by_cases big : 3≤B+1
    · obtain ⟨s⟩ := scales_exist (p:=((B+1:ℕ):ℝ)) (by exact_mod_cast big)
      let F := 50*((((B+1:ℕ):ℝ))+1)^2
      have fp : 0<F := by dsimp [F]; positivity
      let δ := min ε (s.error/F)
      have small : δ≤ε := min_le_left _ _
      refine ⟨δ,lt_min ep (div_pos s.error_pos fp),small.trans e1,?_⟩
      intro p hp cap
      rcases Nat.lt_or_eq_of_le cap with prev|rfl
      · obtain ⟨t,good⟩ := all p hp (by omega)
        exact ⟨t,(mul_le_mul_of_nonneg_left small (by positivity)).trans good⟩
      · refine ⟨s,?_⟩
        change F*δ≤s.error
        rw [mul_comm]
        exact (le_div_iff₀ fp).mp (min_le_right _ _)
    · exact ⟨ε,ep,e1,fun p hp cap => False.elim (by omega)⟩

/-- A newly exceptional piece carries an actual two-limb main ball.
The regularity bound supplies a single remaining ball on each other limb. -/
def NewlyExceptional {V : Type u} [Fintype V] (T : SimpleGraph V) (M R : ℕ) : Prop :=
  ∃ (P : NearPiece T) (t : ℕ) (c : V), 0<P.extra ∧ P.support=Set.univ ∧ P.regular M t ∧ M+t≤2*R ∧
    (∀ x∈P.core,T.dist c x≤R) ∧
    (∀ j : Fin (P.extra+1),j.val<2 → ∀ x,T.dist c (P.attach j x)≤R) ∧
    4*((P.extra+1)*M) ≤ 4*T.edgeSet.ncard+M

theorem NewlyExceptional.gap {V : Type u} [Fintype V] {T : SimpleGraph V} {M R : ℕ}
    (h : NewlyExceptional T M R) :
    (number T R:ℝ)*M+3*(M:ℝ)/4 ≤ (T.edgeSet.ncard:ℝ) := by
  obtain ⟨P,t,c,two,all,reg,space,core,pair,len⟩ := h
  have actual := new_exception_strict P two (fun x => all ▸ Set.mem_univ x) c core pair
    (fun j => (reg.2.1 j).trans space) len
  have cast : 4*((number T R:ℝ)*M)+3*M ≤ 4*(T.edgeSet.ncard:ℝ) := by exact_mod_cast actual
  linarith

/-- One finite estimate for the actual mixed exceptional family after
the radius shift. The common gap is εM/4 per exceptional piece. -/
theorem family_gap {J : Type*} [Fintype J] {V : J → Type u} [∀ j,Fintype (V j)]
    (T : ∀ j,SimpleGraph (V j)) (ht : ∀ j,(T j).IsTree)
    {n M shift B H : ℕ} {ε : ℝ} (np : 0<n) (nM : n≤M) (closeScale : M≤2*n)
    (ep : 0<ε) (e1 : ε≤1) (width : max 1 (2*H)≤B)
    (shift_small : (B:ℝ)*shift ≤ ε*n/2) (change_small : (B:ℝ)*(M-n:ℕ) ≤ ε*n/2)
    (kind : ∀ j, ((3*M≤(T j).edgeSet.ncard ∧ (T j).edgeSet.ncard≤H*M) ∧
      ∀ p,3≤p → p≤B → ¬Nonempty (CoarsePacking (T j) n p ε)) ∨ NewlyExceptional (T j) M (M-shift)) :
    ((∑ j,number (T j) (M-shift) : ℕ):ℝ)*M+(Fintype.card J:ℝ)*(ε*M/4) ≤
      ∑ j,((T j).edgeSet.ncard:ℝ) := by
  let R := M-shift
  have one : 1≤B := (le_max_left 1 _).trans width
  have bs : (shift:ℝ)≤(B:ℝ)*shift := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (show (1:ℝ)≤B by exact_mod_cast one)
      (Nat.cast_nonneg shift : (0:ℝ)≤shift)
  have tol : ε*n≤n := by simpa only [one_mul] using mul_le_mul_of_nonneg_right e1 (Nat.cast_nonneg n : (0:ℝ)≤n)
  have sh : 2*shift≤n := by exact_mod_cast (show 2*(shift:ℝ)≤n by linarith)
  have rp : 0<R := by dsimp [R]; omega
  have half : M≤2*R := by dsimp [R]; omega
  have each (j : J) : (number (T j) R:ℝ)*M+ε*M/4≤((T j).edgeSet.ncard:ℝ) := by
    rcases kind j with ⟨⟨long,cap⟩,old⟩|new
    · exact original_exception_gap (ht j) np nM closeScale ep e1
        ((number_le_twice_length_bound (ht j) rp half cap).trans width) shift_small change_small long old
    · have gain := new.gap
      change (number (T j) R:ℝ)*M+3*(M:ℝ)/4≤((T j).edgeSet.ncard:ℝ) at gain
      have mm := mul_le_mul_of_nonneg_right e1 (Nat.cast_nonneg M : (0:ℝ)≤M)
      linarith [Nat.cast_nonneg M (α:=ℝ)]
  have summed := sum_le_sum (fun j (_ : j∈(univ : Finset J)) => each j)
  simpa only [sum_add_distrib,←sum_mul,←Nat.cast_sum,sum_const,card_univ,nsmul_eq_mul,R] using summed

/-- The linear common gap pays any specified integer overhead smaller than
εM/4 when the exceptional family is nonempty. This is the form used in
the final integer surplus comparison. -/
theorem integer_overhead {J : Type*} [Fintype J] (balls edges : J → ℕ) {M e : ℕ} {ν : ℝ}
    (present : Nonempty J) (nonneg : 0≤ν) (count : ∑ j,balls j=e)
    (gain : ((∑ j,balls j : ℕ):ℝ)*M+(Fintype.card J:ℝ)*ν ≤ ∑ j,(edges j:ℝ))
    {bill : ℤ} (room : (bill:ℝ)≤ν) : (e:ℤ)*M+bill ≤ ∑ j,(edges j:ℤ) := by
  letI := present
  have one : (1:ℝ)≤Fintype.card J := by exact_mod_cast Fintype.card_pos (α:=J)
  have paid := mul_le_mul_of_nonneg_right one nonneg
  rw [count] at gain
  have all : (e:ℝ)*M+(bill:ℝ) ≤ ∑ j,(edges j:ℝ) := by linarith
  exact_mod_cast all

#print axioms uniform_coarse_scales
#print axioms NewlyExceptional.gap
#print axioms family_gap
#print axioms integer_overhead
end GraphBurning.ExceptionalCover
