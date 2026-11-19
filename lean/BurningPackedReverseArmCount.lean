import BurningReverseArmCount
import BurningRecoveredArmCount

namespace GraphBurning.IntervalCover

open SimpleGraph Finset GraphBurningProbe GraphBurning.StarExtraction GraphBurning.ExceptionalCover
universe u
variable {V : Type u} {G : SimpleGraph V}

/-- A uniform bound for the mean integer error when the sum of ordinary
deficits is at most A and the arm count has density at least 1/D. -/
def meanAllowance (B D A s : ℕ) :=
  100*(B+1)^2*(1000*B)*(A*D*B)+100*(B+1)^2+s+1

def lengthAllowance (B A s : ℕ) := (10+8*B)*(1000*B)*A+s

theorem packed_outside_length {I : Type*} [Fintype I] {n M B A p : ℕ} (positive : 0<n)
    (leM : n≤M) (large : M≤2*n) (P : I→PackedStar G n) (width : ∀ i,(P i).extra+1≤B)
    (arms : (∑ i,((P i).extra+1))=p) (few : p≤M) (outside : ℕ)
    (square : (∑ i,(P i).graph.edgeSet.ncard)+outside≤M*M)
    (total : (∑ i,(P i).deficit)≤A) :
    outside≤(M-p+lengthAllowance B A (M-n))*M := by
  have h := (upper_arm_count positive leM large P width outside square).2
  have count : (∑ i,(((P i).extra+1:ℕ):ℝ))=p := by exact_mod_cast arms
  rw [count] at h
  have c : 0≤lengthConstant B := by dsimp [lengthConstant]; positivity
  have pr : (p:ℝ)≤M := by exact_mod_cast few
  have nr : (n:ℝ)≤M := by exact_mod_cast leM
  let z : ℝ := (M:ℝ)-p+lengthConstant B*A
  have lep : n*((M:ℝ)-p+lengthConstant B*(∑ i,(P i).deficit))≤n*z := by
    dsimp [z]; gcongr
  have nn : 0≤z := add_nonneg (sub_nonneg.mpr pr) (mul_nonneg c (Nat.cast_nonneg _))
  have mul := mul_le_mul_of_nonneg_right nr nn
  have goal : (outside:ℝ)≤((M:ℝ)-p+(lengthAllowance B A (M-n):ℝ))*M := by
    dsimp [z,lengthConstant] at mul lep
    dsimp [lengthConstant] at h
    dsimp [lengthAllowance]
    push_cast
    nlinarith [h]
  exact_mod_cast (by simpa only [←Nat.cast_sub few] using goal :
    (outside:ℝ)≤((M-p:ℕ)+(lengthAllowance B A (M-n):ℝ))*M)

/-- The square edge budget and bounded total deficit imply the reverse
arm-count estimate for a coarse star, interval and exceptional
partition. No leftover label schedule or interval cover is assumed. -/
theorem packed_burns_or_arm_lower {I J E : Type*} [Fintype I] [Nonempty I] [Fintype J] [Fintype E]
    (ambient : G.IsTree) {n M B A D e u p q : ℕ} (positive : 0<n) (nM : n≤M) (large : M≤2*n)
    (P : I→PackedStar G n) (width : ∀ i,(P i).extra+1≤B)
    (size : Fintype.card I=q) (arms : (∑ i,((P i).extra+1))=p) (density : M≤D*p)
    (total : (∑ i,(P i).deficit)≤A)
    (small : ∀ i,6*(errorSlope B n*(P i).deficit+errorOffset B (M-n))≤q)
    {X : E→Type*} [∀ j,Fintype (X j)] (U : ∀ j,SimpleGraph (X j)) (exTree : ∀ j,(U j).IsTree)
    (f : ∀ j,U j →g G) (exCount : ∑ j,number (U j) (M-u)=e) (exSpace : e≤u) (exSmall : 9*e≤M)
    {Y : J→Type*} [∀ j,Fintype (Y j)] (T : ∀ j,SimpleGraph (Y j)) (tree : ∀ j,(T j).IsTree)
    (g : ∀ j,T j →g G) (a b : ∀ j,Y j)
    (long : ∀ j,24*D*M≤(T j).edgeSet.ncard) (thin : ∀ j,(T j).edgeSet.ncard≤(T j).dist (a j) (b j)+M)
    (all : ∀ x,((∃ i,x∈Set.range (P i).attach) ∨ (∃ j y,f j y=x)) ∨ ∃ j y,g j y=x)
    (square : (∑ i,(P i).graph.edgeSet.ncard)+(∑ j,(T j).edgeSet.ncard)≤M*M) :
    let s := M-n
    let C := meanAllowance B D A s
    let K := lengthAllowance B A s
    BurnsWithin G M ∨ M≤p+missingLimit (3*D) K ((6*C+(e+1))+e) := by
  classical
  intro s C K
  by_cases manyArms : M≤p
  · exact Or.inr (by omega)
  obtain ⟨F,each,point,sum⟩ := packed_family_models ambient positive nM P width
  have few : p≤M := by omega
  have pq : 3*q≤p := by
    have h := sum_le_sum (s := (univ : Finset I)) (fun i _ => show 3≤(P i).extra+1 by have := (P i).many; omega)
    rw [sum_const,card_univ,size,nsmul_eq_mul,arms] at h
    simpa [Nat.mul_comm] using h
  have pq' : p≤B*q := by
    have h := sum_le_sum (s := (univ : Finset I)) (fun i _ => width i)
    rw [sum_const,card_univ,size,nsmul_eq_mul,arms] at h
    simpa [Nat.mul_comm] using h
  have nBound : n≤D*B*q := by
    have h := nM.trans (density.trans (Nat.mul_le_mul_left D pq'))
    simpa [Nat.mul_assoc] using h
  have zeroSlope : 0≤errorSlope B n := by dsimp [errorSlope]; positivity
  have cost : (∑ i,F.err i)≤C*q := by
    have bound := mul_le_mul_of_nonneg_left total zeroSlope
    have nb : (n:ℝ)≤D*B*q := by exact_mod_cast nBound
    have factor : 0≤100*((B:ℝ)+1)^2*(1000*(B:ℝ))*A := by positivity
    have sl := mul_le_mul_of_nonneg_left nb factor
    rw [size,Nat.cast_sum] at sum
    dsimp [errorSlope,errorOffset] at bound sum
    have h : ((∑ i,F.err i:ℕ):ℝ)≤(C:ℝ)*q := by
      dsimp [C,meanAllowance,s]
      push_cast
      nlinarith only [sum,bound,sl]
    exact_mod_cast h
  have indiv (i : I) : 6*F.err i≤q := by
    have bound := mul_le_mul_of_nonneg_left (point i) (by norm_num : (0:ℝ)≤6)
    exact_mod_cast bound.trans (small i)
  have armF : (∑ i,((F.piece i).extra+1))=p :=
    (sum_congr rfl (fun i (_ : i∈univ) => congrArg (·+1) (each i).1)).trans arms
  have coverF (x : V) : ((∃ i,x∈(F.piece i).support) ∨ (∃ j y,f j y=x)) ∨ ∃ j y,g j y=x := by
    rcases all x with (⟨i,h⟩|h)|h
    · exact Or.inl (Or.inl ⟨i,(each i).2.1.symm ▸ h⟩)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  exact burns_or_arm_lower ambient.connected F.piece F.err U exTree f T tree g a b (by omega)
    size armF F.many (fun i => (each i).2.2.2.1) cost indiv (fun i => by have := indiv i; omega)
    (le_refl _) exCount exSpace coverF density long thin
    (fun below => packed_outside_length positive nM large P width arms below _ square total)

end GraphBurning.IntervalCover
