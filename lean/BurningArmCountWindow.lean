import BurningPackedReverseArmCount

namespace GraphBurning.IntervalCover

open SimpleGraph Finset GraphBurningProbe GraphBurning.StarExtraction GraphBurning.ExceptionalCover
universe u
variable {V : Type u} {G : SimpleGraph V}

/-- The number of arms differs from M by a constant in any uncovered
partition meeting the coarse star and interval hypotheses. Both the
total size outside the stars and the number of interval pieces are
bounded at the same time. The constants depend only on the deficit,
scale shift, density, arm width and exceptional-piece bounds. -/
theorem arm_window_of_nonburning {I J E : Type*} [Fintype I] [Nonempty I] [Fintype J] [Fintype E]
    (ambient : G.IsTree) {n M B A D H p q : ℕ} (positive : 0<n) (nM : n≤M) (large : M≤2*n)
    (P : I→PackedStar G n) (width : ∀ i,(P i).extra+1≤B)
    (size : Fintype.card I=q) (arms : (∑ i,((P i).extra+1))=p) (density : M≤D*p)
    (total : (∑ i,(P i).deficit)≤A)
    (small : ∀ i,6*(errorSlope B n*(P i).deficit+errorOffset B (M-n))≤q)
    {X : E→Type*} [∀ j,Fintype (X j)] (U : ∀ j,SimpleGraph (X j)) (exTree : ∀ j,(U j).IsTree)
    (f : ∀ j,U j →g G) (exLength : ∀ j,(U j).edgeSet.ncard≤H*M)
    (exSmall : 9*(Fintype.card E*max 1 (2*H))≤M)
    {Y : J→Type*} [∀ j,Fintype (Y j)] (T : ∀ j,SimpleGraph (Y j)) (tree : ∀ j,(T j).IsTree)
    (g : ∀ j,T j →g G) (a b : ∀ j,Y j)
    (long : ∀ j,24*D*M≤(T j).edgeSet.ncard) (thin : ∀ j,(T j).edgeSet.ncard≤(T j).dist (a j) (b j)+M)
    (all : ∀ x,((∃ i,x∈Set.range (P i).attach) ∨ (∃ j y,f j y=x)) ∨ ∃ j y,g j y=x)
    (square : (∑ i,(P i).graph.edgeSet.ncard)+((∑ j,(T j).edgeSet.ncard)+(∑ j,(U j).edgeSet.ncard))≤M*M)
    (bad : ¬ BurnsWithin G M) :
    let s := M-n
    let ex := Fintype.card E*max 1 (2*H)
    let C := meanAllowance B D A s
    let K := lengthAllowance B A s
    let lim := missingLimit (3*D) K ((6*C+(ex+1))+ex)
    M≤p+lim ∧ p≤M+(K+s) ∧
      (∑ j,(T j).edgeSet.ncard)+(∑ j,(U j).edgeSet.ncard)≤(lim+K)*M ∧ Fintype.card J≤lim+K := by
  classical
  intro s ex C K lim
  let R := M-M/2
  have posR : 0<R := by dsimp [R]; omega
  have er : M≤2*R := by dsimp [R]; omega
  let e := ∑ j,number (U j) R
  have eLe : e≤ex := by
    have localCount (j : E) : number (U j) R≤max 1 (2*H) := by
      apply number_bounded (exTree j) posR
      calc (U j).edgeSet.ncard ≤ H*M := exLength j
           _ ≤ H*(2*R) := Nat.mul_le_mul_left _ er
           _ = _ := by ring
    have sum := sum_le_sum (s := univ) (fun j _ => localCount j)
    simpa [e,ex] using sum
  have tiny : 9*e≤M := by change 9*ex≤M at exSmall; omega
  let outside := (∑ j,(T j).edgeSet.ncard)+(∑ j,(U j).edgeSet.ncard)
  have sq : (∑ i,(P i).graph.edgeSet.ncard)+(∑ j,(T j).edgeSet.ncard)≤M*M := by omega
  have lower := (packed_burns_or_arm_lower ambient positive nM large P width size arms density total small U exTree f
    (u := M/2) (show (∑ j,number (U j) (M-M/2))=e from rfl) (by omega) tiny T tree g a b long thin all sq).resolve_left bad
  have monot : missingLimit (3*D) K ((6*C+(e+1))+e)≤lim := by
    dsimp only [lim,missingLimit]
    gcongr
  have bound : M≤p+lim := lower.trans (Nat.add_le_add_left monot _)
  have up := upper_arm_count positive nM large P width outside square
  have count : (∑ i,(((P i).extra+1:ℕ):ℝ))=p := by exact_mod_cast arms
  rw [count] at up
  let c := lengthConstant B
  have c0 : 0≤c := by dsimp [c,lengthConstant]; positivity
  have dc : c*(∑ i,(P i).deficit)≤c*A := mul_le_mul_of_nonneg_left total c0
  have val : (K:ℝ)=c*A+s := by dsimp [K,c,lengthAllowance,lengthConstant]; push_cast; ring
  have armBound : p≤M+(K+s) := by
    have h := up.1
    change (p:ℝ)≤M+2*s+c*(∑ i,(P i).deficit) at h
    exact_mod_cast (show (p:ℝ)≤M+((K:ℝ)+s) by linarith only [h,dc,val])
  have nr : (n:ℝ)≤M := by exact_mod_cast nM
  have br : (M:ℝ)≤p+lim := by exact_mod_cast bound
  have mu := mul_le_mul_of_nonneg_left (show (M:ℝ)-p+c*(∑ i,(P i).deficit)≤lim+c*A by linarith)
    (Nat.cast_nonneg n : 0≤(n:ℝ))
  have nu := mul_le_mul_of_nonneg_right nr (show 0≤(lim:ℝ)+c*A by positivity)
  have out : outside≤(lim+K)*M := by
    have h := up.2
    change (outside:ℝ)≤n*((M:ℝ)-p+c*(∑ i,(P i).deficit))+M*s at h
    exact_mod_cast (show (outside:ℝ)≤((lim:ℝ)+K)*M by
      rw [val]; linarith only [h,mu,nu])
  have posM : 0<M := by omega
  have posD : 0<D := by by_contra! z; rw [show D=0 by omega] at density; simp at density; omega
  have number : Fintype.card J*M≤outside := by
    have each (j : J) : M≤(T j).edgeSet.ncard :=
      (show M≤24*D*M by nlinarith [Nat.mul_le_mul_right M (show 1≤24*D by omega)]).trans (long j)
    have v := sum_le_sum (s := univ) (fun j _ => each j)
    rw [sum_const,card_univ,nsmul_eq_mul] at v
    exact v.trans (Nat.le_add_right _ _)
  exact ⟨bound,armBound,out,Nat.le_of_mul_le_mul_right (number.trans out) posM⟩

end GraphBurning.IntervalCover
