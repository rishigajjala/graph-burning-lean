import BurningReplacementSurplus

open Finset SimpleGraph GraphBurningProbe
open GraphBurning.ExceptionalCover
open scoped Classical

namespace GraphBurning.StarExtraction

/-- Fixed-order error, arm and exception bounds suffice for all the
integer inequalities in the last schedule. The radius shift is chosen
after the bounds and is then fixed independently of the order. -/
theorem eventually_burns_of_separated_models (B A E C D : ℕ)
    (Bp : 0 < B) (Dp : 0 < D) {γ : ℝ} (gp : 0 < γ) :
    ∃ (initial shift threshold : ℕ), 2 ≤ initial ∧ shift = initial+E ∧
      ∀ M ≥ threshold, ∀ {V I J : Type*} [Fintype I] [Fintype J]
        {G : SimpleGraph V} (_conn : G.Connected) (F : PieceModels G I)
        {W : J → Type*} [∀ j,Fintype (W j)] (U : ∀ j,SimpleGraph (W j))
        (_trees : ∀ j,(U j).IsTree) (attach : ∀ j,U j →g G),
      let q := Fintype.card I
      let e := ∑ j, number (U j) (M-shift)
      let a := F.arms+e-M
      let d := M-(F.arms+e)
      M ≤ D*q → 4*q ≤ M → e ≤ E → a ≤ A → d ≤ A →
      (∀ x, (∃ i, x∈(F.piece i).support) ∨ ∃ j y, attach j y=x) →
      (∀ i, (F.piece i).regular M (F.err i)) →
      (∑ i, (F.replacement i).graph.edgeSet.ncard)+(∑ j, (U j).edgeSet.ncard)<M*M →
      (∀ i, -(B : ℤ)≤F.surplus (M+d-a) i) →
      (Nonempty J → (e:ℝ)*M+γ*M ≤ ∑ j, ((U j).edgeSet.ncard:ℝ)) →
      (∑ i, F.err i) ≤ C*q → (∀ i, 12*F.err i ≤ q) →
      BurnsWithin G M := by
  let W := ⌈2*((B:ℝ)+1)*C+2*(B:ℝ)*C/γ⌉₊
  have smallCount : 2*((B:ℝ)+1)*C ≤ (W:ℝ)+1 := by
    have base := Nat.le_ceil (2*((B:ℝ)+1)*C+2*(B:ℝ)*C/γ)
    have extra : 0 ≤ 2*(B:ℝ)*C/γ := by positivity
    change _ ≤ (W:ℝ) at base
    linarith only [base,extra]
  have smallBill : 2*(B:ℝ)*C ≤ γ*((W:ℝ)+1) := by
    have base := Nat.le_ceil (2*((B:ℝ)+1)*C+2*(B:ℝ)*C/γ)
    have first : 0 ≤ 2*((B:ℝ)+1)*C := by positivity
    change _ ≤ (W:ℝ) at base
    have basic : 2*(B:ℝ)*C/γ ≤ (W:ℝ)+1 := by linarith only [base,first]
    simpa only [mul_comm γ] using (div_le_iff₀ gp).1 basic
  let N := 12*C+2*A+E+3*W+4
  let s := N+E
  let R : ℝ := ((A:ℝ)+E)^2+(B:ℝ)*N
  let T := 2*D*N+8*E+2*N+3*W+1+2*D*(A*A+2*(B+1)*N)+⌈2*R/γ⌉₊
  have Nbig : 2 ≤ N := by dsimp [N]; omega
  refine ⟨N,s,T,Nbig,rfl,?_⟩
  intro M large V I J _ _ G conn F carrier _ U trees attach q e a d density spare eE aA dA cover
    models order floor gap sumError maxError
  have large_q : 2*N ≤ q := by
    apply Nat.le_of_mul_le_mul_left (c := D) ?_ Dp
    have choose : 2*D*N ≤ M := by dsimp [T] at large; omega
    linarith only [density,choose,show D*(2*N)=2*D*N by ring]
  have qpos : 0 < q := by omega
  letI : Nonempty I := Fintype.card_pos_iff.mp qpos
  let n := q-N
  have nlarge : q ≤ 2*n := by dsimp [n]; omega
  have modelSize : Fintype.card I = N+n := by change q=N+n; dsimp [n]; omega
  have aN : a ≤ N := by dsimp [N]; omega
  have rankOne : 2*N+3*W+1≤M := by dsimp [T] at large; omega
  have room : 2+3*W+a≤d+N := by dsimp [N]; omega
  have rank (i : I) : 2*(N+n+e)+2*F.err i≤M := by
    have hc : 8*E ≤ M := by dsimp [T] at large; omega
    have hi := maxError i
    change q=N+n at modelSize
    omega
  have sumN : ∑ i, F.err i ≤ (2*C)*n := by
    calc
      _ ≤ C*q := sumError
      _ ≤ C*(2*n) := Nat.mul_le_mul_left _ nlarge
      _ = _ := by ring
  have maxN (i : I) : 6*F.err i ≤ n := by have := maxError i; omega
  have needed : 6*(2*C)+(2*a+e+2) ≤ N := by dsimp [N]; omega
  let t := (∑ i,F.err i)/(W+1)
  have num : (t:ℝ)*((W:ℝ)+1) ≤ (C:ℝ)*q := by
    have div := Nat.div_mul_le_self (∑ i,F.err i) (W+1)
    have h : t*(W+1) ≤ C*q := div.trans sumError
    exact_mod_cast h
  have qn : (0:ℝ) ≤ q := by positivity
  have Wp : (0:ℝ) < (W:ℝ)+1 := by positivity
  have countT : ((B:ℝ)+1)*t ≤ (q:ℝ)/2 := by
    apply le_of_mul_le_mul_right _ Wp
    have b := mul_le_mul_of_nonneg_left num (show 0 ≤ (B:ℝ)+1 by positivity)
    have c := mul_le_mul_of_nonneg_right smallCount qn
    nlinarith only [b,c]
  have billT : (B:ℝ)*t ≤ γ*M/2 := by
    apply le_of_mul_le_mul_right _ Wp
    have b := mul_le_mul_of_nonneg_left num (show 0 ≤ (B:ℝ) by positivity)
    have c := mul_le_mul_of_nonneg_right smallBill qn
    have qM : (q:ℝ) ≤ M := by exact_mod_cast (show q≤M by omega)
    have d := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left qM gp.le) Wp.le
    nlinarith only [b,c,d]
  let z : ℝ := (a:ℝ)-d
  have zA : |z| ≤ (A:ℝ) := by
    have aa : (a:ℝ) ≤ A := by exact_mod_cast aA
    have da : (d:ℝ) ≤ A := by exact_mod_cast dA
    have an : (0:ℝ) ≤ a := Nat.cast_nonneg a
    have dn : (0:ℝ) ≤ d := Nat.cast_nonneg d
    exact abs_le.mpr ⟨by dsimp [z]; linarith only [aa,da,an,dn],
      by dsimp [z]; linarith only [aa,da,an,dn]⟩
  have squareZ : z^2 ≤ (A:ℝ)^2 := sq_le_sq' (abs_le.mp zA).1 (abs_le.mp zA).2
  have squareTerm : z*(z-(e:ℝ))-1 ≤ ((A:ℝ)+E)^2 := by
    have lim : |z-(e:ℝ)| ≤ (A:ℝ)+E := calc
      _ ≤ |z|+|(e:ℝ)| := abs_sub _ _
      _ ≤ _ := add_le_add zA (by rw [abs_of_nonneg (Nat.cast_nonneg e)]; exact_mod_cast eE)
    have all := mul_le_mul zA lim (abs_nonneg _) (Nat.cast_nonneg A)
    rw [← abs_mul] at all
    nlinarith only [(le_abs_self (z*(z-(e:ℝ)))).trans all,
      mul_nonneg (Nat.cast_nonneg E : (0:ℝ)≤E) (show 0 ≤ (A:ℝ)+E by positivity)]
  have constDensity : ((A:ℝ)^2+2*((B:ℝ)+1)*N) ≤ (q:ℝ)/2 := by
    have cc : 2*D*(A*A+2*(B+1)*N) ≤ M := by dsimp [T] at large; omega
    have bounded := Nat.le_of_mul_le_mul_left (c := D)
      ((show D*(2*(A*A+2*(B+1)*N)) ≤ M by
        rw [show D*(2*(A*A+2*(B+1)*N))=2*D*(A*A+2*(B+1)*N) by ring]
        exact cc).trans density) Dp
    have real : (2:ℝ)*(A*A+2*(B+1)*N) ≤ q := by exact_mod_cast bounded
    nlinarith only [real]
  have constGap : R ≤ γ*M/2 := by
    have enough : ⌈2*R/γ⌉₊ ≤ M := by dsimp [T] at large; omega
    have le := (Nat.le_ceil (2*R/γ)).trans (by exact_mod_cast enough : (⌈2*R/γ⌉₊:ℝ)≤M)
    have h := (div_le_iff₀ gp).1 le
    nlinarith only [h]
  have Density : ((a:ℤ)-d)^2-1+(B+1:ℤ)*(2*N+t : ℕ) ≤ Fintype.card I := by
    change _ ≤ (q:ℤ)
    have real : ((a:ℝ)-d)^2-1+(B+1:ℝ)*(2*N+(t:ℝ)) ≤ q := by
      dsimp only [z] at squareZ
      nlinarith only [squareZ,countT,constDensity]
    exact_mod_cast real
  have Gap : Nonempty J → (e:ℤ)*M+((a:ℤ)-d)*((a:ℤ)-d-e)-1+
      (B:ℤ)*(N+t:ℕ) ≤ ∑ j, ((U j).edgeSet.ncard:ℤ) := by
    intro some
    have real : (e:ℝ)*M+((a:ℝ)-d)*((a:ℝ)-d-e)-1+
        (B:ℝ)*(N+t:ℕ) ≤ ∑ j, ((U j).edgeSet.ncard:ℝ) := by
      push_cast
      dsimp only [R] at constGap
      dsimp only [z] at squareTerm
      nlinarith only [gap some,squareTerm,billT,constGap]
    exact_mod_cast real
  exact burns_of_piece_lengths conn F U trees attach (e := e) (shift := s) (W := W)
    modelSize Nbig rfl (by dsimp [s]; omega)
    ⟨rfl,rfl⟩ aN Bp cover models order floor Gap Density rankOne room rank sumN maxN needed

end GraphBurning.StarExtraction

#print axioms GraphBurning.StarExtraction.eventually_burns_of_separated_models
