import BurningNoExceptionalSurplus

namespace GraphBurning.StarExtraction

open SimpleGraph Finset GraphBurningProbe GraphBurning.ExceptionalCover

/-- The lower bound for the individual surplus follows from excluding
a two-limb main ball at one fixed rank. It only uses the original
deepest tips and preservation of edge count under replacement. -/
theorem surplus_floor_of_separation {V I : Type*} {G : SimpleGraph V} (F : PieceModels G I)
    (i : I) {M k a d A : ℕ} (armBound : (F.piece i).extra+1≤A)
    (apart : ∀ j l, j≠l → 2*(M-k) ≤ (F.original i).graph.dist ((F.original i).tip j) ((F.original i).tip l)) :
    -((A*(k+d) : ℕ) : ℤ) ≤ F.surplus (M+d-a) i := by
  classical
  let O := F.original i
  let width := (F.piece i).extra+1
  have capacity : width*(M-k) ≤ O.graph.edgeSet.ncard := by
    by_cases radius : 0<M-k
    · have inj : Function.Injective O.tip := by
        intro j l same
        by_contra ne
        have h := apart j l ne
        change 2*(M-k) ≤ O.graph.dist (O.tip j) (O.tip l) at h
        rw [same,O.graph.dist_self] at h
        omega
      let tips := univ.image O.tip
      have card : tips.card=width := by simp [tips,card_image_of_injective _ inj,width]
      have several := F.many i
      apply Eq.subst (motive := fun n => n*(M-k)≤O.graph.edgeSet.ncard) card
      apply separated_edges O.tree (P := tips) (K := M-k) (by dsimp [width] at card; omega) radius
      intro x hx y hy ne
      obtain ⟨j,_,rfl⟩ := mem_image.mp hx
      obtain ⟨l,_,rfl⟩ := mem_image.mp hy
      exact apart j l (fun eq => ne (congrArg O.tip eq))
    · rw [show M-k=0 by omega,Nat.mul_zero]
      omega
  have scale : width*(M+d-a) ≤ width*(M-k)+A*(k+d) := by
    calc
      width*(M+d-a) ≤ width*((M-k)+(k+d)) := Nat.mul_le_mul_left _ (by omega)
      _ = width*(M-k)+width*(k+d) := Nat.mul_add _ _ _
      _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ armBound) _
  rw [O.edges] at capacity
  change -((A*(k+d) : ℕ) : ℤ) ≤ ((F.replacement i).graph.edgeSet.ncard : ℤ)-(width*(M+d-a) : ℕ)
  omega

/-- The integer cover from actual piece lengths, with no prescribed
surplus sign, special pair, homogeneous family, or ordering. The
nonempty exceptional family needs quantitative surplus over its e
minimum equal-radius balls. In the absence of exceptions the strict
global edge count alone gives the required total surplus. -/
theorem burns_of_piece_lengths {V I J : Type*} [Fintype I] [Nonempty I] [Fintype J]
    {G : SimpleGraph V} (conn : G.Connected) (F : PieceModels G I)
    {A : J → Type*} [∀ j, Fintype (A j)] (U : ∀ j, SimpleGraph (A j))
    (trees : ∀ j, (U j).IsTree) (attach : ∀ j, U j →g G)
    {M N n e shift a d B C W : ℕ} (size : Fintype.card I=N+n) (Nbig : 2≤N)
    (count : ∑ j, number (U j) (M-shift)=e) (allowance : N+e≤shift)
    (parameters : a=F.arms+e-M ∧ d=M-(F.arms+e)) (aN : a≤N) (Bpos : 0<B)
    (cover : ∀ x, (∃ i, x∈(F.piece i).support) ∨ ∃ j y, attach j y=x)
    (model : ∀ i, (F.piece i).regular M (F.err i))
    (edgeCount : (∑ i, (F.replacement i).graph.edgeSet.ncard)+(∑ j, (U j).edgeSet.ncard)<M*M)
    (floor : ∀ i, -(B : ℤ)≤F.surplus (M+d-a) i)
    (exceptionGap : Nonempty J → (e : ℤ)*M + ((a : ℤ)-d)*((a : ℤ)-d-e)-1+
       (B : ℤ)*(N+(∑ i, F.err i)/(W+1) : ℕ) ≤ ∑ j, ((U j).edgeSet.ncard : ℤ))
    (density : ((a : ℤ)-d)^2-1+(B+1 : ℤ)*(2*N+(∑ i, F.err i)/(W+1) : ℕ) ≤ Fintype.card I)
    (firstRank : 2*N+3*W+1≤M) (firstSpace : 2+3*W+a≤d+N)
    (rank : ∀ i, 2*(N+n+e)+2*F.err i≤M)
    (sumError : ∑ i, F.err i≤C*n) (maxError : ∀ i, 6*F.err i≤n)
    (space : 6*C+(2*a+e+2)≤N) : BurnsWithin G M := by
  classical
  have ar : F.arms+e+d=M+a := by omega
  have sign : a=0 ∨ d=0 := by omega
  have Kpos : 0<M+d-a := by have h := rank (Classical.choice (inferInstance : Nonempty I)); omega
  have countZ : (∑ i, ((((F.piece i).extra+1 : ℕ) : ℤ)))+e=(M : ℤ)+((a : ℤ)-d) := by
    have nat := ar
    unfold PieceModels.arms at nat
    have z : (∑ i, ((((F.piece i).extra+1 : ℕ) : ℤ)))+e+d=(M : ℤ)+a := by exact_mod_cast nat
    omega
  have orderZ : (∑ i, ((F.replacement i).graph.edgeSet.ncard : ℤ))+(∑ j, ((U j).edgeSet.ncard : ℤ))
      ≤ (M : ℤ)^2-1 := by
    have h : (∑ i, ((F.replacement i).graph.edgeSet.ncard : ℤ))+(∑ j, ((U j).edgeSet.ncard : ℤ))
      < (M : ℤ)*M := by exact_mod_cast edgeCount
    rw [pow_two]
    omega
  have bound := excess_budget (fun i => (F.replacement i).graph.edgeSet.ncard)
    (fun i => (F.piece i).extra+1) (fun j => (U j).edgeSet.ncard) (K := M+d-a) countZ (by omega) orderZ
  have loss : ∑ i, F.surplus (M+d-a) i ≤
      (e : ℤ)*M-(∑ j, ((U j).edgeSet.ncard : ℤ))+((a : ℤ)-d)*((a : ℤ)-d-e)-1 := by
    simpa only [PieceModels.surplus,Nat.cast_mul] using bound
  by_cases present : Nonempty J
  · have exc := exceptionGap present
    apply burns_of_negative_replacement_surplus conn U trees attach F.piece F.replacement F.err size
      F.many Bpos Kpos count allowance sign aN ar cover model F.coreDiam (F.surplus (M+d-a))
      (fun _ => rfl) floor _ firstRank firstSpace rank sumError maxError (by omega)
    linarith
  · letI : IsEmpty J := not_nonempty_iff.mp present
    have ez : e=0 := by simpa using count.symm
    subst e
    have none : ∀ x, ∃ i, x∈(F.piece i).support := by
      intro x
      rcases cover x with h | ⟨j,_,_⟩
      · exact h
      · exact isEmptyElim j
    apply burns_without_exceptions_of_surplus conn F size Nbig aN Kpos sign (by simpa using ar)
      none model floor _ density firstRank firstSpace (by simpa using rank) sumError maxError (by omega)
    simpa [pow_two] using loss

end GraphBurning.StarExtraction
