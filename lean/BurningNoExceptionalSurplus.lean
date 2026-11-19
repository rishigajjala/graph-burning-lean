import BurningBalancedReplacement

namespace GraphBurning.StarExtraction

open SimpleGraph Finset GraphBurningProbe GraphBurning.IntegerStar GraphBurning.ExceptionalCover
universe u
variable {V : Type u} {G : SimpleGraph V}

/-- Actual near-star, replacement, and original-piece data before the
integer alternative or main-ball order is known. -/
structure PieceModels (G : SimpleGraph V) (I : Type*) where
  piece : I → NearPiece G
  replacement : ∀ i, Replacement (piece i)
  central : ∀ i, CentralData (replacement i)
  original : ∀ i, OriginalData (replacement i)
  err : I → ℕ
  many : ∀ i, 2≤(piece i).extra
  coreDiam : ∀ i, ∀ x∈(piece i).core, ∀ y∈(piece i).core, G.dist x y≤err i

def PieceModels.arms {I : Type*} [Fintype I] (F : PieceModels G I) : ℕ := ∑ i, ((F.piece i).extra+1)

noncomputable def PieceModels.surplus {I : Type*} (F : PieceModels G I) (K : ℕ) (i : I) : ℤ :=
  ((F.replacement i).graph.edgeSet.ncard : ℤ)-(((F.piece i).extra+1)*K : ℕ)

/-- With no exceptional pieces, the integer surplus bound yields the
burning schedule for every sign of p−M. At equality the model's limbs
are extended through the actual central tree. In the balanced case a
strictly deficient first piece exists, and its original tip distances
choose the starting construction. -/
theorem burns_without_exceptions_of_surplus {I : Type*} [Fintype I] [Nonempty I]
    (conn : G.Connected) (F : PieceModels G I) {M N n a d B C W : ℕ}
    (size : Fintype.card I=N+n) (Nbig : 2≤N) (aN : a≤N) (Kpos : 0<M+d-a)
    (sign : a=0 ∨ d=0) (arms : F.arms+d=M+a)
    (every : ∀ x, ∃ i, x∈(F.piece i).support) (model : ∀ i, (F.piece i).regular M (F.err i))
    (floor : ∀ i, -(B : ℤ)≤F.surplus (M+d-a) i)
    (total : ∑ i, F.surplus (M+d-a) i ≤ ((a : ℤ)-d)^2-1)
    (density : ((a : ℤ)-d)^2-1+(B+1 : ℤ)*(2*N+(∑ i, F.err i)/(W+1) : ℕ) ≤ Fintype.card I)
    (firstRank : 2*N+3*W+1≤M) (firstSpace : 2+3*W+a≤d+N)
    (rank : ∀ i, 2*(N+n)+2*F.err i≤M)
    (sumError : ∑ i, F.err i≤C*n) (maxError : ∀ i, 6*F.err i≤n)
    (space : 6*C+(2*a+2)≤N) : BurnsWithin G M := by
  classical
  let K := M+d-a
  let good := univ.filter (fun i => F.surplus K i≤0 ∧ F.err i≤W)
  let short (i : I) := ShortPairAt G (F.piece i).support (F.piece i).extra M K (F.err i)
  let eligible := good.filter short
  have many : 2*N≤good.card := select_nonpositive (F.surplus K) F.err floor total density
  have reg (i : I) : UnrankedRegular G (F.piece i).support (F.piece i).extra M (F.err i) :=
    ⟨F.piece i,rfl,fun _ hx => hx,model i⟩
  by_cases enough : N≤eligible.card
  · let U := fun _ : Empty => (⊥ : SimpleGraph Unit)
    let f (i : Empty) : U i →g G := nomatch i
    apply burns_of_unordered_short_pairs conn U (fun i => nomatch i) f
      (fun i => (F.piece i).support) (fun i => (F.piece i).extra) F.err eligible
      (shift := N) (e := 0) size enough F.many (by simp) (by omega) sign aN
      (by simpa [PieceModels.arms] using arms) (fun x => Or.inl (every x)) _ reg _ sumError maxError (by omega)
    · intro i hi
      obtain ⟨goodI,pair⟩ := mem_filter.mp hi
      have small := (mem_filter.mp goodI).2.2
      exact ⟨pair,by omega,by omega⟩
    · simpa using rank
  · let H := good.filter fun i => ¬short i
    have large : N≤H.card := by
      have split := card_filter_add_card_filter_not (s := good) short
      change eligible.card+H.card=good.card at split
      omega
    have hom (i : I) (hi : i∈H) : HomogeneousAt G (F.piece i).support (F.piece i).extra K := by
      obtain ⟨goodI,notShort⟩ := mem_filter.mp hi
      have value := (mem_filter.mp goodI).2.1
      change ((F.replacement i).graph.edgeSet.ncard : ℤ)-(((F.piece i).extra+1)*K : ℕ)≤0 at value
      have limit : (F.replacement i).graph.edgeSet.ncard≤((F.piece i).extra+1)*K := by omega
      exact (short_or_homogeneous (F.piece i) (F.replacement i) (F.central i) (model _) (F.many _) Kpos
        (F.coreDiam i) limit).resolve_left notShort
    by_cases nonzero : 0<a ∨ 0<d
    · have modes : (0<a ∧ d=0) ∨ (a=0 ∧ 0<d) := by rcases sign with h|h <;> omega
      exact burns_unordered_homogeneous_nonzero conn (fun i => (F.piece i).support)
        (fun i => (F.piece i).extra) F.err H size large (by omega) aN modes F.many arms every hom reg
        rank sumError maxError (by omega)
    · have za : a=0 := by omega
      have zd : d=0 := by omega
      subst a
      subst d
      have loss : (∑ i, F.surplus M i)<0 := by
        have h : (∑ i, F.surplus M i)≤ -1 := by simpa using total
        omega
      obtain ⟨first,negative⟩ : ∃ i, F.surplus M i<0 := by
        by_contra! all
        exact (not_lt_of_ge (sum_nonneg fun i _ => all i)) loss
      have deficit : (F.replacement first).graph.edgeSet.ncard < ((F.piece first).extra+1)*M := by
        change ((F.replacement first).graph.edgeSet.ncard : ℤ)-(((F.piece first).extra+1)*M : ℕ)<0 at negative
        omega
      apply burns_unordered_balanced conn F.piece F.err H first (F.replacement first) (F.original first)
        size large Nbig F.many (by simpa [PieceModels.arms] using arms) every _ model (F.coreDiam first)
        deficit rank sumError maxError (by omega)
      intro i hi
      simpa [K] using hom i hi

end GraphBurning.StarExtraction
