import BurningShortTipCenters
import BurningProvisionalExceptionSchedule

open SimpleGraph Finset GraphBurningProbe GraphBurning.IntegerStar
open scoped Classical

namespace GraphBurning.StarExtraction
variable {V I : Type*} [Fintype I] {G : SimpleGraph V}

/-- If D pieces save a ball at the fixed rank k, temporarily move those
pieces into the old exception pool. Their one saved label apiece funds
the unused low prefix. The entire enlarged pool fits after N ordinary
main balls, so the order of the auxiliary labels is unchanged. -/
theorem few_short_tips_of_nonburning (conn : G.Connected) (F : PieceModels G I)
    (Z : Finset V) {M k D N s B C : ℕ}
    (many : D<Fintype.card I) (delay : Z.card+B*D≤N)
    (rankPool : N+(Z.card+B*D)≤k) (initialRoom : N≤Fintype.card I-D)
    (saving : F.arms+Z.card+s≤M+D) (space : 6*C+1≤s)
    (width : ∀ i,(F.piece i).extra≤B)
    (cover : ∀ x,(∃ i,x∈(F.piece i).support) ∨ ∃ z∈Z,G.dist z x≤M-k)
    (model : ∀ i,(F.piece i).regular M (F.err i))
    (shift : ∀ i,2*k+3*F.err i≤M)
    (rank : ∀ i,2*((Fintype.card I-D)+(Z.card+B*D))+2*F.err i≤M)
    (sumError : ∑ i,F.err i≤C*(Fintype.card I-D))
    (maxError : ∀ i,6*F.err i+2*(Z.card+B*D)≤Fintype.card I-D)
    (bad : ¬BurnsWithin G M) : (shortAtRank F M k).card<D := by
  classical
  by_contra! enough
  obtain ⟨A,sel,size⟩ := exists_subset_card_eq enough
  let J := {i : I // i∉A}
  let q := Fintype.card J
  let e₀ := Z.card+B*D
  have qSize : q=Fintype.card I-D := by
    have split := Fintype.card_congr (Equiv.sumCompl (fun i => i∈A))
    rw [Fintype.card_sum,Fintype.card_coe] at split
    change A.card+q=_ at split
    omega
  letI : Nonempty J := Fintype.card_pos_iff.mp (show 0<q by omega)
  choose ball cost hits using fun i : A => centers_of_short_tips conn F (model i) (shift i) (sel i.property)
  let whole := Z ∪ (univ : Finset A).biUnion ball
  let e := whole.card
  let removed := ∑ i : A,(F.piece i).extra
  have unionCap : (univ.biUnion ball).card ≤ removed :=
    card_biUnion_le.trans (sum_le_sum (fun i (_ : i∈univ) => cost i))
  have eCap : e≤Z.card+removed := (card_union_le ..).trans (Nat.add_le_add_left unionCap _)
  have small : removed≤B*D := by
    calc
      removed ≤ ∑ _i : A,B := sum_le_sum (fun i _ => width i)
      _ = B*D := by simp [size,Nat.mul_comm]
  have eb : e≤e₀ := by dsimp only [e₀]; omega
  have armsSum := (Equiv.sumCompl (fun i => i∈A)).sum_comp (fun i => (F.piece i).extra+1)
  rw [Fintype.sum_sum_type] at armsSum
  change (∑ i : A,((F.piece i).extra+1)) + (∑ j : J,((F.piece j).extra+1))=F.arms at armsSum
  rw [sum_add_distrib] at armsSum
  simp only [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,mul_one,size] at armsSum
  change removed+D+_=F.arms at armsSum
  let pick := (Fintype.equivFinOfCardEq (show Fintype.card whole=e from Fintype.card_coe _)).symm
  let X (j : ℕ) : Set V := if h : j<e then {x | G.dist (pick ⟨j,h⟩).val x≤M-k} else ∅
  have coveredCenter (z : V) (hz : z∈whole) (x : V) (zx : G.dist z x≤M-k) :
      ∃ a : Fin e,x∈X a := by
    let v : whole := ⟨z,hz⟩
    refine ⟨pick.symm v,?_⟩
    simp only [X,dif_pos (pick.symm v).isLt,Fin.eta,pick.apply_symm_apply,Set.mem_setOf_eq]
    exact zx
  apply bad
  refine burns_with_provisional_cover (I:=J) conn (fun i => (F.piece i).support) (fun i => (F.piece i).extra)
    (fun i => F.err i) X (N:=N) (C:=C) (s:=s) (M:=M) (e:=e)
    (by change N≤q; omega) (fun i => F.many i) (by omega) ?_ ?_
    (fun i => ⟨F.piece i,rfl,fun _ h => h,model i⟩) ?_ ?_ ?_ space (eb.trans delay)
  · intro x
    rcases cover x with ⟨i,h⟩|⟨z,hz,hit⟩
    · by_cases chosen : i∈A
      · obtain ⟨z,hz,hit⟩ := hits ⟨i,chosen⟩ x h
        exact Or.inr (coveredCenter z (mem_union_right _ (mem_biUnion.mpr ⟨⟨i,chosen⟩,mem_univ _,hz⟩)) x hit)
      · exact Or.inl ⟨⟨i,chosen⟩,h⟩
    · exact Or.inr (coveredCenter z (mem_union_left _ hz) x hit)
  · intro j hj
    refine ⟨(pick ⟨j,hj⟩).val,fun x hx => ?_⟩
    have near : G.dist (pick ⟨j,hj⟩).val x≤M-k := by simpa only [X,dif_pos hj,Set.mem_setOf_eq] using hx
    apply near.trans
    dsimp only [e₀] at eb
    omega
  · intro j
    have h := rank j
    change 2*(q+e)+2*F.err j≤M
    rw [←qSize] at h
    change 2*(q+e₀)+_≤M at h
    omega
  · have h : ∑ j : J,F.err j ≤ ∑ i,F.err i := by
      have z := (Equiv.sumCompl (fun i => i∈A)).sum_comp F.err
      rw [Fintype.sum_sum_type] at z
      exact (Nat.le_add_left _ _).trans_eq z
    change ∑ j : J,F.err j ≤ C*q
    rw [qSize]
    exact h.trans sumError
  · intro j
    have h := maxError j
    change 6*F.err j+2*e≤q
    rw [←qSize] at h
    change 6*F.err j+2*e₀≤q at h
    omega

#print axioms few_short_tips_of_nonburning
end GraphBurning.StarExtraction
