import BurningBoundedShortTips

open SimpleGraph Finset Filter GraphBurningProbe
open scoped Classical

namespace GraphBurning.StarExtraction
variable {V I : ℕ → Type*} [∀ n,Fintype (I n)] {G : ∀ n,SimpleGraph (V n)}

private theorem arms_floor {V I : Type*} [Fintype I] {G : SimpleGraph V} (F : PieceModels G I) :
    3*Fintype.card I ≤ F.arms := by
  have lower := sum_le_sum (s:=univ) (f:=fun _ : I => 3) (g:=fun i => (F.piece i).extra+1)
    (fun i _ => by have h := F.many i; omega)
  simpa only [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,PieceModels.arms,Nat.mul_comm 3] using lower

/-- Uniform input in a candidate counterexample sequence. This only uses
the upper arm window, the initial bounded equal-radius exception cover
and the standard average and individual star error bounds. -/
def ProvisionalRow {V I : Type*} [Fintype I] {G : SimpleGraph V}
    (F : PieceModels G I) (M : ℕ) (Z : Finset V) (A E B C : ℕ) : Prop :=
  Z.card≤E ∧ F.arms≤M+A ∧ (∀ i,(F.piece i).extra≤B) ∧
  (∀ x,(∃ i,x∈(F.piece i).support) ∨ ∃ z∈Z,G.dist z x≤M/2) ∧
  (∀ i,(F.piece i).regular M (F.err i)) ∧ (∑ i,F.err i)≤C*Fintype.card I ∧
  (∀ i,12*F.err i≤Fintype.card I) ∧ ¬ BurnsWithin G M

/-- Choose all constants in order. With q growing, a fixed surplus of D
saved labels creates enough low labels even after reserving all newly
provisional exceptions. Thus the initial short-pair count is bounded. -/
theorem eventually_few_short (conn : ∀ n,(G n).Connected) (F : ∀ n,PieceModels (G n) (I n))
    (M : ℕ → ℕ) (Z : ∀ n,Finset (V n)) {A E B C : ℕ}
    (large : Tendsto (fun n => Fintype.card (I n)) atTop atTop)
    (rows : ∀ᶠ n in atTop,ProvisionalRow (F n) (M n) (Z n) A E B C) :
    let s := 12*C+1
    let D := A+E+s
    let N := E+B*D
    ∀ᶠ n in atTop,(shortAtRank (F n) (M n) (2*N)).card<D := by
  intro s D N
  filter_upwards [rows,(tendsto_atTop.mp large) (8*(A+N+D+1))] with n data largeN
  obtain ⟨ze,arms,width,cover,reg,total,err,bad⟩ := data
  let q := Fintype.card (I n)
  change 8*(A+N+D+1)≤q at largeN
  have order := (arms_floor (F n)).trans arms
  change 3*q≤M n+A at order
  have haveN : (Z n).card+B*D≤N := by dsimp [N]; omega
  have npos : D<q := by omega
  have mean : C*q≤(2*C)*(q-D) := by
    have z : q≤2*(q-D) := by omega
    exact (Nat.mul_le_mul_left C z).trans_eq (by ring)
  apply few_short_tips_of_nonburning (conn n) (F n) (Z n) (k:=2*N) (D:=D) (N:=N)
    (s:=s) (B:=B) (C:=2*C) npos haveN (by omega) (by change N≤q-D; omega)
    (by dsimp only [D]; omega) (by dsimp [s]; omega) width ?_ reg ?_ ?_ (total.trans mean) ?_ bad
  · intro x
    rcases cover x with h|⟨z,mem,near⟩
    · exact Or.inl h
    · exact Or.inr ⟨z,mem,near.trans (by omega)⟩
  · intro i
    have h : 12*(F n).err i≤q := err i
    omega
  · intro i
    have h : 12*(F n).err i≤q := err i
    change 2*((q-D)+((Z n).card+B*D))+2*(F n).err i≤M n
    omega
  · intro i
    have h : 12*(F n).err i≤q := err i
    change 6*(F n).err i+2*((Z n).card+B*D)≤q-D
    omega

/-- A fixed-rank pruning of the actual counterexample sequence, with uniform
separation on all remaining pieces and arbitrarily large simultaneous ranks
for every new exception. -/
theorem counterexample_pruning (conn : ∀ n,(G n).Connected) (F : ∀ n,PieceModels (G n) (I n))
    (M : ℕ → ℕ) (Z : ∀ n,Finset (V n)) {A E B C : ℕ}
    (large : Tendsto (fun n => Fintype.card (I n)) atTop atTop)
    (rows : ∀ᶠ n in atTop,ProvisionalRow (F n) (M n) (Z n) A E B C) :
    ∃ k c : ℕ,c≤A+E+(12*C+1) ∧ ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ moved : ∀ j,Finset (I (σ j)),
        (∀ j,(moved j).card=c ∧ (k+j+1)^2≤M (σ j)) ∧
        (∀ j,∀ i∉moved j,∀ a b,a≠b → 2*(M (σ j)-k)<
          ((F (σ j)).original i).graph.dist (((F (σ j)).original i).tip a) (((F (σ j)).original i).tip b)) ∧
        ∀ K : ℕ,∀ᶠ j in atTop, ∀ i∈moved j,
          ∃ centers : Finset (V (σ j)),centers.card≤((F (σ j)).piece i).extra ∧
          ∀ x∈((F (σ j)).piece i).support,∃ z∈centers,(G (σ j)).dist z x≤M (σ j)-K := by
  let D := A+E+(12*C+1)
  let k₀ := 2*(E+B*D)
  have few : ∀ᶠ n in atTop,(shortAtRank (F n) (M n) k₀).card≤D :=
    (eventually_few_short conn F M Z large rows).mono (fun n h => h.le)
  have growth : Tendsto M atTop atTop := by
    apply tendsto_atTop.mpr
    intro m
    filter_upwards [rows,(tendsto_atTop.mp large) (m+A)] with n info h
    have bill := (arms_floor (F n)).trans info.2.1
    omega
  obtain ⟨k,_,c,cb,σ,mono,all⟩ := prune_ranks (fun n => shortAtRank (F n) (M n))
    (fun n => shortAtRank_antitone _ _) M growth few
  let moved j := shortAtRank (F (σ j)) (M (σ j)) k
  refine ⟨k,c,cb,σ,mono,moved,fun j => ⟨(all j).2.1,(all j).1⟩,?_,?_⟩
  · intro j i regular a b ne
    exact lt_of_not_ge (fun close => regular (mem_filter.mpr ⟨mem_univ _,a,b,ne,close⟩))
  · intro K
    have info := mono.tendsto_atTop.eventually rows
    have cards := large.comp mono.tendsto_atTop
    filter_upwards [info,(tendsto_atTop.mp cards) A,eventually_ge_atTop K] with j row qlarge after
    intro i hi
    have actual := all j
    have sq := actual.1
    have linear : 4*(k+j)≤M (σ j) := by
      have ineq : ∀ t : ℕ,4*t≤(t+1)^2 := by intro t; rcases t with _|t <;> nlinarith
      exact (ineq _).trans sq
    have near : i ∈ shortAtRank (F (σ j)) (M (σ j)) (k+j) := actual.2.2 ▸ hi
    have qsize := (arms_floor (F (σ j))).trans row.2.1
    have upper := row.2.2.2.2.2.2.1 i
    change A≤Fintype.card (I (σ j)) at qlarge
    have time : 2*(k+j)+3*(F (σ j)).err i≤M (σ j) := by omega
    obtain ⟨centers,ct,covered⟩ := centers_of_short_tips (conn _) _ (row.2.2.2.2.1 i) time near
    exact ⟨centers,ct,fun x hx => by obtain ⟨z,hz,d⟩ := covered x hx; exact ⟨z,hz,d.trans (by omega)⟩⟩

#print axioms eventually_few_short
#print axioms counterexample_pruning
end GraphBurning.StarExtraction
