import BurningCounterexampleRankPruning

open SimpleGraph Finset GraphBurningProbe
open scoped Classical
namespace GraphBurning.StarExtraction

universe u
variable {V : Type u} {G : SimpleGraph V} {I J : Type*}

def PieceModels.reindex (F : PieceModels G I) {K : Type*} (f : K → I) : PieceModels G K :=
  ⟨fun i => F.piece (f i),fun i => F.replacement (f i),fun i => F.central (f i),
    fun i => F.original (f i),F.err ∘ f,fun i => F.many (f i),fun i => F.coreDiam (f i)⟩

abbrev Kept (A : Finset I) := {i : I // i∉A}

def PieceModels.keep (F : PieceModels G I) (A : Finset I) : PieceModels G (Kept A) :=
  F.reindex Subtype.val

/-- A piece with its graph and the given map back into the ambient tree. -/
structure AttachedTree (G : SimpleGraph V) where
  Vertex : Type u
  [finite : Fintype Vertex]
  graph : SimpleGraph Vertex
  tree : graph.IsTree
  attach : graph →g G

attribute [instance] AttachedTree.finite

def PieceModels.attached (F : PieceModels G I) (i : I) : AttachedTree G :=
  ⟨(F.original i).Vertex,(F.original i).graph,(F.original i).tree,
    (F.original i).attach⟩

def PieceModels.exceptions (F : PieceModels G I) (old : J → AttachedTree G) (A : Finset I) :
    J ⊕ ↥A → AttachedTree G :=
  Sum.elim old (fun i => F.attached i.val)

noncomputable abbrev AttachedTree.edges (T : AttachedTree G) := T.graph.edgeSet.ncard
noncomputable abbrev AttachedTree.number (T : AttachedTree G) (R : ℕ) :=
  GraphBurning.ExceptionalCover.number T.graph R

theorem cleaned_card [Fintype I] (A : Finset I) :
    A.card+Fintype.card (Kept A)=Fintype.card I := by
  classical
  simpa only [Fintype.card_sum,Fintype.card_coe] using
    Fintype.card_congr (Equiv.sumCompl (fun i => i∈A))

theorem cleaned_sum [Fintype I] (A : Finset I) (f : I → ℕ) :
    (∑ i : A,f i)+(∑ i : Kept A,f i)=∑ i,f i := by
  classical
  have s := (Equiv.sumCompl (fun i => i∈A)).sum_comp f
  rw [Fintype.sum_sum_type] at s
  exact s

theorem cleaned_exception_sum [Fintype J] (F : PieceModels G I) (old : J → AttachedTree G)
    (A : Finset I) (f : AttachedTree G → ℕ) :
    (∑ j,f (F.exceptions old A j))=(∑ j,f (old j))+(∑ i : A,f (F.attached i)) := by
  classical
  rw [Fintype.sum_sum_type]
  rfl

theorem cleaned_support (F : PieceModels G I) (old : J → AttachedTree G) (A : Finset I)
    (original : ∀ i,Set.range (F.original i).attach=(F.piece i).support) (x : V) :
    ((∃ i : Kept A,x∈((F.keep A).piece i).support) ∨
        ∃ j,x∈Set.range (F.exceptions old A j).attach) ↔
      ((∃ i,x∈(F.piece i).support) ∨ ∃ j,x∈Set.range (old j).attach) := by
  constructor
  · rintro (⟨i,h⟩|⟨j,h⟩)
    · exact Or.inl ⟨i.val,h⟩
    · rcases j with j|i
      · exact Or.inr ⟨j,h⟩
      · exact Or.inl ⟨i.val,original i ▸ h⟩
  · rintro (⟨i,h⟩|⟨j,h⟩)
    · by_cases moved : i∈A
      · refine Or.inr ⟨.inr ⟨i,moved⟩,?_⟩
        change x∈Set.range (F.original i).attach
        rwa [original i]
      · exact Or.inl ⟨⟨i,moved⟩,h⟩
    · exact Or.inr ⟨.inl j,h⟩

theorem cleaned_edges [Fintype I] [Fintype J] (F : PieceModels G I)
    (old : J → AttachedTree G) (A : Finset I) :
    (∑ i,((F.keep A).replacement i).graph.edgeSet.ncard)+(∑ j,(F.exceptions old A j).edges)=
    (∑ i,(F.replacement i).graph.edgeSet.ncard)+(∑ j,(old j).edges) := by
  classical
  rw [cleaned_exception_sum (f:=AttachedTree.edges)]
  change (∑ i : Kept A,(F.replacement i.val).graph.edgeSet.ncard)+
      ((∑ j,(old j).edges)+∑ i : A,(F.original i.val).graph.edgeSet.ncard)=_
  simp_rw [fun i : A => (F.original i.val).edges]
  have split := cleaned_sum A (fun i => (F.replacement i).graph.edgeSet.ncard)
  omega

theorem cleaned_arms [Fintype I] (F : PieceModels G I) (A : Finset I) :
    (∑ i : A,((F.piece i).extra+1))+(F.keep A).arms=F.arms :=
  cleaned_sum A (fun i => (F.piece i).extra+1)

/-- Quantitative bounds after removing at most half the regular rows.
The factors of two account for the smaller denominator in the average
and maximum errors. -/
theorem cleaned_density [Fintype I] (F : PieceModels G I) (A : Finset I) {M C D : ℕ}
    (sparse : 2*A.card≤Fintype.card I) (upper : M≤D*Fintype.card I)
    (lower : 4*Fintype.card I≤M) (budget : (∑ i,F.err i)≤C*Fintype.card I)
    (maximal : ∀ i,24*F.err i≤Fintype.card I) :
    M≤(2*D)*Fintype.card (Kept A) ∧ 4*Fintype.card (Kept A)≤M ∧
    (∑ i,(F.keep A).err i)≤(2*C)*Fintype.card (Kept A) ∧
    ∀ i,12*(F.keep A).err i≤Fintype.card (Kept A) := by
  classical
  have split := cleaned_card A
  have scale : Fintype.card I ≤ 2*Fintype.card (Kept A) := by omega
  have bill := cleaned_sum A F.err
  refine ⟨upper.trans ((Nat.mul_le_mul_left D scale).trans_eq (by ring)),by omega,?_,?_⟩
  · change (∑ i : Kept A,F.err i)≤_
    have h : (∑ i : Kept A,F.err i)≤∑ i,F.err i := by omega
    exact h.trans (budget.trans ((Nat.mul_le_mul_left C scale).trans_eq (by ring)))
  · intro i
    have h := maximal i.val
    change 12*F.err i.val≤_
    omega

/-- Costs of promoted pieces at a fixed final radius, from their ambient
covers and the original realization data of the recovered pieces. -/
theorem promoted_number (conn : G.Connected) (F : PieceModels G I) (A : Finset I) (R : ℕ)
    (original : ∀ i,Set.range (F.original i).attach=(F.piece i).support)
    (metric : ∀ i x y,G.dist ((F.original i).attach x) ((F.original i).attach y)=
      (F.original i).graph.dist x y)
    (covers : ∀ i∈A,∃ Z : Finset V,Z.card≤(F.piece i).extra ∧
      ∀ x∈(F.piece i).support,∃ z∈Z,G.dist z x≤R) :
    ∀ i : A,(F.attached i.val).number R ≤ (F.piece i.val).extra := by
  intro i
  obtain ⟨Z,bound,cover⟩ := covers _ i.property
  exact (local_number_of_ambient_cover (F.original i.val).tree conn (F.original i.val).attach
    (metric i.val) R Z (fun x => cover _ ((original i.val) ▸ Set.mem_range_self x))).trans bound

/-- The final arm window and the uniform reservation bound do not depend
on the radius at which the promoted covers are requested. -/
theorem cleaned_window [Fintype I] [Fintype J] (F : PieceModels G I)
    (old : J → AttachedTree G) (A : Finset I) {R M B E W : ℕ}
    (window : F.arms≤M+W ∧ M≤F.arms+W) (width : ∀ i,(F.piece i).extra+1≤B)
    (oldCost : (∑ j,(old j).number R)≤E)
    (promoted : ∀ i : A,(F.attached i.val).number R ≤ (F.piece i.val).extra) :
    let S := F.keep A
    let e := ∑ j,(F.exceptions old A j).number R
    e≤E+B*A.card ∧ S.arms+e≤M+(W+E) ∧ M≤S.arms+e+(W+B*A.card) := by
  classical
  intro S e
  have split := cleaned_arms F A
  have costs := cleaned_exception_sum F old A (fun T => T.number R)
  change e=_ at costs
  have saved : (∑ i : A,(F.attached i.val).number R) ≤ ∑ i : A,((F.piece i).extra+1) :=
    sum_le_sum (fun i _ => (promoted i).trans (Nat.le_succ _))
  have cap : (∑ i : A,((F.piece i).extra+1))≤B*A.card := by
    calc
      _ ≤ ∑ _ : A,B := sum_le_sum (fun i _ => width i.val)
      _ = _ := by simp [Nat.mul_comm]
  change _+S.arms=_ at split
  omega

#print axioms cleaned_support
#print axioms cleaned_edges
#print axioms cleaned_density
#print axioms promoted_number
#print axioms cleaned_window
end GraphBurning.StarExtraction
