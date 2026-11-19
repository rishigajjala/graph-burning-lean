import BurningCleanedStarFamily
import BurningReplacementSurplus

open SimpleGraph Finset Filter GraphBurningProbe
open scoped Classical
namespace GraphBurning.StarExtraction

variable {V I J : Type*} [Fintype I] [Fintype J] {G : SimpleGraph V}

/-- The original row before any promotion. The old equal-radius covering
number can depend on the later final shift; its bound is supplied separately. -/
structure CleanableRow (F : PieceModels G I) (old : J → AttachedTree G)
    (M : ℕ) (Z : Finset V) (W E B C D : ℕ) : Prop where
  provisional : ProvisionalRow F M Z W E B C
  lowerArms : M≤F.arms+W
  width : ∀ i,(F.piece i).extra+1≤B
  density : M≤D*Fintype.card I
  space : 4*Fintype.card I≤M
  maxError : ∀ i,24*F.err i≤Fintype.card I
  support : ∀ i,Set.range (F.original i).attach=(F.piece i).support
  dist : ∀ i x y,G.dist ((F.original i).attach x) ((F.original i).attach y)=
    (F.original i).graph.dist x y
  cover : ∀ x,(∃ i,x∈(F.piece i).support) ∨ ∃ j,x∈Set.range (old j).attach
  edges : (∑ i,(F.replacement i).graph.edgeSet.ncard)+(∑ j,(old j).edges)<M*M

/-- Geometry and bounds for the final schedule on a cleaned row. -/
structure CleanedRow (F : PieceModels G I) (old : J → AttachedTree G) (A : Finset I)
    (M K k W E B C D : ℕ) : Prop where
  density : M≤D*Fintype.card (Kept A)
  space : 4*Fintype.card (Kept A)≤M
  regular : ∀ i,((F.keep A).piece i).regular M ((F.keep A).err i)
  sumError : (∑ i,(F.keep A).err i)≤C*Fintype.card (Kept A)
  maxError : ∀ i,12*(F.keep A).err i≤Fintype.card (Kept A)
  cover : ∀ x,(∃ i,x∈((F.keep A).piece i).support) ∨ ∃ j y,(F.exceptions old A j).attach y=x
  edges : (∑ i,((F.keep A).replacement i).graph.edgeSet.ncard)+(∑ j,(F.exceptions old A j).edges)<M*M
  apart : ∀ i,∀ a b,a≠b → 2*(M-k)<
    ((F.keep A).original i).graph.dist (((F.keep A).original i).tip a) (((F.keep A).original i).tip b)
  promoted : ∀ i : A,(F.attached i.val).number (M-K)+1≤(F.piece i.val).extra+1
  budget : (∑ j,(F.exceptions old A j).number (M-K))≤E
  upperArms : (F.keep A).arms+(∑ j,(F.exceptions old A j).number (M-K))≤M+W
  lowerArms : M≤(F.keep A).arms+(∑ j,(F.exceptions old A j).number (M-K))+W
  floor : ∀ a d,d≤W → ∀ i,-((B*(k+W) : ℕ):ℤ)≤(F.keep A).surplus (M+d-a) i

theorem cleanedRow_of_covers (conn : G.Connected) (F : PieceModels G I) (old : J → AttachedTree G)
    (A : Finset I) {M W E B C D K k : ℕ} {Z : Finset V}
    (row : CleanableRow F old M Z W E B C D)
    (sparse : 2*A.card≤Fintype.card I)
    (apart : ∀ i∉A,∀ a b,a≠b → 2*(M-k)<
      (F.original i).graph.dist ((F.original i).tip a) ((F.original i).tip b))
    (cost : (∑ j,(old j).number (M-K))≤E)
    (covers : ∀ i∈A,∃ centers : Finset V,centers.card≤(F.piece i).extra ∧
      ∀ x∈(F.piece i).support,∃ z∈centers,G.dist z x≤M-K) :
    CleanedRow F old A M K k (W+E+B*A.card) (E+B*A.card) B (2*C) (2*D) := by
  classical
  obtain ⟨_,upper,_,_,reg,total,_,_⟩ := row.provisional
  obtain ⟨den,space,sumE,maxE⟩ := cleaned_density F A sparse row.density row.space total row.maxError
  have promote := promoted_number conn F A (M-K) row.support row.dist covers
  obtain ⟨budget,up,low⟩ := cleaned_window F old A ⟨upper,row.lowerArms⟩ row.width cost promote
  refine ⟨den,space,fun i => reg i.val,sumE,maxE,
    fun x => (cleaned_support F old A row.support x).2 (row.cover x),?_,fun i => apart i.val i.property,
    fun i => Nat.succ_le_succ (promote i),budget,?_,?_,?_⟩
  · rw [cleaned_edges]
    exact row.edges
  · omega
  · omega
  · intro a d cap i
    have h := surplus_floor_of_separation (F.keep A) i (M:=M) (a:=a) (d:=d) (row.width i.val)
      (fun x y ne => (apart i.val i.property x y ne).le)
    have bound := Nat.mul_le_mul_left B (Nat.add_le_add_left cap k)
    omega

/-- Select the subsequence and the fixed separation rank *before* the
final shift. Whenever that shift is later specified, the promoted pieces
save an arm and the entire cleaned row satisfies common schedule bounds. -/
theorem cleaned_sequence {X Y T : ℕ → Type*} [∀ n,Fintype (Y n)] [∀ n,Fintype (T n)]
    {H : ∀ n,SimpleGraph (X n)} (conn : ∀ n,(H n).Connected)
    (F : ∀ n,PieceModels (H n) (Y n)) (old : ∀ n,T n → AttachedTree (H n))
    (M : ℕ → ℕ) (Z : ∀ n,Finset (X n)) {W E B C D : ℕ}
    (large : Tendsto (fun n => Fintype.card (Y n)) atTop atTop)
    (rows : ∀ᶠ n in atTop,CleanableRow (F n) (old n) (M n) (Z n) W E B C D)
    (cost : ∀ K : ℕ,∀ᶠ n in atTop,(∑ j,(old n j).number (M n-K))≤E) :
    ∃ k c : ℕ,c≤W+E+(12*C+1) ∧ ∃ σ : ℕ → ℕ,StrictMono σ ∧
      ∃ moved : ∀ j,Finset (Y (σ j)),
        (∀ j,(moved j).card=c ∧ (k+j+1)^2≤M (σ j)) ∧
        ∀ K : ℕ,∀ᶠ j in atTop,
          CleanedRow (F (σ j)) (old (σ j)) (moved j) (M (σ j)) K k
            (W+E+B*c) (E+B*c) B (2*C) (2*D) := by
  have prov := rows.mono (fun _ h => h.provisional)
  obtain ⟨k,c,cap,σ,mono,A,size,apart,covers⟩ := counterexample_pruning conn F M Z large prov
  refine ⟨k,c,cap,σ,mono,A,size,?_⟩
  intro K
  filter_upwards [mono.tendsto_atTop.eventually rows,mono.tendsto_atTop.eventually (cost K),
    (tendsto_atTop.mp (large.comp mono.tendsto_atTop)) (2*c),covers K] with j row oldCost grown cover
  have count := (size j).1
  have sparse : 2*(A j).card≤Fintype.card (Y (σ j)) := by rw [count]; exact grown
  simpa only [count] using cleanedRow_of_covers (conn (σ j)) (F (σ j)) (old (σ j)) (A j)
    row sparse (apart j) oldCost cover

#print axioms cleanedRow_of_covers
#print axioms cleaned_sequence
end GraphBurning.StarExtraction
