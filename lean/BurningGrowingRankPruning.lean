import BurningReplacementSurplus

open SimpleGraph Finset Filter
open scoped Classical

namespace GraphBurning.StarExtraction

/-- A bounded nested family can be pruned at one fixed rank. On the selected
rows the same members remain eligible at a growing rank, with the square of
that rank bounded by the available round count. -/
theorem prune_ranks {I : ℕ → Type*} (E : ∀ n,ℕ → Finset (I n))
    (nested : ∀ n,Antitone (E n)) (M : ℕ → ℕ) (grows : Tendsto M atTop atTop)
    {k₀ B : ℕ} (few : ∀ᶠ n in atTop,(E n k₀).card≤B) :
    ∃ k₁≥k₀,∃ c≤B,∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ j,(k₁+j+1)^2≤M (σ j) ∧ (E (σ j) k₁).card=c ∧ E (σ j) k₁=E (σ j) (k₁+j) := by
  classical
  let recurring (c : ℕ) := ∀ k≥k₀,∀ N,∃ n≥N,c≤(E n k).card
  let S := (range (B+1)).filter recurring
  have live : S.Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),fun k _ N => ⟨N,le_rfl,Nat.zero_le _⟩⟩⟩
  let c := S.max' live
  have cin := mem_filter.mp (S.max'_mem live)
  have often : recurring c := cin.2
  have cap : c≤B := by have h := mem_range.mp cin.1; change c<B+1 at h; omega
  obtain ⟨N₀,bound⟩ := eventually_atTop.mp few
  have stop : ¬recurring (c+1) := by
    intro more
    obtain ⟨n,hn,high⟩ := more k₀ le_rfl N₀
    have small := bound n hn
    have inside : c+1∈S := mem_filter.mpr ⟨mem_range.mpr (by omega),more⟩
    have h : c+1≤c := S.le_max' _ inside
    omega
  dsimp only [recurring] at stop
  push Not at stop
  obtain ⟨k₁,atLeast,N,maxCount⟩ := stop
  have available (j lower : ℕ) : ∃ n≥lower,(k₁+j+1)^2≤M n ∧
      (E n k₁).card=c ∧ E n k₁=E n (k₁+j) := by
    obtain ⟨nM,large⟩ := eventually_atTop.mp ((tendsto_atTop.mp grows) ((k₁+j+1)^2))
    obtain ⟨n,hn,tall⟩ := often (k₁+j) (by omega) (max N (max nM lower))
    have old := maxCount n (by omega)
    have sub := nested n (show k₁≤k₁+j by omega)
    have sizes := card_le_card sub
    exact ⟨n,by omega,large n (by omega),by omega,(eq_of_subset_of_card_le sub (by omega)).symm⟩
  let pick (j lower : ℕ) := (available j lower).choose
  let σ : ℕ → ℕ := Nat.rec (pick 0 0) (fun j last => pick (j+1) (last+1))
  have mono : StrictMono σ := strictMono_nat_of_lt_succ (fun j => (available (j+1) (σ j+1)).choose_spec.1)
  refine ⟨k₁,atLeast,c,cap,σ,mono,fun j => ?_⟩
  cases j with
  | zero => exact (available 0 0).choose_spec.2
  | succ j => exact (available (j+1) (σ j+1)).choose_spec.2

variable {V I : Type*} [Fintype I] {G : SimpleGraph V}

/-- Recovered pieces with two original deepest tips that fit at rank k. -/
noncomputable def shortAtRank (F : PieceModels G I) (M k : ℕ) := univ.filter fun i =>
  ∃ a b,a≠b ∧ (F.original i).graph.dist ((F.original i).tip a) ((F.original i).tip b)≤2*(M-k)

theorem shortAtRank_antitone (F : PieceModels G I) (M : ℕ) : Antitone (shortAtRank F M) := by
  intro k l le i hi
  obtain ⟨a,b,ab,near⟩ := (mem_filter.mp hi).2
  exact mem_filter.mpr ⟨mem_univ _,a,b,ab,by omega⟩

/-- Along a counterexample sequence only a fixed bounded number of recovered
pieces need be moved. Every remaining piece has separated tips at a single
fixed rank. All moved pieces supply a short pair at the same growing rank. -/
theorem prune_tip_ranks {V I : ℕ → Type*} [∀ n,Fintype (I n)] {G : ∀ n,SimpleGraph (V n)}
    (F : ∀ n,PieceModels (G n) (I n)) (M : ℕ → ℕ) (grows : Tendsto M atTop atTop) {k₀ B : ℕ}
    (few : ∀ᶠ n in atTop,(shortAtRank (F n) (M n) k₀).card≤B) :
    ∃ k₁≥k₀,∃ c≤B,∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ j,
      (k₁+j+1)^2≤M (σ j) ∧ ∃ A : Finset (I (σ j)),A.card=c ∧
        (∀ i∉A,∀ a b,a≠b → 2*(M (σ j)-k₁)<
          ((F (σ j)).original i).graph.dist (((F (σ j)).original i).tip a) (((F (σ j)).original i).tip b)) ∧
        ∀ i∈A,∃ a b,a≠b ∧ ((F (σ j)).original i).graph.dist (((F (σ j)).original i).tip a)
          (((F (σ j)).original i).tip b) ≤ 2*(M (σ j)-(k₁+j)) := by
  obtain ⟨k₁,large,c,cb,σ,mono,all⟩ := prune_ranks (fun n => shortAtRank (F n) (M n))
    (fun n => shortAtRank_antitone _ _) M grows few
  refine ⟨k₁,large,c,cb,σ,mono,fun j => ?_⟩
  obtain ⟨scale,card,eq⟩ := all j
  refine ⟨scale,shortAtRank (F (σ j)) (M (σ j)) k₁,card,?_,?_⟩
  · intro i hi a b ne
    exact lt_of_not_ge (fun near => hi (mem_filter.mpr ⟨mem_univ _,a,b,ne,near⟩))
  · intro i hi
    rw [eq] at hi
    exact (mem_filter.mp hi).2

#print axioms prune_ranks
#print axioms prune_tip_ranks
end GraphBurning.StarExtraction
