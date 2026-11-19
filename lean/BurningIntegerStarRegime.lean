import BurningDirectShortPair
import BurningTightTipPacking

namespace GraphBurning.IntegerStar

open SimpleGraph GraphBurningProbe RootedLimb
universe u
variable {V : Type u}

/-- The regular pieces in their chosen main-ball order. The width of a
piece is its number of limbs other than the first. -/
structure StarFamily (V : Type u) where
  count : ℕ
  vertices : ℕ → Set V
  width : ℕ → ℕ
  many : ∀ i<count, 2 ≤ width i

def StarFamily.arms (F : StarFamily V) : ℕ := usedBefore (fun i => F.width i+1) F.count
def StarFamily.covers (F : StarFamily V) : Prop := ∀ v, ∃ i : Fin F.count, v∈F.vertices i

/-- The finite geometric alternatives in the integer star assignment.
The ordinary rows contain rooted graph models. The short-pair
alternative specifies the independent exceptional balls and the
combined edge counts of the two short limbs. -/
inductive StarRegime (G : SimpleGraph V) (M : ℕ) (F : StarFamily V) : Prop where
  | positive (a : ℕ) (pos : 0<a) (bounded : a≤F.count) (every : F.covers)
      (count : F.arms=M+a)
      (start : ∀ i<a, HomogeneousAt G (F.vertices i) (F.width i) (M-a))
      (tail : ∀ (i : ℕ), i < F.count → a ≤ i → HomogeneousAt G (F.vertices i) (F.width i) (M-a) ∨
        ∃ t, RegularAt G (F.vertices i) (F.width i) M (i+1) t ∧ 3*t+2*a ≤ i)
  | negative (d : ℕ) (pos : 0<d) (pieces : 0<F.count) (every : F.covers)
      (count : F.arms+d=M) (first : HomogeneousAt G (F.vertices 0) (F.width 0) (M+d))
      (tail : ∀ (i : ℕ), i < F.count → 0 < i → HomogeneousAt G (F.vertices i) (F.width i) (M+d) ∨
        ∃ t, RegularAt G (F.vertices i) (F.width i) M (i+1) t ∧ 3*t+1 ≤ d+i)
  | balancedSeparated {A : Type u} [Fintype A] {T : SimpleGraph A} (tree : T.IsTree) (embed : T →g G)
      (pieces : 0<F.count) (every : F.covers) (count : F.arms=M)
      (first : F.vertices 0 ⊆ Set.range embed) (tip : Fin (F.width 0+1) → A)
      (sep : ∀ i j, i≠j → 2*(M-1)<T.dist (tip i) (tip j))
      (order : Fintype.card A ≤ (F.width 0+1)*M)
      (tail : ∀ (i : ℕ), i < F.count → 0 < i → HomogeneousAt G (F.vertices i) (F.width i) M ∨
        ∃ t, RegularAt G (F.vertices i) (F.width i) M (i+1) t ∧ 3*t+1 ≤ i)
  | balancedDouble (P : NearPiece G) (t : ℕ) (pieces : 2≤F.count) (every : F.covers) (count : F.arms=M)
      (first : F.vertices 0 ⊆ P.support) (width : P.extra=F.width 0) (regular : P.regular M t)
      (rank : 2+3*t ≤ M) (room : 1+3*t ≤ 1+usedBefore F.width F.count-F.width 0)
      (pair : let j : Fin (P.extra+1) := ⟨1,by have h := F.many 0 (by omega); omega⟩
        branchHeight (P.graph 0) (P.root 0)+G.dist (P.attach 0 (P.root 0)) (P.attach j (P.root j))+
          branchHeight (P.graph j) (P.root j) ≤ 2*(M-1))
      (second : HomogeneousAt G (F.vertices 1) (F.width 1) M)
      (tail : ∀ (i : ℕ), i < F.count → 2 ≤ i → HomogeneousAt G (F.vertices i) (F.width i) M ∨
        ∃ t, RegularAt G (F.vertices i) (F.width i) M (i+1) t ∧ 3*t+2 ≤ i)
  | shortPair (A U N e : ℕ) (X : ℕ → Set V) (sign : A=0 ∨ U=0) (AN : A≤N) (Nq : N≤F.count)
      (count : F.arms+e+U=M+A)
      (every : ∀ x, (∃ i : Fin F.count, x∈F.vertices i) ∨ ∃ j : Fin e, x∈X j)
      (first : ∀ i<N, ∃ t, ShortPairAt G (F.vertices i) (F.width i) M (M+U-A) t ∧
        2*(i+1)+3*t+1 ≤ M ∧ 2+3*t+A ≤ U+N)
      (exceptions : ∀ k<e, ∃ c : V, ∀ x∈X k, G.dist c x ≤ M-(N+k+1))
      (tail : ∀ (i : ℕ), i < F.count → N ≤ i → ∃ t,
        RegularAt G (F.vertices i) (F.width i) M (i+e+1) t ∧ 3*t+A+e+1 ≤ U+i)

/-- Any one of the five finite star-family alternatives yields a
burning schedule with the distinct integer radii 0 through M−1. -/
theorem burns_of_star_regime {G : SimpleGraph V} (conn : G.Connected) {M : ℕ} {F : StarFamily V}
    (regime : StarRegime G M F) : BurnsWithin G M := by
  cases regime with
  | positive a pos bound every count start tail =>
    exact burns_mixed_positive conn F.vertices F.width pos bound every F.many count start tail
  | negative d pos pieces every count first tail =>
    exact burns_mixed_negative conn F.vertices F.width pos pieces every F.many count first tail
  | balancedSeparated tree embed pieces every count first tip sep order tail =>
    exact burns_balanced_of_separated_tips tree conn embed F.vertices F.width pieces every F.many
      count first tip sep order tail
  | balancedDouble P t pieces every count first width regular rank room pair second tail =>
    exact burns_balanced_of_two_limbs conn P F.vertices F.width pieces every F.many
      count first width regular rank room pair second tail
  | shortPair A U N e X sign AN Nq count every first exceptions tail =>
    exact burns_short_pair_family conn F.vertices X F.width sign AN Nq F.many count every first exceptions tail

end GraphBurning.IntegerStar
