import BurningReplacementTipRigidity
import BurningUnorderedStarFamily

namespace GraphBurning.StarExtraction

open SimpleGraph Finset GraphBurningProbe GraphBurning.IntegerStar GraphBurning.ExceptionalCover
universe u
variable {V : Type u} {G : SimpleGraph V}

/-- The replacement tree records the original central tree and one
path per limb with the same number of edges. Only its tip distances
are needed in the strict deficit case. -/
structure Replacement (P : NearPiece G) where
  Vertex : Type u
  finite : Fintype Vertex
  graph : SimpleGraph Vertex
  tree : graph.IsTree
  tip : Fin (P.extra+1) → Vertex
  distance : ∀ i j, i≠j → graph.dist (tip i) (tip j) =
    (P.graph i).edgeSet.ncard+G.dist (P.attach i (P.root i)) (P.attach j (P.root j))+
      (P.graph j).edgeSet.ncard

instance {P : NearPiece G} (D : Replacement P) : Fintype D.Vertex := D.finite

private def reorder (P : NearPiece G) (π : Equiv.Perm (Fin (P.extra+1))) : NearPiece G where
  extra := P.extra
  Arm j := P.Arm (π j)
  finite j := P.finite (π j)
  graph j := P.graph (π j)
  tree j := P.tree (π j)
  root j := P.root (π j)
  attach j := P.attach (π j)
  core := P.core
  rootCore j := P.rootCore (π j)

/-- A strict deficit in the replacement tree gives the actual short
pair needed by the integer schedule, with the original error t.
The central diameter hypothesis allows either limb to become first. -/
theorem replacement_short_pair (P : NearPiece G) (D : Replacement P) {M K t : ℕ}
    (regular : P.regular M t) (two : 0<P.extra) (positive : 0<K)
    (core : ∀ x∈P.core, ∀ y∈P.core, G.dist x y≤t)
    (deficit : D.graph.edgeSet.ncard < (P.extra+1)*K) :
    ShortPairAt G P.support P.extra M K t := by
  classical
  obtain ⟨i,j,ne,near⟩ := short_pair_of_deficit D.tree D.tip (by simp; omega) positive (by simpa using deficit)
  let one : Fin (P.extra+1) := ⟨1,by omega⟩
  let first := Equiv.swap (0 : Fin (P.extra+1)) i
  let π := first.trans (Equiv.swap (first one) j)
  have s0 : first 0=i := by simp [first]
  have diff : i≠first one := by
    intro eq
    have same := first.injective (s0.trans eq)
    have v := congrArg Fin.val same
    simp [one] at v
  have f0 : π 0=i := by
    simp only [π,Equiv.trans_apply,s0]
    exact Equiv.swap_apply_of_ne_of_ne diff ne
  have f1 : π one=j := by simp [π]
  let Q := reorder P π
  refine ⟨Q,two,rfl,?_,?_,?_⟩
  · intro x hx
    rcases hx with h | ⟨a,y,rfl⟩
    · exact Or.inl h
    · apply Or.inr
      refine ⟨π.symm a,?_⟩
      change ∃ z : P.Arm (π (π.symm a)), P.attach (π (π.symm a)) z=P.attach a y
      rw [π.apply_symm_apply]
      exact ⟨y,rfl⟩
  · refine ⟨fun x hx => core _ (P.rootCore _) x hx,fun j => regular.2.1 (π j),fun j => regular.2.2 (π j)⟩
  · change (P.graph (π 0)).edgeSet.ncard+
      G.dist (P.attach (π 0) (P.root (π 0))) (P.attach (π one) (P.root (π one)))+
      (P.graph (π one)).edgeSet.ncard ≤ 2*K-1
    rw [f0,f1,← D.distance i j ne]
    exact near

/-- Negative total surplus, a uniform lower bound per piece, and a
total error budget are enough to choose N actual short pairs. The
remaining pieces and all exceptional balls are allocated automatically. -/
theorem burns_of_negative_replacement_surplus {I J : Type*} [Fintype I] [Nonempty I] [Fintype J]
    (conn : G.Connected) {A : J → Type*} [∀ j, Fintype (A j)] (U : ∀ j, SimpleGraph (A j))
    (trees : ∀ j, (U j).IsTree) (f : ∀ j, U j →g G)
    (P : I → NearPiece G) (D : ∀ i, Replacement (P i)) (t : I → ℕ)
    {N n M a unused e shift C B W : ℕ} (size : Fintype.card I=N+n)
    (many : ∀ i, 2≤(P i).extra) (Bpos : 0<B) (Kpos : 0<M+unused-a)
    (count : ∑ j, number (U j) (M-shift)=e) (allowance : N+e≤shift)
    (sign : a=0 ∨ unused=0) (aN : a≤N)
    (arms : (∑ i, ((P i).extra+1))+e+unused=M+a)
    (every : ∀ x, (∃ i, x∈(P i).support) ∨ ∃ j y, f j y=x)
    (model : ∀ i, (P i).regular M (t i))
    (core : ∀ i, ∀ x∈(P i).core, ∀ y∈(P i).core, G.dist x y≤t i)
    (z : I → ℤ)
    (surplus_value : ∀ i, z i = ((D i).graph.edgeSet.ncard : ℤ)-
      (((P i).extra+1)*(M+unused-a) : ℕ))
    (floor : ∀ i, -(B : ℤ)≤z i)
    (surplus : ∑ i, z i ≤ -(B : ℤ)*(N+(∑ i, t i)/(W+1) : ℕ))
    (firstRank : 2*N+3*W+1≤M) (firstSpace : 2+3*W+a≤unused+N)
    (rank : ∀ i, 2*(N+n+e)+2*t i≤M)
    (totalError : ∑ i, t i≤C*n) (maxError : ∀ i, 6*t i≤n)
    (earlySpace : 6*C+(a+e+1)≤unused+N) : BurnsWithin G M := by
  classical
  let eligible := univ.filter fun i => z i<0 ∧ t i≤W
  have enough := select_negative z t Bpos floor surplus
  apply burns_of_unordered_short_pairs conn U trees f (fun i => (P i).support) (fun i => (P i).extra) t
    eligible size enough many count allowance sign aN arms every _ _ rank totalError maxError earlySpace
  · intro i hi
    obtain ⟨negative,small⟩ := (mem_filter.mp hi).2
    have val := surplus_value i
    have deficit : (D i).graph.edgeSet.ncard < ((P i).extra+1)*(M+unused-a) := by omega
    exact ⟨replacement_short_pair (P i) (D i) (model i) (by have := many i; omega) Kpos (core i) deficit,
      by omega,by omega⟩
  · intro i
    exact ⟨P i,rfl,fun _ h => h,model i⟩

end GraphBurning.StarExtraction
