import BurningDenseShapeGroups
import BurningCleanedStarFamily
import BurningProvisionalStarModels

open SimpleGraph Finset GraphBurningProbe
open GraphBurning.IntervalCover GraphBurning.StarExtraction
open scoped Classical

namespace GraphBurning.DenseSquare.DeficitPartition

variable {V : Type} [Fintype V] {G : SimpleGraph V} {M s k : ℕ}
variable {mark : Fin k → Tripod G (M/1000000000000000+1)}

/-- The original exceptional family on the common vertex set of the
square tree, including every remaining interval. -/
def old (D : DeficitPartition M s mark) {ε : ℝ} (i : D.Nonstar ε) : AttachedTree G :=
  let Q := D.piece (D.nonstarIdx i)
  ⟨Q.V,Q.G,Q.tree,Q.embed⟩

theorem recovered_cover (D : DeficitPartition M s mark) [Nontrivial V] (tree : G.IsTree)
    {ε : ℝ} {sc : ScalesAt ε} {B : ℕ} (R : RecoveredStars (D.packed sc) M B) (x : V) :
    (∃ i,x∈(R.models.piece i).support) ∨ ∃ j : D.Nonstar ε,x∈Set.range (D.old j).attach := by
  rcases D.stars_or_nonstars_cover tree sc x with ⟨i,m⟩|⟨j,y,eq⟩
  · exact Or.inl ⟨i,(R.support i).symm ▸ m⟩
  · exact Or.inr ⟨j,y,eq⟩

theorem recovered_edges (D : DeficitPartition M s mark) {ε : ℝ} {sc : ScalesAt ε}
    {B : ℕ} (R : RecoveredStars (D.packed sc) M B) :
    (∑ i,(R.models.replacement i).graph.edgeSet.ncard)+(∑ i : D.Nonstar ε,(D.old i).edges)=
      G.edgeFinset.card := by
  simp_rw [R.replacement_edges]
  let f (i : D.Idx) := (D.piece i).G.edgeSet.ncard
  change _ +(∑ i : D.Nonstar ε,f (D.nonstarIdx i))=_
  rw [D.nonstar_sum]
  exact D.edge_total sc

/-- The original exception requests and their positive length gap at any
fixed final shift. The threshold is uniform over the partition row. -/
theorem eventual_old_laws (s shift : ℕ) {ε : ℝ} (ep : 0<ε) (small : ε<1) :
    ∃ N : ℕ,∀ M≥N,∀ {V : Type} [Fintype V] {G : SimpleGraph V} {k : ℕ}
      {mark : Fin k → Tripod G (M/1000000000000000+1)} (D : DeficitPartition M s mark),
      (∑ i : D.Nonstar ε,(D.old i).number (M-shift))≤Fintype.card (D.Nonstar ε)*(2*maxArms) ∧
      ∀ i : D.Nonstar ε,((D.old i).number (M-shift):ℝ)*M+ε*M/4≤((D.old i).edges:ℝ) := by
  obtain ⟨N,works⟩ := eventual_nonstar_laws s shift ep small
  refine ⟨N,?_⟩
  intro M big V _ G k mark D
  obtain ⟨cost,edge⟩ := works M big D
  have sum := Finset.sum_le_sum (fun i (_ : i∈(univ : Finset (D.Nonstar ε))) => cost i)
  refine ⟨?_,edge⟩
  rw [sum_const,card_univ,nsmul_eq_mul] at sum
  exact sum


private theorem promoted_arithmetic {p n M s b e ε : ℝ}
    (n0 : 0<n) (s0 : 0≤s) (sum : n+s=M) (en : 0≤ε) (small : 6*ε≤1)
    (budget : 2*p*s≤M) (length : |e/n-p|≤ε) (saving : b+1≤p) :
    b*M+ε*M/4≤e := by
  have M0 : 0≤M := by linarith only [n0,s0,sum]
  have eLo : (p-ε)*n≤e := (le_div_iff₀ n0).1 (by linarith only [(abs_le.mp length).1])
  have edge := mul_le_mul_of_nonneg_right saving M0
  have max := mul_le_mul_of_nonneg_right small M0
  have drop := mul_nonneg en s0
  rw [←sum] at max edge budget ⊢
  nlinarith only [eLo,edge,max,budget,drop,n0,s0]

/-- A promoted star that saves one ball pays the same linear premium as
an original exception. This uses its measured edge count before replacement. -/
theorem promoted_gap (D : DeficitPartition M s mark) {ε : ℝ} {sc : ScalesAt ε} {B : ℕ}
    (R : RecoveredStars (D.packed sc) M B) (i : ↥(D.stars ε)) (shift : ℕ)
    (ep : 0<ε) (small : 6*ε≤1) (budget : 2*maxArms*s≤M)
    (saving : (R.models.attached i).number (M-shift)+1≤(R.models.piece i).extra+1) :
    ((R.models.attached i).number (M-shift):ℝ)*M+ε*M/4≤((R.models.attached i).edges:ℝ) := by
  let P := D.packed sc i
  have pB := (D.packed_bounds sc (by linarith only [small]) i).2
  rw [R.extra] at saving
  have t : (R.models.attached i).edges=P.graph.edgeFinset.card := by
    change (R.models.original i).graph.edgeSet.ncard=_
    rw [(R.models.original i).edges,R.replacement_edges,←P.graph.coe_edgeFinset,Set.ncard_coe_finset]
  have b := Nat.mul_le_mul_right s (Nat.mul_le_mul_left 2 pB)
  have b' : 2*((P.extra:ℝ)+1)*(s:ℝ)≤(M:ℝ) := by exact_mod_cast b.trans budget
  rw [t]
  apply promoted_arithmetic (p := (P.extra:ℝ)+1) (n := ((M-s:ℕ):ℝ)) (s := (s:ℝ))
    (Nat.cast_pos.mpr D.scale_pos) (Nat.cast_nonneg s) (by exact_mod_cast D.restore) ep.le small b'
  · exact P.length
  · exact_mod_cast saving

/-- A member of either exceptional family pays the fixed surplus at the
final shift, so a nonempty mixed family pays it at least once. -/
theorem eventual_mixed_gap (s shift : ℕ) {ε : ℝ} (ep : 0<ε) (small : 6*ε≤1) :
    ∃ N : ℕ,∀ M≥N,∀ {V : Type} [Fintype V] {G : SimpleGraph V} {k : ℕ}
      {mark : Fin k → Tripod G (M/1000000000000000+1)} (D : DeficitPartition M s mark)
      (sc : ScalesAt ε) {B : ℕ} (R : RecoveredStars (D.packed sc) M B) (A : Finset ↥(D.stars ε)),
      (∀ i : A,(R.models.attached i.val).number (M-shift)+1≤(R.models.piece i.val).extra+1) →
      Nonempty (D.Nonstar ε ⊕ ↥A) →
      let U := R.models.exceptions (D.old (ε:=ε)) A
      ((∑ j,(U j).number (M-shift):ℕ):ℝ)*M+(ε/4)*M≤∑ j,((U j).edges:ℝ) := by
  obtain ⟨N,old⟩ := eventual_old_laws s shift ep (by linarith only [small])
  refine ⟨max N (2*maxArms*s),?_⟩
  intro M wide V _ G k mark D sc B R A saving present U
  letI := present
  have h₀ := (old M ((le_max_left ..).trans wide) D).2
  have each (j : D.Nonstar ε ⊕ ↥A) :
      ((U j).number (M-shift):ℝ)*M+ε*M/4 ≤ ((U j).edges:ℝ) := by
    cases j with
    | inl j => exact h₀ j
    | inr i => exact D.promoted_gap R i.val shift ep small ((le_max_right ..).trans wide) (saving i)
  have total := sum_le_sum (fun j (_ : j∈(univ : Finset (D.Nonstar ε ⊕ ↥A))) => each j)
  simp only [sum_add_distrib,←sum_mul,sum_const,card_univ,nsmul_eq_mul,←Nat.cast_sum] at total
  have card : (1:ℝ)≤Fintype.card (D.Nonstar ε ⊕ ↥A) := by exact_mod_cast Fintype.card_pos
  have cap := mul_le_mul_of_nonneg_right card (show 0≤ε*M/4 by positivity)
  rw [one_mul] at cap
  rw [←Nat.cast_sum,show ε/4*(M:ℝ)=ε*M/4 by ring]
  exact (add_le_add (le_refl _) cap).trans total

end GraphBurning.DenseSquare.DeficitPartition
#print axioms GraphBurning.DenseSquare.DeficitPartition.recovered_cover
#print axioms GraphBurning.DenseSquare.DeficitPartition.recovered_edges
#print axioms GraphBurning.DenseSquare.DeficitPartition.eventual_old_laws

#print axioms GraphBurning.DenseSquare.DeficitPartition.eventual_mixed_gap
