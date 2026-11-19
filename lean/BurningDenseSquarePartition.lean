import BurningMarkedCoefficientSavings
import BurningMarkedRealization

open SimpleGraph Finset GraphBurningProbe
open GraphBurning.TripodPartition GraphBurning.MetricRealization
open GraphBurning.StarStability GraphBurning.BudgetDiscretization GraphBurning.LinearStarBudget
open scoped Classical

namespace GraphBurning.DenseSquare

universe u

/-- The fixed block length is chosen before the marked-piece skew constant. -/
abbrev blockSize : ℕ := 10^30
abbrev armDenominator : ℕ := 2*10^25
noncomputable abbrev packingRate : ℝ := 1/1000000000
noncomputable abbrev armRate : ℝ := 1/1000000000000000
noncomputable abbrev markRate : ℝ := (packingRate-2/(blockSize:ℝ))*armRate/(2*(blockSize:ℝ))

theorem markRate_pos : 0<markRate := by norm_num [markRate,packingRate,armRate,blockSize]

/-- The local skew input restricted to the actual discrete pieces and simplex
demands used in the dense partition. The lower cutoff may be arbitrary. -/
def MarkedSkew (d : ℝ) (P₀ : ℕ) : Prop :=
  ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) (tree : G.IsTree) (root : V)
    (P k : ℕ), P₀≤P → 0<P → blockSize*P≤G.edgeFinset.card →
    G.edgeFinset.card≤5*(blockSize*P) → armRate*(P:ℝ)≤k → Nonempty (Tripod G k) →
    ∀ w∈stdSimplex ℝ V,
      let m := metricConcentration (vertex (scaledSegments tree root P)) w
      1≤((G.edgeFinset.card:ℝ)/P)*(J m 0 1-d*skew m)

/-- The subtrees supplied by an actual dense square-order counterexample.
Their total uniform coefficient deficit is bounded independently of the radius. -/
structure DeficitPartition {V : Type u} [Fintype V] {G : SimpleGraph V}
    (M s : ℕ) {k : ℕ} (mark : Fin k → Tripod G (M/1000000000000000+1)) where
  pieces : List (Piece G (Fin k) (M/1000000000000000+1) (fun i => (mark i).edgeSet))
  partition : Partition (blockSize*(M-s)) G.edgeFinset.card k G.edgeFinset pieces
  scale_pos : 0<M-s
  restore : M-s+s=M
  reserve_room : s^2≤M-s
  many_marked : markRate*((M-s:ℕ):ℝ)≤markedCount pieces
  deficit : (∑ i : Fin pieces.length,
    let Q := pieces.get i
    (Q.size:ℝ)/(M-s:ℕ)-coefficient (vertex (scaledSegments Q.tree Q.root (M-s))))≤4*(s:ℝ)+2

/-- All numerical reserves and graph thresholds are fixed before seeing M,
its tree, or its packing. -/
theorem partition_of_counterexample {d : ℝ} {P₀ : ℕ} (dp : 0<d) (d1 : d≤1)
    (skew_test : MarkedSkew.{u} d P₀) :
    ∃ B K N : ℕ, 0<B ∧ 2≤K ∧ ∀ M≥N, ∀ (V : Type u) [Fintype V] (G : SimpleGraph V)
      (_ : G.IsTree), Fintype.card V=M*M →
      ∀ (k : ℕ) (mark : Fin k → Tripod G (M/1000000000000000+1)),
      M/1000000000<k → Pairwise (fun i j => Disjoint (mark i).edgeSet (mark j).edgeSet) →
      ¬BurnsWithin G M → Nonempty (DeficitPartition M (DenseMatch.reserve B K) mark) := by
  classical
  let η := min 1 ((blockSize:ℝ)*d*markRate)
  have ηpos : 0<η := lt_min zero_lt_one (mul_pos (mul_pos (by norm_num) dp) markRate_pos)
  obtain ⟨B,K,bp,km,AB,corr,cut⟩ := DenseMatch.constants_exist (A := 5*(blockSize:ℝ)) (by norm_num) ηpos
  let s := DenseMatch.reserve B K
  refine ⟨B,K,s^2+4*s+blockSize+P₀+4,bp,km,?_⟩
  intro M hM V _ G tree order k mark many disj bad
  let P := M-s
  have scale : P+s=M := by dsimp [P]; omega
  have pp : 0<P := by dsimp [P]; omega
  have late : P₀≤P := by dsimp [P]; omega
  have room : s^2≤P := by dsimp [P]; omega
  have saved : 3*s≤P := by dsimp [P]; omega
  have hh : blockSize<M := by omega
  have pm : P≤M := by omega
  have mp : 0<M := by omega
  have two : 2≤M := by omega
  letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [order]; exact (show 1<2*2 by decide).trans_le (Nat.mul_le_mul two two))
  have edgeNum := tree.card_edgeFinset
  rw [order] at edgeNum
  have enough : blockSize*P≤G.edgeFinset.card := by
    have l := Nat.mul_le_mul_left blockSize pm
    have r := Nat.mul_lt_mul_of_pos_right hh mp
    omega
  have edge_budget : G.edgeFinset.card≤2*P*P := by
    have ss := Nat.mul_le_mul_left s (show s≤P by omega)
    have sp := Nat.mul_le_mul_left P saved
    rw [←scale] at edgeNum
    nlinarith only [edgeNum,ss,sp]
  have manyR : packingRate*(P:ℝ)≤k := by
    have h : P≤1000000000*k := by omega
    have r : (P:ℝ)≤1000000000*(k:ℝ) := by exact_mod_cast h
    dsimp [packingRate]; linarith
  have armsR : armRate*(P:ℝ)≤(M/1000000000000000+1:ℕ) := by
    have h : P≤1000000000000000*(M/1000000000000000+1) := by omega
    have r : (P:ℝ)≤1000000000000000*((M/1000000000000000+1:ℕ):ℝ) := by exact_mod_cast h
    dsimp [armRate]; linarith
  obtain ⟨ps,part'⟩ := TripodPartition.partition G tree mark (fun i j ne => disj ne)
    (blockSize*P) (Nat.mul_pos (by decide) pp) (by omega) enough
  have part : Partition (blockSize*P) G.edgeFinset.card k G.edgeFinset ps := by simpa only [Fintype.card_fin] using part'
  let skewAt (i : Fin ps.length) : ℝ := if 0<(ps.get i).marks then d else 0
  have skews (i : Fin ps.length) (w) (hw : w∈stdSimplex ℝ (ps.get i).V) :
      let Q := ps.get i
      let m := metricConcentration (vertex (scaledSegments Q.tree Q.root P)) w
      1≤((Q.size:ℝ)/P)*(J m 0 1-skewAt i*skew m) := by
    let Q := ps.get i
    let m := metricConcentration (vertex (scaledSegments Q.tree Q.root P)) w
    obtain ⟨l,r⟩ := part.bounds Q (List.get_mem ps i)
    by_cases marked : 0<(ps.get i).marks
    · simpa only [skewAt,if_pos marked,Q,Piece.size] using
        skew_test Q.V Q.G Q.tree Q.root P _ late pp l r armsR (Q.has_tripod marked) w hw
    · obtain ⟨cn,ca,t⟩ := coefficient_of_normalized_tree Q.tree Q.root pp
        ((Nat.mul_le_mul_right P (show 2≤blockSize by decide)).trans l)
      have test := t w hw
      have jn : 0≤J m 0 1 := by
        by_contra! neg
        have h := mul_nonpos_of_nonneg_of_nonpos cn neg.le
        change 1≤coefficient (vertex (scaledSegments Q.tree Q.root P))*J m 0 1 at test
        linarith
      simpa only [skewAt,if_neg marked,zero_mul,sub_zero,Q,Piece.size] using
        test.trans (mul_le_mul_of_nonneg_right ca jn)
  have num := part.scaled_marked_count pp (show 0<blockSize by decide) edge_budget
    manyR armsR (by norm_num [armRate]) (by norm_num [packingRate,blockSize])
  refine ⟨⟨ps,part,pp,scale,room,num,?_⟩⟩
  apply DenseMatch.total_coefficient_deficit_bounded tree part pp (by decide) bp km
      manyR armsR (by norm_num [armRate]) (by norm_num [packingRate,blockSize]) dp.le ηpos
      (min_le_left ..) (min_le_right ..) AB corr cut edge_budget _ _ skewAt _ _ _ skews
  · simpa [s,scale] using bad
  · change G.edgeFinset.card≤(P+s)^2
    rw [scale,pow_two]
    omega
  · exact_mod_cast room
  · intro i; dsimp only [skewAt]; split <;> linarith
  · intro i; dsimp only [skewAt]; split <;> linarith
  · intro i pos; dsimp only [skewAt]; rw [if_pos pos]


private theorem half_count {a b c : ℝ} (h : a≤b+c) (hc : c≤a/2) : a≤2*b := by linarith

/-- After discarding a bounded number of exceptional pieces, the marked
density supplies the arm bound M ≤ Dp with fixed D independent of B and K. -/
theorem arm_density {M s q exceptions p : ℕ} (room : s≤M-s)
    (count : markRate*((M-s:ℕ):ℝ)≤q+(exceptions:ℝ))
    (small : (exceptions:ℝ)≤markRate*((M-s:ℕ):ℝ)/2)
    (width : (blockSize-1)*q≤p) : M≤armDenominator*p := by
  let P := M-s
  have total : (M:ℝ)≤2*(P:ℝ) := by exact_mod_cast (show M≤2*P by dsimp [P]; omega)
  have many : markRate*(P:ℝ)≤2*(q:ℝ) := by
    change markRate*(P:ℝ)≤(q:ℝ)+exceptions at count
    change (exceptions:ℝ)≤markRate*(P:ℝ)/2 at small
    exact half_count count small
  have arm : ((blockSize-1:ℕ):ℝ)*q≤(p:ℝ) := by exact_mod_cast width
  have gain : 4≤(armDenominator:ℝ)*((blockSize-1:ℕ):ℝ)*markRate := by
    norm_num [armDenominator,blockSize,markRate,packingRate,armRate]
  have h := mul_le_mul_of_nonneg_left many (show 0≤(armDenominator:ℝ)*((blockSize-1:ℕ):ℝ) by positivity)
  have j := mul_le_mul_of_nonneg_left arm (Nat.cast_nonneg (α:=ℝ) armDenominator)
  have c := mul_le_mul_of_nonneg_right gain (Nat.cast_nonneg (α:=ℝ) P)
  exact_mod_cast (show (M:ℝ)≤(armDenominator:ℝ)*p by nlinarith only [total,h,j,c])

/-- The very same block size is large enough for the later interval cover. -/
theorem interval_long {M s E : ℕ} (room : s≤M-s) (enough : blockSize*(M-s)≤E) :
    24*armDenominator*M≤E := by
  have t : M≤2*(M-s) := by omega
  calc
    24*armDenominator*M ≤ 24*armDenominator*(2*(M-s)) := Nat.mul_le_mul_left _ t
    _ = (48*armDenominator)*(M-s) := by ring
    _ ≤ blockSize*(M-s) := Nat.mul_le_mul_right _ (by norm_num [armDenominator,blockSize])
    _ ≤ E := enough

end GraphBurning.DenseSquare
#print axioms GraphBurning.DenseSquare.partition_of_counterexample

#print axioms GraphBurning.DenseSquare.arm_density
#print axioms GraphBurning.DenseSquare.interval_long
