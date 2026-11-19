import BurningDenseSavings
import BurningMarkedRealization

open Finset SimpleGraph
open GraphBurning.TripodPartition
open GraphBurning.BudgetDiscretization GraphBurning.MetricRealization
open GraphBurning.StarStability GraphBurningProbe
open scoped Classical

namespace GraphBurning.DenseMatch

variable {V I : Type*} {G : SimpleGraph V} {L : ℕ} {allow : I → Set (Sym2 V)}

private theorem sum_get {P A : Type*} (ps : List P) (f : P → A)
    [AddCommMonoid A] : (∑ i : Fin ps.length, f (ps.get i)) = (ps.map f).sum := by
  rw [← List.sum_ofFn]
  change (List.ofFn (f ∘ ps.get)).sum = _
  rw [← List.map_ofFn,List.ofFn_get]

private theorem marked_count_eq (ps : List (Piece G I L allow)) :
    (markedCount ps : ℝ) = ∑ i : Fin ps.length, if 0 < (ps.get i).marks then 1 else 0 := by
  have eq : markedCount ps = (ps.map fun Q => if 0 < Q.marks then (1:ℕ) else 0).sum := by
    induction ps with
    | nil => simp [markedCount]
    | cons Q ps ih =>
      by_cases h : 0 < Q.marks
      · simp [markedCount,h,← ih,Nat.add_comm]
      · simp [markedCount,h,← ih]
  rw [← sum_get] at eq
  rw [eq,Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  split <;> simp

/-- Every original vertex is contained in a piece, since a connected
nontrivial tree has an incident edge at every vertex. -/
theorem partition_covers_vertices [Fintype V] [Nontrivial V] (tree : G.IsTree)
    {a k : ℕ} {ps : List (Piece G I L allow)}
    (part : Partition a G.edgeFinset.card k G.edgeFinset ps) (x : V) :
    ∃ i : Fin ps.length, ∃ y : (ps.get i).V, (ps.get i).embed y = x := by
  obtain ⟨z,hz⟩ := tree.connected.preconnected.exists_adj_of_nontrivial x
  obtain ⟨Q,hQ,he⟩ := part.covered s(x,z) (G.mem_edgeFinset.mpr hz)
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hQ
  subst Q
  obtain ⟨e,_,map⟩ := mem_image.mp he
  have hit : x ∈ Sym2.map (ps.get i).embed e := map ▸ Sym2.mem_mk_left x z
  obtain ⟨y,_,eq⟩ := Sym2.mem_map.mp hit
  exact ⟨i,y,eq⟩

private theorem aggregate_marked_gain {P h k : ℕ} (Ppos : 0 < P) (hpos : 0 < h)
    {ps : List (Piece G I L allow)} {n : ℕ} {E : Finset (Sym2 V)}
    (part : Partition (h*P) n k E ps) (budget : n ≤ 2*P*P)
    {c δ d₀ η : ℝ} (many : c*(P:ℝ) ≤ k) (arms : δ*(P:ℝ) ≤ L) (δn : 0 ≤ δ)
    (large_h : 2 ≤ c*(h:ℝ)) (d₀n : 0 ≤ d₀)
    (ηle : η ≤ (h:ℝ)*d₀*((c-2/(h:ℝ))*δ/(2*(h:ℝ))))
    (d : Fin ps.length → ℝ) (dn : ∀ i, 0 ≤ d i)
    (marked : ∀ i, 0 < (ps.get i).marks → d₀ ≤ d i) :
    η*(P:ℝ) ≤ ∑ i, ((ps.get i).size/(P:ℝ))*d i := by
  have pp : 0 < (P : ℝ) := Nat.cast_pos.mpr Ppos
  have hn : 0 ≤ (h : ℝ) := Nat.cast_nonneg _
  have qty := part.scaled_marked_count Ppos hpos budget many arms δn large_h
  let z : ℝ := (h:ℝ)*d₀
  have zn : 0 ≤ z := mul_nonneg hn d₀n
  calc
    _ ≤ (z*((c-2/(h:ℝ))*δ/(2*(h:ℝ))))*(P:ℝ) := mul_le_mul_of_nonneg_right ηle pp.le
    _ = z*(((c-2/(h:ℝ))*δ/(2*(h:ℝ)))*(P:ℝ)) := by ring
    _ ≤ z*(markedCount ps:ℝ) := mul_le_mul_of_nonneg_left qty zn
    _ = ∑ i : Fin ps.length, z*(if 0 < (ps.get i).marks then 1 else 0) := by
      rw [marked_count_eq,mul_sum]
    _ ≤ _ := by
      apply sum_le_sum
      intro i _
      split
      · rename_i hi
        rw [mul_one]
        have hs : (h:ℝ)*(P:ℝ) ≤ ((ps.get i).size:ℝ) := by
          exact_mod_cast (part.bounds _ (List.get_mem ps i)).1
        exact mul_le_mul ((le_div_iff₀ pp).2 hs) (marked i hi) d₀n (by positivity)
      · rw [mul_zero]
        exact mul_nonneg (by positivity) (dn i)

/-- Apply the uniform-savings bound to the actual marked partition.
A uniform positive skew on marked pieces supplies the aggregate gain;
the other pieces can use skew zero. -/
theorem marked_partition_savings_bounded [Fintype V] [Nontrivial V]
    (tree : G.IsTree) {h P B K k : ℕ} {ps : List (Piece G I L allow)}
    (part : Partition (h*P) G.edgeFinset.card k G.edgeFinset ps)
    (Ppos : 0 < P) (hpos : 0 < h) (Bpos : 0 < B) (Kmin : 2 ≤ K)
    {c δ d₀ η : ℝ} (many : c*(P:ℝ) ≤ k) (arms : δ*(P:ℝ) ≤ L) (δn : 0 ≤ δ)
    (large_h : 2 ≤ c*(h:ℝ)) (d₀n : 0 ≤ d₀)
    (ηpos : 0 < η) (ηcap : η ≤ 1)
    (ηle : η ≤ (h:ℝ)*d₀*((c-2/(h:ℝ))*δ/(2*(h:ℝ))))
    (AB : 5*(h:ℝ) < B) (correction : 2*(5*(h:ℝ))/(B-5*(h:ℝ)) ≤ η/4)
    (cutoff : 2*((12*(B : ℝ)^2+2*(B : ℝ)^3)/(η/4)^4)/((K : ℝ)-1) < 1/32)
    (edge_budget : G.edgeFinset.card ≤ 2*P*P)
    (edge_order : G.edgeFinset.card ≤ (P+reserve B K)^2)
    (room : ((reserve B K:ℕ):ℝ)^2 ≤ (P:ℝ))
    (u d : Fin ps.length → ℝ)
    (un : ∀ i, 0 ≤ u i) (ua : ∀ i, u i ≤ ((ps.get i).size:ℝ)/P)
    (dn : ∀ i, 0 ≤ d i) (d1 : ∀ i, d i ≤ 1)
    (marked : ∀ i, 0 < (ps.get i).marks → d₀ ≤ d i)
    (uniform : ∀ i, ∀ w ∈ stdSimplex ℝ (ps.get i).V,
      let Q := ps.get i
      let m := metricConcentration (vertex (scaledSegments Q.tree Q.root P)) w
      1 ≤ (((Q.size:ℝ)/P)-u i)*J m 0 1)
    (skews : ∀ i, ∀ w ∈ stdSimplex ℝ (ps.get i).V,
      let Q := ps.get i
      let m := metricConcentration (vertex (scaledSegments Q.tree Q.root P)) w
      1 ≤ ((Q.size:ℝ)/P)*(J m 0 1 - d i*skew m))
    (bad : ¬ BurnsWithin G (P+reserve B K)) :
    (∑ i, u i) ≤ 4*(reserve B K:ℝ)+2 := by
  let a (i : Fin ps.length) := ((ps.get i).size:ℝ)/P
  have pp : 0 < (P:ℝ) := Nat.cast_pos.mpr Ppos
  have aA (i : Fin ps.length) : a i ≤ 5*(h:ℝ) := by
    apply (div_le_iff₀ pp).2
    have hb := (part.bounds _ (List.get_mem ps i)).2
    exact_mod_cast (show (ps.get i).size ≤ (5*h)*P by simpa [Nat.mul_assoc] using hb)
  have size_sum : (∑ i : Fin ps.length, (ps.get i).size) = G.edgeFinset.card :=
    (sum_get ps Piece.size).trans part.totals
  have lengthBudget : (∑ i, a i) ≤ ((P:ℝ)+reserve B K)^2/(P:ℝ) := by
    simp only [a,← sum_div,← Nat.cast_sum,size_sum]
    exact div_le_div_of_nonneg_right (by exact_mod_cast edge_order) pp.le
  have gain := aggregate_marked_gain Ppos hpos part edge_budget many arms δn large_h d₀n ηle d dn marked
  exact uniform_savings_bounded tree.connected (fun i => (ps.get i).G) (fun i => (ps.get i).tree)
    (fun i => (ps.get i).root) (fun i => (ps.get i).embed) (partition_covers_vertices tree part)
    Ppos Bpos Kmin (by positivity) AB ηpos ηcap correction cutoff a u d aA un ua dn d1
    uniform skews lengthBudget room gain bad

end GraphBurning.DenseMatch

#print axioms GraphBurning.DenseMatch.partition_covers_vertices
#print axioms GraphBurning.DenseMatch.marked_partition_savings_bounded
