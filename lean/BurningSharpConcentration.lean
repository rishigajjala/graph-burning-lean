import BurningLocalConcentration

open MeasureTheory Set
open GraphBurning.BudgetDiscretization GraphBurning.FiniteTreeDemand GraphBurning.StarOverlap
open GraphBurning.ConcentrationReplacement
open scoped BigOperators

namespace GraphBurning.SharpConcentration

variable {X Y : Type*} [Fintype X] [PseudoMetricSpace Y] [Nonempty Y]
variable (site : X → Y)

noncomputable def demandMass (w : X → ℝ) : ℝ := ∑ x, w x

omit [Nonempty Y] in
private theorem ball_mass_le (w : X → ℝ) (nonneg : ∀ x, 0 ≤ w x) (r : ℝ) (c : Y) :
    metricBallMass site w r c ≤ metricConcentration site w r := by
  apply le_csSup _ (Set.mem_range_self c)
  use demandMass w
  rintro _ ⟨z,rfl⟩
  classical
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) fun x _ _ => nonneg x

theorem concentration_mono_weights {u w : X → ℝ} (nonneg : ∀ x, 0 ≤ w x)
    (le : ∀ x, u x ≤ w x) (r : ℝ) :
    metricConcentration site u r ≤ metricConcentration site w r := by
  obtain ⟨c,hc⟩ := metricConcentration_attained site u r
  rw [← hc]
  refine (le_trans ?_ (ball_mass_le site w nonneg r c))
  unfold metricBallMass
  exact Finset.sum_le_sum fun x _ => le x

omit [Nonempty Y] in
theorem cover_mass_one (w : X → ℝ) (nonneg : ∀ x, 0 ≤ w x)
    (r : ℝ) (z : Y) (cover : ∀ x, 0 < w x → dist z (site x) ≤ r) :
    demandMass w ≤ metricConcentration site w r := by
  classical
  apply (le_trans ?_ (ball_mass_le site w nonneg r z))
  unfold demandMass metricBallMass
  rw [Finset.sum_filter]
  apply Finset.sum_le_sum
  intro x _
  by_cases h : 0 < w x
  · simp [cover x h]
  · have zero : w x = 0 := le_antisymm (le_of_not_gt h) (nonneg x)
    simp [zero]

omit [Nonempty Y] in
theorem cover_mass_two (w : X → ℝ) (nonneg : ∀ x, 0 ≤ w x)
    (r s : ℝ) (c d : Y)
    (cover : ∀ x, 0 < w x → dist c (site x) ≤ r ∨ dist d (site x) ≤ s) :
    demandMass w ≤ metricConcentration site w r + metricConcentration site w s := by
  classical
  refine (le_trans ?_ (add_le_add (ball_mass_le site w nonneg r c) (ball_mass_le site w nonneg s d)))
  unfold demandMass metricBallMass
  rw [Finset.sum_filter,Finset.sum_filter,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  by_cases h : 0 < w x
  · rcases cover x h with l | h'
    · simp only [l, if_true, le_add_iff_nonneg_right]
      split
      · exact nonneg x
      · exact le_rfl
    · simp only [h', if_true, le_add_iff_nonneg_left]
      split
      · exact nonneg x
      · exact le_rfl
  · have zero : w x = 0 := le_antisymm (le_of_not_gt h) (nonneg x)
    simp [zero]

/-- Summing two ordinary subproblems, or the three pairwise unions of a
three-way split, uses only the mass multiplicity and the length identity. -/
theorem combine_restrictions {I : Type*} [Fintype I] (w : X → ℝ)
    (piece : I → X → ℝ) (L : I → ℝ) {a s c : ℝ}
    (w₀ : ∀ x, 0 ≤ w x) (piece₀ : ∀ i x, 0 ≤ piece i x)
    (hle : ∀ i x, piece i x ≤ w x)
    (len : ∀ i, 0 ≤ L i) (len_sum : ∑ i, L i = c*a)
    (scale : 0 ≤ s) (factor : 0 < c) (multiplicity : ∀ x, c*w x ≤ ∑ i, piece i x)
    (bound : ∀ i, demandMass (piece i)*s^2 ≤ L i*primitive (metricConcentration site (piece i)) s) :
    demandMass w*s^2 ≤ a*primitive (metricConcentration site w) s := by
  let q := primitive (metricConcentration site w) s
  have m : c*demandMass w ≤ ∑ i, demandMass (piece i) := by
    unfold demandMass
    rw [Finset.mul_sum, Finset.sum_comm]
    exact Finset.sum_le_sum fun x _ => multiplicity x
  have qp (i : I) : primitive (metricConcentration site (piece i)) s ≤ q :=
    intervalIntegral.integral_mono_on scale
      (metricConcentration_mono site (piece i) (piece₀ i)).intervalIntegrable
      (metricConcentration_mono site w w₀).intervalIntegrable
      (fun r _ => concentration_mono_weights site w₀ (hle i) r)
  have calcBound : c*(demandMass w*s^2) ≤ c*(a*q) := calc
    _ = (c*demandMass w)*s^2 := by ring
    _ ≤ (∑ i, demandMass (piece i))*s^2 := mul_le_mul_of_nonneg_right m (sq_nonneg s)
    _ = ∑ i, demandMass (piece i)*s^2 := Finset.sum_mul _ _ _
    _ ≤ ∑ i, L i*q := Finset.sum_le_sum fun i _ =>
      (bound i).trans (mul_le_mul_of_nonneg_left (qp i) (len i))
    _ = (∑ i, L i)*q := (Finset.sum_mul _ _ _).symm
    _ = c*(a*q) := by rw [len_sum]; ring
  exact le_of_mul_le_mul_left calcBound factor

omit [Nonempty Y] in
/-- All distinct sites of a finite demand set have a common positive
separation, even when several indices denote the same location. -/
theorem finite_separation : ∃ δ : ℝ, 0 < δ ∧
    ∀ x y, dist (site x) (site y) = 0 ∨ 2*δ ≤ dist (site x) (site y) := by
  classical
  let pairs := (Finset.univ : Finset (X × X)).filter (fun p => 0 < dist (site p.1) (site p.2))
  by_cases nonempty : pairs.Nonempty
  · obtain ⟨b,bmem,least⟩ := Finset.exists_min_image pairs (fun p => dist (site p.1) (site p.2)) nonempty
    have bn : 0 < dist (site b.1) (site b.2) := (Finset.mem_filter.mp bmem).2
    refine ⟨dist (site b.1) (site b.2) / 2, by positivity, ?_⟩
    intro x y
    by_cases h : 0 < dist (site x) (site y)
    · right
      have cmp := least (x,y) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
      dsimp at cmp
      linarith only [cmp]
    · exact Or.inl (le_antisymm (le_of_not_gt h) dist_nonneg)
  · refine ⟨1,zero_lt_one,?_⟩
    intro x y
    left
    by_contra h
    exact nonempty ⟨(x,y),Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, lt_of_le_of_ne dist_nonneg (Ne.symm h)⟩⟩

/-- A piece shorter than the positive separation of its demand sites
can cover the entire positive demand in a single ball at every radius. -/
theorem short_piece (tree : TreeGeometry Y) {δ L r : ℝ} (δpos : 0 < δ)
    (separated : ∀ x y, dist (site x) (site y) = 0 ∨ 2*δ ≤ dist (site x) (site y))
    (small : L ≤ δ) (scale : 0 ≤ r) (len : r ≤ L)
    (w : X → ℝ) (w₀ : ∀ x, 0 ≤ w x)
    (diam : ∀ x y, 0 < w x → 0 < w y → dist (site x) (site y) ≤ L) :
    demandMass w*r^2 ≤ L*primitive (metricConcentration site w) r := by
  classical
  let S := Finset.univ.filter fun x => 0 < w x
  have hMass : ∑ x ∈ S, w x = demandMass w := by
    unfold S demandMass
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : 0 < w x
    · simp [h]
    · simp [le_antisymm (le_of_not_gt h) (w₀ x)]
  have hm (s : ℝ) (hs : 0 ≤ s) : demandMass w ≤ metricConcentration site w s := by
    apply (concentration_is_max tree site w w₀ hs).2
    refine ⟨S,?_,hMass.symm⟩
    intro x hx y hy
    rcases separated x y with equal | apart
    · rw [equal]; positivity
    · have bound := diam x y (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
      linarith
  have lower :=
    intervalIntegral.integral_mono_on scale (intervalIntegrable_const (μ := volume) (c := demandMass w))
      (metricConcentration_mono site w w₀).intervalIntegrable
      (fun s hs => hm s hs.1)
  have b : demandMass w*r ≤ primitive (metricConcentration site w) r := by
    simpa [primitive,mul_comm] using lower
  have mass₀ : 0 ≤ demandMass w := Finset.sum_nonneg fun x _ => w₀ x
  calc
    _ = r*(demandMass w*r) := by ring
    _ ≤ L*(demandMass w*r) := mul_le_mul_of_nonneg_right len (mul_nonneg mass₀ scale)
    _ ≤ _ := mul_le_mul_of_nonneg_left b (scale.trans len)

/-- The geometric data required for the sharp scalar recursion. Each
piece is represented inside the same ambient metric tree. The reported
lengths and leaf counts are those of the individual pieces. -/
structure Decomposition (P Y : Type*) [PseudoMetricSpace Y] where
  carrier : P → Set Y
  length : P → ℝ
  leaves : P → ℕ
  splitSize : P → ℝ
  size_pos : ∀ T, 0 < length T
  diam_bound : ∀ T x y, x ∈ carrier T → y ∈ carrier T → dist x y ≤ length T
  half_le_split : ∀ T, length T/2 ≤ splitSize T
  balanced : ∀ T, splitSize T = length T/2 →
    ∃ sub : Bool → P, (∀ i, length (sub i) = length T/2) ∧
      (∀ i, leaves (sub i) ≤ leaves T) ∧ (∀ x ∈ carrier T, ∃ i, x ∈ carrier (sub i))
  nonbalanced : ∀ T, length T/2 < splitSize T →
    ∃ sub : Fin 3 → P, (∀ i, splitSize T ≤ length (sub i)) ∧
      (∀ i, leaves (sub i) < leaves T) ∧ (∑ i, length (sub i)) = 2*length T ∧
      (∀ x ∈ carrier T, ∃ i j, i ≠ j ∧ x ∈ carrier (sub i) ∧ x ∈ carrier (sub j))
  local_family : ∀ T, ∃ u, 0 ≤ u ∧ u ≤ length T/12 ∧ length T/4+u ≤ splitSize T/2 ∧
    (∀ r ≥ length T/2-2*u, ∃ c : Y, ∀ x ∈ carrier T, dist c x ≤ r) ∧
    (∀ t, 0 ≤ t → t ≤ length T/4-3*u → ∃ c d : Y, ∀ x ∈ carrier T,
      dist c x ≤ length T/4-3*u-t ∨ dist d x ≤ length T/4+u+t)

private theorem length_rank_decreases {L l δ : ℝ} (δpos : 0 < δ)
    (small : l = L/2) (large : δ < L) (ln : 0 ≤ l) :
    Nat.ceil (2*l/δ) < Nat.ceil (2*L/δ) := by
  rw [Nat.lt_ceil]
  refine (Nat.ceil_lt_add_one (show 0 ≤ 2*l/δ by positivity)).trans_le ?_
  calc
    2*l/δ+1 = (2*l+δ)/δ := by field_simp
    _ ≤ 2*L/δ := by
      apply div_le_div_of_nonneg_right _ δpos.le
      linarith

/-- Sharp concentration for a finite demand on any piece in a verified
decomposition. The recursion terminates on the number of leaves and the
length relative to the original finite demand separation. -/
theorem sharp_of_decomposition (tree : TreeGeometry Y) {P : Type*} (D : Decomposition P Y)
    (T : P) (w : X → ℝ) (w₀ : ∀ x, 0 ≤ w x)
    (supported : ∀ x, 0 < w x → site x ∈ D.carrier T)
    {r : ℝ} (rpos : 0 < r) (range : 2*r ≤ D.length T) :
    demandMass w*r^2 ≤ D.length T*primitive (metricConcentration site w) r := by
  classical
  obtain ⟨δ,δpos,sep⟩ := finite_separation site
  let Rank (U : P) := Nat.ceil (2*D.length U/δ)
  let Good (U : P) := ∀ (weight : X → ℝ), (∀ x, 0 ≤ weight x) →
    (∀ x, 0 < weight x → site x ∈ D.carrier U) →
    ∀ s, 0 < s → 2*s ≤ D.length U →
    demandMass weight*s^2 ≤ D.length U*primitive (metricConcentration site weight) s
  suffices all : ∀ n k : ℕ, ∀ U, D.leaves U = n → Rank U = k → Good U by
    exact all _ _ T rfl rfl w w₀ supported r rpos range
  intro n
  induction n using Nat.strong_induction_on with
  | h n less_leaves =>
    intro k
    induction k using Nat.strong_induction_on with
    | h k less_length =>
      intro U nEq kEq weight wn support s sp sr
      by_cases short : D.length U ≤ δ
      · exact short_piece site tree δpos sep short sp.le (by linarith) weight wn
          (fun x y hx hy => D.diam_bound U _ _ (support x hx) (support y hy))
      have split (r : ℝ) (rp : 0 < r) (cap : 2*r ≤ D.splitSize U) :
          demandMass weight*r^2 ≤ D.length U*primitive (metricConcentration site weight) r := by
        by_cases is_balanced : D.splitSize U = D.length U/2
        · obtain ⟨V,lengths,leaves,covers⟩ := D.balanced U is_balanced
          let piece (i : Bool) (x : X) := if site x ∈ D.carrier (V i) then weight x else 0
          have norm (i x) : 0 ≤ piece i x := by unfold piece; split <;> first | exact wn x | rfl
          have suble (i x) : piece i x ≤ weight x := by unfold piece; split <;> first | rfl | exact wn x
          have cover (x : X) : 1*weight x ≤ ∑ i, piece i x := by
            by_cases hx : 0 < weight x
            · obtain ⟨j,hj⟩ := covers (site x) (support x hx)
              have eq : piece j x = weight x := by simp [piece,hj]
              rw [one_mul, ← eq]
              exact Finset.single_le_sum (fun i _ => norm i x) (Finset.mem_univ j)
            · rw [le_antisymm (le_of_not_gt hx) (wn x), mul_zero]
              exact Finset.sum_nonneg fun i _ => norm i x
          have solved (i : Bool) : Good (V i) := by
            have hn : D.leaves (V i) ≤ n := (leaves i).trans_eq nEq
            rcases lt_or_eq_of_le hn with lt | eq
            · exact less_leaves _ lt (Rank (V i)) (V i) rfl rfl
            · have hk : Rank (V i) < k := (length_rank_decreases δpos (lengths i)
                (lt_of_not_ge short) (D.size_pos (V i)).le).trans_eq kEq
              exact less_length _ hk (V i) eq rfl
          refine combine_restrictions site weight piece (fun i => D.length (V i)) wn norm suble
            (fun i => (D.size_pos (V i)).le) ?_ rp.le zero_lt_one cover ?_
          · simp [lengths]; ring
          · intro i
            refine solved i (piece i) (norm i) ?_ r rp ?_
            · intro x hx
              by_contra h
              simp [piece,h] at hx
            · simpa [lengths, is_balanced] using cap
        · have strict : D.length U/2 < D.splitSize U := lt_of_le_of_ne (D.half_le_split U) (Ne.symm is_balanced)
          obtain ⟨V,lengths,leaves,all_lengths,covers⟩ := D.nonbalanced U strict
          let piece (i : Fin 3) (x : X) := if site x ∈ D.carrier (V i) then weight x else 0
          have norm (i x) : 0 ≤ piece i x := by unfold piece; split <;> first | exact wn x | rfl
          have suble (i x) : piece i x ≤ weight x := by unfold piece; split <;> first | rfl | exact wn x
          have cover (x : X) : 2*weight x ≤ ∑ i, piece i x := by
            by_cases hx : 0 < weight x
            · obtain ⟨i,j,ij,hi,hj⟩ := covers _ (support x hx)
              have a : ∑ u ∈ ({i,j} : Finset (Fin 3)), piece u x ≤ ∑ u, piece u x :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun u _ _ => norm u x
              have b : piece i x + piece j x = 2*weight x := by simp [piece,hi,hj,two_mul]
              rw [Finset.sum_pair ij,b] at a
              exact a
            · rw [le_antisymm (le_of_not_gt hx) (wn x), mul_zero]
              exact Finset.sum_nonneg fun i _ => norm i x
          refine combine_restrictions site weight piece (fun i => D.length (V i)) wn norm suble
            (fun i => (D.size_pos (V i)).le) all_lengths rp.le (by norm_num) cover ?_
          intro i
          have lt : D.leaves (V i) < n := (leaves i).trans_eq nEq
          refine less_leaves _ lt (Rank (V i)) (V i) rfl rfl (piece i) (norm i) ?_ r rp ?_
          · intro x hx
            by_contra h
            simp [piece,h] at hx
          · exact cap.trans (lengths i)
      by_cases cap : 2*s ≤ D.splitSize U
      · exact split s sp cap
      · obtain ⟨u,un,up,ul,hOne,hTwo⟩ := D.local_family U
        have mn : 0 ≤ demandMass weight := Finset.sum_nonneg fun x _ => wn x
        let f := metricConcentration site weight
        have mono : Monotone f := metricConcentration_mono site weight wn
        have one (r : ℝ) (hr : r ≥ D.length U/2-2*u) : demandMass weight ≤ f r := by
          obtain ⟨c,hc⟩ := hOne r hr
          exact cover_mass_one site weight wn r c fun x hx => hc _ (support x hx)
        have two (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ D.length U/4-3*u) :
            demandMass weight ≤ f (D.length U/4-3*u-t) + f (D.length U/4+u+t) := by
          obtain ⟨c,d,hcd⟩ := hTwo t ht hu
          exact cover_mass_two site weight wn _ _ c d fun x hx => hcd _ (support x hx)
        have rlo : D.splitSize U/2 < s := by linarith [lt_of_not_ge cap]
        exact (local_replacement (fun _ _ => mono.intervalIntegrable) (D.size_pos U) mn
          un up ul rlo sr one two mono (fun r rp hr => split r rp (by linarith))).1

end GraphBurning.SharpConcentration

#print axioms GraphBurning.SharpConcentration.combine_restrictions
#print axioms GraphBurning.SharpConcentration.finite_separation
#print axioms GraphBurning.SharpConcentration.short_piece
#print axioms GraphBurning.SharpConcentration.sharp_of_decomposition
