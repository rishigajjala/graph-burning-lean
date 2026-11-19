import BurningTripodAffineBand

open Set MeasureTheory
open GraphBurning.BudgetDiscretization GraphBurning.ConcentrationReplacement
open scoped Classical

namespace GraphBurning.TripodGain

noncomputable def boundary (a : ℝ) (T : List Tile) (j : ℕ) (t : ℝ) : ℝ :=
  a+2*prefixRadius T j t

@[simp] theorem boundary_zero (a : ℝ) (T : List Tile) (t : ℝ) : boundary a T 0 t = a := by
  simp [boundary,prefixRadius]

theorem boundary_step (a : ℝ) (T : List Tile) {j : ℕ} (hj : j < T.length) (t : ℝ) :
    boundary a T (j+1) t = boundary a T j t+2*T[j] t := by
  unfold boundary prefixRadius
  rw [List.take_succ_eq_append_getElem hj]
  simp only [List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,add_zero]
  ring

theorem boundary_last {s r : ℝ} {T : List Tile} (B : AffineBand s r T) (a t : ℝ) :
    boundary a T T.length t = a+T.length*(s+r) := by
  have eq : prefixRadius T T.length t = tileCost T id t := by simp [prefixRadius,tileCost]
  simp [boundary,eq,B.length_eq]; ring

private theorem boundary_cont {s r : ℝ} {T : List Tile} (B : AffineBand s r T) (a : ℝ) (j : ℕ) :
    Continuous (boundary a T j) := by
  have H (l : List Tile) (h : ∀ g ∈ l, Continuous g) :
      Continuous (fun t => (l.map (fun g => g t)).sum) := by
    induction l with
    | nil => exact continuous_const
    | cons f tail ih =>
      exact (h f (by simp)).add (ih (fun g hg => h g (by simp [hg])))
  exact continuous_const.add (continuous_const.mul (H _ fun f hf => B.cont f (List.mem_of_mem_take hf)))

/-- Every coordinate lies between two consecutive boundaries. The first
boundary at or beyond it is enough, even when some tiles have radius zero. -/
theorem exists_tile {s r a v t : ℝ} {T : List Tile} (B : AffineBand s r T)
    (hn : 0 < T.length) (lo : a ≤ v) (hi : v ≤ a+T.length*(s+r)) :
    ∃ j : Fin T.length, boundary a T j t ≤ v ∧ v ≤ boundary a T (j+1 : ℕ) t := by
  classical
  have ex : ∃ n : ℕ, 0 < n ∧ v ≤ boundary a T n t := ⟨T.length,hn,by simpa [boundary_last B] using hi⟩
  let n := Nat.find ex
  have hn' := Nat.find_spec ex
  have ncap : n ≤ T.length := Nat.find_min' ex ⟨hn,by simpa [boundary_last B] using hi⟩
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 from Nat.ne_of_gt hn'.1)
  refine ⟨⟨j,by omega⟩,?_,by simpa [n,hj] using (show v ≤ boundary a T n t from hn'.2)⟩
  by_cases j0 : j=0
  · simpa [j0] using lo
  · by_contra! gt
    have min := Nat.find_min' ex (m := j) ⟨by omega,gt.le⟩
    change n ≤ j at min
    omega

/-- A fixed interior hub lies strictly inside one tile throughout an
interval of parameter values of positive length, with a common positive
margin on both sides. -/
theorem hub_window {s r a h : ℝ} {T : List Tile} (B : AffineBand s r T)
    (hn : 0 < T.length) (left : a < h) (right : h < a+T.length*(s+r)) :
    ∃ δ l u : ℝ, 0 < δ ∧ 0 ≤ l ∧ l < u ∧ u ≤ 1 ∧ ∃ j : Fin T.length,
      ∀ t ∈ Icc l u, boundary a T j t ≤ h-δ ∧ h+δ ≤ boundary a T (j+1 : ℕ) t := by
  classical
  let J := Finset.Ioo 0 T.length
  let bad (j : ℕ) := boundary a T j ⁻¹' {h}
  have finite : (⋃ j ∈ (J : Set ℕ), bad j).Finite := J.finite_toSet.biUnion (by
    intro j hj
    obtain ⟨jpos,jlt⟩ := Finset.mem_Ioo.mp hj
    have strict : StrictMono (boundary a T j) := by
      intro x y xy
      exact add_lt_add_right (mul_lt_mul_of_pos_left (B.interior j jpos jlt xy) (by norm_num : (0:ℝ)<2)) a
    exact (Set.finite_singleton h).preimage strict.injective.injOn)
  obtain ⟨t₀,ht₀,avoid⟩ := (Set.Ioo_infinite (show (0:ℝ)<1 by norm_num)).exists_notMem_finite finite
  have never (j : ℕ) (jpos : 0<j) (jlt : j<T.length) : boundary a T j t₀ ≠ h := by
    intro eq
    exact avoid (Set.mem_iUnion₂.mpr ⟨j,(Finset.mem_Ioo.mpr ⟨jpos,jlt⟩ : j∈J),eq⟩)
  obtain ⟨j,hj,hj'⟩ := exists_tile (t := t₀) B hn left.le right.le
  have lstrict : boundary a T j t₀ < h := by
    by_cases eq : j.val = 0
    · simpa [eq] using left
    · exact hj.lt_of_ne (never j.val (by omega) j.isLt)
  have rstrict : h < boundary a T (j+1 : ℕ) t₀ := by
    by_cases eq : j.val+1=T.length
    · simpa [eq,boundary_last B] using right
    · exact hj'.lt_of_ne (Ne.symm (never _ (by omega) (by omega)))
  let δ := min (h-boundary a T j t₀) (boundary a T (j+1 : ℕ) t₀-h)/2
  have dp : 0<δ := half_pos (lt_min (sub_pos.mpr lstrict) (sub_pos.mpr rstrict))
  have mm := min_le_left (h-boundary a T j t₀) (boundary a T (j+1 : ℕ) t₀-h)
  have nn := min_le_right (h-boundary a T j t₀) (boundary a T (j+1 : ℕ) t₀-h)
  let good := {t | boundary a T j t < h-δ} ∩ {t | h+δ < boundary a T (j+1 : ℕ) t} ∩ Ioo 0 1
  have open_ : IsOpen good :=
    ((isOpen_lt (boundary_cont B a j) continuous_const).inter
      (isOpen_lt continuous_const (boundary_cont B a (j+1 : ℕ)))).inter isOpen_Ioo
  have ht : t₀ ∈ good := ⟨⟨by dsimp [δ]; linarith,by dsimp [δ]; linarith⟩,ht₀⟩
  obtain ⟨ε,ep,ball⟩ := Metric.isOpen_iff.mp open_ t₀ ht
  have interval (t : ℝ) (mem : t ∈ Icc t₀ (t₀+ε/2)) : t ∈ good := by
    apply ball
    rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr mem.1)]
    linarith [mem.2]
  have top := (interval _ ⟨by linarith,le_rfl⟩).2.2
  refine ⟨δ,t₀,t₀+ε/2,dp,ht₀.1.le,by linarith,top.le,j,?_⟩
  intro t ht
  exact ⟨(interval t ht).1.1.le,(interval t ht).1.2.le⟩

end GraphBurning.TripodGain

#print axioms GraphBurning.TripodGain.hub_window
