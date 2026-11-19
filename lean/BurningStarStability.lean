import BurningTerminalSubgraphs
import Mathlib.Tactic

open MeasureTheory
namespace GraphBurning.StarStability

noncomputable abbrev J (m : ℝ → ℝ) (a b : ℝ) := ∫ r in a..b, m r
noncomputable def skew (m : ℝ → ℝ) := J m (1/2) 1 - J m 0 (1/2)
noncomputable def score (m : ℝ → ℝ) (d a b : ℝ) :=
  (1+d)*J m a b+(1-d)*J m (1-b) (1-a)

private theorem addJ {m : ℝ → ℝ} (hm : Monotone m) (a b c : ℝ) :
    J m a b + J m b c = J m a c :=
  intervalIntegral.integral_add_adjacent_intervals hm.intervalIntegrable hm.intervalIntegrable

private theorem upperJ {m : ℝ → ℝ} {a b c : ℝ} (ab : a ≤ b)
    (hi : IntervalIntegrable m volume a b) (bound : ∀ x ∈ Set.Icc a b, m x ≤ c) :
    J m a b ≤ (b-a)*c := by
  simpa [J,intervalIntegral.integral_const,smul_eq_mul] using
    intervalIntegral.integral_mono_on (g := fun _ => c) ab hi intervalIntegrable_const bound

private theorem lowerJ {m : ℝ → ℝ} {a b c : ℝ} (ab : a ≤ b)
    (hi : IntervalIntegrable m volume a b) (bound : ∀ x ∈ Set.Icc a b, c ≤ m x) :
    (b-a)*c ≤ J m a b := by
  simpa [J,intervalIntegral.integral_const,smul_eq_mul] using
    intervalIntegral.integral_mono_on (f := fun _ => c) ab intervalIntegrable_const hi bound

private theorem shiftJ {m : ℝ → ℝ} (hm : Monotone m) (a b : ℝ) {ε : ℝ} (he : 0 ≤ ε) :
    J m (a+ε) (b+ε) ≤ J m a b + ε*(m (b+ε)-m a) := by
  have hl := lowerJ (m := m) (a := a) (b := a+ε) (by linarith) hm.intervalIntegrable
    (fun _ hx => hm hx.1)
  have hu := upperJ (m := m) (a := b) (b := b+ε) (by linarith) hm.intervalIntegrable
    (fun _ hx => hm hx.2)
  linarith [addJ hm a (a+ε) (b+ε),addJ hm a b (b+ε)]

private theorem reflected {m : ℝ → ℝ} (hm : Monotone m) (c : ℝ) :
    Antitone fun x => m (c-x) := fun _ _ h => hm (by linarith)

private theorem gap_nonneg {m : ℝ → ℝ} (hm : Monotone m) {a b : ℝ} (ab : a ≤ b) (half : b ≤ 1/2) :
    0 ≤ J m (1-b) (1-a) - J m a b := by
  have h := intervalIntegral.integral_mono_on (μ := volume) ab hm.intervalIntegrable ((reflected hm 1).intervalIntegrable)
    (fun x hx => hm (show x ≤ 1-x by linarith [hx.2]))
  rw [intervalIntegral.integral_comp_sub_left] at h
  exact sub_nonneg.mpr h

/-- A steep change of profile across the middle forces skew on the two
outside intervals. -/
theorem oscillation_le_skew {m : ℝ → ℝ} (hm : Monotone m) {b ε : ℝ} (he : 0 ≤ ε)
    (eb : ε ≤ b) (half : b ≤ 1/2) :
    (b-ε)*(m (1-b+ε)-m b) ≤ skew m := by
  let c := b-ε
  have c0 : 0 ≤ c := sub_nonneg.mpr eb
  have c1 : c ≤ 1/2 := by dsimp [c]; linarith
  have h := gap_nonneg hm c1 (by norm_num : (1/2 : ℝ) ≤ 1/2)
  have lo := upperJ (m := m) (a := 0) (b := c) c0 hm.intervalIntegrable
    (fun x hx => hm (show x ≤ b by dsimp [c] at hx; linarith [hx.2]))
  have hi := lowerJ (m := m) (a := 1-c) (b := 1) (by linarith) hm.intervalIntegrable
    (fun x hx => hm (show 1-b+ε ≤ x by dsimp [c] at hx; linarith [hx.1]))
  have s := addJ hm 0 c (1/2)
  have t := addJ hm (1/2) (1-c) 1
  norm_num at h
  change c*(m (1-b+ε)-m b) ≤ J m (1/2) 1 - J m 0 (1/2)
  linarith

private theorem score_add {m : ℝ → ℝ} (hm : Monotone m) (d a b c : ℝ) :
    score m d a b+score m d b c = score m d a c := by
  dsimp only [score]
  rw [← addJ hm a b c,← addJ hm (1-c) (1-b) (1-a)]
  ring

private theorem score_total {m : ℝ → ℝ} (hm : Monotone m) (d : ℝ) :
    score m d 0 (1/2) = J m 0 1 - d*skew m := by
  unfold score skew
  norm_num only [sub_zero,show (1:ℝ)-1/2=1/2 by norm_num]
  rw [← addJ hm 0 (1/2) 1]
  ring

/-- The perturbed one-large-ball star cover controls the entire middle
interval. Its error is proportional to the global skew through the
oscillation estimate, even for demands with arbitrarily small skew. -/
theorem shifted_middle {m : ℝ → ℝ} (hm : Monotone m) {p b ε d : ℝ} (p3 : 3 ≤ p)
    (he : 0 ≤ ε) (_eb : ε ≤ b) (half : b ≤ 1/2) (dsmall : p*d ≤ p-2)
    (shift : ∀ r ∈ Set.Icc b (1/2), 1 ≤ m (1-r+ε)+(p-1)*m (r+ε)) :
    (1-2*b)/p - 2*ε*(m (1-b+ε)-m b) ≤ score m d b (1/2) := by
  have hp : 0 < p := by linarith
  have pos : 0 ≤ p-1 := by linarith
  have lm : Monotone (fun r => m (r+ε)) := fun _ _ h => hm (by linarith)
  have um : Antitone (fun r => m (1-r+ε)) := fun _ _ h => hm (by linarith)
  have integ : IntervalIntegrable (fun r => m (1-r+ε)+(p-1)*m (r+ε)) volume b (1/2) :=
    um.intervalIntegrable.add (lm.intervalIntegrable.const_mul _)
  have raw := lowerJ half integ shift
  unfold J at raw
  rw [intervalIntegral.integral_add um.intervalIntegrable (lm.intervalIntegrable.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_add_right] at raw
  have reflection : (∫ r in b..(1/2:ℝ), m (1-r+ε)) = J m (1/2+ε) (1-b+ε) := by
    simp_rw [show ∀ r : ℝ, 1-r+ε = (1+ε)-r by intro; ring]
    rw [intervalIntegral.integral_comp_sub_left]
    congr 1; ring
  rw [reflection] at raw
  have ht := shiftJ hm (1/2) (1-b) he
  have hl := shiftJ hm b (1/2) he
  have improve1 := hm (show b ≤ (1/2:ℝ) by linarith)
  have improve2 := hm (show 1/2+ε ≤ 1-b+ε by linarith)
  let gap := m (1-b+ε)-m b
  have u : J m (1/2+ε) (1-b+ε) ≤ J m (1/2) (1-b)+ε*gap :=
    ht.trans (by dsimp only [gap]; gcongr)
  have l : J m (b+ε) (1/2+ε) ≤ J m b (1/2)+ε*gap :=
    hl.trans (by dsimp only [gap]; gcongr)
  have mid := gap_nonneg hm half (by norm_num : (1/2:ℝ) ≤ 1/2)
  norm_num at mid
  change ((1/2:ℝ)-b)*1 ≤ _+ (p-1)*J m (b+ε) (1/2+ε) at raw
  have coarse : 1/2-b ≤ J m (1/2) (1-b)+(p-1)*J m b (1/2)+p*ε*gap := by
    nlinarith [mul_le_mul_of_nonneg_left l pos]
  have fac : 0 ≤ (p-2-p*d)*(J m (1/2) (1-b)-J m b (1/2)) :=
    mul_nonneg (by linarith) (sub_nonneg.mpr mid)
  change _ ≤ (1+d)*J m b (1/2)+(1-d)*J m (1-1/2) (1-b)
  rw [show (1:ℝ)-1/2=1/2 by norm_num,sub_le_iff_le_add,div_le_iff₀ hp]
  dsimp only [gap] at coarse
  nlinarith

#print axioms oscillation_le_skew
#print axioms shifted_middle

private theorem compareJ {m n : ℝ → ℝ} (hm : Monotone m) (hn : Monotone n)
    {a b Q : ℝ} (ab : a ≤ b) (cmp : ∀ x ∈ Set.Icc a b, n x ≤ m x+Q) :
    J n a b ≤ J m a b+(b-a)*Q := by
  have h := upperJ ab (hn.intervalIntegrable.sub hm.intervalIntegrable)
    (m := fun x => n x-m x) (c := Q) (fun x hx => by linarith [cmp x hx])
  unfold J at h ⊢
  rw [intervalIntegral.integral_sub hn.intervalIntegrable hm.intervalIntegrable] at h
  linarith

/-- Only the two endpoint intervals pay for the change of demand. Each has
length b; the lower and upper coefficients sum to two. -/
theorem compare_endpoints {m n : ℝ → ℝ} (hm : Monotone m) (hn : Monotone n) {b Q d : ℝ}
    (b0 : 0 ≤ b) (dlo : -1 ≤ d) (dhi : d ≤ 1)
    (cmp : ∀ x, x ∈ Set.Icc 0 b ∨ x ∈ Set.Icc (1-b) 1 → n x ≤ m x+Q) :
    score n d 0 b ≤ score m d 0 b + 2*b*Q := by
  have l := compareJ hm hn b0 (fun x hx => cmp x (Or.inl hx))
  have h := compareJ hm hn (show 1-b ≤ 1 by linarith) (fun x hx => cmp x (Or.inr hx))
  unfold score
  rw [sub_zero]
  nlinarith [mul_le_mul_of_nonneg_left l (show 0 ≤ 1+d by linarith),
    mul_le_mul_of_nonneg_left h (show 0 ≤ 1-d by linarith)]

private theorem constJ {m : ℝ → ℝ} (hm : Monotone m) {a b c : ℝ} (ab : a ≤ b)
    (fixed : ∀ x ∈ Set.Icc a b, m x = c) : J m a b = (b-a)*c :=
  le_antisymm (upperJ ab hm.intervalIntegrable (fun x hx => (fixed x hx).le))
    (lowerJ ab hm.intervalIntegrable (fun x hx => (fixed x hx).ge))

private theorem flat_score {n : ℝ → ℝ} (hn : Monotone n) {b p : ℝ} (d : ℝ) (half : b ≤ 1/2)
    (flat : ∀ x ∈ Set.Icc b (1-b), n x = 1/p) : score n d b (1/2) = (1-2*b)/p := by
  have l := constJ hn half (fun x hx => flat x ⟨hx.1,by linarith [hx.2]⟩)
  have h := constJ hn (show 1/2 ≤ 1-b by linarith) (fun x hx => flat x ⟨by linarith [hx.1],hx.2⟩)
  unfold score
  rw [show (1:ℝ)-1/2=1/2 by norm_num,l,h]
  ring

/-- An equal-mass terminal comparison profile can be substituted on the
endpoints. A shifted star cover treats the middle, with both losses charged
against the skew of the original demand. -/
theorem endpoint_middle_stability {m n : ℝ → ℝ} (hm : Monotone m) (hn : Monotone n)
    {p a b ε d Q : ℝ} (p3 : 3 ≤ p) (d0 : 0 ≤ d) (d1 : 2*d ≤ 1) (ds : p*(2*d) ≤ p-2)
    (he : 0 ≤ ε) (eb : ε ≤ b) (half : b ≤ 1/2)
    (terminal : (2*d)*skew n ≤ J n 0 1 - 1/a)
    (flat : ∀ x ∈ Set.Icc b (1-b), n x = 1/p)
    (cmp : ∀ x, x ∈ Set.Icc 0 b ∨ x ∈ Set.Icc (1-b) 1 → n x ≤ m x+Q)
    (shift : ∀ r ∈ Set.Icc b (1/2), 1 ≤ m (1-r+ε)+(p-1)*m (r+ε))
    (endLoss : 4*b*Q ≤ d*skew m) (midLoss : 4*ε ≤ d*(b-ε)) :
    d*skew m ≤ J m 0 1 - 1/a := by
  let Δ := m (1-b+ε)-m b
  have Δ0 : 0 ≤ Δ := sub_nonneg.mpr (hm (by linarith))
  have osc := oscillation_le_skew hm he eb half
  change (b-ε)*Δ ≤ skew m at osc
  have err : 4*ε*Δ ≤ d*skew m := by
    nlinarith [mul_le_mul_of_nonneg_right midLoss Δ0,mul_le_mul_of_nonneg_left osc d0]
  have endpt := compare_endpoints hm hn (he.trans eb) (show -1 ≤ 2*d by linarith) d1 cmp
  have middle := shifted_middle hm p3 he eb half ds shift
  change (1-2*b)/p - 2*ε*Δ ≤ _ at middle
  rw [← flat_score hn (2*d) half flat] at middle
  have scM := score_add hm (2*d) 0 b (1/2)
  have scN := score_add hn (2*d) 0 b (1/2)
  rw [score_total hm] at scM
  rw [score_total hn] at scN
  linarith

#print axioms compare_endpoints
#print axioms endpoint_middle_stability

noncomputable def dyadic (T : ℝ) (j : ℕ) : ℝ := T*(1/2)^j

@[simp] theorem dyadic_zero (T : ℝ) : dyadic T 0 = T := by simp [dyadic]
theorem dyadic_succ (T : ℝ) (j : ℕ) : dyadic T (j+1) = dyadic T j/2 := by
  simp [dyadic,pow_succ]; ring

private theorem dyadic_nonneg {T : ℝ} (hT : 0 ≤ T) (j : ℕ) : 0 ≤ dyadic T j :=
  mul_nonneg hT (by positivity)

/-- One of N disjoint dyadic intervals has small scale times tail mass.
The bound integrates only the fixed, finite range that is actually used. -/
theorem exists_dyadic {D : ℝ → ℝ} (anti : Antitone D) {T : ℝ} (hT : 0 ≤ T)
    {N : ℕ} (hN : 0 < N) :
    ∃ j < N, dyadic T j * D (dyadic T j) ≤ (2*J D (dyadic T N) T)/(N : ℝ) := by
  have sum (k : ℕ) :
      ∑ j ∈ Finset.range k, dyadic T j*D (dyadic T j) ≤ 2*J D (dyadic T k) T := by
    induction k with
    | zero => simp [J]
    | succ k ih =>
      let s := dyadic T k
      have s0 : 0 ≤ s := dyadic_nonneg hT k
      have bin := lowerJ (m := D) (a := s/2) (b := s) (by linarith)
        anti.intervalIntegrable (fun x hx => anti hx.2)
      have adj := intervalIntegral.integral_add_adjacent_intervals
        (anti.intervalIntegrable (μ := volume) (a := s/2) (b := s)) (anti.intervalIntegrable (b := T))
      change J D (s/2) s + J D s T = J D (s/2) T at adj
      rw [Finset.sum_range_succ,dyadic_succ]
      change _+s*D s ≤ 2*J D (s/2) T
      change _ ≤ 2*J D s T at ih
      linarith
  let c := 2*J D (dyadic T N) T/(N : ℝ)
  have rhs : (∑ _j ∈ Finset.range N, c) = 2*J D (dyadic T N) T := by
    simp [c,field]
  obtain ⟨j,hj,bound⟩ := Finset.exists_le_of_sum_le (show (Finset.range N).Nonempty from ⟨0,Finset.mem_range.mpr hN⟩)
    ((sum N).trans_eq rhs.symm)
  exact ⟨j,Finset.mem_range.mp hj,bound⟩

#print axioms exists_dyadic

private theorem dyadic_antitone {T : ℝ} (t0 : 0 ≤ T) : Antitone (dyadic T) := by
  apply antitone_nat_of_succ_le
  intro j
  rw [dyadic_succ]
  linarith [dyadic_nonneg t0 j]

/-- A fixed family of dyadic scales suffices. The integrated mass tail and
branch-mass correction are charged to G. All constants, including the
smallest permitted geometric error, are independent of the demand. -/
theorem fixed_dyadic_stability {m D : ℝ → ℝ} (hm : Monotone m) (anti : Antitone D)
    {p a ε d T K W : ℝ} {N : ℕ} (p3 : 3 ≤ p) (d0 : 0 ≤ d) (d1 : 2*d ≤ 1)
    (ds : p*(2*d) ≤ p-2) (hN : 0 < N) (t0 : 0 ≤ T) (t1 : 10*T ≤ 1/2)
    (he : 0 ≤ ε) (small : ε ≤ 10*dyadic T N) (geom : 4*ε ≤ d*(10*dyadic T N-ε))
    (w0 : 0 ≤ W) (constants : 40*(2*K/(N : ℝ)+T*W) ≤ d)
    (tail : J D (dyadic T N) T ≤ K*skew m)
    (shift : ∀ r ∈ Set.Icc (10*dyadic T N) (1/2), 1 ≤ m (1-r+ε)+(p-1)*m (r+ε))
    (balanced : ∀ j < N, let t := dyadic T j; let b := 10*t
      ∃ n : ℝ → ℝ, Monotone n ∧ (2*d)*skew n ≤ J n 0 1-1/a ∧
        (∀ x ∈ Set.Icc b (1-b), n x = 1/p) ∧
        ∀ x, x ∈ Set.Icc 0 b ∨ x ∈ Set.Icc (1-b) 1 → n x ≤ m x+(D t+W*skew m)) :
    d*skew m ≤ J m 0 1-1/a := by
  obtain ⟨j,hj,hsmall⟩ := exists_dyadic anti t0 hN
  let t := dyadic T j
  have lo : dyadic T N ≤ t := dyadic_antitone t0 hj.le
  have hi : t ≤ T := (dyadic_antitone t0 (Nat.zero_le j)).trans_eq (dyadic_zero T)
  have G0 : 0 ≤ skew m := by
    simpa only [skew,sub_zero,show (1:ℝ)-1/2=1/2 by norm_num] using
      gap_nonneg hm (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) ≤ 1/2)
  have n0 : (0:ℝ) < N := by exact_mod_cast hN
  have quantity : t*D t ≤ (2*K/(N:ℝ))*skew m := by
    apply hsmall.trans
    calc (2*J D (dyadic T N) T)/(N:ℝ) ≤ 2*(K*skew m)/(N:ℝ) := by gcongr
         _ = _ := by ring
  obtain ⟨n,hn,gain,flat,changeMass⟩ := balanced j hj
  apply endpoint_middle_stability hm hn p3 d0 d1 ds he (by linarith : ε ≤ 10*t) (by linarith)
    gain flat changeMass (fun r hr => shift r ⟨by linarith [hr.1],hr.2⟩) _ _
  · have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hi w0) G0
    nlinarith [mul_le_mul_of_nonneg_right constants G0]
  · nlinarith [mul_le_mul_of_nonneg_left lo d0]

#print axioms fixed_dyadic_stability

open GraphBurning.EqualTerminal GraphBurning.BudgetDiscretization GraphBurning.MetricRealization
open GraphBurning.TreeFourPoint GraphBurning.TerminalSubgraphs

/-- A comparison profile is exactly flat at any radius which contains an
entire cluster and whose doubled radius separates every two clusters. -/
theorem flat_at {I Y : Type*} [Fintype I] [Nonempty I] [PseudoMetricSpace Y] [Nonempty Y]
    {X : I → Type*} [∀ i,Fintype (X i)] (o : I → Y) (point : (Σ i, X i) → Y)
    (w : ∀ i,X i → ℝ) (hw : ∀ i x, 0 ≤ w i x) (unit : ∀ i, ∑ x,w i x=1) {r : ℝ}
    (height : ∀ i x, dist (o i) (point ⟨i,x⟩) ≤ r)
    (separated : ∀ i j, i ≠ j → ∀ x y, 2*r < dist (point ⟨i,x⟩) (point ⟨j,y⟩)) :
    profile point w r = 1/(Fintype.card I : ℝ) := by
  classical
  let p : ℝ := Fintype.card I
  let weight (v : Σ i, X i) := w v.1 v.2 / p
  have p0 : 0 < p := Nat.cast_pos.mpr Fintype.card_pos
  let branch (i : I) := (Finset.univ : Finset (X i)).map (Function.Embedding.sigmaMk i)
  have branchMass (i : I) : ∑ v ∈ branch i, weight v = 1/p := by
    simp [branch,weight,Function.Embedding.sigmaMk,← Finset.sum_div,unit]
  have total (i : I) (v : Σ i, X i) : v ∈ branch i ↔ v.1=i := by
    rcases v with ⟨j,x⟩
    constructor
    · rintro h
      obtain ⟨u,_,e⟩ := Finset.mem_map.mp h
      exact (congrArg Sigma.fst e).symm
    · rintro rfl; exact Finset.mem_map.mpr ⟨x,Finset.mem_univ _,rfl⟩
  have upper (c : Y) : metricBallMass point weight r c ≤ 1/p := by
    by_cases meet : ∃ v, dist c (point v) ≤ r
    · obtain ⟨⟨i,x⟩,hx⟩ := meet
      rw [← branchMass i]
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => div_nonneg (hw _ _) p0.le)
      intro v hv
      apply (total i v).mpr
      by_contra h
      have tri := dist_triangle (point v) c (point ⟨i,x⟩)
      rw [dist_comm (point v) c] at tri
      exact (not_lt_of_ge (by linarith [(Finset.mem_filter.mp hv).2] : dist (point v) (point ⟨i,x⟩) ≤ 2*r))
        (separated v.1 i h v.2 x)
    · have empty : (Finset.univ.filter fun v => dist c (point v) ≤ r) = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr (fun v hv => meet ⟨v,(Finset.mem_filter.mp hv).2⟩)
      simp [metricBallMass,empty,p0.le]
  obtain ⟨c,attain⟩ := metricConcentration_attained point weight r
  change metricConcentration point weight r = _
  refine le_antisymm (attain.ge.trans (upper c)) ?_
  let i := Classical.choice (inferInstance : Nonempty I)
  have lower : 1/p ≤ metricBallMass point weight r (o i) := by
    rw [← branchMass i]
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => div_nonneg (hw _ _) p0.le)
    intro v hv
    obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,height i x⟩
  exact lower.trans (le_csSup ⟨_,Set.forall_mem_range.mpr upper⟩ (Set.mem_range_self _))

variable {V : Type*} {G : SimpleGraph V}

/-- Actual terminal graph components give both analytic inputs for the
balanced comparison, including the entire flat middle interval. -/
theorem terminal_comparison {I : Type*} [Fintype I] [Nonempty I] [Finite V] [Fintype G.edgeSet]
    (tree : G.IsTree) (base : V) (w : Sym2 V → ℝ) (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e)
    (R : I → Region G)
    (apart : Pairwise (fun i j => Disjoint (R i).subgraph.verts (R j).subgraph.verts))
    (boundary : ∀ i, ∀ x ∈ (R i).subgraph.verts, ∀ y ∉ (R i).subgraph.verts, G.Adj x y → x = (R i).root.val)
    (maximal : ∀ i (x : (R i).subgraph.verts), weightedPathDist G w x.val (R i).root.val ≤
      weightedPathDist G w (R i).tip.val (R i).root.val)
    (η : ℝ) (small : ∀ i, weightedPathDist G w (R i).tip.val (R i).root.val ≤ η)
    (scale : η ≤ 1/(16*(Fintype.card I : ℝ)))
    (separation : ∀ i j, i ≠ j → 2-2*η ≤ weightedPathDist G w (R i).root.val (R j).root.val)
    {X : I → Type*} [∀ i, Fintype (X i)] (demand : ∀ i, X i → Space ((R i).model tree w hw))
    (mass : ∀ i, X i → ℝ) (positive : ∀ i x, 0 ≤ mass i x) (unit : ∀ i, ∑ x, mass i x = 1)
    (pc : 3 ≤ Fintype.card I)
    (close : |(∑ e ∈ G.edgeFinset, w e)-(Fintype.card I : ℝ)| ≤ 1/1000) (b : ℝ) (height_le : η ≤ b) (separate : 2*η < b) :
    let m := profile (fun t : Σ i, X i => (R t.1).inclusion tree base w hw (demand t.1 t.2)) mass
    Monotone m ∧ skew m/(30*(Fintype.card I : ℝ)) ≤ J m 0 1-1/(∑ e ∈ G.edgeFinset,w e) ∧
      ∀ x ∈ Set.Icc b (1-b), m x = 1/(Fintype.card I : ℝ) := by
  classical
  letI : Nonempty (Space (Region.ambient tree base w hw)) := ⟨vertex _ base⟩
  have gain := equal_terminal_subgraphs tree base w hw R apart boundary maximal η small scale separation
    demand mass positive unit pc close
  let o := fun i => vertex (Region.ambient tree base w hw) (R i).root.val
  let point := fun t : Σ i, X i => (R t.1).inclusion tree base w hw (demand t.1 t.2)
  have bound (i : I) (x : X i) : dist (o i) (point ⟨i,x⟩) ≤ η := by
    have h := (R i).height_bound tree base w hw (maximal i) (demand i x)
    rw [Region.piece_attachment,Region.piece_height] at h
    exact h.trans (small i)
  refine ⟨metricConcentration_mono _ _ (fun x => div_nonneg (positive _ _) (Nat.cast_nonneg _)),?_,?_⟩
  · simpa only [skew,J,intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1/2),
      intervalIntegral.integral_of_le (by norm_num : (1/2:ℝ)≤1),
      intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1), integral_Icc_eq_integral_Ioc] using gain
  · intro r hr
    apply flat_at o point mass positive unit (fun i x => (bound i x).trans (height_le.trans hr.1))
    intro i j ne x y
    have h := dist_triangle (o i) (point ⟨i,x⟩) (o j)
    have h' := dist_triangle (point ⟨i,x⟩) (point ⟨j,y⟩) (o j)
    rw [dist_comm (point ⟨j,y⟩) (o j)] at h'
    have sep : 2-2*η ≤ dist (o i) (o j) := by simpa only [o,weighted_vertex_dist] using separation i j ne
    linarith [bound i x,bound j y,hr.2]

#print axioms terminal_comparison

/-- Moving all sites in a chosen finite set, and changing their weights,
increases maximum ball mass by at most the moved original mass plus
the total absolute weight change. -/
theorem concentration_transport {X Y : Type*} [Fintype X] [PseudoMetricSpace Y] [Nonempty Y]
    (old moved : X → Y) (w q : X → ℝ) (hw : ∀ x, 0 ≤ w x) (B : Finset X)
    (same : ∀ x ∉ B, moved x = old x) (r : ℝ) :
    metricConcentration moved q r ≤ metricConcentration old w r +
      ∑ x ∈ B, w x + ∑ x, |q x-w x| := by
  classical
  obtain ⟨c,attains⟩ := metricConcentration_attained moved q r
  have oldBound : metricBallMass old w r c ≤ metricConcentration old w r := by
    apply le_csSup _ (Set.mem_range_self c)
    refine ⟨∑ x,w x,?_⟩
    rintro _ ⟨u,rfl⟩
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) (fun x _ _ => hw x)
  have single (x : X) :
      (if dist c (moved x) ≤ r then q x else 0) ≤
        (if dist c (old x) ≤ r then w x else 0)+(if x ∈ B then w x else 0)+|q x-w x| := by
    have abs := le_abs_self (q x-w x)
    by_cases bad : x ∈ B
    · simp only [if_pos bad]
      split <;> split <;> linarith [abs_nonneg (q x-w x),hw x]
    · rw [same x bad,if_neg bad]
      split <;> linarith [abs_nonneg (q x-w x)]
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun x _ => single x)
  have badSum : (∑ x, if x ∈ B then w x else 0) = ∑ x ∈ B, w x := by
    rw [← Finset.sum_filter]; simp
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,badSum] at sum
  simp only [metricBallMass,Finset.sum_filter] at oldBound attains
  linarith

/-- Equalizing branch masses and relocating a tail of atoms costs its mass
plus the sum of the deviations of the original branch masses from 1/p. -/
theorem rebalance_profile {I Y : Type*} [Fintype I] [Nonempty I] [PseudoMetricSpace Y] [Nonempty Y]
    {X : I → Type*} [∀ i,Fintype (X i)]
    (old moved : (Σ i, X i) → Y) (α : I → ℝ) (α0 : ∀ i, 0 ≤ α i)
    (w : ∀ i, X i → ℝ) (hw : ∀ i x, 0 ≤ w i x) (unit : ∀ i, ∑ x,w i x=1)
    (B : Finset (Σ i, X i)) (same : ∀ x ∉ B, moved x = old x) (r : ℝ) :
    let p := (Fintype.card I : ℝ)
    let mass := fun x : Σ i, X i => α x.1*w x.1 x.2
    profile moved w r ≤ metricConcentration old mass r + ∑ x ∈ B, mass x + ∑ i, |1/p-α i| := by
  let p : ℝ := Fintype.card I
  let mass := fun x : Σ i, X i => α x.1*w x.1 x.2
  have h := concentration_transport old moved mass (fun x => w x.1 x.2/p)
    (fun x => mul_nonneg (α0 _) (hw _ _)) B same r
  have delta (x : Σ i, X i) :
      |w x.1 x.2/p-mass x| = |1/p-α x.1| * w x.1 x.2 := by
    rw [show w x.1 x.2/p-mass x = (1/p-α x.1)*w x.1 x.2 by dsimp only [mass]; ring,abs_mul,
      abs_of_nonneg (hw _ _)]
  simp_rw [delta] at h
  rw [Fintype.sum_sigma] at h
  simpa only [profile,p,mass,← Finset.mul_sum,unit,mul_one] using h

#print axioms concentration_transport
#print axioms rebalance_profile

end GraphBurning.StarStability
