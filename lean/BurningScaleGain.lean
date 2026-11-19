import BurningLocalConcentration

open MeasureTheory Set

namespace GraphBurning.ConcentrationReplacement

/-- Surplus in the finite-demand test at one radius cutoff. -/
noncomputable def defect (L mass : ℝ) (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  L*primitive f r-mass*r^2

/-- A one-ball band preserves the entire surplus at its smaller cutoff. -/
theorem one_band_defect {L mass S r : ℝ} (Ln : 0 ≤ L) (mn : 0 ≤ mass)
    (sr : S ≤ r) (cost : r+S ≤ L) (f : ℝ → ℝ)
    (coverage : mass*(r-S) ≤ primitive f r-primitive f S) :
    defect L mass f S ≤ defect L mass f r := by
  have h := mul_le_mul_of_nonneg_left coverage Ln
  have z := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cost mn)
    (sub_nonneg.mpr sr)
  unfold defect
  nlinarith only [h,z]

/-- In the two-ball band, the surplus at the larger cutoff dominates an
explicit weighted mean of the two smaller surpluses. -/
theorem two_bands_defect {L m A C r : ℝ} (Ln : 0 ≤ L) (mn : 0 ≤ m)
    (ca : C < A) (ar : A < r) (cost : 2*A+C+r ≤ L) (Q : ℝ → ℝ)
    (coverage : m ≤ (Q A-Q C)/(A-C)+(Q r-Q A)/(r-A)) :
    let ω := (r-A)/(A-C)
    ω*(L*Q C-m*C^2)+(1-ω)*(L*Q A-m*A^2) ≤ L*Q r-m*r^2 := by
  let ω := (r-A)/(A-C)
  have ca' : 0 < A-C := sub_pos.mpr ca
  have ar' : 0 < r-A := sub_pos.mpr ar
  have avg : m*(r-A) ≤ ω*(Q A-Q C)+Q r-Q A := by
    have h := mul_le_mul_of_nonneg_right coverage ar'.le
    have eq : ((Q A-Q C)/(A-C)+(Q r-Q A)/(r-A))*(r-A) =
        ω*(Q A-Q C)+Q r-Q A := by
      dsimp [ω]
      field_simp
      ring
    rwa [← eq]
  have we : r^2-ω*C^2-(1-ω)*A^2 = (r-A)*(2*A+C+r) := by
    dsimp [ω]
    field_simp
    ring
  have h : m*(r^2-ω*C^2-(1-ω)*A^2) ≤ L*(m*(r-A)) := by
    rw [we]
    have z := mul_le_mul_of_nonneg_left cost (mul_nonneg mn ar'.le)
    nlinarith only [z]
  have final := h.trans (mul_le_mul_of_nonneg_left avg Ln)
  change ω*(L*Q C-m*C^2)+(1-ω)*(L*Q A-m*A^2) ≤ L*Q r-m*r^2
  nlinarith only [final]

private theorem pair_band_average {f : ℝ → ℝ} (mono : Monotone f)
    {A B r mass : ℝ} (ba : B ≤ A) (ar : A < r) (cap : r ≤ A+B)
    (cover : ∀ x, 0 ≤ x → x ≤ B → mass ≤ f (B-x)+f (A+x)) :
    let C := A+B-r
    mass ≤ (primitive f A-primitive f C)/(A-C)+(primitive f r-primitive f A)/(r-A) := by
  let C := A+B-r
  have ca : C < A := by dsimp [C]; linarith
  apply two_interval_averages (fun _ _ => mono.intervalIntegrable) ca ar
  intro t tn t1
  let x := (r-A)*t
  have xn : 0 ≤ x := mul_nonneg (sub_nonneg.mpr ar.le) tn
  have xx : x ≤ r-A := mul_le_of_le_one_right (sub_nonneg.mpr ar.le) t1
  have xB : x ≤ B := xx.trans (by linarith)
  have comp : B-x ≤ A-(A-C)*t := by
    dsimp [C,x]
    nlinarith only [mul_nonneg (sub_nonneg.mpr ba) (sub_nonneg.mpr t1)]
  exact (cover x xn xB).trans (add_le_add (mono comp) le_rfl)

/-- The scalar cover tests needed for the local radius family. -/
def LocalCoverTest (L u m : ℝ) (f : ℝ → ℝ) : Prop :=
  (∀ x ≥ L/2-2*u, m ≤ f x) ∧
  (∀ x, 0 ≤ x → x ≤ L/4-3*u → m ≤ f (L/4-3*u-x)+f (L/4+u+x))

/-- A quantitative surplus transfer for every admissible demand profile. -/
def Transfers (L cut u r s k : ℝ) : Prop :=
  ∀ (m : ℝ), 0 ≤ m → ∀ (f : ℝ → ℝ), Monotone f → LocalCoverTest L u m f →
    (∀ q, 0 < q → q ≤ cut/2 → 0 ≤ defect L m f q) →
    k*defect L m f s ≤ defect L m f r

private theorem pair_range_transfer {L cut u r : ℝ}
    (Lpos : 0 < L) (un : 0 ≤ u) (ucut : L/4+u ≤ cut/2)
    (lower : cut/2 < r) (upper : r ≤ L/2-2*u) (strict : 2*r < L) :
    ∃ s, 0 < s ∧ s ≤ cut/2 ∧ ∃ k, 0 < k ∧ Transfers L cut u r s k := by
  let A := L/4+u
  let B := L/4-3*u
  let C := A+B-r
  let k := (r-A)/(A-C)
  have An : 0 < A := by dsimp [A]; linarith
  have Ac : A ≤ cut/2 := ucut
  have BA : B ≤ A := by dsimp [A,B]; linarith
  have Ar : A < r := Ac.trans_lt lower
  have hC : 0 ≤ C := by dsimp [A,B,C]; linarith
  have CA : C < A := by dsimp [C]; linarith
  have ucap : r ≤ A+B := by dsimp [A,B]; linarith
  have cost : 2*A+C+r ≤ L := by dsimp [C,A,B]; linarith
  have kp : 0 < k := div_pos (sub_pos.mpr Ar) (sub_pos.mpr CA)
  have k1 : k ≤ 1 := by
    apply (div_le_iff₀ (sub_pos.mpr CA)).2
    dsimp [C]
    linarith
  have eval (m : ℝ) (mn : 0 ≤ m) (f : ℝ → ℝ) (mono : Monotone f)
      (cover : LocalCoverTest L u m f) :
      k*defect L m f C+(1-k)*defect L m f A ≤ defect L m f r := by
    exact two_bands_defect Lpos.le mn CA Ar cost (primitive f)
      (pair_band_average mono BA Ar ucap cover.2)
  rcases eq_or_lt_of_le hC with zero | Cp
  · have spare : 0 < 1-k := by
      apply sub_pos.mpr
      apply (div_lt_iff₀ (sub_pos.mpr CA)).2
      dsimp [A,B,C] at zero ⊢
      linarith
    refine ⟨A,An,Ac,1-k,spare,?_⟩
    intro m mn f mono cover _
    have h := eval m mn f mono cover
    rw [← zero] at h
    simpa [defect,primitive] using h
  · refine ⟨C,Cp,CA.le.trans Ac,k,kp,?_⟩
    intro m mn f mono cover children
    have h := eval m mn f mono cover
    have skip : 0 ≤ (1-k)*defect L m f A :=
      mul_nonneg (sub_nonneg.mpr k1) (children A An Ac)
    linarith only [h,skip]

/-- Above half the optimal split size, one fixed positive smaller scale
transfers a fixed fraction of its surplus. The choice of scale and
fraction is independent of the finite demand. -/
theorem positive_scale_transfer {L cut u r : ℝ}
    (Lpos : 0 < L) (un : 0 ≤ u) (u12 : u ≤ L/12) (ucut : L/4+u ≤ cut/2)
    (lower : cut/2 < r) (strict : 2*r < L) :
    ∃ s, 0 < s ∧ s ≤ cut/2 ∧ ∃ k, 0 < k ∧ Transfers L cut u r s k := by
  let S := L/2-2*u
  by_cases upper : r ≤ S
  · exact pair_range_transfer Lpos un ucut lower upper strict
  have sr : S < r := lt_of_not_ge upper
  have Sn : 0 < S := by dsimp [S]; linarith only [Lpos,u12]
  have lift (m : ℝ) (mn : 0 ≤ m) (f : ℝ → ℝ) (mono : Monotone f)
      (cover : LocalCoverTest L u m f) :
      defect L m f S ≤ defect L m f r :=
    one_band_defect Lpos.le mn sr.le (by linarith) f
      (single_interval_average (fun _ _ => mono.intervalIntegrable) sr.le cover.1)
  by_cases Sc : S ≤ cut/2
  · refine ⟨S,Sn,Sc,1,zero_lt_one,?_⟩
    intro m mn f mono cover _
    rw [one_mul]
    exact lift m mn f mono cover
  · obtain ⟨s,sp,sc,k,kp,tr⟩ := pair_range_transfer Lpos un ucut (lt_of_not_ge Sc)
      (show S ≤ L/2-2*u from le_rfl) (by linarith)
    refine ⟨s,sp,sc,k,kp,?_⟩
    intro m mn f mono cover low
    exact (tr m mn f mono cover low).trans (lift m mn f mono cover)

/-- A fixed strict coefficient at the smaller scale gives a fixed strict
coefficient at the larger scale for every admissible demand profile. -/
theorem Transfers.improved_coefficient {L cut u r s k b : ℝ}
    (tr : Transfers L cut u r s k) (Lp : 0 < L)
    (sp : 0 < s) (sc : s ≤ cut/2) (kp : 0 < k) (bl : b < L) :
    ∃ c, 0 ≤ c ∧ c < L ∧
      ∀ (m : ℝ), 0 ≤ m → ∀ (f : ℝ → ℝ), Monotone f → LocalCoverTest L u m f →
        (∀ q, 0 < q → q ≤ cut/2 → 0 ≤ defect L m f q) →
        m*s^2 ≤ b*primitive f s → m*r^2 ≤ c*primitive f r := by
  let g := (L-b)/L
  let gap := k*g*s^2
  let c := L*r^2/(r^2+gap)
  have gp : 0 < g := div_pos (sub_pos.mpr bl) Lp
  have gap_pos : 0 < gap := mul_pos (mul_pos kp gp) (sq_pos_of_pos sp)
  have den : 0 < r^2+gap := add_pos_of_nonneg_of_pos (sq_nonneg _) gap_pos
  refine ⟨c,div_nonneg (mul_nonneg Lp.le (sq_nonneg _)) den.le,?_,?_⟩
  · apply (div_lt_iff₀ den).2
    have strict := mul_pos Lp gap_pos
    linarith only [strict]
  intro m mn f mono cover low hs
  have sharp_s : m*s^2 ≤ L*primitive f s := sub_nonneg.mp (low s sp sc)
  have product := mul_le_mul_of_nonneg_left sharp_s gp.le
  have identity : g*(L*primitive f s) = (L-b)*primitive f s := by
    dsimp [g]
    field_simp
  rw [identity] at product
  have spare : g*(m*s^2) ≤ defect L m f s := by
    unfold defect
    nlinarith only [product,hs]
  have scale := (mul_le_mul_of_nonneg_left spare kp.le).trans (tr m mn f mono cover low)
  have strong : m*(r^2+gap) ≤ L*primitive f r := by
    unfold defect at scale
    dsimp [gap]
    nlinarith only [scale]
  have strong' : m ≤ L*primitive f r/(r^2+gap) := (le_div_iff₀ den).2 strong
  calc
    m*r^2 ≤ (L*primitive f r/(r^2+gap))*r^2 :=
      mul_le_mul_of_nonneg_right strong' (sq_nonneg _)
    _ = c*primitive f r := by dsimp [c]; ring

end GraphBurning.ConcentrationReplacement

#print axioms GraphBurning.ConcentrationReplacement.two_bands_defect
#print axioms GraphBurning.ConcentrationReplacement.positive_scale_transfer

#print axioms GraphBurning.ConcentrationReplacement.Transfers.improved_coefficient
