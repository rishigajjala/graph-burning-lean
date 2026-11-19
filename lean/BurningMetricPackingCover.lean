import BurningCheapCoverGain

open Finset GraphBurning.StarOverlap GraphBurning.BudgetDiscretization GraphBurning.StarStability
namespace GraphBurning.MetricPackingCover

variable {X Y : Type*} [PseudoMetricSpace Y]

/-- Greedy equal-radius covering for an arbitrary finite family of marked
points in a real tree. Demand labels may repeat metric locations. -/
theorem covering_and_packing (tree : TreeGeometry Y) (base : Y) (site : X → Y)
    (S : Finset X) {R : ℝ} (r0 : 0 ≤ R) :
    ∃ (C : Finset Y) (P : Finset X), P ⊆ S ∧ C.card ≤ P.card ∧
      (∀ x∈S, ∃ c∈C, dist c (site x) ≤ R) ∧
      ∀ x∈P, ∀ y∈P, x≠y → 2*R < dist (site x) (site y) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases members : S.Nonempty
    · obtain ⟨x,hx,maximal⟩ := S.exists_max_image (fun x => dist base (site x)) members
      obtain ⟨c,_,shrink⟩ := ball_gate tree base (site x) r0
      let Q := S.filter fun y => 2*R < dist (site x) (site y)
      have sub : Q ⊆ S := filter_subset _ _
      have noX : x ∉ Q := by simp [Q,show 0 ≤ 2*R by linarith]
      have strict : Q ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun eq => noX (eq ▸ hx)⟩
      obtain ⟨D,P,pIn,counts,hit,sep⟩ := ih Q strict
      have fresh : x∉P := fun h => noX (pIn h)
      refine ⟨insert c D,insert x P,insert_subset_iff.mpr ⟨hx,pIn.trans sub⟩,?_,?_,?_⟩
      · rw [card_insert_of_notMem fresh]
        exact (card_insert_le ..).trans (by omega)
      · intro y hy
        by_cases near : dist (site x) (site y) ≤ 2*R
        · exact ⟨c,mem_insert_self ..,shrink (site y) R (by linarith [maximal y hy]) (by linarith)⟩
        · obtain ⟨a,ha,covered⟩ := hit y (mem_filter.mpr ⟨hy,lt_of_not_ge near⟩)
          exact ⟨a,mem_insert_of_mem ha,covered⟩
      · intro a ha b hb ne
        rcases mem_insert.mp ha with rfl|hPa
        · rcases mem_insert.mp hb with rfl|hPb
          · exact (ne rfl).elim
          · exact (mem_filter.mp (pIn hPb)).2
        · rcases mem_insert.mp hb with rfl|hPb
          · rw [dist_comm]
            exact (mem_filter.mp (pIn hPa)).2
          · exact sep a hPa b hPb ne
    · rw [Finset.not_nonempty_iff_eq_empty.mp members]
      exact ⟨∅,∅,by simp⟩

/-- A threshold criterion with its strict boundary: either k closed balls
cover the specified demands, or k+1 of them are more than 2R apart. -/
theorem cover_or_packing (tree : TreeGeometry Y) (base : Y) (site : X → Y)
    (S : Finset X) (k : ℕ) {R : ℝ} (r0 : 0 ≤ R) :
    (∃ C : Finset Y, C.card ≤ k ∧ ∀ x∈S, ∃ c∈C,dist c (site x) ≤ R) ∨
    ∃ P : Finset X,P ⊆ S ∧ P.card=k+1 ∧ ∀ x∈P,∀ y∈P,x≠y → 2*R < dist (site x) (site y) := by
  obtain ⟨C,P,pIn,count,hit,sep⟩ := covering_and_packing tree base site S r0
  by_cases ok : C.card ≤ k
  · exact Or.inl ⟨C,ok,hit⟩
  · obtain ⟨Q,qIn,card⟩ := Finset.exists_subset_card_eq (show k+1 ≤ P.card by omega)
    exact Or.inr ⟨Q,qIn.trans pIn,card,fun x hx y hy => sep x (qIn hx) y (qIn hy)⟩

/-- Simultaneously for every probability demand on the given sites, a
positive skew test gives the cheap-cover saving, unless k+1 fixed sites
form a packing. The packing is independent of all demand weights. -/
theorem saving_or_packing [Fintype X] [Nonempty Y] (tree : TreeGeometry Y) (base : Y)
    (site : X → Y) (k : ℕ) {a R d : ℝ} (k0 : 0 < k) (ka : (k:ℝ) < a)
    (r0 : 0 ≤ R) (r1 : R < 1) (d0 : 0 ≤ d) :
    let c := d*(1-R)/2
    (∀ w : X → ℝ,(∀ x,0 ≤ w x) → (∑ x,w x)=1 →
      d*skew (metricConcentration site w) ≤ J (metricConcentration site w) 0 1-1/a →
      1 ≤ (a-a*c*(a-k)/(k+a*c))*J (metricConcentration site w) 0 1) ∨
    ∃ P : Finset X,P.card=k+1 ∧ ∀ x∈P,∀ y∈P,x≠y → 2*R < dist (site x) (site y) := by
  intro c
  rcases cover_or_packing tree base site univ k r0 with ⟨C,num,hit⟩|⟨P,_,pc,far⟩
  · left
    intro w wn unit test
    exact CheapCoverGain.cheap_cover site w wn unit C (by exact_mod_cast k0) ka
      (by exact_mod_cast num) r0 r1 (fun x _ => hit x (mem_univ _)) d0 test
  · exact Or.inr ⟨P,pc,far⟩

/-- Every cover at a strictly smaller radius than half the separation
needs at least as many centers as packed sites. -/
theorem packing_le_cover (site : X → Y) {P : Finset X} {C : Finset Y} {r : ℝ}
    (apart : ∀ x∈P,∀ y∈P,x≠y → 2*r < dist (site x) (site y))
    (cover : ∀ x∈P, ∃ c∈C,dist c (site x) ≤ r) : P.card ≤ C.card := by
  choose f inside hit using fun x : P => cover x.val x.property
  let g (x : P) : C := ⟨f x,inside x⟩
  have inj : Function.Injective g := by
    intro x y eq
    apply Subtype.ext
    by_contra ne
    have same : f x=f y := congrArg Subtype.val eq
    have hx := hit x
    rw [same] at hx
    have t := dist_triangle (site x.val) (f y) (site y.val)
    rw [dist_comm (site x.val) (f y)] at t
    linarith [apart x.val x.property y.val y.property ne,hit y]
  simpa using Fintype.card_le_of_injective g inj

/-- Finite-demand equal balls duality with attainment on both sides.
Exactly at the critical radius the cover and the non-strict packing
coexist. Every strictly smaller radius is insufficient. -/
theorem exact_radius (tree : TreeGeometry Y) (base : Y) (site : X → Y)
    (S : Finset X) (k : ℕ) (k0 : 0 < k) (enough : k+1 ≤ S.card) :
    ∃ R : ℝ,0 ≤ R ∧
      (∃ C : Finset Y,C.card ≤ k ∧ ∀ x∈S,∃ c∈C,dist c (site x) ≤ R) ∧
      (∃ P : Finset X,P ⊆ S ∧ P.card=k+1 ∧ ∀ x∈P,∀ y∈P,x≠y → 2*R ≤ dist (site x) (site y)) ∧
      ∀ t : ℝ,∀ C : Finset Y,C.card ≤ k → (∀ x∈S,∃ c∈C,dist c (site x) ≤ t) → R ≤ t := by
  classical
  let pairs (P : Finset X) := (P.product P).filter (fun q => q.1 ≠ q.2)
  let sep (z : X × X) := dist (site z.1) (site z.2)
  let score (P : Finset X) := if nz : (pairs P).Nonempty then
    ((pairs P).image sep).min' (nz.image sep) else 0
  have nz (P : Finset X) (pc : P.card=k+1) : (pairs P).Nonempty := by
    obtain ⟨x,hx,y,hy,ne⟩ := Finset.one_lt_card.mp (show 1 < P.card by omega)
    exact ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,ne⟩⟩
  have minBound (P : Finset X) (pc : P.card=k+1) (z : X×X) (hz : z ∈ pairs P) : score P ≤ sep z := by
    dsimp only [score]; rw [dif_pos (nz P pc)]
    exact Finset.min'_le _ _ (mem_image_of_mem _ hz)
  have attained (P : Finset X) (pc : P.card=k+1) : ∃ x∈P,∃ y∈P,x≠y ∧ score P=dist (site x) (site y) := by
    have h := ((pairs P).image sep).min'_mem ((nz P pc).image sep)
    obtain ⟨⟨x,y⟩,pair,eq⟩ := mem_image.mp h
    obtain ⟨both,ne⟩ := mem_filter.mp pair
    obtain ⟨hx,hy⟩ := mem_product.mp both
    refine ⟨x,hx,y,hy,ne,?_⟩
    simpa only [score,dif_pos (nz P pc),sep] using eq.symm
  obtain ⟨Q,qS,qc⟩ := exists_subset_card_eq enough
  have family : (S.powersetCard (k+1)).Nonempty := ⟨Q,mem_powersetCard.mpr ⟨qS,qc⟩⟩
  obtain ⟨P,pIn,best⟩ := (S.powersetCard (k+1)).exists_max_image score family
  obtain ⟨pS,pc⟩ := mem_powersetCard.mp pIn
  let R := score P/2
  have r0 : 0 ≤ R := by
    obtain ⟨x,_,y,_,_,eq⟩ := attained P pc
    dsimp only [R]; rw [eq]; positivity
  have far (x : X) (hx : x ∈ P) (y : X) (hy : y ∈ P) (ne : x≠y) : 2*R ≤ dist (site x) (site y) := by
    have pair : (x,y) ∈ pairs P := mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,ne⟩
    have h := minBound P pc _ pair
    change score P ≤ dist (site x) (site y) at h
    dsimp [R]; linarith
  refine ⟨R,r0,?_,⟨P,pS,pc,far⟩,?_⟩
  · rcases cover_or_packing tree base site S k r0 with covered|⟨B,bS,bc,strict⟩
    · exact covered
    · obtain ⟨x,hx,y,hy,ne,eq⟩ := attained B bc
      have above := strict x hx y hy ne
      have bound := best B (mem_powersetCard.mpr ⟨bS,bc⟩)
      dsimp [R] at above
      linarith
  · intro t C count hit
    by_contra fail
    have tr := lt_of_not_ge fail
    have packing := packing_le_cover site (P := P) (C := C) (r := t)
      (fun x hx y hy ne => by linarith [far x hx y hy ne]) (fun x hx => hit x (pS hx))
    omega

#print axioms packing_le_cover
#print axioms exact_radius

#print axioms covering_and_packing
#print axioms cover_or_packing
#print axioms saving_or_packing
end GraphBurning.MetricPackingCover
