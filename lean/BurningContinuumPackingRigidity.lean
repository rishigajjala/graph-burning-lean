import BurningSeparatedTipHub

open SimpleGraph GraphBurning.MetricRealization GraphBurning.TerminalSubgraphs
open GraphBurning.TreeFourPoint GraphBurning.TerminalTour

namespace GraphBurning.ContinuumPackingRigidity

variable {V I : Type*} {G : SimpleGraph V} [Fintype G.edgeSet]
variable (tree : G.IsTree) (root : V) (w : Sym2 V → ℝ) (nn : ∀ e∈G.edgeSet,0 ≤ w e)

noncomputable abbrev model := weightedSegments tree root w nn

/-- An upper bound for all vertex distances extends to every pair of realized points. -/
theorem extend_diameter {D : ℝ} (bound : ∀ a b : V, weightedPathDist G w a b ≤ D)
    (x y : Space (model tree root w nn)) : dist x y ≤ D := by
  let T := model tree root w nn
  have extend (z : Space T) (bound' : ∀ a : V,dist (vertex T a) z ≤ D) (t : Space T) : dist t z ≤ D := by
    obtain ⟨a,b,between⟩ := vertices_span tree root w nn t
    rw [segment_distance (space_geometry T) _ _ _ z between]
    exact max_le (sub_le_self _ dist_nonneg |>.trans (bound' a))
      (sub_le_self _ dist_nonneg |>.trans (bound' b))
  apply extend y _ x
  intro b
  rw [_root_.dist_comm]
  apply extend (vertex T b)
  intro a
  simpa only [T,model,weighted_vertex_dist] using bound a b

/-- An open contour between any two vertices visits the packed continuum sites.
Its duration bounds the distance between arbitrary points of the realization. -/
theorem diameter_of_packing [Fintype I] [Nonempty I]
    (mark : I → Space (model tree root w nn)) {s : ℝ}
    (apart : ∀ i j,i ≠ j → s ≤ dist (mark i) (mark j))
    (x y : Space (model tree root w nn)) :
    dist x y ≤ 2*(∑ e∈G.edgeFinset,w e)-((Fintype.card I : ℝ)-1)*s := by
  apply extend_diameter tree root w nn _ x y
  intro a b
  let T := model tree root w nn
  let U := model tree b w nn
  obtain ⟨f,iso,_⟩ := extend_landmarks (space_geometry T) (space_geometry U) (vertex T) (vertex U)
    (fun i j => by simp only [T,U,model,weighted_vertex_dist]) (vertices_span tree root w nn)
  obtain ⟨γ,lip,_,_,visits⟩ := metric_terminal_first_visits tree a b w nn
  choose τ first last using fun i => visits (f (mark i))
  let D := weightedPathDist G w a b
  let L := ∑ e∈G.edgeFinset,w e
  have range (i : I) : τ i ∈ Set.Icc 0 (2*L-D) := by
    refine ⟨(first i).1.1,?_⟩
    have hi := last i
    change τ i ≤ D-dist (f (mark i)) (vertex U b)+2*(L-D) at hi
    linarith [dist_nonneg (x := f (mark i)) (y := vertex U b)]
  have sep (i j : I) (ne : i ≠ j) : s ≤ |τ i-τ j| := by
    have h := lip.dist_le_mul (τ i) (τ j)
    simp only [(first i).1.2,(first j).1.2,iso.dist_eq,NNReal.coe_one,one_mul,Real.dist_eq] at h
    exact (apart i j ne).trans h
  have packed := SeparatedTipHub.times_pack τ range sep
  change D ≤ 2*L-_
  linarith

/-- A packing of at least two points accounts for at least one radius per point.
At equality, every pair of distinct marks is diametral, and the midpoint of
any such pair is a center for the whole realization. -/
theorem rigidity [Fintype I] [Nontrivial I] (mark : I → Space (model tree root w nn)) {r : ℝ}
    (r0 : 0 ≤ r) (apart : ∀ i j,i ≠ j → 2*r ≤ dist (mark i) (mark j))
    (cap : (∑ e∈G.edgeFinset,w e) ≤ (Fintype.card I : ℝ)*r) :
    (∑ e∈G.edgeFinset,w e) = (Fintype.card I : ℝ)*r ∧
    (∀ x y : Space (model tree root w nn),dist x y ≤ 2*r) ∧
    (∀ i j,i ≠ j → dist (mark i) (mark j)=2*r) ∧
    ∃ c : Space (model tree root w nn),∀ x,dist c x ≤ r := by
  let T := model tree root w nn
  let L := ∑ e∈G.edgeFinset,w e
  let p := (Fintype.card I : ℝ)
  obtain ⟨i,j,ne⟩ := exists_pair_ne I
  have bound := diameter_of_packing tree root w nn mark apart
  have len : L=p*r := by
    apply le_antisymm cap
    have h := bound (mark i) (mark j)
    change dist (mark i) (mark j) ≤ 2*L-(p-1)*(2*r) at h
    nlinarith [apart i j ne]
  have diam (x y : Space T) : dist x y ≤ 2*r := by
    have h := bound x y
    change dist x y ≤ 2*L-(p-1)*(2*r) at h
    rw [len] at h
    linarith
  have eqd (a b : I) (n : a ≠ b) := le_antisymm (diam (mark a) (mark b)) (apart a b n)
  have far := eqd i j ne
  obtain ⟨c,left,right⟩ := (space_geometry T).split (mark i) (mark j) r r0 (by rw [far]; linarith)
  rw [far] at right
  have between : dist (mark i) (mark j)=dist (mark i) c+dist c (mark j) := by linarith
  refine ⟨len,diam,eqd,c,fun x => ?_⟩
  rw [segment_distance (space_geometry T) _ _ _ x between,left,_root_.dist_comm (mark j) c,right]
  exact max_le (by linarith [diam (mark i) x]) (by linarith [diam (mark j) x])

/-- At ceiling cardinality, a separated packing forces exact length and a
single closed radius-r ball covering the full continuum. -/
theorem ceil_rigidity {r : ℝ} (hr : 0 < r) {p : ℕ} (hp : 2 ≤ p)
    (count : p = ⌈(∑ e∈G.edgeFinset,w e)/r⌉₊)
    (mark : Fin p → Space (model tree root w nn))
    (apart : ∀ i j,i ≠ j → 2*r ≤ dist (mark i) (mark j)) :
    (∑ e∈G.edgeFinset,w e) = p*r ∧
    (∀ x y : Space (model tree root w nn),dist x y ≤ 2*r) ∧
    ∃ c : Space (model tree root w nn),∀ x,dist c x ≤ r := by
  letI := Fin.nontrivial_iff_two_le.mpr hp
  have cap : (∑ e∈G.edgeFinset,w e) ≤ (p:ℝ)*r := by
    apply (div_le_iff₀ hr).mp
    rw [count]
    exact Nat.le_ceil _
  obtain ⟨len,diam,_,center⟩ := rigidity tree root w nn mark hr.le apart
    (by simpa only [Fintype.card_fin] using cap)
  exact ⟨by simpa only [Fintype.card_fin] using len,diam,center⟩

#print axioms diameter_of_packing
#print axioms rigidity
#print axioms ceil_rigidity
end GraphBurning.ContinuumPackingRigidity
