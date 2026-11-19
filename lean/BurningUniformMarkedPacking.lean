import BurningUniformCoarsePieces
import BurningMarkedLimit

namespace GraphBurning

open SimpleGraph Filter Set Metric GromovHausdorff MetricRealization LimitTransport
open scoped Classical Topology

/-- If Y contains a tripod with three arms of length δ, any compact
comparison space that embeds into the real line is at least δ/3 away
in Gromov--Hausdorff distance, expressed with an open tolerance. -/
theorem MarkedLimit.arm_bound_of_line_approximation
    {X Y : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    {f : X→ℝ} (line : Isometry f) {δ ε : ℝ} (mark : MarkedLimit.Marked Y δ)
    (close : ghDist X Y<ε) : δ≤3*ε := by
  classical
  obtain ⟨a,b,ia,ib,eq⟩ := ghDist_eq_hausdorffDist X Y
  have haus : hausdorffDist (Set.range b) (Set.range a)<ε := by
    rw [hausdorffDist_comm,←eq]
    exact close
  have near (y : Y) : ∃ x : X,dist (b y) (a x)<ε := by
    obtain ⟨_,⟨x,rfl⟩,h⟩ := exists_dist_lt_of_hausdorffDist_lt (mem_range_self y) haus
      (hausdorffEDist_ne_top_of_nonempty_of_bounded (range_nonempty b) (range_nonempty a)
        (isCompact_range ib.continuous).isBounded (isCompact_range ia.continuous).isBounded)
    exact ⟨x,h⟩
  choose m hm using near
  have distort (x y : Y) : |dist x y-dist (m x) (m y)|≤2*ε := by
    have h := dist_dist_dist_le (b x) (b y) (a (m x)) (a (m y))
    rw [ib.dist_eq,ia.dist_eq,Real.dist_eq] at h
    linarith only [h,hm x,hm y]
  have transported := MarkedLimit.marked_of_correspondence id m Function.surjective_id distort mark
  by_contra! excess
  exact MarkedLimit.no_line (by linarith : 0<δ-3*(2*ε)/2) transported line

/-- Changing the chosen root preserves triples including marks in the
interiors of the edges. -/
theorem NormalizedTree.marked_at_root (Q : NormalizedTree) (base : Q.V) {δ : ℝ}
    (marked : MarkedLimit.Marked (Space Q.segments) δ) :
    MarkedLimit.Marked (Space (scaledSegments Q.tree base Q.P)) δ := by
  let w (_ : Sym2 Q.V) : ℝ := 1/(Q.P:ℝ)
  have wn (e) (_ : e∈Q.G.edgeSet) : 0≤w e := by dsimp [w]; positivity
  obtain ⟨iso,_⟩ := WeightedModelEquivalence.of_vertices Q.tree Q.tree Q.root base w w wn wn
    id Function.surjective_id (fun _ _ => rfl)
  obtain ⟨a,b,c,h⟩ := marked
  refine ⟨iso a,iso b,iso c,?_⟩
  simpa only [MarkedLimit.Arms,iso.dist_eq] using h

/-- Every coarse interval model of a marked tree must have error at
least a third of the marked arm length. -/
theorem NormalizedTree.interval_error_of_marked (Q : NormalizedTree) {δ : ℝ}
    (marked : MarkedLimit.Marked (Space Q.segments) δ) {M : ℕ}
    (model : IntervalCover.IntervalModel Q.tree Q.P M) : δ≤3*model.error := by
  letI : Nonempty (Set.Icc (0:ℝ) model.length) := ⟨⟨0,le_rfl,model.nonneg⟩⟩
  letI : Nonempty (Space (scaledSegments Q.tree model.root Q.P)) := ⟨vertex _ model.root⟩
  exact MarkedLimit.arm_bound_of_line_approximation (Isometry.of_dist_eq (fun _ _ => rfl) :
    Isometry (Subtype.val : Set.Icc (0:ℝ) model.length→ℝ)) (Q.marked_at_root model.root marked) model.close

theorem LimitTransport.PackingAt.mono {V : Type*} [Fintype V] {G : SimpleGraph V}
    {n k : ℕ} {ε t : ℝ} (P : PackingAt G n k t) (inc : t≤ε) : PackingAt G n k ε := by
  obtain ⟨S,card,separated⟩ := P.separated
  refine ⟨P.mesh.trans inc,P.length.trans inc,S,card,?_⟩
  intro x hx y hy ne
  exact le_trans (by linarith : 2*(1-ε)≤2*(1-t)) (separated x hx y hy ne)

/-- Every sufficiently fine, sufficiently sharp marked piece has a
coarse vertex packing with at least three and at most ⌈A⌉ vertices. -/
theorem NormalizedTree.uniform_marked_packing {H A δ ε : ℝ} (H4 : 4≤H) (dp : 0<δ) (ep : 0<ε) :
    ∃ η : ℝ,0<η ∧ ∃ P₀ : ℕ,∀ Q : NormalizedTree,P₀≤Q.P →
      H≤Q.length → Q.length≤A → Q.deficit≤η → MarkedLimit.Marked (Space Q.segments) δ →
      ∃ k : ℕ,2≤k ∧ k+1≤⌈A⌉₊ ∧ PackingAt Q.G Q.P k ε := by
  let t := min ε (min (δ/4) (1/6))
  have pos : 0<t := lt_min ep (lt_min (by positivity) (by norm_num))
  have tε : t≤ε := min_le_left _ _
  have tm : t≤δ/4 := (min_le_right _ _).trans (min_le_left _ _)
  have ts : t≤1/6 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨η,en,N,coarse⟩ := uniform_coarse_of_small_deficit (A:=A) H4 pos (by linarith)
  refine ⟨η,en,N,?_⟩
  intro Q fine lo hi near marks
  rcases coarse Q fine lo hi near with ⟨k,many,cap,pack⟩ | ⟨m,err,_⟩
  · exact ⟨k,many,cap,pack.mono tε⟩
  · have h := Q.interval_error_of_marked marks m
    rw [err] at h
    linarith

end GraphBurning

#print axioms GraphBurning.NormalizedTree.interval_error_of_marked
#print axioms GraphBurning.NormalizedTree.uniform_marked_packing
