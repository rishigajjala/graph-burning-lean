import BurningBoundedLeafCore
import BurningMarkedRealization
import BurningSkewIntegerCover
import BurningSuppressedRealization
import BurningBoundedTreeLimit

open SimpleGraph Finset Filter GraphBurningProbe
open GraphBurning.MetricRealization GraphBurning.TerminalSubgraphs
open scoped Classical Topology

namespace GraphBurning.MarkedLimit

/-- The three unrooted arm lengths, read from the metric on three points. -/
def Arms {Y : Type*} [PseudoMetricSpace Y] (a b c : Y) (δ : ℝ) : Prop :=
  2*δ ≤ dist a b+dist a c-dist b c ∧
  2*δ ≤ dist a b+dist b c-dist a c ∧
  2*δ ≤ dist a c+dist b c-dist a b

def Marked (Y : Type*) [PseudoMetricSpace Y] (δ : ℝ) : Prop :=
  ∃ a b c : Y, Arms a b c δ

theorem Arms.mono {Y : Type*} [PseudoMetricSpace Y] {a b c : Y} {δ s : ℝ}
    (h : Arms a b c δ) (hs : s≤δ) : Arms a b c s := by
  rcases h with ⟨h₁,h₂,h₃⟩
  exact ⟨by linarith,by linarith,by linarith⟩

/-- A common distortion bound for the three pairs loses at most three
halves of that bound on every arm. -/
theorem Arms.transport {Y Z : Type*} [PseudoMetricSpace Y] [PseudoMetricSpace Z]
    {a b c : Y} {x y z : Z} {δ e : ℝ} (h : Arms a b c δ)
    (ab : |dist a b-dist x y|≤e) (ac : |dist a c-dist x z|≤e)
    (bc : |dist b c-dist y z|≤e) : Arms x y z (δ-3*e/2) := by
  obtain ⟨u,v,w⟩ := h
  have ⟨ab₁,ab₂⟩ := abs_le.mp ab
  have ⟨ac₁,ac₂⟩ := abs_le.mp ac
  have ⟨bc₁,bc₂⟩ := abs_le.mp bc
  exact ⟨by linarith,by linarith,by linarith⟩

theorem marked_of_correspondence {Y Z I : Type*} [PseudoMetricSpace Y] [PseudoMetricSpace Z]
    (point : I → Y) (target : I → Z) (onto : Function.Surjective point)
    {δ e : ℝ} (compare : ∀ i j,|dist (point i) (point j)-dist (target i) (target j)|≤e)
    (marked : Marked Y δ) : Marked Z (δ-3*e/2) := by
  obtain ⟨a,b,c,h⟩ := marked
  obtain ⟨i,rfl⟩ := onto a
  obtain ⟨j,rfl⟩ := onto b
  obtain ⟨k,rfl⟩ := onto c
  exact ⟨_,_,_,h.transport (compare i j) (compare i k) (compare j k)⟩

private theorem single_segment {V : Type*} [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (tree : G.IsTree) (base : V) (w : Sym2 V → ℝ)
    (wn : ∀ e∈G.edgeSet,0≤w e) (few : leafCount G≤2) :
    let Y := Space (weightedSegments tree base w wn)
    ∃ a b : Y, ∀ z,dist a b=dist a z+dist z b := by
  classical
  let T := weightedSegments tree base w wn
  let v := vertex T
  let S := SuppressedTree.Terminal G
  letI : Fintype S := Fintype.ofFinite _
  have bound : Fintype.card S≤2 := by
    rcases subsingleton_or_nontrivial V with sub|nt
    · letI := sub
      exact (Fintype.card_le_one_iff.mpr (fun a b : S => Subsingleton.elim a b)).trans (by decide)
    · letI := nt
      have h := SuppressedTree.size tree
      change Nat.card S+2≤2*leafCount G at h
      rw [Nat.card_eq_fintype_card] at h
      omega
  obtain ⟨a,_,_⟩ := SuppressedTree.terminals_span tree base w wn (v base)
  have ends : ∃ b : S,∀ x : S,x=a ∨ x=b := by
    by_cases only : ∀ x : S,x=a
    · exact ⟨a,fun x => Or.inl (only x)⟩
    push Not at only
    obtain ⟨b,ba⟩ := only
    refine ⟨b,fun x => ?_⟩
    by_contra! no
    have f := Finset.card_le_univ ({x,b,a} : Finset S)
    simp [no.1,no.2,ba] at f
    omega
  obtain ⟨b,ends⟩ := ends
  refine ⟨v a.val,v b.val,fun z => ?_⟩
  obtain ⟨s,t,st⟩ := SuppressedTree.terminals_span tree base w wn z
  change dist (v s.val) (v t.val)=dist (v s.val) z+dist z (v t.val) at st
  have same (u : Space T) (eq : dist u u=dist u z+dist z u) : z=u := by
    rw [_root_.dist_self,_root_.dist_comm u z] at eq
    exact dist_eq_zero.mp (by linarith)
  rcases ends s with e|e <;> subst s <;> rcases ends t with e|e <;> subst t
  · rw [same _ st]; simp
  · exact st
  · simpa only [_root_.dist_comm (v b.val) (v a.val),_root_.dist_comm (v b.val) z,
      _root_.dist_comm z (v a.val),add_comm] using st
  · rw [same _ st]; simp

/-- A weighted tree with at most two leaves has a real coordinate
preserving the distance between every pair of points. -/
theorem line_coordinate {V : Type*} [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (tree : G.IsTree) (base : V) (w : Sym2 V → ℝ)
    (wn : ∀ e∈G.edgeSet,0≤w e) (few : leafCount G≤2) :
    let Y := Space (weightedSegments tree base w wn)
    ∃ f : Y → ℝ, Isometry f := by
  let T := weightedSegments tree base w wn
  obtain ⟨a,b,span⟩ := single_segment tree base w wn few
  refine ⟨fun x => dist a x,Isometry.of_dist_eq (fun x y => ?_)⟩
  rw [Real.dist_eq,segment_distance (space_geometry T) a b x y (span x)]
  have sx := span x
  have sy := span y
  rw [_root_.dist_comm x b] at sx
  rw [_root_.dist_comm y b] at sy
  rcases le_total (dist a x) (dist a y) with xy|yx
  · rw [abs_of_nonpos (sub_nonpos.mpr xy),max_eq_left (by linarith)]
    ring
  · rw [abs_of_nonneg (sub_nonneg.mpr yx),max_eq_right (by linarith)]
    linarith

theorem no_line {Y : Type*} [PseudoMetricSpace Y] {δ : ℝ} (positive : 0<δ)
    (h : Marked Y δ) {f : Y → ℝ} (iso : Isometry f) : False := by
  obtain ⟨a,b,c,h₁,h₂,h₃⟩ := h
  have d (x y : Y) : dist x y=|f x-f y| := by rw [←iso.dist_eq,Real.dist_eq]
  rw [d,d,d] at h₁ h₂ h₃
  rcases le_total (f a) (f b) with ab|ab <;>
    rcases le_total (f a) (f c) with ac|ac <;> rcases le_total (f b) (f c) with bc|bc <;>
    simp_all only [abs_of_nonneg,abs_of_nonpos,sub_nonneg,sub_nonpos] <;> linarith

theorem three_leaves {V : Type*} [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (tree : G.IsTree) (base : V) (w : Sym2 V → ℝ)
    (wn : ∀ e∈G.edgeSet,0≤w e) {δ : ℝ} (positive : 0<δ)
    (h : Marked (Space (weightedSegments tree base w wn)) δ) : 3≤leafCount G := by
  by_contra! small
  obtain ⟨f,iso⟩ := line_coordinate tree base w wn (by omega)
  exact no_line positive h iso


private theorem simple_length {V : Type*} {G : SimpleGraph V} (tree : G.IsTree) {x y : V}
    (p : G.Walk x y) (sp : p.IsPath) : p.length=G.dist x y := by
  obtain ⟨q,sq,h⟩ := tree.connected.exists_path_of_dist x y
  simpa [(tree.existsUnique_path x y).unique sp sq] using h

private theorem arm_distance {V : Type*} {G : SimpleGraph V} (tree : G.IsTree)
    {c x y : V} (p : G.Walk c x) (q : G.Walk c y) (sp : p.IsPath) (sq : q.IsPath)
    (meet : ∀ z∈p.support,z∈q.support → z=c) : G.dist x y=p.length+q.length := by
  let a := p.reverse
  have nodup := sp.reverse.support_nodup
  have full : (a.support.dropLast ++ [c]).Nodup := by rw [a.dropLast_support_concat]; exact nodup
  obtain ⟨left,_,disj⟩ := List.nodup_append'.mp full
  have simple : (a.append q).IsPath := by
    rw [Walk.isPath_def,Walk.support_append_eq_support_dropLast_append,List.nodup_append']
    refine ⟨left,sq.support_nodup,List.disjoint_left.mpr ?_⟩
    intro z za zq
    have pz : z∈a.support := by rw [←a.dropLast_support_concat]; exact List.mem_append_left _ za
    have eq := meet z (by simpa [a] using pz) zq
    exact List.disjoint_left.mp disj za (by simp [eq])
  rw [←simple_length tree _ simple,Walk.length_append,Walk.length_reverse]

/-- A discrete tripod of arm length k gives three marked continuum sites
whose three metric arms are exactly k/P. -/
theorem scaled_tripod {V : Type*} [Fintype V] {G : SimpleGraph V} (tree : G.IsTree)
    (root : V) (P k : ℕ) (T : Tripod G k) :
    Arms (vertex (scaledSegments tree root P) T.tip₁)
      (vertex (scaledSegments tree root P) T.tip₂) (vertex (scaledSegments tree root P) T.tip₃)
      ((k:ℝ)/P) := by
  have ab := arm_distance tree T.first T.second T.first_path T.second_path T.first_second
  have ac := arm_distance tree T.first T.third T.first_path T.third_path T.first_third
  have bc := arm_distance tree T.second T.third T.second_path T.third_path T.second_third
  unfold Arms
  simp only [scaled_vertex_dist,ab,ac,bc,T.first_length,T.second_length,T.third_length,
    Nat.cast_add,add_div]
  exact ⟨by linarith,by linarith,by linarith⟩

theorem core_distance {V : Type*} {G : SimpleGraph V} {N : ℕ} (tree : G.IsTree)
    (C : LeafCore G N) (x y : C.W) : G.dist (C.embed x) (C.embed y)=C.T.dist x y := by
  obtain ⟨p,sp,h⟩ := C.tree.connected.exists_path_of_dist x y
  rw [←simple_length tree (p.map C.embed) (sp.map C.injective),Walk.length_map,h]

/-- Projecting vertices onto the core has distortion at most two rounds
in the graph metric, then at most 2·rounds/P in the normalized metric. -/
theorem core_distortion {V : Type*} [Fintype V] {G : SimpleGraph V} {N : ℕ}
    (tree : G.IsTree) (C : LeafCore G N) (root : V) (base : C.W) (P : ℕ) (x y : V) :
    |dist (vertex (scaledSegments tree root P) x) (vertex _ y)-
      dist (vertex (scaledSegments C.tree base P) (C.near x)) (vertex _ (C.near y))|≤
      2*((C.rounds:ℝ)/P) := by
  have a := C.close x
  have b := C.close y
  have upper := C.pair_distance tree.connected x y
  have left := tree.connected.dist_triangle (u := C.embed (C.near x)) (v := x) (w := y)
  have right := tree.connected.dist_triangle (u := C.embed (C.near x)) (v := y) (w := C.embed (C.near y))
  rw [core_distance tree C] at right
  rw [G.dist_comm (u := C.embed (C.near x)) (v := x)] at left
  have lower : C.T.dist (C.near x) (C.near y) ≤ G.dist x y+2*C.rounds := by omega
  have up : (G.dist x y : ℝ)≤C.T.dist (C.near x) (C.near y)+2*(C.rounds:ℝ) := by exact_mod_cast upper
  have low : (C.T.dist (C.near x) (C.near y):ℝ)≤G.dist x y+2*(C.rounds:ℝ) := by exact_mod_cast lower
  have ap : |(P:ℝ)|=(P:ℝ) := abs_of_nonneg (Nat.cast_nonneg P)
  rw [scaled_vertex_dist,scaled_vertex_dist,←sub_div,abs_div,ap,←mul_div_assoc]
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith,by linarith⟩) (Nat.cast_nonneg _)

/-- On the actual trimmed tree, each of the three marked arms retains
its normalized original length minus at most three trimming rounds. -/
theorem core_marked {V : Type*} [Fintype V] {G : SimpleGraph V} {N : ℕ} (tree : G.IsTree)
    (C : LeafCore G N) (root : V) (base : C.W) (P k : ℕ) (T : Tripod G k) :
    Marked (Space (scaledSegments C.tree base P)) ((k:ℝ)/P-3*((C.rounds:ℝ)/P)) := by
  have d := core_distortion tree C root base P
  have h := (scaled_tripod tree root P k T).transport (d T.tip₁ T.tip₂) (d T.tip₁ T.tip₃) (d T.tip₂ T.tip₃)
  refine ⟨_,_,_,h.mono (by linarith)⟩

/-- A positive-length marked tripod stays branched in a limit of
trimmed weighted trees, given the convergent common metric coordinates.
It suffices to transport any one late triple to the limit. -/
theorem limit_three_leaves {I : Type*} {X : ℕ → Type*} [∀ j,PseudoMetricSpace (X j)]
    (M : BoundedTreeLimit.Model) (point : ∀ j,I → X j) (limit : I → Space M.segments)
    (onto : ∀ j,Function.Surjective (point j)) {δ : ℝ} (positive : 0<δ)
    (z err : ℕ → ℝ) (hz : Tendsto z atTop (𝓝 0)) (he : Tendsto err atTop (𝓝 0))
    (compare : ∀ j a b, |dist (point j a) (point j b)-dist (limit a) (limit b)|≤err j)
    (marks : ∀ j,Marked (X j) (δ-3*z j)) : 3≤leafCount M.G := by
  have laterZ := (tendsto_order.mp hz).2 (δ/12) (by positivity)
  have laterE := (tendsto_order.mp he).2 (δ/6) (by positivity)
  obtain ⟨j,zsmall,esmall⟩ := (laterZ.and laterE).exists
  have h := marked_of_correspondence (point j) limit (onto j) (compare j) (marks j)
  exact three_leaves M.tree M.root M.w (fun e he => (M.positive e he).le) (by linarith) h


/-- One normalized pruning round costs at least its length in deleted edges.
In particular the normalized pruning time goes to zero with the length loss. -/
theorem rounds_le_loss {V : Type*} [Fintype V] {G : SimpleGraph V} {N : ℕ}
    (C : LeafCore G N) (n₁ : 1≤N) (P : ℕ) :
    (C.rounds:ℝ)/P ≤ (G.edgeFinset.card:ℝ)/P-(C.T.edgeFinset.card:ℝ)/P := by
  classical
  have card₁ : C.T.edgeSet.ncard=C.T.edgeFinset.card := by
    rw [←C.T.coe_edgeFinset,Set.ncard_coe_finset]
  have card₂ : G.edgeSet.ncard=G.edgeFinset.card := by
    rw [←G.coe_edgeFinset,Set.ncard_coe_finset]
  have h := C.loss
  rw [card₁,card₂] at h
  have less : C.rounds ≤ N*C.rounds := by simpa using Nat.mul_le_mul_right C.rounds n₁
  have bound : (C.rounds:ℝ)+(C.T.edgeFinset.card:ℝ)≤G.edgeFinset.card := by
    exact_mod_cast (show C.rounds+C.T.edgeFinset.card≤G.edgeFinset.card by omega)
  rw [←sub_div]
  exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg P)

/-- On a sequence of normalized discrete pieces, the distance correspondence
of the bounded-leaf compactness theorem sends a retained discrete tripod to a
branched positive-weight limit whenever the pruned length vanishes. -/
theorem discrete_limit_three_leaves {V : ℕ → Type*} [∀ j,Fintype (V j)]
    {G : ∀ j,SimpleGraph (V j)} (tree : ∀ j,(G j).IsTree) {N : ℕ} (n₁ : 1≤N)
    (C : ∀ j,LeafCore (G j) N) (base : ∀ j,(C j).W) (P k : ℕ → ℕ)
    (tripod : ∀ j,Tripod (G j) (k j)) {δ : ℝ} (dp : 0<δ)
    (long : ∀ j,δ≤(k j:ℝ)/P j)
    (loss : Tendsto (fun j => ((G j).edgeFinset.card:ℝ)/P j-((C j).T.edgeFinset.card:ℝ)/P j) atTop (𝓝 0))
    (M : BoundedTreeLimit.Model) {I : Type*}
    (point : ∀ j,I → Space (scaledSegments (C j).tree (base j) (P j)))
    (lim : I → Space M.segments) (onto : ∀ j,Function.Surjective (point j))
    (err : ℕ → ℝ) (he : Tendsto err atTop (𝓝 0))
    (compare : ∀ j a b,|dist (point j a) (point j b)-dist (lim a) (lim b)|≤err j) :
    3≤leafCount M.G := by
  let z j := ((C j).rounds:ℝ)/P j
  have hz : Tendsto z atTop (𝓝 0) :=
    squeeze_zero (fun j => by dsimp [z]; positivity) (fun j => rounds_le_loss (C j) n₁ (P j)) loss
  apply limit_three_leaves M point lim onto dp z err hz he compare
  intro j
  have m := core_marked (tree j) (C j) (tripod j).center (base j) (P j) (k j) (tripod j)
  obtain ⟨a,b,c,h⟩ := m
  exact ⟨a,b,c,h.mono (by dsimp [z]; linarith only [long j])⟩

end GraphBurning.MarkedLimit
#print axioms GraphBurning.MarkedLimit.three_leaves

#print axioms GraphBurning.MarkedLimit.core_marked
#print axioms GraphBurning.MarkedLimit.limit_three_leaves

#print axioms GraphBurning.MarkedLimit.discrete_limit_three_leaves
