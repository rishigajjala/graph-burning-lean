import BurningDenseSquarePartition
import BurningMarkedLimit
import BurningUniformMarkedPacking
import BurningExceptionalFamilyGap
import BurningPackedDeficitUpper

open Finset SimpleGraph GraphBurningProbe
open GraphBurning.TripodPartition GraphBurning.LimitTransport GraphBurning.IntervalCover
open GraphBurning.MetricRealization GraphBurning.StarExtraction GraphBurning.ExceptionalCover
open scoped Classical

namespace GraphBurning.DenseSquare

variable {V : Type} [Fintype V] {G : SimpleGraph V} {M s k : ℕ}
variable {mark : Fin k → Tripod G (M/1000000000000000+1)}

namespace DeficitPartition

abbrev Idx (D : DeficitPartition M s mark) := Fin D.pieces.length
abbrev piece (D : DeficitPartition M s mark) (i : D.Idx) := D.pieces.get i
noncomputable def model (D : DeficitPartition M s mark) (i : D.Idx) : NormalizedTree :=
  ⟨(D.piece i).V,(D.piece i).G,(D.piece i).tree,(D.piece i).root,M-s,D.scale_pos⟩

abbrev maxArms : ℕ := 5*blockSize

theorem model_bounds (D : DeficitPartition M s mark) (i : D.Idx) :
    (blockSize:ℝ)≤(D.model i).length ∧ (D.model i).length≤(maxArms:ℝ) := by
  have pp : 0<((M-s:ℕ):ℝ) := Nat.cast_pos.mpr D.scale_pos
  obtain ⟨l,r⟩ := D.partition.bounds (D.piece i) (List.get_mem _ _)
  constructor
  · apply (le_div_iff₀ pp).2
    exact_mod_cast l
  · apply (div_le_iff₀ pp).2
    exact_mod_cast (show (D.piece i).size≤maxArms*(M-s) by simpa only [maxArms,mul_assoc] using r)

theorem model_marked (D : DeficitPartition M s mark) (i : D.Idx)
    (pos : 0<(D.piece i).marks) : MarkedLimit.Marked (Space (D.model i).segments) armRate := by
  obtain ⟨T⟩ := (D.piece i).has_tripod pos
  have h := MarkedLimit.scaled_tripod (D.piece i).tree (D.piece i).root (M-s) _ T
  have loss : M-s≤1000000000000000*(M/1000000000000000+1) := by omega
  have realLoss : ((M-s:ℕ):ℝ)≤1000000000000000*((M/1000000000000000+1:ℕ):ℝ) := by exact_mod_cast loss
  refine ⟨_,_,_,h.mono ((le_div_iff₀ (Nat.cast_pos.mpr D.scale_pos)).2 ?_)⟩
  dsimp only [armRate]; linarith only [realLoss]

def IsStar (D : DeficitPartition M s mark) (ε : ℝ) (i : D.Idx) : Prop :=
  ∃ j : ℕ,2≤j ∧ j+1≤maxArms ∧ PackingAt (D.piece i).G (M-s) j ε

def IsInterval (D : DeficitPartition M s mark) (ε : ℝ) (i : D.Idx) : Prop :=
  (D.piece i).marks=0 ∧ ∃ m : IntervalModel (D.piece i).tree (M-s) (M-s),m.error=ε ∧
    |(D.model i).length-m.length|≤ε

noncomputable abbrev stars (D : DeficitPartition M s mark) (ε : ℝ) : Finset D.Idx :=
  univ.filter (D.IsStar ε)
noncomputable abbrev intervals (D : DeficitPartition M s mark) (ε : ℝ) : Finset D.Idx :=
  univ.filter (fun i => ¬D.IsStar ε i ∧ D.IsInterval ε i)
noncomputable abbrev exceptions (D : DeficitPartition M s mark) (ε : ℝ) : Finset D.Idx :=
  univ.filter (fun i => ¬D.IsStar ε i ∧ ¬D.IsInterval ε i)

theorem grouped (D : DeficitPartition M s mark) (ε : ℝ) (i : D.Idx) :
    i∈D.stars ε ∨ i∈D.intervals ε ∨ i∈D.exceptions ε := by
  simp only [stars,intervals,exceptions,mem_filter,mem_univ,true_and]
  tauto

theorem excluded_of_not_star (D : DeficitPartition M s mark) {ε : ℝ} {i : D.Idx} (bad : ¬D.IsStar ε i)
    (mesh : 1/((M-s:ℕ):ℝ)≤ε) (p : ℕ) (p3 : 3≤p) (pB : p≤maxArms) :
    ¬Nonempty (CoarsePacking (D.piece i).G (M-s) p ε) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show p≠0 by omega)
  rintro ⟨C⟩
  apply bad
  refine ⟨j,by omega,pB,mesh,?_,C.tips,C.count,C.separated⟩
  simpa only [←(D.piece i).G.coe_edgeFinset,Set.ncard_coe_finset,Nat.cast_succ] using C.length

private theorem marked_count_eq (D : DeficitPartition M s mark) :
    markedCount D.pieces=(univ.filter (fun i : D.Idx => 0<(D.piece i).marks)).card := by
  let f (Q : Piece G (Fin k) (M/1000000000000000+1) (fun i => (mark i).edgeSet)) :=
    if 0<Q.marks then 1 else (0:ℕ)
  have h (ps : List (Piece G (Fin k) (M/1000000000000000+1) (fun i => (mark i).edgeSet))) :
      markedCount ps=(ps.map f).sum := by
    induction ps with
    | nil => simp [markedCount]
    | cons P ps ih => by_cases hp : 0<P.marks <;> simp [f,hp,markedCount,←ih,Nat.add_comm]
  calc
    markedCount D.pieces=(D.pieces.map f).sum := h _
    _ = ∑ i : D.Idx,f (D.piece i) := by
      rw [←List.sum_ofFn]
      change _ = (List.ofFn (f ∘ D.pieces.get)).sum
      rw [←List.map_ofFn,List.ofFn_get]
    _ = _ := by simp only [f,sum_boole,Nat.cast_id]

theorem marked_in_stars_or_exceptions (D : DeficitPartition M s mark) (ε : ℝ) :
    markedCount D.pieces≤(D.stars ε).card+(D.exceptions ε).card := by
  rw [marked_count_eq]
  apply (card_le_card (t := D.stars ε ∪ D.exceptions ε) ?_).trans (card_union_le ..)
  intro i hi
  rcases D.grouped ε i with a|b|c
  · exact mem_union_left _ a
  · have impossible := (mem_filter.mp b).2.2.1
    have positive := (mem_filter.mp hi).2
    omega
  · exact mem_union_right _ c

/-- The fixed total deficit bounds the number of pieces that are neither
stars nor admissible intervals. Every marked interval is counted as an
exception. -/
theorem count_exceptions (D : DeficitPartition M s mark) {ε η : ℝ}
    (general : ∀ i,(D.model i).deficit≤η → CoarseAlternative (D.piece i).tree (M-s) maxArms ε)
    (marked : ∀ i,(D.model i).deficit≤η → 0<(D.piece i).marks → D.IsStar ε i) :
    ((D.exceptions ε).card:ℝ)*η≤4*(s:ℝ)+2 := by
  have nonneg (i : D.Idx) := (D.model i).deficit_nonneg ((show (2:ℝ)≤blockSize by norm_num).trans (D.model_bounds i).1)
  have each (i) (h : i∈D.exceptions ε) : η≤(D.model i).deficit := by
    have both := (mem_filter.mp h).2
    by_contra! small
    by_cases m : 0<(D.piece i).marks
    · exact both.1 (marked i small.le m)
    · rcases general i small.le with pack|intv
      · exact both.1 pack
      · exact both.2 ⟨by omega,intv⟩
  calc
    ((D.exceptions ε).card:ℝ)*η=∑ _∈D.exceptions ε,η := by simp
    _ ≤ ∑ i∈D.exceptions ε,(D.model i).deficit := sum_le_sum each
    _ ≤ ∑ i,(D.model i).deficit := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => nonneg i)
    _ ≤ _ := D.deficit


/-- A family-independent bound from the two uniform compactness theorems.
The lower cutoff is selected before the instance of the square partition. -/
theorem uniform_exception_bound {ε : ℝ} (ep : 0<ε) (tiny : 6*ε≤1) :
    ∃ η : ℝ,0<η ∧ ∃ N : ℕ,∀ {V : Type} [Fintype V] {G : SimpleGraph V} {M s k : ℕ}
      {mark : Fin k → Tripod G (M/1000000000000000+1)} (D : DeficitPartition M s mark),
      N≤M-s → (D.exceptions ε).card≤⌈(4*(s:ℝ)+2)/η⌉₊ := by
  obtain ⟨a,ap,N,f⟩ := NormalizedTree.uniform_coarse_of_small_deficit
    (A := (maxArms:ℝ)) (H := (blockSize:ℝ)) (by norm_num) ep tiny
  obtain ⟨b,bp,K,g⟩ := NormalizedTree.uniform_marked_packing
    (A := (maxArms:ℝ)) (H := (blockSize:ℝ)) (by norm_num) (show 0<armRate by norm_num [armRate]) ep
  let η := min a b
  have pos : 0<η := lt_min ap bp
  refine ⟨η,pos,max N K,?_⟩
  intro V _ G M s k mark D late
  have c := D.count_exceptions (ε:=ε) (η:=η) (fun i near => by
    have bounds := D.model_bounds i
    have h := f (D.model i) ((le_max_left ..).trans late) bounds.1 bounds.2 (near.trans (min_le_left ..))
    simpa only [Nat.ceil_natCast,model] using h) (fun i near mark => by
    have bounds := D.model_bounds i
    have h := g (D.model i) ((le_max_right ..).trans late) bounds.1 bounds.2
      (near.trans (min_le_right ..)) (D.model_marked i mark)
    obtain ⟨j,two,cap,pack⟩ := h
    refine ⟨j,two,by simpa only [Nat.ceil_natCast] using cap,?_⟩
    exact pack)
  have q := ((le_div_iff₀ pos).2 c).trans (Nat.le_ceil _)
  exact_mod_cast q

abbrev ScalesAt (ε : ℝ) := ∀ j : ℕ, 2≤j → j+1≤maxArms →
  ∃ S : GraphStarStability.Scales ((j:ℝ)+1),50*((j:ℝ)+1+1)^2*ε≤S.error

private theorem star_spec (D : DeficitPartition M s mark) {ε : ℝ} (i : ↥(D.stars ε)) :
    D.IsStar ε i.val := (mem_filter.mp i.property).2

noncomputable def packed (D : DeficitPartition M s mark) {ε : ℝ} (sc : ScalesAt ε)
    (i : ↥(D.stars ε)) : PackedStar G (M-s) :=
  let j := (D.star_spec i).choose
  let h := (D.star_spec i).choose_spec
  let t := sc j h.1 h.2.1
  h.2.2.toPackedStar (D.piece i).tree (D.piece i).root (D.piece i).embed
    (D.piece i).injective h.1 t.choose t.choose_spec

theorem packed_graph (D : DeficitPartition M s mark) {ε : ℝ} (sc : ScalesAt ε) (i : ↥(D.stars ε)) :
    (D.packed sc i).graph=(D.piece i).G := rfl

theorem packed_bounds (D : DeficitPartition M s mark) {ε : ℝ} (sc : ScalesAt ε) (small : ε≤1)
    (i : ↥(D.stars ε)) : blockSize-1≤(D.packed sc i).extra+1 ∧ (D.packed sc i).extra+1≤maxArms := by
  refine ⟨?_,(D.star_spec i).choose_spec.2.1⟩
  have bound := (abs_le.mp (D.packed sc i).length).2
  have low := (D.model_bounds i).1
  change (D.model i).length-((D.packed sc i).extra+1:ℝ)≤ε at bound
  have realBound : (blockSize:ℝ)≤((D.packed sc i).extra:ℝ)+1+1 := by linarith only [bound,low,small]
  have natBound : blockSize≤(D.packed sc i).extra+1+1 := by exact_mod_cast realBound
  omega

theorem packed_deficit (D : DeficitPartition M s mark) {ε : ℝ} (sc : ScalesAt ε) (i : ↥(D.stars ε)) :
    (D.packed sc i).deficit=(D.model i).deficit := rfl

theorem packed_deficit_sum (D : DeficitPartition M s mark) {ε : ℝ} (sc : ScalesAt ε) :
    (∑ i : ↥(D.stars ε),(D.packed sc i).deficit)≤4*(s:ℝ)+2 := by
  calc
    (∑ i : ↥(D.stars ε),(D.packed sc i).deficit) = ∑ i∈D.stars ε,(D.model i).deficit :=
      (D.stars ε).sum_coe_sort (fun i => (D.model i).deficit)
    _ ≤ ∑ i,(D.model i).deficit := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ =>
      (D.model i).deficit_nonneg ((show (2:ℝ)≤blockSize by norm_num).trans (D.model_bounds i).1))
    _ ≤ _ := D.deficit

noncomputable def intervalModel (D : DeficitPartition M s mark) {ε : ℝ} (j : ↥(D.intervals ε)) :
    IntervalModel (D.piece j).tree (M-s) M :=
  let h := (mem_filter.mp j.property).2.2.2.choose
  { root := h.root, length := h.length, nonneg := h.nonneg, error := h.error,
    close := h.close, mass := h.mass, round := h.round.trans (by exact_mod_cast Nat.sub_le M s) }

theorem groups_cover (D : DeficitPartition M s mark) [Nontrivial V] (tree : G.IsTree) {ε : ℝ}
    (sc : ScalesAt ε) (x : V) :
    ((∃ i : ↥(D.stars ε),x∈Set.range (D.packed sc i).attach) ∨
      (∃ j : ↥(D.exceptions ε),∃ y,(D.piece j).embed y=x)) ∨
      ∃ j : ↥(D.intervals ε),∃ y,(D.piece j).embed y=x := by
  obtain ⟨i,y,eq⟩ := DenseMatch.partition_covers_vertices tree D.partition x
  rcases D.grouped ε i with a|b|c
  · exact Or.inl (Or.inl ⟨⟨i,a⟩,y,eq⟩)
  · exact Or.inr ⟨⟨i,b⟩,y,eq⟩
  · exact Or.inl (Or.inr ⟨⟨i,c⟩,y,eq⟩)

theorem group_sum {A : Type*} [AddCommMonoid A] (D : DeficitPartition M s mark) (ε : ℝ)
    (f : D.Idx→A) :
    (∑ i : ↥(D.stars ε),f i)+(∑ i : ↥(D.intervals ε),f i)+(∑ i : ↥(D.exceptions ε),f i) = ∑ i,f i := by
  have ab : Disjoint (D.stars ε) (D.intervals ε) := Finset.disjoint_left.mpr fun i a b =>
    (mem_filter.mp b).2.1 ((mem_filter.mp a).2)
  have ac : Disjoint (D.stars ε∪D.intervals ε) (D.exceptions ε) := by
    apply Finset.disjoint_left.mpr
    intro i h ex
    rcases mem_union.mp h with a|b
    · exact (mem_filter.mp ex).2.1 ((mem_filter.mp a).2)
    · exact (mem_filter.mp ex).2.2 ((mem_filter.mp b).2.2)
  have cover : D.stars ε∪D.intervals ε∪D.exceptions ε=univ := by
    apply eq_univ_of_forall
    intro i
    rcases D.grouped ε i with a|b|c <;> simp only [mem_union] <;> tauto
  rw [sum_coe_sort,sum_coe_sort,sum_coe_sort,←sum_union ab,←sum_union ac,cover]

theorem edge_total (D : DeficitPartition M s mark) {ε : ℝ} (sc : ScalesAt ε) :
    (∑ i : ↥(D.stars ε),(D.packed sc i).graph.edgeSet.ncard)+
      ((∑ j : ↥(D.intervals ε),(D.piece j).G.edgeSet.ncard)+
       (∑ e : ↥(D.exceptions ε),(D.piece e).G.edgeSet.ncard))=G.edgeFinset.card := by
  let f (i : D.Idx) := (D.piece i).G.edgeSet.ncard
  have split := D.group_sum ε f
  have eq (i : D.Idx) : f i=(D.piece i).size := by
    change (D.piece i).G.edgeSet.ncard=(D.piece i).G.edgeFinset.card
    rw [←(D.piece i).G.coe_edgeFinset,Set.ncard_coe_finset]
  change (∑ i : ↥(D.stars ε),f i)+((∑ j : ↥(D.intervals ε),f j)+(∑ e : ↥(D.exceptions ε),f e))=_
  rw [←add_assoc,split]
  simp_rw [eq]
  rw [←List.sum_ofFn]
  change (List.ofFn (Piece.size ∘ D.pieces.get)).sum=_
  rw [←List.map_ofFn,List.ofFn_get,D.partition.totals]


/-- A nonstar also excludes all larger packing sizes. Such a size exceeds
the normalized piece length by at least one. -/
theorem excluded_all (D : DeficitPartition M s mark) {ε : ℝ} {i : D.Idx}
    (notStar : ¬D.IsStar ε i) (mesh : 1/((M-s:ℕ):ℝ)≤ε) (small : ε<1)
    (p : ℕ) (p3 : 3≤p) : ¬Nonempty (CoarsePacking (D.piece i).G (M-s) p ε) := by
  by_cases bound : p≤maxArms
  · exact D.excluded_of_not_star notStar mesh p p3 bound
  rintro ⟨C⟩
  have ht := (abs_le.mp C.length).1
  have eq : (D.piece i).G.edgeSet.ncard=(D.piece i).G.edgeFinset.card := by
    rw [←(D.piece i).G.coe_edgeFinset,Set.ncard_coe_finset]
  rw [eq] at ht
  have hi := (D.model_bounds i).2
  have later : (maxArms:ℝ)+1≤p := by exact_mod_cast (show maxArms+1≤p by omega)
  change -ε≤(D.model i).length-(p:ℝ) at ht
  linarith only [hi,ht,later,small]

/-- After the arm window, both original exception and interval families
are scheduled as nonstars. -/
abbrev Nonstar (D : DeficitPartition M s mark) (ε : ℝ) := ↥(D.intervals ε) ⊕ ↥(D.exceptions ε)

abbrev nonstarIdx (D : DeficitPartition M s mark) {ε : ℝ} (i : D.Nonstar ε) : D.Idx :=
  i.elim Subtype.val Subtype.val

theorem nonstar_excluded (D : DeficitPartition M s mark) {ε : ℝ} (i : D.Nonstar ε)
    (mesh : 1/((M-s:ℕ):ℝ)≤ε) (small : ε<1) (p : ℕ) (p3 : 3≤p) :
    ¬Nonempty (CoarsePacking (D.piece (D.nonstarIdx i)).G (M-s) p ε) := by
  apply D.excluded_all _ mesh small p p3
  cases i with
  | inl i => exact (mem_filter.mp i.property).2.1
  | inr i => exact (mem_filter.mp i.property).2.1

theorem nonstar_sum {A : Type*} [AddCommMonoid A] (D : DeficitPartition M s mark)
    (ε : ℝ) (f : D.Idx→A) :
    (∑ i : D.Nonstar ε, f (D.nonstarIdx i)) =
      (∑ j : ↥(D.intervals ε),f j)+(∑ j : ↥(D.exceptions ε),f j) := by
  rw [Fintype.sum_sum_type]
  rfl

theorem stars_or_nonstars_cover (D : DeficitPartition M s mark) [Nontrivial V] (tree : G.IsTree)
    {ε : ℝ} (sc : ScalesAt ε) (x : V) :
    (∃ i : ↥(D.stars ε),x∈Set.range (D.packed sc i).attach) ∨
      ∃ j : D.Nonstar ε,∃ y,(D.piece (D.nonstarIdx j)).embed y=x := by
  rcases D.groups_cover tree sc x with (star|⟨i,y,eq⟩)|⟨i,y,eq⟩
  · exact Or.inl star
  · exact Or.inr ⟨Sum.inr i,y,eq⟩
  · exact Or.inr ⟨Sum.inl i,y,eq⟩


theorem reserve_le (D : DeficitPartition M s mark) : s≤M-s := by
  by_cases h : s=0
  · omega
  have sq := Nat.mul_le_mul_left s (show 1≤s by omega)
  have room := D.reserve_room
  rw [pow_two] at room
  omega

theorem piece_length (D : DeficitPartition M s mark) (i : D.Idx) :
    3*M≤(D.piece i).G.edgeSet.ncard ∧ (D.piece i).G.edgeSet.ncard≤maxArms*M := by
  have ⟨lo,hi⟩ := D.partition.bounds (D.piece i) (List.get_mem _ _)
  rw [←(D.piece i).G.coe_edgeFinset,Set.ncard_coe_finset]
  have nM : M≤2*(M-s) := by have := D.reserve_le; omega
  constructor
  · calc
      3*M ≤ 3*(2*(M-s)) := Nat.mul_le_mul_left _ nM
      _ = 6*(M-s) := by ring
      _ ≤ blockSize*(M-s) := Nat.mul_le_mul_right _ (by norm_num [blockSize])
      _ ≤ _ := lo
  · apply hi.trans
    rw [←Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.sub_le M s)

/-- The uniform edge surplus of every nonstar at a prescribed large
exception radius. The width bound automatically covers every such piece. -/
theorem nonstar_gap_each (D : DeficitPartition M s mark) {ε : ℝ} (ep : 0<ε) (small : ε<1)
    (mesh : 1/((M-s:ℕ):ℝ)≤ε) (shift : ℕ) (room : 2*shift≤M)
    (shift_small : ((2*maxArms:ℕ):ℝ)*shift ≤ ε*((M-s:ℕ):ℝ)/2)
    (reserve_small : ((2*maxArms:ℕ):ℝ)*s ≤ ε*((M-s:ℕ):ℝ)/2)
    (i : D.Nonstar ε) :
    (number (D.piece (D.nonstarIdx i)).G (M-shift):ℝ)*M+ε*M/4≤
      ((D.piece (D.nonstarIdx i)).G.edgeSet.ncard:ℝ) := by
  let Q := D.piece (D.nonstarIdx i)
  have h := D.piece_length (D.nonstarIdx i)
  have mp : 0<M := D.scale_pos.trans_le (Nat.sub_le M s)
  have radpos : 0<M-shift := by omega
  have cap := number_le_twice_length_bound Q.tree radpos (show M≤2*(M-shift) by omega) h.2
  have width : number Q.G (M-shift) ≤ 2*maxArms := by
    simpa only [max_eq_right (show 1≤2*maxArms by norm_num [maxArms,blockSize])] using cap
  apply original_exception_gap Q.tree D.scale_pos (Nat.sub_le M s) (by have := D.reserve_le; omega)
    ep small.le width shift_small _ h.1
  · exact fun p p3 _ => D.nonstar_excluded i mesh small p p3
  · rw [show M-(M-s)=s by have := D.restore; omega]
    exact reserve_small

theorem nonstar_gap_sum (D : DeficitPartition M s mark) {ε : ℝ} (ep : 0<ε) (small : ε<1)
    (mesh : 1/((M-s:ℕ):ℝ)≤ε) (shift : ℕ) (room : 2*shift≤M)
    (shift_small : ((2*maxArms:ℕ):ℝ)*shift ≤ ε*((M-s:ℕ):ℝ)/2)
    (reserve_small : ((2*maxArms:ℕ):ℝ)*s ≤ ε*((M-s:ℕ):ℝ)/2) :
    (∑ i : D.Nonstar ε,(number (D.piece (D.nonstarIdx i)).G (M-shift):ℝ))*M+
      (Fintype.card (D.Nonstar ε):ℝ)*(ε*M/4)≤
      ∑ i : D.Nonstar ε,((D.piece (D.nonstarIdx i)).G.edgeSet.ncard:ℝ) := by
  have h := sum_le_sum (fun i (_ : i∈(univ : Finset (D.Nonstar ε))) =>
    D.nonstar_gap_each ep small mesh shift room shift_small reserve_small i)
  simpa only [sum_add_distrib,←sum_mul,sum_const,card_univ,nsmul_eq_mul] using h


private theorem split_room {A x y b : ℝ} (all : 1+2*A*(x+y)≤b) (ax : 0≤A*x) (ay : 0≤A*y) :
    A*x≤b/2 ∧ A*y≤b/2 := ⟨by nlinarith only [all,ay],by nlinarith only [all,ax]⟩

/-- With both reserves fixed, the integer covering-number bound and the
positive edge surplus hold simultaneously for all nonstar pieces. -/
theorem eventual_nonstar_laws (s shift : ℕ) {ε : ℝ} (ep : 0<ε) (small : ε<1) :
    ∃ N : ℕ,∀ M≥N,∀ {V : Type} [Fintype V] {G : SimpleGraph V} {k : ℕ}
      {mark : Fin k → Tripod G (M/1000000000000000+1)} (D : DeficitPartition M s mark),
      (∀ i : D.Nonstar ε,number (D.piece (D.nonstarIdx i)).G (M-shift)≤2*maxArms) ∧
      ∀ i : D.Nonstar ε, (number (D.piece (D.nonstarIdx i)).G (M-shift):ℝ)*M+ε*M/4≤
        ((D.piece (D.nonstarIdx i)).G.edgeSet.ncard:ℝ) := by
  let A : ℝ := (2*maxArms:ℕ)
  obtain ⟨C,big⟩ := exists_nat_gt ((1+2*A*((shift:ℝ)+s))/ε)
  refine ⟨C+s+2*shift+1,?_⟩
  intro M late V _ G k mark D
  have sc : C≤M-s := by omega
  have nn : 0≤A := by dsimp only [A]; positivity
  have ns := mul_nonneg nn (Nat.cast_nonneg (α:=ℝ) s)
  have nh := mul_nonneg nn (Nat.cast_nonneg (α:=ℝ) shift)
  have all : 1+2*A*((shift:ℝ)+s) ≤ ε*((M-s:ℕ):ℝ) := by
    have c : (1+2*A*((shift:ℝ)+s))/ε≤((M-s:ℕ):ℝ) := big.le.trans (by exact_mod_cast sc)
    simpa only [mul_comm ε] using (div_le_iff₀ ep).mp c
  have mesh : 1/((M-s:ℕ):ℝ)≤ε := (div_le_iff₀ (Nat.cast_pos.mpr D.scale_pos)).2 (by
    nlinarith only [all,ns,nh])
  constructor
  · intro i
    have cap := number_le_twice_length_bound (D.piece (D.nonstarIdx i)).tree
      (show 0<M-shift by omega) (show M≤2*(M-shift) by omega) (D.piece_length (D.nonstarIdx i)).2
    simpa only [max_eq_right (show 1≤2*maxArms by norm_num [maxArms,blockSize])] using cap
  · apply D.nonstar_gap_each ep small mesh shift (by omega)
    · exact (split_room all nh ns).1
    · exact (split_room all nh ns).2

end DeficitPartition
end GraphBurning.DenseSquare

#print axioms GraphBurning.DenseSquare.DeficitPartition.count_exceptions

#print axioms GraphBurning.DenseSquare.DeficitPartition.uniform_exception_bound

#print axioms GraphBurning.DenseSquare.DeficitPartition.groups_cover

#print axioms GraphBurning.DenseSquare.DeficitPartition.edge_total

#print axioms GraphBurning.DenseSquare.DeficitPartition.packed_deficit_sum

#print axioms GraphBurning.DenseSquare.DeficitPartition.packed_bounds

#print axioms GraphBurning.DenseSquare.DeficitPartition.nonstar_excluded

#print axioms GraphBurning.DenseSquare.DeficitPartition.nonstar_gap_sum

#print axioms GraphBurning.DenseSquare.DeficitPartition.eventual_nonstar_laws
