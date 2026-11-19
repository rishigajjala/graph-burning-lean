import BurningMetricRealization
import Mathlib.Tactic

open SimpleGraph
open GraphBurning.TreeFourPoint GraphBurning.MetricRealization

namespace GraphBurning.TerminalTour

variable {V : Type*} {G : SimpleGraph V}

private theorem support_of_closed {a b : V} (p : G.Walk a b) (conn : G.Connected)
    (closed : ∀ u ∈ p.support, ∀ v, G.Adj u v → v ∈ p.support) :
    ∀ x, x ∈ p.support := by
  intro x
  obtain ⟨q⟩ := conn.preconnected x a
  have follow {x y : V} (walk : G.Walk x y) : y ∈ p.support → x ∈ p.support := by
    induction walk with
    | nil => exact id
    | cons h q ih => exact fun hy => closed _ (ih hy) _ h.symm
  exact follow q p.start_mem_support

private theorem next_edge {a b : V} (p : G.Walk a b) (conn : G.Connected)
    (missing : ∃ e ∈ G.edgeSet, e ∉ p.edges) :
    ∃ u v, u ∈ p.support ∧ G.Adj u v ∧ s(u,v) ∉ p.edges := by
  classical
  by_contra! done
  have full := support_of_closed p conn (fun u hu v uv => p.snd_mem_support_of_mem_edges (done u v hu uv))
  obtain ⟨e,he,hp⟩ := missing
  induction e using Sym2.inductionOn with
  | _ u v => exact hp (done u v (full u) he)

private noncomputable def detour {a b u v : V} (p : G.Walk a b) (hu : u ∈ p.support)
    (uv : G.Adj u v) : G.Walk a b := open Classical in
  (p.takeUntil u hu).append (.cons uv (.cons uv.symm (p.dropUntil u hu)))

open Classical in
private theorem detour_count {a b u v : V} (p : G.Walk a b) (hu : u ∈ p.support)
    (uv : G.Adj u v) (e : Sym2 V) :
    (detour p hu uv).edges.count e = p.edges.count e + if e = s(u,v) then 2 else 0 := by
  classical
  have orig := congrArg (fun q : G.Walk a b => q.edges.count e) (p.take_spec hu)
  simp only [Walk.edges_append, List.count_append] at orig
  simp only [detour, Walk.edges_append, Walk.edges_cons, List.count_append, List.count_cons,
    Sym2.eq_swap (a := v) (b := u)]
  by_cases h : e = s(u,v)
  · subst e
    simp
    omega
  · simp [h,Ne.symm h]
    omega

variable [Fintype G.edgeSet]

open Classical in
/-- Complete any walk by splicing out-and-back traversals along the unused
edges. Each missing edge occurs exactly twice, and the initial walk keeps
its multiplicity on all previously visited edges. -/
theorem complete_walk {a b : V} (conn : G.Connected) (p : G.Walk a b) :
    ∃ q : G.Walk a b, (∀ x, x ∈ q.support) ∧ ∀ e ∈ G.edgeSet,
      q.edges.count e = p.edges.count e + if e ∈ p.edges then 0 else 2 := by
  classical
  by_cases missing : ∃ e ∈ G.edgeSet, e ∉ p.edges
  · obtain ⟨u,v,hu,uv,absent⟩ := next_edge p conn missing
    let q := detour p hu uv
    have mem (e : Sym2 V) : e ∈ q.edges ↔ e ∈ p.edges ∨ e = s(u,v) := by
      have h := detour_count p hu uv e
      change q.edges.count e = _ at h
      rw [← List.count_pos_iff, ← List.count_pos_iff, h]
      by_cases he : e = s(u,v) <;> simp [he]
    have sub : G.edgeFinset \ q.edges.toFinset ⊂ G.edgeFinset \ p.edges.toFinset := by
      apply (Finset.ssubset_iff_of_subset ?_).mpr
      · refine ⟨s(u,v), ?_, ?_⟩
        · exact Finset.mem_sdiff.mpr ⟨G.mem_edgeFinset.mpr uv,by simpa using absent⟩
        · exact fun h => (Finset.mem_sdiff.mp h).2 (List.mem_toFinset.mpr ((mem _).mpr (Or.inr rfl)))
      · intro e he
        have hx := Finset.mem_sdiff.mp he
        exact Finset.mem_sdiff.mpr ⟨hx.1,fun h => hx.2 (List.mem_toFinset.mpr
          ((mem e).mpr (Or.inl (List.mem_toFinset.mp h))))⟩
    obtain ⟨tour,visits,counts⟩ := complete_walk conn q
    refine ⟨tour,visits,fun e he => ?_⟩
    rw [counts e he, show q.edges.count e = _ from detour_count p hu uv e]
    by_cases old : e ∈ p.edges <;> by_cases eq : e = s(u,v) <;>
      simp_all
  · refine ⟨p, support_of_closed p conn ?_, ?_⟩
    · intro u _ v uv
      exact p.snd_mem_support_of_mem_edges (Classical.byContradiction (fun h => missing ⟨s(u,v),uv,h⟩))
    · intro e he
      have hp : e ∈ p.edges := Classical.byContradiction (fun h => missing ⟨e,he,h⟩)
      simp [hp]
termination_by (G.edgeFinset \ p.edges.toFinset).card
decreasing_by exact Finset.card_lt_card sub

open Classical in
/-- A closed contour through every vertex with each edge traversed twice. -/
theorem closed_contour (conn : G.Connected) (root : V) :
    ∃ q : G.Walk root root, (∀ x, x ∈ q.support) ∧ ∀ e ∈ G.edgeSet, q.edges.count e = 2 := by
  obtain ⟨q,hv,hc⟩ := complete_walk conn (Walk.nil : G.Walk root root)
  exact ⟨q,hv,fun e he => by simpa using hc e he⟩

open Classical in
/-- The open contour traverses its specified simple path once and every
edge off that path twice. -/
theorem open_contour {tip root : V} (conn : G.Connected) (p : G.Walk tip root) (hp : p.IsPath) :
    ∃ q : G.Walk tip root, (∀ x, x ∈ q.support) ∧ ∀ e ∈ G.edgeSet,
      q.edges.count e = if e ∈ p.edges then 1 else 2 := by
  classical
  obtain ⟨q,hv,hc⟩ := complete_walk conn p
  refine ⟨q,hv,fun e he => ?_⟩
  by_cases ein : e ∈ p.edges
  · simpa [ein,List.count_eq_one_of_mem hp.isTrail.edges_nodup ein] using hc e he
  · simpa [ein,List.count_eq_zero_of_not_mem ein] using hc e he

#print axioms complete_walk
#print axioms closed_contour
#print axioms open_contour

open Classical in
/-- Travel duration counts repeated traversals with their edge weights. -/
noncomputable def duration {a b : V} (w : Sym2 V → ℝ) (p : G.Walk a b) : ℝ :=
  ∑ e ∈ G.edgeFinset, (p.edges.count e : ℝ) * w e

theorem duration_append {a b c : V} (w : Sym2 V → ℝ) (p : G.Walk a b) (q : G.Walk b c) :
    duration w (p.append q) = duration w p+duration w q := by
  classical
  simp [duration, Walk.edges_append, List.count_append, Nat.cast_add, add_mul, Finset.sum_add_distrib]

private theorem path_weight_formula {a b : V} (hT : G.IsTree) (w : Sym2 V → ℝ)
    (p : G.Walk a b) (hp : p.IsPath) : duration w p = weightedPathDist G w a b := by
  classical
  rw [weightedPathDist_eq_sum hT w p hp]
  unfold duration
  have sub : p.edges.toFinset ⊆ G.edgeFinset := by
    intro e he; exact G.mem_edgeFinset.mpr (p.edges_subset_edgeSet (List.mem_toFinset.mp he))
  rw [← Finset.sum_subset sub (f := fun e => (p.edges.count e : ℝ)*w e) (by
    intro e _ he
    rw [List.mem_toFinset] at he
    simp [List.count_eq_zero_of_not_mem he])]
  apply Finset.sum_congr rfl
  intro e he
  simp [List.count_eq_one_of_mem hp.isTrail.edges_nodup (List.mem_toFinset.mp he)]

theorem path_dist_le_duration {a b : V} (hT : G.IsTree) (w : Sym2 V → ℝ)
    (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) (p : G.Walk a b) :
    weightedPathDist G w a b ≤ duration w p := by
  classical
  rw [← path_weight_formula hT w p.toPath.val p.toPath.property]
  apply Finset.sum_le_sum
  intro e he
  apply mul_le_mul_of_nonneg_right _ (hw _ (G.mem_edgeFinset.mp he))
  apply Nat.cast_le.mpr
  by_cases h : e ∈ p.toPath.val.edges
  · rw [List.count_eq_one_of_mem p.toPath.property.isTrail.edges_nodup h]
    exact List.count_pos_iff.mpr (p.edges_toPath_subset_edges h)
  · simp [List.count_eq_zero_of_not_mem h]

open Classical in
/-- The first vertex visit occurs no later than the total duration less its
weighted distance to the final vertex, since the remaining walk still
has to reach that vertex. -/
theorem first_visit_bound {a b : V} (hT : G.IsTree) (w : Sym2 V → ℝ)
    (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) (q : G.Walk a b) (y : V) (hy : y ∈ q.support) :
    duration w (q.takeUntil y hy) ≤ duration w q - weightedPathDist G w y b := by
  have h := path_dist_le_duration hT w hw (q.dropUntil y hy)
  have eq := duration_append w (q.takeUntil y hy) (q.dropUntil y hy)
  rw [q.take_spec hy] at eq
  linarith

open Classical in
/-- For an open terminal tour of length H+2E, E is the total weight off the
tip-to-root path. All vertices are visited, with the desired first-visit bound. -/
theorem weighted_terminal_contour (hT : G.IsTree) (tip root : V) (w : Sym2 V → ℝ)
    (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) :
    let H := weightedPathDist G w tip root
    let E := (∑ e ∈ G.edgeFinset, w e)-H
    ∃ q : G.Walk tip root, ∃ full : ∀ x, x ∈ q.support,
      duration w q = H+2*E ∧ ∀ x,
      duration w (q.takeUntil x (full x)) ≤ H-weightedPathDist G w x root+2*E := by
  classical
  obtain ⟨p,hp⟩ := hT.connected.exists_isPath tip root
  obtain ⟨q,full,count⟩ := open_contour hT.connected p hp
  have sum : duration w q + duration w p = 2*(∑ e ∈ G.edgeFinset, w e) := by
    rw [duration, duration, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e he
    rw [count e (G.mem_edgeFinset.mp he)]
    by_cases h : e ∈ p.edges
    · simp [h,List.count_eq_one_of_mem hp.isTrail.edges_nodup h]; ring
    · simp [h,List.count_eq_zero_of_not_mem h]
  rw [path_weight_formula hT w p hp] at sum
  refine ⟨q,full,by linarith,fun x => ?_⟩
  linarith [first_visit_bound hT w hw q x (full x)]

#print axioms first_visit_bound
#print axioms weighted_terminal_contour

private structure Trace {Y : Type*} [MetricSpace Y] (a b : Y) where
  length : ℝ
  nonneg : 0 ≤ length
  run : ℝ → Y
  lipschitz : LipschitzWith 1 run
  start : ∀ t ≤ 0, run t = a
  finish : ∀ t ≥ length, run t = b

private noncomputable def constant {Y : Type*} [MetricSpace Y] (a : Y) : Trace a a :=
  ⟨0,le_rfl,fun _ => a, (LipschitzWith.const _).weaken (by norm_num),fun _ _ => rfl,fun _ _ => rfl⟩

private noncomputable def arc {T : RootedSegments V} (a b : Space T) : Trace a b :=
  let data := exists_isometric_segment T a b
  let L := dist a b
  let hL : 0 ≤ L := dist_nonneg
  let f := Classical.choose data
  { length := L, nonneg := hL, run := fun t => f (Set.projIcc 0 L hL t)
    lipschitz := by simpa [f, Function.comp_def] using ((Classical.choose_spec data).1.lipschitz.comp (LipschitzWith.projIcc hL))
    start := by
      intro t ht
      rw [Set.projIcc_of_le_left hL ht]
      exact (_root_.dist_eq_zero.mp ((Classical.choose_spec data).2 _).1).symm
    finish := by
      intro t ht
      rw [Set.projIcc_of_right_le hL ht]
      exact _root_.dist_eq_zero.mp (by simpa [L] using ((Classical.choose_spec data).2
        (⟨L,Set.right_mem_Icc.mpr hL⟩ : Set.Icc 0 L)).2) }

private noncomputable def join {Y : Type*} [MetricSpace Y] {a b c : Y}
    (p : Trace a b) (q : Trace b c) : Trace a c := by
  let f (t : ℝ) := if t ≤ p.length then p.run t else q.run (t-p.length)
  have left (t : ℝ) (h : t ≤ p.length) : f t = p.run t := if_pos h
  have right (t : ℝ) (h : p.length ≤ t) : f t = q.run (t-p.length) := by
    rcases h.eq_or_lt with rfl|ht
    · simp [f, p.finish _ le_rfl, q.start _ le_rfl]
    · exact if_neg (not_le.mpr ht)
  have ordered (s t : ℝ) (st : s ≤ t) : dist (f s) (f t) ≤ t-s := by
    by_cases h₁ : t ≤ p.length
    · rw [left _ (st.trans h₁),left _ h₁]
      simpa [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr st)] using p.lipschitz.dist_le_mul s t
    · by_cases h₂ : p.length ≤ s
      · rw [right _ h₂,right _ (h₂.trans st)]
        simpa [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr st)] using q.lipschitz.dist_le_mul
          (s-p.length) (t-p.length)
      · have s₀ := (lt_of_not_ge h₂).le
        have t₀ := (lt_of_not_ge h₁).le
        rw [left _ s₀,right _ t₀]
        have hu := p.lipschitz.dist_le_mul s p.length
        have hv := q.lipschitz.dist_le_mul 0 (t-p.length)
        rw [p.finish _ le_rfl] at hu
        rw [q.start _ le_rfl] at hv
        simp only [NNReal.coe_one, one_mul, Real.dist_eq,
          abs_of_nonpos (sub_nonpos.mpr s₀)] at hu
        simp only [NNReal.coe_one, one_mul, Real.dist_eq, zero_sub, abs_neg,
          abs_of_nonneg (sub_nonneg.mpr t₀)] at hv
        linarith [_root_.dist_triangle (p.run s) b (q.run (t-p.length))]
  refine ⟨p.length+q.length,add_nonneg p.nonneg q.nonneg,f,?_,?_,?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro s t
    simp only [NNReal.coe_one,one_mul,Real.dist_eq]
    rcases le_total s t with h|h
    · simpa [abs_of_nonpos (sub_nonpos.mpr h)] using ordered s t h
    · rw [_root_.dist_comm (f s) (f t), abs_of_nonneg (sub_nonneg.mpr h)]
      exact ordered t s h
  · exact fun t ht => (left _ (ht.trans p.nonneg)).trans (p.start t ht)
  · intro t ht
    rw [right _ (by linarith [q.nonneg])]
    exact q.finish _ (by linarith)

private theorem join_second {Y : Type*} [MetricSpace Y] {a b c : Y}
    (p : Trace a b) (q : Trace b c) (t : ℝ) (ht : 0 ≤ t) :
    (join p q).run (p.length+t) = q.run t := by
  change (if p.length+t ≤ p.length then p.run (p.length+t) else q.run (p.length+t-p.length)) = _
  rcases ht.eq_or_lt with rfl|ht
  · simp [p.finish _ le_rfl, q.start _ le_rfl]
  · simp [show ¬p.length+t ≤ p.length by linarith]

private theorem duration_cons {a b c : V} (w : Sym2 V → ℝ) (h : G.Adj a b) (p : G.Walk b c) :
    duration w (.cons h p) = w s(a,b)+duration w p := by
  classical
  unfold duration
  simp only [Walk.edges_cons,List.count_cons, Nat.cast_add, add_mul, Finset.sum_add_distrib]
  simp [ite_mul, add_comm, G.mem_edgeFinset.mpr (show s(a,b) ∈ G.edgeSet from h)]

private theorem duration_nonneg {a b : V} (w : Sym2 V → ℝ) (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e)
    (p : G.Walk a b) : 0 ≤ duration w p := by
  classical
  exact Finset.sum_nonneg fun e he => mul_nonneg (Nat.cast_nonneg _) (hw _ (G.mem_edgeFinset.mp he))

open Classical in
private theorem walk_trace (hT : G.IsTree) (root : V) (w : Sym2 V → ℝ)
    (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) {a b : V} (p : G.Walk a b) :
    let v := vertex (weightedSegments hT root w hw)
    ∃ f : Trace (v a) (v b), f.length = duration w p ∧
      ∀ x (hx : x ∈ p.support), f.run (duration w (p.takeUntil x hx)) = v x := by
  classical
  let v := vertex (weightedSegments hT root w hw)
  induction p with
  | nil =>
    refine ⟨constant _,by simp [constant,duration],?_⟩
    intro x hx
    obtain rfl := Walk.mem_support_nil_iff.mp hx
    rfl
  | @cons a b c uv p ih =>
    obtain ⟨tail,len,hits⟩ := ih
    let head := arc (v a) (v b)
    have hlen : head.length = w s(a,b) := by
      change dist (v a) (v b) = w s(a,b)
      rw [weighted_vertex_dist, weightedPathDist_eq_sum hT w uv.toWalk (Walk.IsPath.of_adj uv)]
      simp
    refine ⟨join head tail, ?_, ?_⟩
    · change head.length + tail.length = _
      rw [hlen,len,duration_cons]
    · intro x hx
      by_cases eq : a = x
      · subst x
        rw [Walk.takeUntil_first,show duration w (.nil : G.Walk a a) = 0 by simp [duration]]
        exact (join head tail).start _ le_rfl
      · have hxp : x ∈ p.support := (List.mem_cons.mp hx).resolve_left (Ne.symm eq)
        rw [Walk.takeUntil_cons hxp eq uv, duration_cons, ← hlen, join_second _ _ _
          (duration_nonneg w hw (p.takeUntil x hxp))]
        exact hits x hxp

open Classical in
/-- Isometrically traversing the consecutive edges gives a 1-Lipschitz
real-time parametrization. It hits every vertex at the duration of the
prefix ending at the first visit to that vertex. -/
theorem continuous_terminal_tour (hT : G.IsTree) (tip root : V) (w : Sym2 V → ℝ)
    (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) :
    let T := weightedSegments hT root w hw
    let H := weightedPathDist G w tip root
    let E := (∑ e ∈ G.edgeFinset, w e)-H
    ∃ f : ℝ → Space T, LipschitzWith 1 f ∧ (∀ t ≤ 0, f t = vertex T tip) ∧
      (∀ t ≥ H+2*E, f t = vertex T root) ∧
      ∃ τ : V → ℝ, ∀ x, 0 ≤ τ x ∧ f (τ x) = vertex T x ∧
        τ x ≤ H-weightedPathDist G w x root+2*E := by
  classical
  obtain ⟨q,full,len,bound⟩ := weighted_terminal_contour hT tip root w hw
  obtain ⟨f,flen,hits⟩ := walk_trace hT root w hw q
  refine ⟨f.run,f.lipschitz,f.start,?_,fun x => duration w (q.takeUntil x (full x)),fun x =>
    ⟨duration_nonneg w hw _,hits x _,bound x⟩⟩
  rw [← len,← flen]
  exact f.finish

#print axioms continuous_terminal_tour

/-- A continuous curve in a four-point tree that joins a and b hits every
point between them. Signed distance across the intermediate point is
1-Lipschitz, including across different branches. -/
theorem curve_hits_between {Y : Type*} [MetricSpace Y] (tree : GraphBurning.StarOverlap.TreeGeometry Y)
    {a b z : Y} (between : dist a b = dist a z+dist z b)
    (f : ℝ → Y) (cont : Continuous f) {s t : ℝ} (st : s ≤ t) (start : f s = a) (finish : f t = b) :
    ∃ u ∈ Set.Icc s t, f u = z := by
  classical
  let beyond (y : Y) := dist a y = dist a z+dist z y
  let signed (y : Y) := if beyond y then dist z y else -(dist z y)
  have split {x y : Y} (hx : beyond x) (hy : ¬beyond y) :
      dist z x+dist z y ≤ dist x y := by
    change dist a x = dist a z+dist z x at hx
    change ¬ dist a y = dist a z+dist z y at hy
    have strict := lt_of_le_of_ne (_root_.dist_triangle a z y) hy
    have h := tree.four_point a x z y
    rw [_root_.dist_comm x z] at h
    rcases le_max_iff.mp h with h|h <;> linarith
  have lip : LipschitzWith 1 signed := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq]
    simp only [NNReal.coe_one,one_mul,signed]
    by_cases hx : beyond x <;> by_cases hy : beyond y <;> simp only [hx,hy,ite_true,ite_false]
    · exact abs_le.mpr ⟨by linarith [_root_.dist_triangle z x y],
        by linarith [_root_.dist_triangle z y x,_root_.dist_comm x y]⟩
    · rw [sub_neg_eq_add, abs_of_nonneg (add_nonneg dist_nonneg dist_nonneg)]
      exact split hx hy
    · rw [show -(dist z x)-dist z y = -(dist z y+dist z x) by ring,abs_neg,
        abs_of_nonneg (add_nonneg dist_nonneg dist_nonneg),_root_.dist_comm x y]
      exact split hy hx
    · rw [neg_sub_neg]
      exact abs_le.mpr ⟨by linarith [_root_.dist_triangle z y x,_root_.dist_comm x y],
        by linarith [_root_.dist_triangle z x y]⟩
  have left : signed a ≤ 0 := by
    dsimp only [signed]
    split
    · rename_i h
      change dist a a = dist a z+dist z a at h
      rw [_root_.dist_self] at h
      linarith [_root_.dist_nonneg (x := a) (y := z)]
    · exact neg_nonpos.mpr dist_nonneg
  have right : 0 ≤ signed b := by simp [signed,beyond,between]
  have iv := intermediate_value_Icc st (lip.continuous.comp cont).continuousOn
  obtain ⟨u,hu,hit⟩ := iv (show (0:ℝ) ∈ Set.Icc ((signed ∘ f) s) ((signed ∘ f) t) by
    simpa [Function.comp_def,start,finish] using And.intro left right)
  refine ⟨u,hu,?_⟩
  change (if beyond (f u) then dist z (f u) else -dist z (f u)) = 0 at hit
  split at hit <;> exact (_root_.dist_eq_zero.mp (by linarith : dist z (f u)=0)).symm

private theorem point_on_vertex_segment (hT : G.IsTree) (root : V) (w : Sym2 V → ℝ)
    (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) (z : Space (weightedSegments hT root w hw)) :
    let T := weightedSegments hT root w hw
    ∃ x : V, dist (vertex T x) (vertex T root) = dist (vertex T x) z + dist z (vertex T root) := by
  let T := weightedSegments hT root w hw
  have zero : T.height root = 0 := by
    change weightedPathDist G w root root = 0
    classical
    simpa using weightedPathDist_eq_sum hT w (Walk.nil : G.Walk root root) Walk.IsPath.nil
  obtain ⟨z,rfl⟩ := SeparationQuotient.surjective_mk z
  refine ⟨z.tip,?_⟩
  have heightRoot : T.overlap z.tip root = 0 := by
    linarith [T.symm z.tip root,T.le_height root z.tip,T.nonneg z.tip root]
  change dist (vertex T z.tip) (vertex T root) =
    (T.height z.tip+z.level-2*min (T.height z.tip) (min z.level (T.overlap z.tip z.tip)))+
      (z.level+T.height root-2*min z.level (min (T.height root) (T.overlap z.tip root)))
  rw [vertex_dist,T.self,zero,heightRoot,min_eq_left z.le_height,min_eq_right z.le_height,
    min_self,min_eq_right z.nonneg]
  ring

open Classical in
/-- The continuous tour covers the entire metric realization. The least
nonnegative visit time of each point satisfies the terminal bound. -/
theorem metric_terminal_first_visits (hT : G.IsTree) (tip root : V) (w : Sym2 V → ℝ)
    (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) :
    let T := weightedSegments hT root w hw
    let H := weightedPathDist G w tip root
    let E := (∑ e ∈ G.edgeFinset, w e)-H
    ∃ f : ℝ → Space T, LipschitzWith 1 f ∧ (∀ t ≤ 0, f t = vertex T tip) ∧
      (∀ t ≥ H+2*E, f t = vertex T root) ∧
      ∀ z : Space T, ∃ τ : ℝ, IsLeast {t : ℝ | 0 ≤ t ∧ f t = z} τ ∧
        τ ≤ H - dist z (vertex T root) + 2*E := by
  classical
  let T := weightedSegments hT root w hw
  let H := weightedPathDist G w tip root
  let E := (∑ e ∈ G.edgeFinset, w e)-H
  let L := H+2*E
  obtain ⟨f,lip,first,last,τ,hit⟩ := continuous_terminal_tour hT tip root w hw
  refine ⟨f,lip,first,last,fun z => ?_⟩
  obtain ⟨x,hz⟩ := point_on_vertex_segment hT root w hw z
  have vx := hit x
  have dx : 0 ≤ weightedPathDist G w x root :=
    (weighted_vertex_dist hT root w hw x root) ▸ dist_nonneg
  have order : τ x ≤ L := by
    have hb : τ x ≤ H - weightedPathDist G w x root + 2*E := vx.2.2
    dsimp only [L]; linarith
  have endp : f L = vertex T root := last L le_rfl
  obtain ⟨t,ht,htz⟩ := curve_hits_between (space_geometry T) hz f lip.continuous order vx.2.1 endp
  let times := Set.Icc 0 L ∩ f ⁻¹' ({z} : Set (Space T))
  have compact : IsCompact times := isCompact_Icc.inter_right (isClosed_singleton.preimage lip.continuous)
  obtain ⟨u,inTimes,least⟩ := compact.exists_isLeast
    (show times.Nonempty from ⟨t,⟨⟨vx.1.trans ht.1,ht.2⟩,htz⟩⟩)
  have uz : f u = z := inTimes.2
  refine ⟨u,⟨⟨inTimes.1.1,uz⟩,?_⟩,?_⟩
  · intro t ht'
    rcases le_total t L with h|h
    · exact least ⟨⟨ht'.1,h⟩,ht'.2⟩
    · exact inTimes.1.2.trans h
  · have h := lip.dist_le_mul u L
    rw [uz,endp] at h
    simp only [NNReal.coe_one,one_mul,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr inTimes.1.2)] at h
    change u ≤ H-dist z (vertex T root)+2*E
    dsimp only [L] at h
    linarith

#print axioms curve_hits_between
#print axioms metric_terminal_first_visits

end GraphBurning.TerminalTour
