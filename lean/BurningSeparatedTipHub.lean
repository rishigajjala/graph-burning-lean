import BurningGraphStarStability
import Mathlib.Data.Fin.Tuple.Sort

open SimpleGraph GraphBurning.MetricRealization GraphBurning.TreeFourPoint GraphBurning.TerminalTour
open GraphBurning.TerminalSubgraphs GraphBurning.StarOverlap GraphBurningProbe

namespace GraphBurning.SeparatedTipHub

theorem times_pack {I : Type*} [Fintype I] [Nonempty I] (u : I → ℝ) {L d : ℝ}
    (range : ∀ i, u i ∈ Set.Icc 0 L) (apart : ∀ i j, i ≠ j → d ≤ |u i-u j|) :
    ((Fintype.card I : ℝ)-1)*d ≤ L := by
  classical
  obtain ⟨n,card⟩ := Nat.exists_eq_succ_of_ne_zero (show Fintype.card I ≠ 0 from Fintype.card_ne_zero)
  let e := (Fintype.equivFinOfCardEq card).symm
  let perm := (Tuple.sort (u ∘ e)).trans e
  let f := u ∘ perm
  have mono : Monotone f := Tuple.monotone_sort (u ∘ e)
  have step (k : Fin n) : d ≤ f k.succ-f k.castSucc := by
    have dif : perm k.succ ≠ perm k.castSucc := fun h => by
      have z := congrArg Fin.val (perm.injective h)
      simp at z
    have h := apart _ _ dif
    change d ≤ |f k.succ-f k.castSucc| at h
    rwa [abs_of_nonneg (sub_nonneg.mpr (mono (Fin.castSucc_le_succ k)))] at h
  have all (k : Fin (n+1)) : (k.val : ℝ)*d ≤ f k-f 0 := by
    induction k using Fin.induction with
    | zero => simp
    | succ k ih =>
      simp only [Fin.val_succ,Fin.val_castSucc,Nat.cast_add,Nat.cast_one] at *
      linarith [step k]
  have result := all (Fin.last n)
  simp only [Fin.val_last] at result
  rw [card,Nat.cast_succ]
  change _ ≤ L
  have a : 0 ≤ f 0 := (range _).1
  have b : f (Fin.last n) ≤ L := (range _).2
  linarith

variable {V : Type*} {G : SimpleGraph V} [Fintype G.edgeSet] 

/-- Every open contour contains p separated visits and has length exactly
twice the edge budget minus its endpoint distance. This bounds the full
diameter using only the packing and the total length. -/
theorem diameter_of_packing {I : Type*} [Fintype I] [Nonempty I] (tree : G.IsTree)
    (w : Sym2 V → ℝ) (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) (mark : I → V) {R : ℝ}
    (sep : ∀ i j, i ≠ j → 2*R ≤ weightedPathDist G w (mark i) (mark j)) (a b : V) :
    weightedPathDist G w a b ≤ 2*(∑ e ∈ G.edgeFinset,w e)-((Fintype.card I : ℝ)-1)*(2*R) := by
  let T := weightedSegments tree b w hw
  let S := ∑ e ∈ G.edgeFinset,w e
  let D := weightedPathDist G w a b
  obtain ⟨f,lip,_,_,hit⟩ := metric_terminal_first_visits tree a b w hw
  choose τ least bound using fun i => hit (vertex T (mark i))
  have times : ∀ i, τ i ∈ Set.Icc 0 (2*S-D) := fun i =>
    ⟨(least i).1.1,by dsimp only [S,D]; linarith [bound i,dist_nonneg (x := vertex T (mark i)) (y := vertex T b)]⟩
  have separated (i j : I) (ne : i ≠ j) : 2*R ≤ |τ i-τ j| := by
    have h := lip.dist_le_mul (τ i) (τ j)
    simp only [(least i).1.2,(least j).1.2,NNReal.coe_one,one_mul,Real.dist_eq] at h
    exact (sep i j ne).trans (by simpa only [T,weighted_vertex_dist] using h)
  have packed := times_pack τ times separated
  dsimp only [S,D] at packed
  linarith

variable (tree : G.IsTree) (w : Sym2 V → ℝ) (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e)

include tree hw in
theorem symm_dist (x y : V) : weightedPathDist G w x y = weightedPathDist G w y x := by
  rw [← weighted_vertex_dist tree x w hw x y,← weighted_vertex_dist tree x w hw y x,_root_.dist_comm]
include tree hw in
theorem dist_pos (x y : V) : 0 ≤ weightedPathDist G w x y := by
  rw [← weighted_vertex_dist tree x w hw x y]; exact dist_nonneg
include tree hw in
theorem triangle_dist (x y z : V) :
    weightedPathDist G w x z ≤ weightedPathDist G w x y+weightedPathDist G w y z := by
  simpa only [weighted_vertex_dist] using _root_.dist_triangle (vertex (weightedSegments tree x w hw) x)
    (vertex (weightedSegments tree x w hw) y) (vertex (weightedSegments tree x w hw) z)

omit [Fintype G.edgeSet] in
private theorem first_cross {u v : V} (p : G.Walk u v) (f : V → ℝ) (s : ℝ) (a : f u ≤ s) (b : s < f v) :
    ∃ x y, ∃ l : G.Walk u x, ∃ e : G.Adj x y, ∃ r : G.Walk y v,
       p = l.append (.cons e r) ∧ f x ≤ s ∧ s < f y := by
  induction p with
  | nil => exact (not_lt_of_ge a b).elim
  | @cons u z v uz q ih =>
    by_cases atZ : f z ≤ s
    · obtain ⟨x,y,l,e,r,eq,h,h'⟩ := ih atZ b
      exact ⟨x,y,.cons uz l,e,r,by rw [eq]; rfl,h,h'⟩
    · exact ⟨u,z,.nil,uz,q,rfl,a,lt_of_not_ge atZ⟩

include tree hw

/-- Select the crossing edge after level s on the unique root-to-mark path.
Its far component has a root-only boundary. -/
theorem level_cut (a b : V) {s μ : ℝ} (s0 : 0 ≤ s)
    (mesh : ∀ e ∈ G.edgeSet,w e ≤ μ) (long : s < weightedPathDist G w a b) :
    ∃ K : G.Subgraph, ∃ u ∈ K.verts, K.Connected ∧ a ∉ K.verts ∧ b ∈ K.verts ∧
      s < weightedPathDist G w a u ∧ weightedPathDist G w a u ≤ s+μ ∧
      (∀ x ∈ K.verts,∀ y ∉ K.verts,G.Adj x y → x=u) ∧
      ∀ x ∈ K.verts, weightedPathDist G w a x = weightedPathDist G w a u+weightedPathDist G w u x := by
  classical
  let D := weightedPathDist G w
  obtain ⟨p,hp⟩ := tree.connected.exists_isPath a b
  have zero : D a a = 0 := by rw [show D a a = _ from (weighted_vertex_dist tree a w hw a a).symm,_root_.dist_self]
  obtain ⟨x,u,l,e,r,hdec,xlo,uhi⟩ := first_cross p (D a) s (by rwa [zero]) long
  have step : D x u = w s(x,u) := by simpa [D] using weightedPathDist_eq_sum tree w e.toWalk (Walk.IsPath.of_adj e)
  have ulo : D a u ≤ s+μ := by
    have h := triangle_dist tree w hw a x u
    change D a u ≤ D a x + D x u at h
    rw [step] at h
    linarith [mesh s(x,u) e]
  have nd := hp.isTrail.edges_nodup
  rw [hdec,Walk.edges_append,Walk.edges_cons,List.nodup_append,List.nodup_cons] at nd
  have left : s(x,u) ∉ l.edges := fun h => nd.2.2 _ h _ (List.mem_cons_self ..) rfl
  have right : s(x,u) ∉ r.edges := nd.2.1.1
  let F := cutForest G u x
  have outside : F.Reachable x a := by
    rw [show F = cutForest G x u by simp [F,cutForest,Sym2.eq_swap]]
    exact ⟨(l.toDeleteEdges {s(x,u)} (by grind)).reverse⟩
  have inside : F.Reachable u b := by
    rw [show F = cutForest G x u by simp [F,cutForest,Sym2.eq_swap]]
    exact ⟨r.toDeleteEdges {s(x,u)} (by grind)⟩
  let C := F.connectedComponentMk u
  let K := (⊤ : G.Subgraph).induce C.supp
  have mem (v : V) : v ∈ K.verts ↔ F.Reachable u v := by
    change v ∈ C.supp ↔ _
    rw [ConnectedComponent.mem_supp_iff,ConnectedComponent.eq]
    exact reachable_comm
  have conn : K.Connected := connected_induce_iff.mp (C.connected_toSimpleGraph.mono (by
    intro i j h; exact (G.deleteEdges_le _) h))
  have aout : a ∉ K.verts := fun ha => cut_endpoints_disconnected tree e.symm (((mem a).mp ha).trans outside.symm)
  have edge : ∀ z ∈ K.verts,∀ v ∉ K.verts,G.Adj z v → z=u :=
    fun z hz v hv h => (cut_crossing_adj tree e.symm h ((mem z).mp hz) (fun f => hv ((mem v).mpr f))).1
  refine ⟨K,u,(mem u).mpr Reachable.rfl,conn,aout,(mem b).mpr inside,uhi,ulo,edge,?_⟩
  intro v hv
  obtain ⟨q,hq⟩ := tree.connected.exists_isPath a v
  have hit := attachment_mem edge q.reverse hv aout
  simp only [Walk.support_reverse,List.mem_reverse] at hit
  exact weighted_split tree w q hq hit

/-- A graph vertex within one mesh of level R on a marked pair is a hub:
all vertices have depth at most R+2E+μ. -/
theorem exists_hub {I : Type*} [Fintype I] [Nonempty I] [Nontrivial I]
    (mark : I → V) {R μ : ℝ} (R0 : 0 < R) (mesh : ∀ e ∈ G.edgeSet,w e ≤ μ)
    (sep : ∀ i j, i ≠ j → 2*R ≤ weightedPathDist G w (mark i) (mark j)) :
    let E := (∑ e ∈ G.edgeFinset,w e)-(Fintype.card I : ℝ)*R
    0 ≤ E ∧ ∃ h : V, (∀ v, weightedPathDist G w h v ≤ R+2*E+μ) ∧
      ∀ i, R-(2*E+μ) ≤ weightedPathDist G w h (mark i) := by
  let D := weightedPathDist G w
  let E := (∑ e ∈ G.edgeFinset,w e)-(Fintype.card I : ℝ)*R
  have diam (x y : V) : D x y ≤ 2*R+2*E := by
    dsimp [D,E]; linarith [diameter_of_packing tree w hw mark sep x y]
  obtain ⟨i,j,ij⟩ := exists_pair_ne I
  have far := sep i j ij
  have e0 : 0 ≤ E := by linarith [diam (mark i) (mark j),show 2*R ≤ D (mark i) (mark j) from far]
  let a := mark i
  let b := mark j
  obtain ⟨K,h,_,_,_,hb,lo,hi,_,split⟩ := level_cut tree w hw a b R0.le mesh (lt_of_lt_of_le (by linarith : R < 2*R) far)
  have split' := split b hb
  change D a b = D a h+D h b at split'
  change R < D a h at lo
  change D a h ≤ R+μ at hi
  change 2*R ≤ D a b at far
  have upper (x : V) : D h x ≤ R+2*E+μ := by
    have four := weighted_path_four_point tree w hw h x a b
    rw [symm_dist tree w hw h a] at four
    change D h x+D a b ≤ max (D a h+D x b) (D h b+D x a) at four
    have m0 : 0 ≤ μ := by linarith
    rcases max_cases (D a h+D x b) (D h b+D x a) with h|h <;> rw [h.1] at four <;>
      linarith [diam x a,diam x b]
  refine ⟨e0,h,upper,?_⟩
  intro k
  obtain ⟨l,ne⟩ := exists_ne k
  have tri := triangle_dist tree w hw (mark l) h (mark k)
  rw [symm_dist tree w hw (mark l) h] at tri
  change D (mark l) (mark k) ≤ D h (mark l)+D h (mark k) at tri
  linarith [show 2*R ≤ D (mark l) (mark k) from sep l k ne,upper (mark l)]

#print axioms diameter_of_packing
#print axioms level_cut
#print axioms exists_hub
end GraphBurning.SeparatedTipHub
