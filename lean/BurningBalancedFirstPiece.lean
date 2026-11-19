import BurningHomogeneousPieces
import Mathlib.Data.Fin.Tuple.Sort

namespace GraphBurning.IntegerStar

open SimpleGraph Finset GraphBurningProbe
variable {V : Type*} {G : SimpleGraph V}

/-- Ordering the vertices of a finite tree by nondecreasing distance
from the root places the vertex of rank j at distance at most j. -/
theorem order_core_by_distance {W : Type*} [Fintype W] {C : SimpleGraph W}
    (tree : C.IsTree) (root : W) {w : ℕ} (order : Fintype.card W=w+1) :
    ∃ e : Fin (w+1) ≃ W, e 0=root ∧ ∀ j, C.dist root (e j) ≤ j.val := by
  classical
  let f := (Fintype.equivFinOfCardEq order).symm
  let depth (j : Fin (w+1)) := C.dist root (f j)
  let e : Fin (w+1) ≃ W := (Tuple.sort depth).trans f
  have increasing : Monotone (fun j => C.dist root (e j)) := Tuple.monotone_sort depth
  have close (j : Fin (w+1)) : C.dist root (e j) ≤ j.val := by
    by_contra! far
    obtain ⟨p,hp,length⟩ := tree.connected.exists_path_of_dist root (e j)
    have earlier (k : Fin (j.val+1)) : e.symm (p.getVert k) < j := by
      have eq : C.dist root (p.getVert k) = k.val := by
        simpa using GraphBurning.distance_getVert_of_le tree hp (Nat.zero_le k.val)
          (show k.val ≤ p.length by omega)
      by_contra! late
      have left := increasing late
      change C.dist root (e j) ≤ C.dist root (e (e.symm (p.getVert k))) at left
      rw [e.apply_symm_apply,eq] at left
      omega
    let g (k : Fin (j.val+1)) : Fin j.val := ⟨(e.symm (p.getVert k)).val,earlier k⟩
    have inj : Function.Injective g := by
      intro k l eq
      have same : e.symm (p.getVert k) = e.symm (p.getVert l) := Fin.ext (congrArg (fun z : Fin j.val => z.val) eq)
      have h := e.symm.injective same
      exact Fin.ext (hp.getVert_injOn (by change k.val ≤ p.length; omega)
        (by change l.val ≤ p.length; omega) h)
    have impossible := Fintype.card_le_of_injective g inj
    simp at impossible
  refine ⟨e,?_,close⟩
  have zero := close 0
  exact (tree.connected.dist_eq_zero_iff.mp (Nat.eq_zero_of_le_zero zero)).symm

/-- The special first piece in the balanced schedule. A path of length
at most R is attached at each vertex of a central tree with w+1
vertices. A radius-R main ball and labels 0 through w−1 cover it. -/
theorem core_with_pendant_paths_row {W : Type*} [Fintype W] {C : SimpleGraph W}
    (tree : C.IsTree) (conn : G.Connected) (root : W) (embed : C →g G)
    {w R : ℕ} (order : Fintype.card W=w+1) (tip : W → V)
    (arm : ∀ j, G.Walk (embed j) (tip j)) (size : ∀ j, (arm j).length ≤ R)
    (S : Set V) (covered : ∀ x ∈ S, ∃ j, x ∈ (arm j).support) :
    RowCover G S R 0 w := by
  obtain ⟨e,first,ranks⟩ := order_core_by_distance tree root order
  have mapped (j : Fin (w+1)) : G.dist (embed root) (embed (e j)) ≤ j.val := by
    obtain ⟨p,_,len⟩ := tree.connected.exists_path_of_dist root (e j)
    exact (SimpleGraph.dist_le (p.map embed)).trans ((p.length_map embed ▸ len).le.trans (ranks j))
  refine ⟨embed root,fun k => tip (e k.succ),?_⟩
  intro x hx
  obtain ⟨v,hv⟩ := covered x hx
  let j := e.symm v
  have eq : e j=v := e.apply_symm_apply v
  rw [← eq] at hv
  obtain ⟨n,hn,bound⟩ := Walk.mem_support_iff_exists_getVert.mp hv
  let p := arm (e j)
  have near : G.dist (embed (e j)) x ≤ n := by
    rw [← hn]
    exact (SimpleGraph.dist_le (p.take n)).trans (by simp [Walk.take_length])
  have fromHub : G.dist (embed root) x ≤ j.val+n :=
    (conn.dist_triangle (u := embed root) (v := embed (e j)) (w := x)).trans (Nat.add_le_add (mapped j) near)
  by_cases main : G.dist (embed root) x ≤ R
  · exact Or.inl main
  · have pos : 0 < j.val := by have h := size (e j); omega
    let k : Fin w := ⟨j.val-1,by omega⟩
    have hsucc : k.succ=j := Fin.ext (by dsimp [k]; omega)
    refine Or.inr ⟨k,?_⟩
    change G.dist (tip (e k.succ)) x ≤ 0+k.val
    rw [hsucc,Nat.zero_add,← hn,G.dist_comm]
    have boundTail := SimpleGraph.dist_le (p.drop n)
    rw [Walk.drop_length] at boundTail
    have h := size (e j)
    change G.dist (p.getVert n) (tip (e j)) ≤ j.val-1
    apply boundTail.trans
    change (arm (e j)).length-n ≤ j.val-1
    omega

end GraphBurning.IntegerStar
