import BurningRootedLimbBalls
import Mathlib.Tactic

namespace GraphBurning.StarExtraction

open SimpleGraph Finset GraphBurningProbe GraphBurning.RootedLimb

/-- When every pair of modeled tip distances equals 2K, the roots
lie at distances K−Lᵢ from a common hub in the central tree. If the
central edges plus the limb lengths account for at most pK edges,
the paths from that hub to the attachment roots cover the central tree. -/
theorem central_stems_of_equal_pairs {I A : Type*} [Fintype I] [Fintype A]
    {G : SimpleGraph A} (tree : G.IsTree) (root : I → A) (L : I → ℕ) (K : ℕ)
    (several : 3 ≤ Fintype.card I)
    (pair : ∀ i j, i≠j → L i+G.dist (root i) (root j)+L j = 2*K)
    (size : G.edgeSet.ncard+(∑ i, L i) ≤ Fintype.card I*K) :
    ∃ h : A, ∃ q : ∀ i, G.Walk h (root i), (∀ i, (q i).length+L i=K) ∧
      ∀ x, ∃ i, x∈(q i).support := by
  classical
  letI : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have other (i : I) : ∃ j k, j≠i ∧ k≠i ∧ j≠k := by
    have c : 1<(univ.erase i).card := by simp; omega
    obtain ⟨j,hj,k,hk,diff⟩ := one_lt_card.mp c
    exact ⟨j,k,(mem_erase.mp hj).1,(mem_erase.mp hk).1,diff⟩
  have short (i : I) : L i≤K := by
    obtain ⟨j,k,ji,ki,jk⟩ := other i
    have d₁ := pair j i ji
    have d₂ := pair i k ki.symm
    have d₃ := pair j k jk
    have d : G.dist (root j) (root k) ≤ G.dist (root j) (root i)+G.dist (root i) (root k) :=
      tree.connected.dist_triangle
    omega
  let s := fun i => K-L i
  have distances (i j : I) (ne : i≠j) : G.dist (root i) (root j)=s i+s j := by
    have h := pair i j ne
    have h₁ := short i
    have h₂ := short j
    dsimp [s]
    omega
  have upper (i j : I) : G.dist (root i) (root j)≤s i+s j := by
    rcases eq_or_ne i j with rfl|ne
    · simp
    · exact (distances i j ne).le
  let a := Classical.choice (inferInstance : Nonempty I)
  obtain ⟨b,_,ba,_,_⟩ := other a
  obtain ⟨p,hp,len⟩ := tree.connected.exists_path_of_dist (root a) (root b)
  have route : p.length=s a+s b := len.trans (distances a b ba.symm)
  let h := p.getVert (s a)
  have reaches (i : I) : G.dist h (root i) ≤ s i :=
    ball_on_path tree hp (by omega) (upper a i) (by have t := upper i b; omega)
  have exactDist (i : I) : G.dist h (root i)=s i := by
    obtain ⟨j,_,ne,_,_⟩ := other i
    have d := distances i j ne.symm
    have tri : G.dist (root i) (root j) ≤ G.dist (root i) h+G.dist h (root j) :=
      tree.connected.dist_triangle
    rw [G.dist_comm (u := root i) (v := h)] at tri
    have left := reaches i
    have right := reaches j
    omega
  choose path isPath lenPath using fun i => tree.connected.exists_path_of_dist (root i) h
  have length (i : I) : (path i).length=s i := by
    rw [lenPath,G.dist_comm,exactDist]
  let g (z : (i : I) × Fin (s i)) := (path z.1).getVert z.2
  have depth (i : I) (k : Fin (s i)) : G.dist (root i) (g ⟨i,k⟩)=k.val := by
    simpa [g] using GraphBurning.distance_getVert_of_le tree (isPath i) (Nat.zero_le k.val)
      (show k.val≤(path i).length by rw [length]; omega)
  have inj : Function.Injective g := by
    rintro ⟨i,k⟩ ⟨j,l⟩ eq
    have same : i=j := by
      by_contra ne
      have e := distances i j ne
      have tri : G.dist (root i) (root j) ≤ G.dist (root i) (g ⟨i,k⟩)+G.dist (g ⟨i,k⟩) (root j) :=
        tree.connected.dist_triangle
      rw [depth,eq,G.dist_comm (u := g ⟨j,l⟩) (v := root j),depth] at tri
      omega
    subst j
    have e := (depth i k).symm.trans ((congrArg (G.dist (root i)) eq).trans (depth i l))
    rw [show k=l from Fin.ext e]
  have notHub (z : (i : I) × Fin (s i)) : g z≠h := by
    intro eq
    rcases z with ⟨i,k⟩
    have d := depth i k
    rw [eq,G.dist_comm,exactDist] at d
    omega
  let all := Sum.elim g (fun _ : Unit => h)
  have injAll : Function.Injective all := by
    intro z y eq
    rcases z with x|⟨⟩ <;> rcases y with y|⟨⟩
    · exact congrArg Sum.inl (inj eq)
    · exact (notHub _ eq).elim
    · exact (notHub _ eq.symm).elim
    · rfl
  have split : (∑ i, s i)+(∑ i, L i)=Fintype.card I*K := by
    rw [← sum_add_distrib]
    simp [s,Nat.sub_add_cancel (short _)]
  have ncard : G.edgeSet.ncard+1=Fintype.card A := by
    letI := Fintype.ofFinite G.edgeSet
    rw [←G.coe_edgeFinset,Set.ncard_coe_finset]
    exact tree.card_edgeFinset
  have surj := (injAll.bijective_of_nat_card_le (by
    simp only [Nat.card_eq_fintype_card,Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin,Fintype.card_unit]
    omega)).2
  refine ⟨h,fun i => (path i).reverse,fun i => ?_,fun x => ?_⟩
  · rw [Walk.length_reverse,length]
    exact Nat.sub_add_cancel (short i)
  · obtain ⟨⟨i,k⟩|⟨⟩,eq⟩ := surj x
    · change (path i).getVert k=x at eq
      exact ⟨i,eq ▸ (by simp)⟩
    · exact ⟨a,eq ▸ (path a).reverse.start_mem_support⟩

end GraphBurning.StarExtraction
