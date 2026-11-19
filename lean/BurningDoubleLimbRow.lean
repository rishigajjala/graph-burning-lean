import BurningDeferredFirstPiece

namespace GraphBurning.IntegerStar

open SimpleGraph Finset GraphBurningProbe RootedLimb
variable {V : Type*} {G : SimpleGraph V}

private theorem shrink_dist {A : Type*} {U : SimpleGraph A} (tree : U.IsTree)
    (f : U →g G) (x y : A) : G.dist (f x) (f y) ≤ U.dist x y := by
  obtain ⟨p,_,len⟩ := tree.connected.exists_path_of_dist x y
  simpa only [Walk.length_map,len] using SimpleGraph.dist_le (p.map f)

/-- Two rooted limbs fit in a main ball if their heights plus the
distance between their roots are at most twice its radius. Its center
lies within the height excess plus the root distance of the first root. -/
theorem two_limb_center {A B : Type*} [Fintype A] [Fintype B]
    {U : SimpleGraph A} {D : SimpleGraph B} (leftT : U.IsTree) (rightT : D.IsTree)
    (conn : G.Connected) (f : U →g G) (g : D →g G) (a : A) (b : B) {R m : ℕ}
    (leftSize : U.edgeSet.ncard ≤ 2*R) (rightSize : D.edgeSet.ncard ≤ 2*R)
    (leftHigh : branchHeight U a ≤ R+m) (rightHigh : branchHeight D b ≤ R+m)
    (fits : branchHeight U a+G.dist (f a) (g b)+branchHeight D b ≤ 2*R) :
    ∃ c : V, G.dist c (f a) ≤ m+G.dist (f a) (g b) ∧
      (∀ x, G.dist c (f x) ≤ R) ∧ ∀ y, G.dist c (g y) ≤ R := by
  let H := branchHeight U a
  let K := branchHeight D b
  let d := G.dist (f a) (g b)
  have left (x : A) : G.dist (f a) (f x) ≤ H := (shrink_dist leftT f a x).trans (dist_le_branchHeight _ _ _)
  have right (y : B) : G.dist (g b) (g y) ≤ K := (shrink_dist rightT g b y).trans (dist_le_branchHeight _ _ _)
  change H+d+K ≤ 2*R at fits
  change H ≤ R+m at leftHigh
  change K ≤ R+m at rightHigh
  have tri (x y z : V) : G.dist x z ≤ G.dist x y+G.dist y z := conn.dist_triangle
  by_cases big : R<H
  · obtain ⟨c,shift,all⟩ := main_center leftT a R leftSize
    have offset := shrink_dist leftT f c a
    rw [U.dist_comm (u := c) (v := a),shift] at offset
    change G.dist (f c) (f a) ≤ H-R at offset
    refine ⟨f c,offset.trans (by omega),fun x => (shrink_dist leftT f c x).trans (all x),fun y => ?_⟩
    have step : G.dist (f c) (g b) ≤ G.dist (f c) (f a)+d := tri _ _ _
    exact (tri _ (g b) _).trans ((Nat.add_le_add step (right y)).trans (by omega))
  by_cases big' : R<K
  · obtain ⟨c,shift,all⟩ := main_center rightT b R rightSize
    have offset := shrink_dist rightT g c b
    rw [D.dist_comm (u := c) (v := b),shift] at offset
    change G.dist (g c) (g b) ≤ K-R at offset
    have step := tri (g c) (g b) (f a)
    rw [G.dist_comm (u := g b) (v := f a)] at step
    change G.dist (g c) (f a) ≤ G.dist (g c) (g b)+d at step
    refine ⟨g c,step.trans (by omega),fun x => ?_,fun y => (shrink_dist rightT g c y).trans (all y)⟩
    exact (tri _ (f a) _).trans ((Nat.add_le_add step (left x)).trans (by omega))
  obtain ⟨p,_,len⟩ := conn.exists_path_of_dist (f a) (g b)
  let k := min d (R-H)
  have toLeft : G.dist (p.getVert k) (f a) ≤ k := by
    rw [G.dist_comm]
    exact (SimpleGraph.dist_le (p.take k)).trans (by simp [Walk.take_length])
  have toRight : G.dist (p.getVert k) (g b) ≤ d-k :=
    (SimpleGraph.dist_le (p.drop k)).trans (by rw [Walk.drop_length,len])
  dsimp [k] at toLeft toRight
  refine ⟨p.getVert k,toLeft.trans (by omega),fun x => ?_,fun y => ?_⟩
  · exact (tri _ (f a) _).trans ((Nat.add_le_add toLeft (left x)).trans (by omega))
  · exact (tri _ (g b) _).trans ((Nat.add_le_add toRight (right y)).trans (by omega))

/-- A near-star with a short pair of rooted limbs saves one auxiliary
label. We designate these limbs as the first two in the model. -/
theorem NearPiece.two_limb_row (P : NearPiece G) (conn : G.Connected) (nonempty : 0<P.extra)
    {M i t b : ℕ} (regular : P.regular M t) (rank : 2*i+3*t ≤ M) (low : i+3*t ≤ b)
    (pair : let j : Fin (P.extra+1) := ⟨1,by omega⟩
      branchHeight (P.graph 0) (P.root 0)+G.dist (P.attach 0 (P.root 0)) (P.attach j (P.root j))+
        branchHeight (P.graph j) (P.root j) ≤ 2*(M-i)) :
    RowCover G P.support (M-i) b (P.extra-1) := by
  let j₁ : Fin (P.extra+1) := ⟨1,by omega⟩
  let a := P.attach 0 (P.root 0)
  let d := P.attach j₁ (P.root j₁)
  have rootDist : G.dist a d ≤ t := regular.1 _ (P.rootCore j₁)
  have large (j : Fin (P.extra+1)) := regular.2.1 j
  have high (j : Fin (P.extra+1)) := (branchHeight_le_edges (P.tree j) (P.root j)).trans (large j)
  obtain ⟨c,whereC,first,second⟩ := two_limb_center (P.tree 0) (P.tree j₁) conn
    (P.attach 0) (P.attach j₁) (P.root 0) (P.root j₁) (R := M-i) (m := i+t)
    (by have := large 0; omega) (by have := large j₁; omega)
    (by have := high 0; omega) (by have := high j₁; omega) pair
  change G.dist c a ≤ (i+t)+G.dist a d at whereC
  have central (x : V) (hx : x∈P.core) : G.dist c x ≤ i+3*t := by
    have h := regular.1 x hx
    change G.dist a x ≤ t at h
    have path : G.dist c x ≤ G.dist c a+G.dist a x := conn.dist_triangle
    omega
  let depth := M-(2*i+3*t)
  have outer (j : Fin (P.extra+1)) := tail_center (P.tree j) (P.root j) depth b (by
    intro _
    have tall := regular.2.2 j
    have size := large j
    dsimp [depth]
    omega)
  choose aux hit using outer
  let armIndex (k : Fin (P.extra-1)) : Fin (P.extra+1) := ⟨k.val+2,by omega⟩
  refine ⟨c,fun k => P.attach (armIndex k) (aux (armIndex k)),?_⟩
  intro x hx
  rcases hx with h | ⟨j,y,rfl⟩
  · exact Or.inl ((central x h).trans (by omega))
  · by_cases atZero : j=0
    · subst j
      exact Or.inl (first y)
    by_cases atOne : j=j₁
    · subst j
      exact Or.inl (second y)
    have later : 2 ≤ j.val := by
      by_contra! less
      rcases Nat.eq_zero_or_pos j.val with z | p
      · exact atZero (Fin.ext z)
      · exact atOne (Fin.ext (show j.val=1 by omega))
    by_cases far : depth < (P.graph j).dist (P.root j) y
    · let k : Fin (P.extra-1) := ⟨j.val-2,by omega⟩
      have same : armIndex k=j := Fin.ext (by dsimp [armIndex,k]; omega)
      refine Or.inr ⟨k,?_⟩
      change G.dist (P.attach (armIndex k) (aux (armIndex k))) (P.attach j y) ≤ b+k.val
      rw [same]
      exact ((shrink_dist (P.tree j) _ _ _).trans (hit j y far)).trans (by omega)
    · have hub := central _ (P.rootCore j)
      have bound := shrink_dist (P.tree j) (P.attach j) (P.root j) y
      have through : G.dist c (P.attach j y) ≤ G.dist c (P.attach j (P.root j))+
          G.dist (P.attach j (P.root j)) (P.attach j y) := conn.dist_triangle
      dsimp [depth] at far
      exact Or.inl (by omega)

/-- The alternative balanced case. The first piece's short tip pair
saves one auxiliary ball, which supplies the zero-radius repair in
the second piece. All remaining pieces use distinct labels. -/
theorem burns_balanced_of_two_limbs (conn : G.Connected) (P : NearPiece G)
    (S : ℕ → Set V) (w : ℕ → ℕ) {q M t : ℕ} (several : 2 ≤ q)
    (covers : ∀ x, ∃ i : Fin q, x ∈ S i)
    (many : ∀ i<q, 2 ≤ w i) (arms : usedBefore (fun i => w i+1) q=M)
    (first : S 0 ⊆ P.support) (width : P.extra=w 0) (regular : P.regular M t)
    (rank : 2+3*t ≤ M) (auxiliarySpace : 1+3*t ≤ 1+usedBefore w q-w 0)
    (pair : let j : Fin (P.extra+1) := ⟨1,by have h := many 0 (by omega); omega⟩
      branchHeight (P.graph 0) (P.root 0)+G.dist (P.attach 0 (P.root 0)) (P.attach j (P.root j))+
        branchHeight (P.graph j) (P.root j) ≤ 2*(M-1))
    (second : HomogeneousAt G (S 1) (w 1) M)
    (tail : ∀ (i : ℕ), i < q → 2 ≤ i → HomogeneousAt G (S i) (w i) M ∨
      ∃ t, RegularAt G (S i) (w i) M (i+1) t ∧ 3*t+2 ≤ i) : BurnsWithin G M := by
  apply burns_balanced_deferred conn S w several covers many arms _ second tail
  have has := many 0 (by omega)
  obtain ⟨c,aux,hit⟩ := P.two_limb_row conn (by omega) regular (i := 1) rank auxiliarySpace pair
  rw [← width]
  exact ⟨c,aux,fun x hx => by
    have bound := hit x (first hx)
    simpa [width] using bound⟩

end GraphBurning.IntegerStar
