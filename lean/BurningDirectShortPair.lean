import BurningShortPairSchedule

namespace GraphBurning.IntegerStar

open SimpleGraph Finset GraphBurningProbe RootedLimb
variable {V : Type*} {G : SimpleGraph V}

private theorem hom_le {A : Type*} {T : SimpleGraph A} (tree : T.IsTree) (f : T →g G) (x y : A) :
    G.dist (f x) (f y) ≤ T.dist x y := by
  obtain ⟨p,_,len⟩ := tree.connected.exists_path_of_dist x y
  simpa only [Walk.length_map,len] using SimpleGraph.dist_le (p.map f)

/-- Place a radius-R ball R steps from a deepest tip of the first
limb, extending the route across the roots and into a deepest path of
the second limb if necessary. -/
theorem main_reaches_second {A B : Type*} [Fintype A] [Fintype B]
    {T : SimpleGraph A} {U : SimpleGraph B} (left : T.IsTree) (right : U.IsTree)
    (conn : G.Connected) (f : T →g G) (g : U →g G) (a : A) (b : B) (R : ℕ)
    (size : T.edgeSet.ncard ≤ 2*R)
    (near : branchHeight T a+G.dist (f a) (g b) ≤ 2*R)
    (span : R ≤ branchHeight T a+G.dist (f a) (g b)+branchHeight U b)
    (offset : U.edgeSet.ncard ≤ branchHeight U b+branchHeight T a+G.dist (f a) (g b)) :
    ∃ c : V, G.dist c (f a) ≤ max (branchHeight T a-R) (R-branchHeight T a) ∧
      (∀ x, G.dist c (f x) ≤ R) ∧ ∀ y, U.dist b y ≤ 2*R-branchHeight T a-G.dist (f a) (g b) →
        G.dist c (g y) ≤ R := by
  let H := branchHeight T a
  let K := branchHeight U b
  let d := G.dist (f a) (g b)
  change H+d ≤ 2*R at near
  change R ≤ H+d+K at span
  change U.edgeSet.ncard ≤ K+H+d at offset
  change ∃ c : V, G.dist c (f a) ≤ max (H-R) (R-H) ∧
    (∀ x, G.dist c (f x) ≤ R) ∧ ∀ y, U.dist b y ≤ 2*R-H-d → G.dist c (g y) ≤ R
  have tri (x y z : V) : G.dist x z ≤ G.dist x y+G.dist y z := conn.dist_triangle
  by_cases tall : R≤H
  · obtain ⟨z,h,hit⟩ := main_center left a R size
    have shift := hom_le left f z a
    rw [T.dist_comm (u := z) (v := a),h] at shift
    change G.dist (f z) (f a) ≤ H-R at shift
    refine ⟨f z,shift.trans (le_max_left _ _),fun x => (hom_le left f z x).trans (hit x),?_⟩
    intro y close
    have reach : G.dist (f z) (g b) ≤ G.dist (f z) (f a)+d := tri _ _ _
    exact (tri _ (g b) _).trans ((Nat.add_le_add reach ((hom_le right g b y).trans close)).trans (by omega))
  by_cases join : R≤H+d
  · obtain ⟨p,_,plen⟩ := conn.exists_path_of_dist (f a) (g b)
    let k := R-H
    have front : G.dist (p.getVert k) (f a) ≤ k := by
      rw [G.dist_comm]
      exact (SimpleGraph.dist_le (p.take k)).trans (by simp [Walk.take_length])
    have back : G.dist (p.getVert k) (g b) ≤ d-k :=
      (SimpleGraph.dist_le (p.drop k)).trans (by rw [Walk.drop_length,plen])
    refine ⟨p.getVert k,front.trans (le_max_right _ _),fun x => ?_,fun y close => ?_⟩
    · have h : G.dist (f a) (f x) ≤ H := (hom_le left f a x).trans (dist_le_branchHeight _ _ _)
      exact (tri _ (f a) _).trans ((Nat.add_le_add front h).trans (by dsimp [k]; omega))
    · exact (tri _ (g b) _).trans ((Nat.add_le_add back ((hom_le right g b y).trans close)).trans
        (by dsimp [k]; omega))
  obtain ⟨tip,height⟩ := exists_dist_eq_branchHeight U b
  obtain ⟨p,hp,len⟩ := right.connected.exists_path_of_dist b tip
  have full : p.length=K := len.trans height
  let k := R-H-d
  have within : k≤p.length := by dsimp [k]; omega
  have towardRoot : G.dist (g (p.getVert k)) (g b) ≤ k := by
    apply (hom_le right g _ _).trans
    rw [U.dist_comm]
    simpa using (GraphBurning.distance_getVert_of_le right hp (Nat.zero_le k) within).le
  have towardFirst := tri (g (p.getVert k)) (g b) (f a)
  rw [G.dist_comm (u := g b) (v := f a)] at towardFirst
  have first : G.dist (g (p.getVert k)) (f a) ≤ k+d := towardFirst.trans (Nat.add_le_add_right towardRoot d)
  refine ⟨g (p.getVert k),first.trans (by dsimp [k]; omega),fun x => ?_,fun y close => ?_⟩
  · have h : G.dist (f a) (f x) ≤ H := (hom_le left f a x).trans (dist_le_branchHeight _ _ _)
    exact (tri _ (f a) _).trans ((Nat.add_le_add first h).trans (by dsimp [k]; omega))
  · apply (hom_le right g _ _).trans
    apply ball_on_path right hp within
    · dsimp [k]
      omega
    · have distance := (dist_le_branchHeight U y tip).trans (branchHeight_le_edges right y)
      dsimp [k]
      omega

/-- Cover the two limbs by R and r, orienting the main ball into the
limb with more edges off its deepest path. The remaining limb then
fits the small ball by the total edge bound. -/
theorem two_limb_edge_budget {A B : Type*} [Fintype A] [Fintype B]
    {T : SimpleGraph A} {U : SimpleGraph B} (left : T.IsTree) (right : U.IsTree)
    (conn : G.Connected) (f : T →g G) (g : U →g G) (a : A) (b : B) {M i t r : ℕ}
    (rank : 2*i+3*t+1≤M) (near : G.dist (f a) (g b) ≤ t)
    (e₁ : T.edgeSet.ncard ≤ M+t) (e₂ : U.edgeSet.ncard ≤ M+t)
    (h₁ : M ≤ branchHeight T a+t) (h₂ : M ≤ branchHeight U b+t)
    (edges : T.edgeSet.ncard+G.dist (f a) (g b)+U.edgeSet.ncard ≤ 2*(M-i)+2*r+1) :
    ∃ c z : V, G.dist c (f a) ≤ i+2*t ∧
      (∀ x, G.dist c (f x) ≤ M-i ∨ G.dist z (f x) ≤ r) ∧
      ∀ y, G.dist c (g y) ≤ M-i ∨ G.dist z (g y) ≤ r := by
  let H := branchHeight T a
  let K := branchHeight U b
  let d := G.dist (f a) (g b)
  have tri (x y z : V) : G.dist x z ≤ G.dist x y+G.dist y z := conn.dist_triangle
  have Hbound : H ≤ T.edgeSet.ncard := branchHeight_le_edges left a
  have Kbound : K ≤ U.edgeSet.ncard := branchHeight_le_edges right b
  change M ≤ H+t at h₁
  change M ≤ K+t at h₂
  change d≤t at near
  change T.edgeSet.ncard+d+U.edgeSet.ncard ≤ 2*(M-i)+2*r+1 at edges
  by_cases orientation : U.edgeSet.ncard+H ≤ T.edgeSet.ncard+K
  · obtain ⟨c,shift,main,reaches⟩ := main_reaches_second left right conn f g a b (M-i)
      (by omega) (show H+d ≤ 2*(M-i) by omega) (show M-i ≤ H+d+K by omega)
      (show U.edgeSet.ncard ≤ K+H+d by omega)
    obtain ⟨z,outer⟩ := tail_center right b (2*(M-i)-H-d) r (by intro _; change _ ≤ K+_+1+_; omega)
    change G.dist c (f a) ≤ max (H-(M-i)) (M-i-H) at shift
    refine ⟨c,g z,shift.trans (by omega),fun x => Or.inl (main x),fun y => ?_⟩
    by_cases far : 2*(M-i)-H-d < U.dist b y
    · exact Or.inr ((hom_le right g z y).trans (outer y far))
    · exact Or.inl (reaches y (le_of_not_gt far))
  · have sym : G.dist (g b) (f a)=d := G.dist_comm
    obtain ⟨c,shift,main,reaches⟩ := main_reaches_second right left conn g f b a (M-i)
      (by omega) (by change K+G.dist (g b) (f a) ≤ _; omega)
      (by change M-i ≤ K+G.dist (g b) (f a)+H; omega)
      (by change T.edgeSet.ncard ≤ H+K+G.dist (g b) (f a); omega)
    obtain ⟨z,outer⟩ := tail_center left a (2*(M-i)-K-d) r (by intro _; change _ ≤ H+_+1+_; omega)
    change G.dist c (g b) ≤ max (K-(M-i)) (M-i-K) at shift
    have nearFirst := tri c (g b) (f a)
    rw [sym] at nearFirst
    refine ⟨c,f z,nearFirst.trans (by omega),fun x => ?_,fun y => Or.inl (main y)⟩
    by_cases far : 2*(M-i)-K-d < T.dist a x
    · exact Or.inr ((hom_le left f z x).trans (outer x far))
    · apply Or.inl <| reaches x ?_
      rw [sym]
      exact le_of_not_gt far

/-- A short pair is determined by two actual limb edge counts and the
distance of their roots. No separate tree on the pair is required. -/
def ShortPairAt (G : SimpleGraph V) (S : Set V) (w M K t : ℕ) : Prop :=
  ∃ P : NearPiece G, ∃ two : 0<P.extra,
    let j : Fin (P.extra+1) := ⟨1,by omega⟩
    P.extra=w ∧ S ⊆ P.support ∧ P.regular M t ∧
      (P.graph 0).edgeSet.ncard+G.dist (P.attach 0 (P.root 0)) (P.attach j (P.root j))+
        (P.graph j).edgeSet.ncard ≤ 2*K-1

theorem ShortPairAt.main {S : Set V} {w M K t i b : ℕ} (pair : ShortPairAt G S w M K t)
    (conn : G.Connected) (rank : 2*i+3*t ≤ M) (low : i+3*t ≤ b)
    (enough : 2*K-1 ≤ 2*(M-i)) : RowCover G S (M-i) b (w-1) := by
  obtain ⟨P,two,e,sub,reg,short⟩ := pair
  let j : Fin (P.extra+1) := ⟨1,by omega⟩
  have height₁ := branchHeight_le_edges (P.tree 0) (P.root 0)
  have height₂ := branchHeight_le_edges (P.tree j) (P.root j)
  have fits : branchHeight (P.graph 0) (P.root 0) +
      G.dist (P.attach 0 (P.root 0)) (P.attach j (P.root j)) + branchHeight (P.graph j) (P.root j) ≤
      2*(M-i) := (Nat.add_le_add (Nat.add_le_add_right height₁ _) height₂).trans (short.trans enough)
  obtain ⟨c,aux,h⟩ := P.two_limb_row conn two reg rank low fits
  rw [← e]
  exact ⟨c,aux,fun x hx => h x (sub hx)⟩

theorem ShortPairAt.main_and_small {S : Set V} {w M K t i r b : ℕ} (pair : ShortPairAt G S w M K t)
    (conn : G.Connected) (rank : 2*i+3*t+1 ≤ M) (low : i+3*t+1 ≤ b)
    (enough : 2*K-1 ≤ 2*(M-i)+2*r+1) : PairRow G S (M-i) r b (w-1) := by
  obtain ⟨P,two,e,sub,reg,short⟩ := pair
  let j : Fin (P.extra+1) := ⟨1,by omega⟩
  obtain ⟨c,z,near,first,second⟩ := two_limb_edge_budget (P.tree 0) (P.tree j) conn
    (P.attach 0) (P.attach j) (P.root 0) (P.root j) rank (reg.1 _ (P.rootCore j))
    (reg.2.1 0) (reg.2.1 j) (reg.2.2 0) (reg.2.2 j) (short.trans enough)
  have h := P.complete_pair_row conn two reg rank low c z (by omega) (fun k early y => by
    rcases Nat.eq_zero_or_pos k.val with zero | pos
    · have eq : k=0 := Fin.ext zero
      subst k
      exact first y
    · have eq : k=j := Fin.ext (show k.val=1 by omega)
      subst k
      exact second y)
  obtain ⟨c,z,aux,hit⟩ := h
  rw [←e]
  exact ⟨c,z,aux,fun x hx => hit x (sub hx)⟩

/-- The entire short-pair alternative with actual geometric input.
The first N pieces have designated pairs of combined edge length at
most 2K−1, including the distance between their roots. The e
exceptional balls occupy their prescribed high labels. -/
theorem burns_short_pair_family (conn : G.Connected) (S X : ℕ → Set V) (w : ℕ → ℕ)
    {q M A U N e : ℕ} (sign : A=0 ∨ U=0) (AN : A≤N) (Nq : N≤q)
    (many : ∀ i<q, 2≤w i) (arms : usedBefore (fun i => w i+1) q+e+U=M+A)
    (covers : ∀ x, (∃ i : Fin q, x∈S i) ∨ ∃ j : Fin e, x∈X j)
    (initial : ∀ i<N, ∃ t, ShortPairAt G (S i) (w i) M (M+U-A) t ∧
      2*(i+1)+3*t+1 ≤ M ∧ 2+3*t+A ≤ U+N)
    (exceptions : ∀ k<e, ∃ c : V, ∀ x∈X k, G.dist c x ≤ M-(N+k+1))
    (regular : ∀ (i : ℕ), i < q → N ≤ i → ∃ t,
      RegularAt G (S i) (w i) M (i+e+1) t ∧ 3*t+A+e+1 ≤ U+i) : BurnsWithin G M := by
  apply burns_short_pair_schedule conn S X w AN Nq many arms covers _ _ exceptions regular
  · intro i early
    obtain ⟨t,p,rank,margin⟩ := initial i (by omega)
    exact p.main conn (by omega) (by omega) (by rcases sign with h|h <;> omega)
  · intro l
    obtain ⟨t,p,rank,margin⟩ := initial (A+l.val) (by omega)
    exact p.main_and_small conn rank (by omega) (by omega)

end GraphBurning.IntegerStar
