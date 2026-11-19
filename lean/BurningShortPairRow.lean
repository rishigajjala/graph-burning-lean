import BurningDoubleLimbRow

namespace GraphBurning.IntegerStar

open SimpleGraph Finset GraphBurningProbe RootedLimb
variable {V : Type*} {T : SimpleGraph V}

/-- The main ball in the two-ball tree theorem can be chosen at one of
three specified coordinates on any diameter. -/
theorem two_balls_at_diameter_coordinate [Fintype V] (tree : T.IsTree)
    {u v : V} {p : T.Walk u v} (path : p.IsPath)
    (diam : ∀ x y, T.dist x y ≤ p.length) {R r : ℕ} (rSmall : r ≤ R)
    (edges : T.edgeSet.ncard ≤ 2*R+2*r+1) (tripod : T.edgeSet.ncard ≤ 3*R+1) :
    ∃ k ≤ p.length, ∃ z : V, (k=R ∨ k=p.length-R ∨ k=(p.length+1)/2) ∧
      ∀ x, T.dist (p.getVert k) x ≤ R ∨ T.dist z x ≤ r := by
  by_cases long : 2*R<p.length
  · rcases two_balls_on_diameter tree path diam rSmall long edges tripod with left | right
    · exact ⟨R,by omega,p.reverse.getVert r,Or.inl rfl,left⟩
    · refine ⟨p.length-R,by omega,p.getVert r,Or.inr (Or.inl rfl),?_⟩
      simpa only [Walk.getVert_reverse] using right
  · let k := (p.length+1)/2
    have inside : k ≤ p.length := by dsimp [k]; omega
    refine ⟨k,inside,u,Or.inr (Or.inr rfl),fun x => Or.inl (ball_on_path tree path inside ?_ ?_)⟩
    · have h := diam u x
      dsimp [k]
      omega
    · have h := diam x v
      dsimp [k]
      omega

/-- If a pair of near-unit limbs has a tip-to-tip diameter, the two-ball
construction places the main center close to the first root along this
diameter. The prescribed root coordinate is h; its distance to either
tip is within d of M. -/
theorem two_balls_near_root [Fintype V] (tree : T.IsTree)
    {u v : V} {p : T.Walk u v} (path : p.IsPath) (diam : ∀ x y, T.dist x y ≤ p.length)
    {M i d h r : ℕ} (onPath : h ≤ p.length) (nearLeft : M ≤ h+d ∧ h ≤ M+d)
    (nearRight : M ≤ (p.length-h)+d ∧ p.length-h ≤ M+d)
    (rank : i ≤ M) (rSmall : r ≤ M-i)
    (edges : T.edgeSet.ncard ≤ 2*(M-i)+2*r+1) (tripod : T.edgeSet.ncard ≤ 3*(M-i)+1) :
    ∃ c z : V, T.dist c (p.getVert h) ≤ i+d+1 ∧
      ∀ x, T.dist c x ≤ M-i ∨ T.dist z x ≤ r := by
  obtain ⟨k,inside,z,pos,cover⟩ := two_balls_at_diameter_coordinate tree path diam rSmall edges tripod
  refine ⟨p.getVert k,z,?_,cover⟩
  rcases le_total k h with kh|hk
  · rw [GraphBurning.distance_getVert_of_le tree path kh onPath]
    rcases pos with pos|pos|pos <;> omega
  · rw [T.dist_comm,GraphBurning.distance_getVert_of_le tree path hk inside]
    rcases pos with pos|pos|pos <;> omega

/-- A main ball and a small ball treat two designated arms. The others
use one ball each from a consecutive block. -/
def PairRow (G : SimpleGraph V) (S : Set V) (R r b n : ℕ) : Prop :=
  ∃ c z : V, ∃ aux : Fin n → V, ∀ x ∈ S, G.dist c x ≤ R ∨ G.dist z x ≤ r ∨
    ∃ j, G.dist (aux j) x ≤ b+j.val

/-- Complete the other limbs of a near-star once a prescribed large and
small ball cover the first two limbs. Only the large center's distance
from the first attachment root enters the remaining-limb estimate. -/
theorem NearPiece.complete_pair_row (P : NearPiece T) (conn : T.Connected) (two : 0<P.extra)
    {M i t r b : ℕ} (regular : P.regular M t) (rank : 2*i+3*t+1 ≤ M) (budget : i+3*t+1 ≤ b)
    (c z : V) (near : T.dist c (P.attach 0 (P.root 0)) ≤ i+2*t+1)
    (pair : ∀ j : Fin (P.extra+1), j.val<2 → ∀ y, T.dist c (P.attach j y) ≤ M-i ∨
      T.dist z (P.attach j y) ≤ r) : PairRow T P.support (M-i) r b (P.extra-1) := by
  let depth := M-(2*i+3*t+1)
  have central (x : V) (hx : x∈P.core) : T.dist c x ≤ i+3*t+1 := by
    have nearCore := regular.1 x hx
    have h : T.dist c x ≤ T.dist c (P.attach 0 (P.root 0))+T.dist (P.attach 0 (P.root 0)) x :=
      conn.dist_triangle
    omega
  have outer (j : Fin (P.extra+1)) := tail_center (P.tree j) (P.root j) depth b (by
    intro _
    have height := regular.2.2 j
    have size := regular.2.1 j
    dsimp [depth]
    omega)
  choose aux hit using outer
  have short (j : Fin (P.extra+1)) (x y : P.Arm j) :
      T.dist (P.attach j x) (P.attach j y) ≤ (P.graph j).dist x y := by
    obtain ⟨p,_,len⟩ := (P.tree j).connected.exists_path_of_dist x y
    simpa only [Walk.length_map,len] using SimpleGraph.dist_le (p.map (P.attach j))
  let armIndex (k : Fin (P.extra-1)) : Fin (P.extra+1) := ⟨k.val+2,by omega⟩
  refine ⟨c,z,fun k => P.attach (armIndex k) (aux (armIndex k)),?_⟩
  intro x hx
  rcases hx with h | ⟨j,y,rfl⟩
  · exact Or.inl ((central x h).trans (by omega))
  · by_cases designated : j.val<2
    · exact (pair j designated y).imp_right Or.inl
    by_cases far : depth < (P.graph j).dist (P.root j) y
    · let k : Fin (P.extra-1) := ⟨j.val-2,by omega⟩
      have same : armIndex k=j := Fin.ext (by dsimp [armIndex,k]; omega)
      refine Or.inr (Or.inr ⟨k,?_⟩)
      change T.dist (P.attach (armIndex k) (aux (armIndex k))) (P.attach j y) ≤ b+k.val
      rw [same]
      exact ((short j _ _).trans (hit j y far)).trans (by omega)
    · have hub := central _ (P.rootCore j)
      have bound := short j (P.root j) y
      have through : T.dist c (P.attach j y) ≤ T.dist c (P.attach j (P.root j))+
          T.dist (P.attach j (P.root j)) (P.attach j y) := conn.dist_triangle
      dsimp [depth] at far
      exact Or.inl (by omega)

/-- Apply the two-ball theorem to the finite subtree formed by the
two selected limbs and their joining path. Their near-unit heights
locate the first attachment within 2t of the midpoint. -/
theorem NearPiece.short_pair_row (P : NearPiece T) (conn : T.Connected)
    (two : 0<P.extra) {M i t r b : ℕ} (regular : P.regular M t)
    (rank : 2*i+3*t+1 ≤ M) (budget : i+3*t+1 ≤ b)
    {A : Type*} [Fintype A] {U : SimpleGraph A} (tree : U.IsTree) (embed : U →g T)
    {u v : A} (p : U.Walk u v) (path : p.IsPath) (diam : ∀ x y, U.dist x y ≤ p.length)
    (h : ℕ) (inside : h ≤ p.length) (root : embed (p.getVert h)=P.attach 0 (P.root 0))
    (nearLeft : M ≤ h+2*t ∧ h ≤ M+2*t)
    (nearRight : M ≤ (p.length-h)+2*t ∧ p.length-h ≤ M+2*t)
    (included : ∀ (j : Fin (P.extra+1)), j.val < 2 → ∀ y, P.attach j y ∈ Set.range embed)
    (rSmall : r ≤ M-i) (edges : U.edgeSet.ncard ≤ 2*(M-i)+2*r+1)
    (tripod : U.edgeSet.ncard ≤ 3*(M-i)+1) : PairRow T P.support (M-i) r b (P.extra-1) := by
  obtain ⟨c,z,near,cover⟩ := two_balls_near_root tree path diam inside nearLeft nearRight
    (show i≤M by omega) rSmall edges tripod
  have shrink (x y : A) : T.dist (embed x) (embed y) ≤ U.dist x y := by
    obtain ⟨q,_,len⟩ := tree.connected.exists_path_of_dist x y
    simpa only [Walk.length_map,len] using SimpleGraph.dist_le (q.map embed)
  apply P.complete_pair_row conn two regular rank budget (embed c) (embed z)
  · rw [← root]
    exact (shrink _ _).trans near
  · intro j small y
    obtain ⟨x,hx⟩ := included j small y
    rw [← hx]
    exact (cover x).imp (fun hit => (shrink _ _).trans hit) (fun hit => (shrink _ _).trans hit)

end GraphBurning.IntegerStar
