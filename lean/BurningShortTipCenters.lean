import BurningGrowingRankPruning
import BurningExceptionalFamilyGap

open SimpleGraph Finset GraphBurningProbe GraphBurning.IntegerStar GraphBurning.ExceptionalCover
open scoped Classical

namespace GraphBurning.StarExtraction
variable {V I : Type*} [Fintype I] {G : SimpleGraph V}

/-- One short pair of original deepest tips supplies a full equal-radius
cover of the near-star using one fewer ball than its number of arms. The
two selected limbs can have arbitrary indices. -/
theorem centers_of_short_tips (conn : G.Connected) (F : PieceModels G I) {i : I} {M k : ℕ}
    (reg : (F.piece i).regular M (F.err i)) (time : 2*k+3*F.err i≤M)
    (near : i∈shortAtRank F M k) :
    ∃ C : Finset V,C.card≤(F.piece i).extra ∧ ∀ x∈(F.piece i).support,∃ c∈C,G.dist c x≤M-k := by
  classical
  let P := F.piece i
  let t := F.err i
  let R := M-k
  obtain ⟨a,b,ne,short⟩ := (mem_filter.mp near).2
  rw [(F.original i).metric a b ne] at short
  let root (j : Fin (P.extra+1)) := P.attach j (P.root j)
  have size (j : Fin (P.extra+1)) : (P.graph j).edgeSet.ncard≤2*R := by
    have h := reg.2.1 j
    change (P.graph j).edgeSet.ncard≤M+t at h
    change 2*k+3*t≤M at time
    dsimp [R]; omega
  have high (j : Fin (P.extra+1)) : branchHeight (P.graph j) (P.root j)≤R+(k+t) := by
    have bound := (branchHeight_le_edges (P.tree j) (P.root j)).trans (reg.2.1 j)
    change _≤M+t at bound
    dsimp [R]; omega
  obtain ⟨c,nearRoot,left,right⟩ := two_limb_center (P.tree a) (P.tree b) conn
    (P.attach a) (P.attach b) (P.root a) (P.root b) (size a) (size b) (high a) (high b) short
  change G.dist c (root a)≤k+t+G.dist (root a) (root b) at nearRoot
  have central (x : V) (hx : x∈P.core) : G.dist c x≤R := by
    have d₁ : G.dist (root a) (root b)≤t := F.coreDiam i _ (P.rootCore a) _ (P.rootCore b)
    have d₂ : G.dist (root a) x≤t := F.coreDiam i _ (P.rootCore a) x hx
    have tri : G.dist c x≤G.dist c (root a)+G.dist (root a) x := conn.dist_triangle
    change 2*k+3*t≤M at time
    dsimp [R]; omega
  have other (j : Fin (P.extra+1)) : ∃ z : V,∀ y,G.dist z (P.attach j y)≤R := by
    obtain ⟨v,_,all⟩ := GraphBurning.RootedLimb.main_center (P.tree j) (P.root j) R (size j)
    refine ⟨P.attach j v,fun y => ?_⟩
    obtain ⟨p,_,len⟩ := (P.tree j).connected.exists_path_of_dist v y
    exact (SimpleGraph.dist_le (p.map (P.attach j))).trans (by rw [Walk.length_map,len]; exact all _)
  choose z hit using other
  let keep := ((univ : Finset (Fin (P.extra+1))).erase a).erase b
  let C := insert c (keep.image z)
  have bmem : b∈(univ : Finset (Fin (P.extra+1))).erase a := mem_erase.mpr ⟨ne.symm,mem_univ _⟩
  have count : keep.card+2=P.extra+1 := by
    have h₁ := card_erase_add_one (mem_univ a)
    have h₂ := card_erase_add_one bmem
    change keep.card+1=_ at h₂
    simp only [card_univ,Fintype.card_fin] at h₁
    dsimp only [P] at h₁ h₂ ⊢
    omega
  change ∃ E : Finset V,E.card≤P.extra ∧ _
  refine ⟨C,(card_insert_le ..).trans (by have := card_image_le (s:=keep) (f:=z); omega),?_⟩
  intro x hx
  rcases hx with core|⟨j,y,rfl⟩
  · exact ⟨c,mem_insert_self ..,central x core⟩
  by_cases ja : j=a
  · subst j; exact ⟨c,mem_insert_self ..,left y⟩
  by_cases jb : j=b
  · subst j; exact ⟨c,mem_insert_self ..,right y⟩
  exact ⟨z j,mem_insert_of_mem (mem_image_of_mem _ (mem_erase.mpr ⟨jb,mem_erase.mpr ⟨ja,mem_univ _⟩⟩)),hit j y⟩

/-- Balls in an ambient tree yield the same upper bound on the number
of centers required inside an isometrically embedded piece. This follows
from the subtree's packing duality even when ambient centers lie outside. -/
theorem local_number_of_ambient_cover {W : Type*} [Fintype W] {H : SimpleGraph W} (ht : H.IsTree)
    (conn : G.Connected) (f : W → V) (preserve : ∀ x y,G.dist (f x) (f y)=H.dist x y)
    (R : ℕ) (C : Finset V) (cover : ∀ x,∃ c∈C,G.dist c (f x)≤R) : number H R≤C.card := by
  classical
  obtain ⟨P,eq,sep⟩ := exact_packing ht R
  choose z member hit using fun x : P => cover x.val
  let pick (x : P) : C := ⟨z x,member x⟩
  have inj : Function.Injective pick := by
    intro x y same
    by_contra distinct
    have far := sep x.val x.prop y.val y.prop (fun e => distinct (Subtype.ext e))
    have centers : z x=z y := congrArg Subtype.val same
    have tri : G.dist (f x) (f y)≤G.dist (f x) (z x)+G.dist (z x) (f y) := conn.dist_triangle
    rw [preserve,G.dist_comm (u:=f x) (v:=z x),centers] at tri
    have l := hit x
    rw [centers] at l
    have r := hit y
    omega
  simpa only [Fintype.card_coe,eq] using Fintype.card_le_of_injective pick inj

/-- From a growing-rank witness on a recovered piece, bound its true
covering number in its own tree. -/
theorem moved_piece_number (conn : G.Connected) (F : PieceModels G I) {i : I} {M k : ℕ}
    (reg : (F.piece i).regular M (F.err i)) (time : 2*k+3*F.err i≤M)
    (near : i∈shortAtRank F M k)
    (preserve : ∀ x y,G.dist ((F.original i).attach x) ((F.original i).attach y)=
      (F.original i).graph.dist x y)
    (all : ∀ x,(F.original i).attach x ∈ (F.piece i).support) :
    number (F.original i).graph (M-k)≤(F.piece i).extra := by
  obtain ⟨C,size,cover⟩ := centers_of_short_tips conn F reg time near
  exact (local_number_of_ambient_cover (F.original i).tree conn (F.original i).attach preserve
    (M-k) C (fun x => cover _ (all x))).trans size

#print axioms centers_of_short_tips
#print axioms moved_piece_number
end GraphBurning.StarExtraction
