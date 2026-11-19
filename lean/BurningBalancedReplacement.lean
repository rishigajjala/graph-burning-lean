import BurningHomogeneousRigidity
import BurningTightTipPacking
import BurningUnorderedHomogeneous

namespace GraphBurning.StarExtraction

open SimpleGraph Finset GraphBurningProbe GraphBurning.IntegerStar
universe u
variable {V : Type u} {G : SimpleGraph V}

/-- The first deficient piece in the balanced case, keeping its
original graph, marked deepest tips, and its map to the full tree. -/
structure OriginalData {P : NearPiece G} (D : Replacement P) where
  Vertex : Type u
  finite : Fintype Vertex
  graph : SimpleGraph Vertex
  tree : graph.IsTree
  attach : graph →g G
  covers : P.support ⊆ Set.range attach
  tip : Fin (P.extra+1) → Vertex
  edges : graph.edgeSet.ncard=D.graph.edgeSet.ncard
  metric : ∀ i j, i≠j → graph.dist (tip i) (tip j)=
    branchHeight (P.graph i) (P.root i)+G.dist (P.attach i (P.root i)) (P.attach j (P.root j))+
      branchHeight (P.graph j) (P.root j)

instance {P : NearPiece G} {D : Replacement P} (O : OriginalData D) : Fintype O.Vertex := O.finite

/-- A deficient first piece in the balanced case always supplies one
of the two starting rows. Its original tip distances choose the row. -/
theorem balanced_rows (conn : G.Connected) (P : NearPiece G) (D : Replacement P) (O : OriginalData D)
    {M t b : ℕ} (regular : P.regular M t) (many : 2≤P.extra) (rank : 2+3*t≤M)
    (room : 1+3*t≤b) (core : ∀ x∈P.core, ∀ y∈P.core, G.dist x y≤t)
    (deficit : D.graph.edgeSet.ncard<(P.extra+1)*M) :
    RowCover G P.support (M-1) 0 P.extra ∨ RowCover G P.support (M-1) b (P.extra-1) := by
  classical
  by_cases close : ∃ i j, i≠j ∧ O.graph.dist (O.tip i) (O.tip j)≤2*(M-1)
  · obtain ⟨i,j,ne,near⟩ := close
    let one : Fin (P.extra+1) := ⟨1,by omega⟩
    let first := Equiv.swap (0 : Fin (P.extra+1)) i
    let π := first.trans (Equiv.swap (first one) j)
    have s0 : first 0=i := by simp [first]
    have diff : i≠first one := by
      intro eq
      have same := first.injective (s0.trans eq)
      have v := congrArg Fin.val same
      simp [one] at v
    have f0 : π 0=i := by
      simp only [π,Equiv.trans_apply,s0]
      exact Equiv.swap_apply_of_ne_of_ne diff ne
    have f1 : π one=j := by simp [π]
    let Q : NearPiece G := ⟨P.extra,fun k => P.Arm (π k),fun k => P.finite (π k),fun k => P.graph (π k),
      fun k => P.tree (π k),fun k => P.root (π k),fun k => P.attach (π k),P.core,fun k => P.rootCore (π k)⟩
    have model : Q.regular M t := ⟨fun x hx => core _ (P.rootCore _) x hx,
      fun k => regular.2.1 (π k),fun k => regular.2.2 (π k)⟩
    have inclusion : P.support ⊆ Q.support := by
      intro x hx
      rcases hx with h | ⟨a,y,rfl⟩
      · exact Or.inl h
      · apply Or.inr
        refine ⟨π.symm a,?_⟩
        change ∃ z : P.Arm (π (π.symm a)), P.attach (π (π.symm a)) z=P.attach a y
        rw [π.apply_symm_apply]
        exact ⟨y,rfl⟩
    obtain ⟨c,aux,cover⟩ := Q.two_limb_row conn (show 0<P.extra by omega) model (i := 1) rank room (by
      change branchHeight (P.graph (π 0)) (P.root (π 0))+
        G.dist (P.attach (π 0) (P.root (π 0))) (P.attach (π one) (P.root (π one)))+
        branchHeight (P.graph (π one)) (P.root (π one)) ≤ 2*(M-1)
      rwa [f0,f1,← O.metric i j ne])
    exact Or.inr ⟨c,aux,fun x hx => cover x (inclusion hx)⟩
  · apply Or.inl
    push Not at close
    have count : Fintype.card O.Vertex ≤ (P.extra+1)*((M-1)+1) := by
      letI := Fintype.ofFinite O.graph.edgeSet
      have ord : O.graph.edgeSet.ncard+1=Fintype.card O.Vertex := by
        rw [←O.graph.coe_edgeFinset,Set.ncard_coe_finset]
        exact O.tree.card_edgeFinset
      rw [show M-1+1=M by omega,←ord,O.edges]
      omega
    obtain ⟨c,aux,hit⟩ := separated_tips_first_row O.tree conn O.attach (by omega) O.tip close count
    exact ⟨c,aux,fun x hx => hit x (O.covers hx)⟩

/-- Pin the deficient piece before sorting; the other initial pieces
are taken from the eligible homogeneous family. Both balanced start
constructions are chosen from the geometry of the pinned piece. -/
theorem burns_unordered_balanced {I : Type*} [Fintype I] [Nonempty I] (conn : G.Connected)
    (P : I→NearPiece G) (t : I→ℕ) (eligible : Finset I) (first : I) (D : Replacement (P first))
    (O : OriginalData D) {N n M C : ℕ} (size : Fintype.card I=N+n) (enough : N≤eligible.card)
    (Nbig : 2≤N) (many : ∀ i, 2≤(P i).extra) (arms : (∑ i, ((P i).extra+1))=M)
    (every : ∀ x, ∃ i, x∈(P i).support)
    (hom : ∀ i∈eligible, HomogeneousAt G (P i).support (P i).extra M)
    (model : ∀ i, (P i).regular M (t i)) (core : ∀ x∈(P first).core, ∀ y∈(P first).core, G.dist x y≤t first)
    (deficit : D.graph.edgeSet.ncard<((P first).extra+1)*M)
    (rank : ∀ i, 2*(N+n)+2*t i≤M) (total : ∑ i, t i≤C*n) (small : ∀ i, 6*t i≤n)
    (space : 6*C+2≤N) : BurnsWithin G M := by
  classical
  obtain ⟨e,atFirst,head,tail⟩ := order_with_first first eligible t size enough (by omega) total small space
  let pick := atRank e
  let S := fun j => (P (pick j)).support
  let w := fun j => (P (pick j)).extra
  have firstEq : pick 0=first := (atRank_fin e ⟨0,by omega⟩).trans atFirst
  have coverAll (x : V) : ∃ i : Fin (N+n), x∈S i := by
    obtain ⟨a,ha⟩ := every x
    exact ⟨e.symm a,by simpa [S,pick] using ha⟩
  have cardinal : usedBefore (fun j => w j+1) (N+n)=M := (reordered_arms e _).trans arms
  have growth (j : ℕ) (hj : 0<j) (inside : j<N+n) :
      HomogeneousAt G (S j) (w j) M ∨ ∃ d, RegularAt G (S j) (w j) M (j+1) d ∧ 3*d+2≤j := by
    by_cases early : j<N
    · let k : Fin N := ⟨j,early⟩
      have eq : pick j=e (Fin.castAdd n k) := atRank_fin e (Fin.castAdd n k)
      exact Or.inl (hom _ (eq ▸ head k hj))
    · let k : Fin n := ⟨j-N,by omega⟩
      have idx : (Fin.natAdd N k).val=j := by dsimp [k]; omega
      have eq : pick j=e (Fin.natAdd N k) := by rw [←idx]; exact atRank_fin e _
      have h := tail k
      rw [←eq] at h
      have room := rank (pick j)
      exact Or.inr ⟨_,⟨P (pick j),rfl,fun _ hx => hx,model _,by omega⟩,by change N+k.val=j at idx; omega⟩
  have second : HomogeneousAt G (S 1) (w 1) M := by
    let k : Fin N := ⟨1,by omega⟩
    have eq : pick 1=e (Fin.castAdd n k) := atRank_fin e (Fin.castAdd n k)
    exact hom _ (eq ▸ head k (by simp [k]))
  have firstWidth : w 0=(P first).extra := congrArg (fun i => (P i).extra) firstEq
  have firstS : S 0=(P first).support := congrArg (fun i => (P i).support) firstEq
  have tailSum (r : ℕ) : w 0+usedBefore (fun i => w (i+1)) r=usedBefore w (r+1) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [usedBefore_succ,usedBefore_succ w (r+1)]
      omega
  have h := tailSum (N+n-1)
  rw [show N+n-1+1=N+n by omega] at h
  have paid := usedBefore_lower (fun i => w (i+1)) 2 (N+n-1) (fun i _ => many _)
  have rank1 := rank first
  have err := small first
  have initial := balanced_rows conn (P first) D O (model _) (many _) (by omega)
    (b := 1+usedBefore w (N+n)-w 0) (by omega) core deficit
  rw [←firstS,←firstWidth] at initial
  rcases initial with direct | deferred
  · apply burns_mixed_balanced conn S w coverAll (fun j _ => many _) cardinal direct
    intro j hj pos
    rcases growth j pos hj with hom | ⟨d,reg,margin⟩
    · exact Or.inl hom
    · exact Or.inr ⟨d,reg,by omega⟩
  · exact burns_balanced_deferred conn S w (by omega) coverAll (fun j _ => many _) cardinal
      deferred second (fun i hi active => growth i (by omega) hi)

end GraphBurning.StarExtraction
