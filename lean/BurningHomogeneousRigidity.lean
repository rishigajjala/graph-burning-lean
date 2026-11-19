import BurningRootedStemLimb
import BurningCentralStems

namespace GraphBurning.StarExtraction

open SimpleGraph Finset GraphBurningProbe GraphBurning.IntegerStar
universe u
variable {V : Type u} {G : SimpleGraph V}

/-- The actual central subtree and its correspondence to the
replacement model. Replacing a limb by a path preserves its edge
count and the distances between its points of attachment. -/
structure CentralData {P : NearPiece G} (D : Replacement P) where
  Vertex : Type u
  finite : Fintype Vertex
  graph : SimpleGraph Vertex
  tree : graph.IsTree
  root : Fin (P.extra+1) → Vertex
  attach : graph →g G
  atRoot : ∀ j, attach (root j)=P.attach j (P.root j)
  core : P.core ⊆ Set.range attach
  metric : ∀ i j, graph.dist (root i) (root j)=G.dist (P.attach i (P.root i)) (P.attach j (P.root j))
  edges : D.graph.edgeSet.ncard=graph.edgeSet.ncard+∑ j, (P.graph j).edgeSet.ncard

instance {P : NearPiece G} {D : Replacement P} (C : CentralData D) : Fintype C.Vertex := C.finite

/-- Make any two distinct limbs first and second without changing the
covered set. The diameter assumption maintains the central error after
the first attachment root changes. -/
theorem short_pair_of_two_limbs (P : NearPiece G) {M K t : ℕ} (regular : P.regular M t)
    (core : ∀ x∈P.core, ∀ y∈P.core, G.dist x y≤t) (two : 0<P.extra)
    (i j : Fin (P.extra+1)) (ne : i≠j)
    (short : (P.graph i).edgeSet.ncard + G.dist (P.attach i (P.root i)) (P.attach j (P.root j)) +
      (P.graph j).edgeSet.ncard ≤ 2*K-1) : ShortPairAt G P.support P.extra M K t := by
  classical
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
  refine ⟨Q,two,rfl,?_,?_,?_⟩
  · intro x hx
    rcases hx with h | ⟨a,y,rfl⟩
    · exact Or.inl h
    · apply Or.inr
      refine ⟨π.symm a,?_⟩
      change ∃ z : P.Arm (π (π.symm a)), P.attach (π (π.symm a)) z=P.attach a y
      rw [π.apply_symm_apply]
      exact ⟨y,rfl⟩
  · exact ⟨fun x hx => core _ (P.rootCore _) x hx,fun k => regular.2.1 (π k),fun k => regular.2.2 (π k)⟩
  · change (P.graph (π 0)).edgeSet.ncard+
      G.dist (P.attach (π 0) (P.root (π 0))) (P.attach (π one) (P.root (π one)))+
      (P.graph (π one)).edgeSet.ncard ≤ 2*K-1
    rwa [f0,f1]

/-- At or below average length, every genuine piece is either a short
pair or a homogeneous piece. In the equality case the central paths
are included in the original rooted limb trees. -/
theorem short_or_homogeneous (P : NearPiece G) (D : Replacement P) (C : CentralData D)
    {M K t : ℕ} (regular : P.regular M t) (many : 2≤P.extra) (positive : 0<K)
    (core : ∀ x∈P.core, ∀ y∈P.core, G.dist x y≤t)
    (small : D.graph.edgeSet.ncard≤(P.extra+1)*K) :
    ShortPairAt G P.support P.extra M K t ∨ HomogeneousAt G P.support P.extra K := by
  classical
  by_cases early : ∃ i j, i≠j ∧ D.graph.dist (D.tip i) (D.tip j) ≤ 2*K-1
  · obtain ⟨i,j,ne,close⟩ := early
    rw [D.distance i j ne] at close
    exact Or.inl (short_pair_of_two_limbs P regular core (by omega) i j ne close)
  · push Not at early
    have sep (i j : Fin (P.extra+1)) (ne : i≠j) : 2*K≤D.graph.dist (D.tip i) (D.tip j) := by
      have d := early i j ne
      omega
    have inj : Function.Injective D.tip := by
      intro i j eq
      by_contra ne
      have h := sep i j ne
      rw [eq,D.graph.dist_self] at h
      omega
    let tips := univ.image D.tip
    have card : tips.card=P.extra+1 := by simp [tips,card_image_of_injective _ inj]
    have marked (i : Fin (P.extra+1)) : D.tip i∈tips := mem_image.mpr ⟨i,mem_univ _,rfl⟩
    obtain ⟨base,path,hp,_⟩ := equality_star D.tree (P := tips) (K := K) (by omega) positive (by
      intro x hx y hy ne
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp hy
      exact sep i j (fun eq => ne (congrArg D.tip eq))) (by rwa [card])
    have radius (i : Fin (P.extra+1)) : D.graph.dist (D.tip i) base≤K :=
      (SimpleGraph.dist_le (path ⟨D.tip i,marked i⟩)).trans_eq (hp _).2
    let L (i : Fin (P.extra+1)) := (P.graph i).edgeSet.ncard
    have pairs (i j : Fin (P.extra+1)) (ne : i≠j) : L i+C.graph.dist (C.root i) (C.root j)+L j=2*K := by
      have d : D.graph.dist (D.tip i) (D.tip j) ≤ D.graph.dist (D.tip i) base+D.graph.dist base (D.tip j) :=
        D.tree.connected.dist_triangle
      rw [D.graph.dist_comm (u := base) (v := D.tip j)] at d
      change (P.graph i).edgeSet.ncard+C.graph.dist (C.root i) (C.root j)+(P.graph j).edgeSet.ncard=2*K
      rw [C.metric,←D.distance i j ne]
      have r₁ := radius i
      have r₂ := radius j
      have apart := sep i j ne
      omega
    obtain ⟨h,stem,budget,covered⟩ := central_stems_of_equal_pairs C.tree C.root L K (by simp; omega)
      pairs (by simpa [L,←C.edges] using small)
    let p (i : Fin (P.extra+1)) : G.Walk (C.attach h) (P.attach i (P.root i)) :=
      ((stem i).map C.attach).copy rfl (C.atRoot i)
    have extended (i : Fin (P.extra+1)) := extend_to_hub (P.tree i) (P.attach i) (P.root i) (p i)
    choose U sizes branches stems using extended
    refine Or.inr <| homogeneous_of_stems U (fun i => ?_) P.support ?_
    · apply (sizes i).trans
      have e : (p i).length=(stem i).length := by simp [p,Walk.length_map]
      have bound := budget i
      change (stem i).length+(P.graph i).edgeSet.ncard=K at bound
      omega
    · intro x hx
      rcases hx with c | ⟨i,y,rfl⟩
      · obtain ⟨y,hy⟩ := C.core c
        obtain ⟨i,hi⟩ := covered y
        refine ⟨i,stems i x ?_⟩
        rw [←hy]
        have m : C.attach y ∈ ((stem i).map C.attach).support := by
          rw [Walk.support_map]
          exact List.mem_map_of_mem hi
        simpa [p] using m
      · exact ⟨i,branches i y⟩

end GraphBurning.StarExtraction
