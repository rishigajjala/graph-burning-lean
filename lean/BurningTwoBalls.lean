import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric

namespace GraphBurning

open SimpleGraph

universe u
variable {V : Type u} {G : SimpleGraph V}

private theorem path_length_eq_dist (hT : G.IsTree) {x y : V}
    (p : G.Walk x y) (hp : p.IsPath) : p.length = G.dist x y := by
  obtain ⟨q, hq, hlen⟩ := hT.connected.exists_path_of_dist x y
  have heq : p = q := (hT.existsUnique_path x y).unique hp hq
  simpa [heq] using hlen

private theorem append_isPath_of_intersection {a b c : V}
    {p : G.Walk a b} {q : G.Walk b c} (hp : p.IsPath) (hq : q.IsPath)
    (hmeet : ∀ x, x ∈ p.support → x ∈ q.support → x = b) :
    (p.append q).IsPath := by
  have hsplit : (p.support.dropLast ++ [b]).Nodup := by
    simpa using hp.support_nodup
  obtain ⟨hleft, _, hdisj⟩ := List.nodup_append'.mp hsplit
  rw [Walk.isPath_def, Walk.support_append_eq_support_dropLast_append, List.nodup_append']
  refine ⟨hleft, hq.support_nodup, List.disjoint_left.mpr ?_⟩
  intro x hx hqx
  have hxp : x ∈ p.support := by
    rw [← p.dropLast_support_concat]
    exact List.mem_append_left _ hx
  have heq := hmeet x hxp hqx
  exact List.disjoint_left.mp hdisj hx (by simp [heq])

private theorem exists_path_with_support_subset {a b c d : V}
    (p : G.Walk a b) (hp : p.IsPath) (hc : c ∈ p.support) (hd : d ∈ p.support) :
    ∃ q : G.Walk c d, q.IsPath ∧ q.support ⊆ p.support := by
  rw [Walk.mem_support_iff_exists_getVert] at hc hd
  obtain ⟨i, hi, hilen⟩ := hc
  obtain ⟨j, hj, hjlen⟩ := hd
  have forward (i j : ℕ) (hij : i ≤ j) :
      ∃ q : G.Walk (p.getVert i) (p.getVert j), q.IsPath ∧ q.support ⊆ p.support := by
    let seg := (p.drop i).take (j - i)
    have hend : (p.drop i).getVert (j-i) = p.getVert j := by
      rw [Walk.drop_getVert, Nat.add_sub_of_le hij]
    have hsub := ((p.drop i).isSubwalk_take (j-i)).trans (p.isSubwalk_drop i)
    refine ⟨seg.copy rfl hend, ?_, ?_⟩
    · simpa [seg] using (Walk.isPath_of_isSubwalk hsub hp)
    · simpa [seg] using hsub.support_subset
  subst c
  subst d
  rcases le_total i j with h | h
  · exact forward i j h
  · obtain ⟨q, hq, hsub⟩ := forward j i h
    have heq : q.reverse.support ⊆ p.support := by simpa using hsub
    exact ⟨q.reverse, hq.reverse, heq⟩

/-- The path from a vertex to the first vertex it meets on a fixed path. -/
structure PathProjection {a b : V} (p : G.Walk a b) (x : V) where
  point : V
  onPath : point ∈ p.support
  arm : G.Walk x point
  isPath : arm.IsPath
  meet : ∀ v, v ∈ arm.support → v ∈ p.support → v = point

/-- Project a tree vertex onto a path along the unique path to its start. -/
noncomputable def pathProjection (hT : G.IsTree) {a b : V} (p : G.Walk a b)
    (x : V) : PathProjection p x := by
  classical
  let w := Classical.choose (hT.connected.exists_path_of_dist x a)
  have hw := (Classical.choose_spec (hT.connected.exists_path_of_dist x a)).1
  have hex : ∃ i, w.getVert i ∈ p.support := ⟨w.length, by simp⟩
  let i := Nat.find hex
  have hi : w.getVert i ∈ p.support := Nat.find_spec hex
  refine ⟨w.getVert i, hi, w.take i, Walk.isPath_of_isSubwalk (w.isSubwalk_take i) hw, ?_⟩
  intro v hv hP
  obtain ⟨j, hj, hjlen⟩ := Walk.mem_support_iff_exists_getVert.mp hv
  have hji : j ≤ i := by
    have h := (w.take_length i).symm ▸ hjlen
    exact h.trans (min_le_left _ _)
  rw [Walk.take_getVert, min_eq_right hji] at hj
  have hmin : i ≤ j := Nat.find_min' hex (hj ▸ hP)
  rw [le_antisymm hji hmin] at hj
  exact hj.symm

/-- Distances to vertices on the target path factor through the projection. -/
theorem PathProjection.distance {a b x c : V} {p : G.Walk a b}
    (hT : G.IsTree) (hp : p.IsPath) (proj : PathProjection p x)
    (hc : c ∈ p.support) :
    G.dist x c = proj.arm.length + G.dist proj.point c := by
  obtain ⟨q, hq, hsub⟩ := exists_path_with_support_subset p hp proj.onPath hc
  have hpath := append_isPath_of_intersection proj.isPath hq
    (fun w hw hw' => proj.meet w hw (hsub hw'))
  rw [← path_length_eq_dist hT (proj.arm.append q) hpath, Walk.length_append,
    path_length_eq_dist hT q hq]

private theorem distance_add_of_mem_path {a b c : V} (hT : G.IsTree)
    {p : G.Walk a b} (hp : p.IsPath) (hc : c ∈ p.support) :
    G.dist a c + G.dist c b = G.dist a b := by
  classical
  rw [← path_length_eq_dist hT _ (hp.takeUntil hc),
    ← path_length_eq_dist hT _ (hp.dropUntil hc), ← Walk.length_append, Walk.take_spec,
    path_length_eq_dist hT p hp]


/-- Path coordinates give exact distances in a tree. -/
theorem distance_getVert_of_le (hT : G.IsTree) {a b : V} {p : G.Walk a b}
    (hp : p.IsPath) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length) :
    G.dist (p.getVert i) (p.getVert j) = j - i := by
  let seg := (p.drop i).take (j-i)
  have hend : (p.drop i).getVert (j-i) = p.getVert j := by
    rw [Walk.drop_getVert, Nat.add_sub_of_le hij]
  have hsub := ((p.drop i).isSubwalk_take (j-i)).trans (p.isSubwalk_drop i)
  have hpath : (seg.copy rfl hend).IsPath := by
    simpa [seg] using (Walk.isPath_of_isSubwalk hsub hp)
  rw [← path_length_eq_dist hT _ hpath]
  simp [seg, min_eq_left (show j-i ≤ p.length-i by omega)]

/-- A center at position t on a diameter path covers the vertices
    at distance at most 2t from the initial vertex. -/
private theorem endpoint_ball (hT : G.IsTree) {a b : V} {p : G.Walk a b}
    (hp : p.IsPath) {t : ℕ} (ht : t ≤ p.length) (x : V)
    (endDist : G.dist x b ≤ p.length) :
    G.dist (p.getVert t) x ≤ t ↔ G.dist a x ≤ 2*t := by
  let arm := pathProjection hT p x
  obtain ⟨j, hq, hj⟩ := Walk.mem_support_iff_exists_getVert.mp arm.onPath
  have hax := arm.distance hT hp p.start_mem_support
  have hbx := arm.distance hT hp p.end_mem_support
  have hcx := arm.distance hT hp (p.getVert_mem_support t)
  have ha : G.dist a arm.point = j := by
    rw [← hq]
    simpa using (distance_getVert_of_le hT hp (Nat.zero_le j) hj)
  have hb : G.dist arm.point b = p.length - j := by
    rw [← hq]
    simpa using (distance_getVert_of_le hT hp hj (le_refl _))
  rw [G.dist_comm (u := x) (v := a), G.dist_comm (u := arm.point) (v := a), ha] at hax
  rw [hb] at hbx
  rw [G.dist_comm (u := x) (v := p.getVert t),
    ← congrArg (fun v => G.dist v (p.getVert t)) hq] at hcx
  by_cases hjt : j ≤ t
  · rw [distance_getVert_of_le hT hp hjt ht] at hcx
    omega
  · rw [G.dist_comm (u := p.getVert j) (v := p.getVert t), distance_getVert_of_le hT hp (by omega) hj] at hcx
    omega

private theorem projection_distance_sum (hT : G.IsTree)
    {a b x : V} {p : G.Walk a b} (hp : p.IsPath) (arm : PathProjection p x) :
    G.dist a x + G.dist b x = p.length + 2 * arm.arm.length := by
  have ha := arm.distance hT hp p.start_mem_support
  have hb := arm.distance hT hp p.end_mem_support
  have hab := distance_add_of_mem_path hT hp arm.onPath
  rw [G.dist_comm (u := x) (v := a), G.dist_comm (u := arm.point) (v := a)] at ha
  rw [G.dist_comm (u := x) (v := b)] at hb
  rw [← path_length_eq_dist hT p hp] at hab
  omega

private theorem arm_disjoint_of_projection_ne (hT : G.IsTree)
    {a b x y : V} {p : G.Walk a b} (hp : p.IsPath)
    (px : PathProjection p x) (py : PathProjection p y) (hne : px.point ≠ py.point) :
    px.arm.support.Disjoint py.arm.support := by
  classical
  rw [List.disjoint_left]
  intro w hwx hwy
  let fromX : PathProjection p w :=
    ⟨px.point, px.onPath, px.arm.dropUntil w hwx, px.isPath.dropUntil hwx,
      fun v hv hP => px.meet v (px.arm.support_dropUntil_subset_support hwx hv) hP⟩
  let fromY : PathProjection p w :=
    ⟨py.point, py.onPath, py.arm.dropUntil w hwy, py.isPath.dropUntil hwy,
      fun v hv hP => py.meet v (py.arm.support_dropUntil_subset_support hwy hv) hP⟩
  have hx := fromX.distance hT hp fromY.onPath
  have hy := fromY.distance hT hp fromX.onPath
  have hdx := path_length_eq_dist hT fromX.arm fromX.isPath
  have hdy := path_length_eq_dist hT fromY.arm fromY.isPath
  have hsym := G.dist_comm (u := fromX.point) (v := fromY.point)
  have hzero : G.dist px.point py.point = 0 := by
    change G.dist fromX.point fromY.point = 0
    omega
  exact hne (hT.connected.dist_eq_zero_iff.mp hzero)



/-- The attachment point is determined by the distance decomposition. -/
theorem PathProjection.point_eq_of_distance {a b x : V} {p : G.Walk a b}
    (hT : G.IsTree) (hp : p.IsPath) (px : PathProjection p x) {z : V}
    (hz : z ∈ p.support)
    (gate : ∀ y ∈ p.support, G.dist x y = G.dist x z + G.dist z y) : px.point = z := by
  have e₁ := px.distance hT hp hz
  have e₂ := px.distance hT hp px.onPath
  have e₃ := gate px.point px.onPath
  rw [G.dist_self, Nat.add_zero] at e₂
  have symm := G.dist_comm (u := px.point) (v := z)
  exact hT.connected.dist_eq_zero_iff.mp (by omega)

/-- A point along the attaching path has the same attachment point. -/
theorem PathProjection.point_eq_on_arm {a b x y : V} {p : G.Walk a b}
    (hT : G.IsTree) (hp : p.IsPath) (px : PathProjection p x) (py : PathProjection p y)
    (hy : y ∈ px.arm.support) : py.point = px.point := by
  classical
  let part : PathProjection p y :=
    ⟨px.point, px.onPath, px.arm.dropUntil y hy, px.isPath.dropUntil hy,
      fun v hv hP => px.meet v (px.arm.support_dropUntil_subset_support hy hv) hP⟩
  apply py.point_eq_of_distance hT hp px.onPath
  intro z hz
  have d₁ := part.distance hT hp hz
  have d₂ := part.distance hT hp px.onPath
  change G.dist y px.point = part.arm.length + G.dist px.point px.point at d₂
  rw [G.dist_self, Nat.add_zero] at d₂
  exact d₁.trans (congrArg (· + G.dist px.point z) d₂.symm)

/-- Distances between distinct attachment fibers traverse both attaching
    paths and the intervening segment of the given path. -/
theorem dist_of_distinct_projections {a b x y : V} {p : G.Walk a b}
    (hT : G.IsTree) (hp : p.IsPath) (px : PathProjection p x) (py : PathProjection p y)
    (ne : px.point ≠ py.point) :
    G.dist x y = G.dist x px.point + G.dist px.point py.point + G.dist py.point y := by
  obtain ⟨mid, hm, midSub⟩ :=
    exists_path_with_support_subset p hp px.onPath py.onPath
  have armDisj := arm_disjoint_of_projection_ne hT hp px py ne
  have joined := append_isPath_of_intersection px.isPath hm
    (fun w hw₁ hw₂ => px.meet w hw₁ (midSub hw₂))
  have whole : ((px.arm.append mid).append py.arm.reverse).IsPath := by
    apply append_isPath_of_intersection joined py.isPath.reverse
    intro w hw₁ hw₂
    have hpy : w ∈ py.arm.support := by simpa using hw₂
    rcases (Walk.mem_support_append_iff px.arm mid).mp hw₁ with hpx | hmid
    · exact (List.disjoint_left.mp armDisj hpx hpy).elim
    · exact py.meet w hpy (midSub hmid)
  rw [← path_length_eq_dist hT _ whole, Walk.length_append, Walk.length_append,
    path_length_eq_dist hT px.arm px.isPath, path_length_eq_dist hT mid hm,
    path_length_eq_dist hT py.arm.reverse py.isPath.reverse]

private theorem disjoint_edges_if_paths_meet_once {a b c d : V}
    (p : G.Walk a b) (q : G.Walk c d)
    (h : ∀ u v, u ∈ p.support → u ∈ q.support →
      v ∈ p.support → v ∈ q.support → u = v) :
    p.edges.Disjoint q.edges := by
  rw [List.disjoint_left]
  intro e hp hq
  induction e using Sym2.ind
  rename_i u v
  exact (p.adj_of_mem_edges hp).ne
    (h u v (p.fst_mem_support_of_mem_edges hp) (q.fst_mem_support_of_mem_edges hq)
      (p.snd_mem_support_of_mem_edges hp) (q.snd_mem_support_of_mem_edges hq))

private theorem edge_count_bound [Fintype V] (edges : List (Sym2 V))
    (hn : edges.Nodup) (hs : ∀ e ∈ edges, e ∈ G.edgeSet) :
    edges.length ≤ G.edgeSet.ncard := by
  classical
  letI : Fintype G.edgeSet := Fintype.ofFinite _
  have sub : edges.toFinset ⊆ G.edgeFinset := by
    intro e he
    exact SimpleGraph.mem_edgeFinset.mpr (hs e (List.mem_toFinset.mp he))
  simpa [List.toFinset_card_of_nodup hn, SimpleGraph.edgeFinset_card,
    Nat.card_eq_fintype_card] using Finset.card_le_card sub

private theorem PathProjection.edges_disjoint {a b x : V}
    {p : G.Walk a b} (arm : PathProjection p x) : p.edges.Disjoint arm.arm.edges :=
  disjoint_edges_if_paths_meet_once p arm.arm
    (fun u v hu hu' hv hv' => (arm.meet u hu' hu).trans (arm.meet v hv' hv).symm)

private theorem path_and_arm_length [Fintype V] {a b x : V} {p : G.Walk a b}
    (hp : p.IsPath) (arm : PathProjection p x) :
    p.length + arm.arm.length ≤ G.edgeSet.ncard := by
  have bound := edge_count_bound (G := G) (p.edges ++ arm.arm.edges)
    (List.nodup_append'.mpr ⟨hp.edges_nodup, arm.isPath.edges_nodup, arm.edges_disjoint⟩)
    (fun e he => (List.mem_append.mp he).elim
      (fun h => p.edges_subset_edgeSet h) (fun h => arm.arm.edges_subset_edgeSet h))
  simpa using bound

private theorem path_and_two_arms_length [Fintype V] {a b x y : V} {p : G.Walk a b}
    (hp : p.IsPath) (px : PathProjection p x) (py : PathProjection p y)
    (disj : px.arm.support.Disjoint py.arm.support) :
    p.length + px.arm.length + py.arm.length ≤ G.edgeSet.ncard := by
  have hab := disjoint_edges_if_paths_meet_once px.arm py.arm
    (fun u _ hu hu' _ _ => (List.disjoint_left.mp disj hu hu').elim)
  have hn : (p.edges ++ px.arm.edges ++ py.arm.edges).Nodup := by
    apply List.nodup_append'.mpr
    refine ⟨List.nodup_append'.mpr ⟨hp.edges_nodup, px.isPath.edges_nodup, px.edges_disjoint⟩,
      py.isPath.edges_nodup, List.disjoint_left.mpr ?_⟩
    intro e he he'
    exact (List.mem_append.mp he).elim
      (fun h => List.disjoint_left.mp py.edges_disjoint h he')
      (fun h => List.disjoint_left.mp hab h he')
  have bound := edge_count_bound (G := G) _ hn (fun e he => (List.mem_append.mp he).elim
    (fun h => (List.mem_append.mp h).elim
      (fun hh => p.edges_subset_edgeSet hh) (fun hh => px.arm.edges_subset_edgeSet hh))
    (fun h => py.arm.edges_subset_edgeSet h))
  simpa [Nat.add_assoc] using bound

/-- When the diameter exceeds twice the large radius, one of the two
    opposite placements along this path covers the tree. -/
theorem two_balls_on_diameter [Fintype V] (hT : G.IsTree)
    {a b : V} {p : G.Walk a b} (hp : p.IsPath)
    (diam : ∀ u v, G.dist u v ≤ p.length)
    {r s : ℕ} (hsr : s ≤ r) (long : 2*r < p.length)
    (hcap : G.edgeSet.ncard ≤ 2*r+2*s+1) (hthree : G.edgeSet.ncard ≤ 3*r+1) :
    (∀ x, G.dist (p.getVert r) x ≤ r ∨ G.dist (p.reverse.getVert s) x ≤ s) ∨
    (∀ x, G.dist (p.reverse.getVert r) x ≤ r ∨ G.dist (p.getVert s) x ≤ s) := by
  classical
  have dr : ∀ u v, G.dist u v ≤ p.reverse.length := by simpa using diam
  have onA (t : ℕ) (ht : t ≤ r) (x : V) :
      G.dist (p.getVert t) x ≤ t ↔ G.dist a x ≤ 2*t :=
    endpoint_ball hT hp (by omega) x (diam x b)
  have onB (t : ℕ) (ht : t ≤ r) (x : V) :
      G.dist (p.reverse.getVert t) x ≤ t ↔ G.dist b x ≤ 2*t :=
    endpoint_ball hT hp.reverse (by simpa using (show t ≤ p.length by omega)) x (dr x a)
  by_cases first : ∀ x, G.dist a x ≤ 2*r ∨ G.dist b x ≤ 2*s
  · exact Or.inl (fun x => (first x).elim
      (fun h => Or.inl ((onA r le_rfl x).mpr h)) (fun h => Or.inr ((onB s hsr x).mpr h)))
  by_cases second : ∀ x, G.dist b x ≤ 2*r ∨ G.dist a x ≤ 2*s
  · exact Or.inr (fun x => (second x).elim
      (fun h => Or.inl ((onB r le_rfl x).mpr h)) (fun h => Or.inr ((onA s hsr x).mpr h)))
  obtain ⟨x, hx⟩ := not_forall.mp first
  obtain ⟨y, hy⟩ := not_forall.mp second
  push Not at hx hy
  let px := pathProjection hT p x
  let py := pathProjection hT p y
  have xsum := projection_distance_sum hT hp px
  have ysum := projection_distance_sum hT hp py
  have no_far (w : V) (pw : PathProjection p w)
      (ha : 2*r < G.dist a w) (hb : 2*r < G.dist b w) : False := by
    have hsum := projection_distance_sum hT hp pw
    have hlen := path_and_arm_length hp pw
    omega
  -- A common projection makes the deeper witness far from both ends.
  have hdiff : px.point ≠ py.point := by
    intro hproj
    have hxa := px.distance hT hp p.start_mem_support
    have hya := py.distance hT hp p.start_mem_support
    have hxb := px.distance hT hp p.end_mem_support
    have hyb := py.distance hT hp p.end_mem_support
    rw [congrArg (fun v => G.dist v a) hproj] at hxa
    rw [congrArg (fun v => G.dist v b) hproj] at hxb
    rw [G.dist_comm (u := x) (v := a)] at hxa
    rw [G.dist_comm (u := y) (v := a)] at hya
    rw [G.dist_comm (u := x) (v := b)] at hxb
    rw [G.dist_comm (u := y) (v := b)] at hyb
    rcases le_total px.arm.length py.arm.length with h | h
    · exact no_far y py (by omega) hy.1
    · exact no_far x px hx.1 (by omega)
  have hlen := path_and_two_arms_length hp px py (arm_disjoint_of_projection_ne hT hp px py hdiff)
  omega

/-- Two balls of prescribed integer radii cover a finite tree under
    the capacity bound and the edge bound that excludes a long tripod. -/
theorem two_balls_cover_tree [Fintype V] (hT : G.IsTree) {r s : ℕ}
    (hsr : s ≤ r) (hcap : G.edgeSet.ncard ≤ 2*r+2*s+1)
    (hthree : G.edgeSet.ncard ≤ 3*r+1) :
    ∃ c d : V, ∀ x, G.dist c x ≤ r ∨ G.dist d x ≤ s := by
  classical
  letI : Nonempty V := hT.connected.nonempty
  obtain ⟨⟨a,b⟩, _, hmax⟩ := (Finset.univ : Finset (V × V)).exists_max_image
    (fun ab => G.dist ab.1 ab.2) Finset.univ_nonempty
  obtain ⟨p, hp, hlen⟩ := hT.connected.exists_path_of_dist a b
  have diam (u v : V) : G.dist u v ≤ p.length := by
    rw [hlen]
    exact hmax (u,v) (Finset.mem_univ _)
  by_cases long : 2*r < p.length
  · rcases two_balls_on_diameter hT hp diam hsr long hcap hthree with h | h
    · exact ⟨_, _, h⟩
    · exact ⟨_, _, h⟩
  · let t := (p.length+1)/2
    have ht : t ≤ p.length := by dsimp [t]; omega
    have htr : t ≤ r := by dsimp [t]; omega
    have htd : p.length ≤ 2*t := by dsimp [t]; omega
    exact ⟨p.getVert t, b, fun x => Or.inl (((endpoint_ball hT hp ht x (diam x b)).mpr
      ((diam a x).trans htd)).trans htr)⟩

/-- In a tree, a finite set of diameter at most 2r has a vertex center
    of radius at most r. -/
theorem exists_center_of_pair_distance {U : Finset V} (hT : G.IsTree) (r : ℕ)
    (diam : ∀ x ∈ U, ∀ y ∈ U, G.dist x y ≤ 2*r) :
    ∃ c : V, ∀ x ∈ U, G.dist c x ≤ r := by
  classical
  by_cases ne : U.Nonempty
  · obtain ⟨⟨a,b⟩, hab, maxPair⟩ := (U ×ˢ U).exists_max_image
      (fun ab => G.dist ab.1 ab.2) (ne.product ne)
    obtain ⟨aIn,bIn⟩ := Finset.mem_product.mp hab
    obtain ⟨p, hp, len⟩ := hT.connected.exists_path_of_dist a b
    have short : p.length ≤ 2*r := len ▸ diam a aIn b bIn
    let t := (p.length+1)/2
    have ht : t ≤ p.length := by dsimp [t]; omega
    have hr : t ≤ r := by dsimp [t]; omega
    have hcover : p.length ≤ 2*t := by dsimp [t]; omega
    refine ⟨p.getVert t, fun x hx => ?_⟩
    have atStart : G.dist a x ≤ p.length :=
      (maxPair (a,x) (Finset.mem_product.mpr ⟨aIn,hx⟩)).trans_eq len.symm
    have atEnd : G.dist x b ≤ p.length :=
      (maxPair (x,b) (Finset.mem_product.mpr ⟨hx,bIn⟩)).trans_eq len.symm
    exact ((endpoint_ball hT hp ht x atEnd).mpr (atStart.trans hcover)).trans hr
  · have h : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp ne
    exact ⟨Classical.choice hT.connected.nonempty, by simp [h]⟩

/-- The pairwise diameter criterion for covering a finite set on a tree. -/
theorem center_iff_pair_distance {U : Finset V} (hT : G.IsTree) (r : ℕ) :
    (∃ c : V, ∀ x ∈ U, G.dist c x ≤ r) ↔
      ∀ x ∈ U, ∀ y ∈ U, G.dist x y ≤ 2*r := by
  refine ⟨?_, exists_center_of_pair_distance hT r⟩
  rintro ⟨c, covered⟩ x hx y hy
  have first := covered x hx
  rw [G.dist_comm (u := c) (v := x)] at first
  have triangle : G.dist x y ≤ G.dist x c + G.dist c y := hT.connected.dist_triangle
  have h := triangle.trans (Nat.add_le_add first (covered y hy))
  omega

#print axioms center_iff_pair_distance

#print axioms two_balls_on_diameter
#print axioms two_balls_cover_tree


private theorem distance_between_distinct_arms (hT : G.IsTree) {a b x y : V}
    {p : G.Walk a b} (hp : p.IsPath) (px : PathProjection p x) (py : PathProjection p y)
    (ne : px.point ≠ py.point) :
    G.dist x y = px.arm.length + G.dist px.point py.point + py.arm.length := by
  obtain ⟨middle, hmiddle, onPath⟩ :=
    exists_path_with_support_subset p hp px.onPath py.onPath
  have h₁ := append_isPath_of_intersection px.isPath hmiddle
    (fun v hv hv' => px.meet v hv (onPath hv'))
  have disjoint := List.disjoint_left.mp (arm_disjoint_of_projection_ne hT hp px py ne)
  have h₂ := append_isPath_of_intersection h₁ py.isPath.reverse
    (fun v hleft hright => by
      have hy : v ∈ py.arm.support := by simpa using hright
      rw [Walk.support_append, List.mem_append] at hleft
      rcases hleft with hx | hmed
      · exact (disjoint hx hy).elim
      · exact py.meet v hy (onPath (List.mem_of_mem_tail hmed)))
  rw [← path_length_eq_dist hT _ h₂, Walk.length_append, Walk.length_append,
    Walk.length_reverse, path_length_eq_dist hT middle hmiddle]

private theorem ball_trace_at_depth (hT : G.IsTree) {root x : V} {p : G.Walk root x}
    (hp : p.IsPath) (c y : V) (r : ℕ) (hit : G.dist c x ≤ r)
    (depth : G.dist root y ≤ G.dist root x) :
    G.dist c y ≤ r ↔
      G.dist root y + G.dist root c ≤ r + 2*G.dist root (pathProjection hT p y).point := by
  let pc := pathProjection hT p c
  let py := pathProjection hT p y
  obtain ⟨i, hi, hil⟩ := Walk.mem_support_iff_exists_getVert.mp pc.onPath
  obtain ⟨j, hj, hjl⟩ := Walk.mem_support_iff_exists_getVert.mp py.onPath
  have rootC : G.dist root pc.point = i := by
    rw [← hi]
    simpa using distance_getVert_of_le hT hp (Nat.zero_le i) hil
  have rootY : G.dist root py.point = j := by
    rw [← hj]
    simpa using distance_getVert_of_le hT hp (Nat.zero_le j) hjl
  have dC := pc.distance hT hp p.start_mem_support
  have dY := py.distance hT hp p.start_mem_support
  rw [G.dist_comm (u := c) (v := root), G.dist_comm (u := pc.point) (v := root), rootC] at dC
  rw [G.dist_comm (u := y) (v := root), G.dist_comm (u := py.point) (v := root), rootY] at dY
  have dCX := pc.distance hT hp p.end_mem_support
  have endC : G.dist pc.point x = p.length-i := by
    rw [← hi]
    simpa using distance_getVert_of_le hT hp hil (le_refl _)
  rw [endC] at dCX
  rw [← path_length_eq_dist hT p hp] at depth
  change G.dist c y ≤ r ↔ G.dist root y + G.dist root c ≤ r + 2*G.dist root py.point
  rw [rootY]
  by_cases hij : i ≤ j
  · have between : G.dist pc.point py.point = j-i := by
      rw [← hi, ← hj]
      exact distance_getVert_of_le hT hp hij hjl
    have cToPC : G.dist c pc.point = pc.arm.length :=
      (path_length_eq_dist hT pc.arm pc.isPath).symm
    have pyToY : G.dist py.point y = py.arm.length := by
      rw [G.dist_comm (u := py.point) (v := y), ← path_length_eq_dist hT py.arm py.isPath]
    have step1 : G.dist c y ≤ G.dist c pc.point + G.dist pc.point y :=
      hT.connected.dist_triangle
    have step2 : G.dist pc.point y ≤ G.dist pc.point py.point + G.dist py.point y :=
      hT.connected.dist_triangle
    omega
  · have between : G.dist pc.point py.point = i-j := by
      rw [G.dist_comm (u := pc.point) (v := py.point), ← hi, ← hj]
      exact distance_getVert_of_le hT hp (by omega) hil
    have ne : pc.point ≠ py.point := by
      intro h
      have h' : G.dist root pc.point = G.dist root py.point := congrArg (G.dist root) h
      omega
    have hCY := distance_between_distinct_arms hT hp pc py ne
    omega

/-- Among demand vertices no deeper than x, the traces of balls that
    contain x are nested. This gives the deepest-row property for
    finite families of tree balls. -/
theorem ball_traces_nested_at_deepest {root x : V} (hT : G.IsTree) (U : Set V)
    (deepest : ∀ y ∈ U, G.dist root y ≤ G.dist root x) (c d : V) (r s : ℕ)
    (hc : G.dist c x ≤ r) (hd : G.dist d x ≤ s) :
    (∀ y ∈ U, G.dist c y ≤ r → G.dist d y ≤ s) ∨
    (∀ y ∈ U, G.dist d y ≤ s → G.dist c y ≤ r) := by
  obtain ⟨p, hp, _⟩ := hT.connected.exists_path_of_dist root x
  rcases le_total (r + G.dist root d) (s + G.dist root c) with h | h
  · left
    intro y hy hcy
    have hc' := (ball_trace_at_depth hT hp c y r hc (deepest y hy)).mp hcy
    apply (ball_trace_at_depth hT hp d y s hd (deepest y hy)).mpr
    omega
  · right
    intro y hy hdy
    have hd' := (ball_trace_at_depth hT hp d y s hd (deepest y hy)).mp hdy
    apply (ball_trace_at_depth hT hp c y r hc (deepest y hy)).mpr
    omega

/-- A nonempty finite set of demand vertices has a row at which all
    incident ball traces are nested. -/
theorem exists_demand_with_nested_ball_traces (hT : G.IsTree)
    (U : Finset V) (ne : U.Nonempty) :
    ∃ x ∈ U, ∀ c d : V, ∀ r s : ℕ, G.dist c x ≤ r → G.dist d x ≤ s →
      (∀ y ∈ U, G.dist c y ≤ r → G.dist d y ≤ s) ∨
      (∀ y ∈ U, G.dist d y ≤ s → G.dist c y ≤ r) := by
  let root : V := Classical.choice hT.connected.nonempty
  obtain ⟨x, hx, deepest⟩ := U.exists_max_image (G.dist root) ne
  exact ⟨x, hx, fun c d r s hc hd =>
    ball_traces_nested_at_deepest hT (U : Set V) deepest c d r s hc hd⟩

#print axioms exists_demand_with_nested_ball_traces


/-- Three paths of a specified length with a common initial vertex
    and with no other vertices in common. -/
structure Tripod (G : SimpleGraph V) (L : ℕ) where
  center : V
  tip₁ : V
  tip₂ : V
  tip₃ : V
  first : G.Walk center tip₁
  second : G.Walk center tip₂
  third : G.Walk center tip₃
  first_path : first.IsPath
  second_path : second.IsPath
  third_path : third.IsPath
  first_length : first.length = L
  second_length : second.length = L
  third_length : third.length = L
  first_second : ∀ v ∈ first.support, v ∈ second.support → v = center
  first_third : ∀ v ∈ first.support, v ∈ third.support → v = center
  second_third : ∀ v ∈ second.support, v ∈ third.support → v = center

private theorem common_support_of_isPath_append {a b c : V}
    {p : G.Walk a b} {q : G.Walk b c} (path : (p.append q).IsPath)
    {v : V} (inP : v ∈ p.support) (inQ : v ∈ q.support) : v = b := by
  have h := path.support_nodup
  rw [Walk.support_append_eq_support_dropLast_append, List.nodup_append'] at h
  by_contra ne
  have inLast : v ∈ p.support.dropLast := by
    rw [← p.dropLast_support_concat,List.mem_append] at inP
    exact inP.resolve_right (by simpa using ne)
  exact (List.disjoint_left.mp h.2.2) inLast inQ

/-- A vertex far from a diameter path yields a tripod with equal arms. -/
theorem tripod_of_far_from_diameter (hT : G.IsTree) {a b : V}
    {p : G.Walk a b} (hp : p.IsPath)
    (diam : ∀ y z, G.dist y z ≤ p.length) (x : V) (L : ℕ)
    (far : ∀ v ∈ p.support, L ≤ G.dist x v) : Nonempty (Tripod G L) := by
  classical
  let projection := pathProjection hT p x
  let o := projection.point
  let leftPart := p.takeUntil o projection.onPath
  let rightPart := p.dropUntil o projection.onPath
  let outgoing := projection.arm.reverse
  have leftPath : leftPart.IsPath := hp.takeUntil projection.onPath
  have rightPath : rightPart.IsPath := hp.dropUntil projection.onPath
  have outPath : outgoing.IsPath := projection.isPath.reverse
  have lenP : leftPart.length + rightPart.length = p.length := by
    rw [← Walk.length_append, show leftPart.append rightPart = p from
      p.take_spec projection.onPath]
  have leftLen : leftPart.length = G.dist a o := path_length_eq_dist hT _ leftPath
  have rightLen : rightPart.length = G.dist o b := path_length_eq_dist hT _ rightPath
  have outLen : outgoing.length = G.dist x o := by
    simp [outgoing, o, path_length_eq_dist hT projection.arm projection.isPath]
  have toA := projection.distance hT hp p.start_mem_support
  have toB := projection.distance hT hp p.end_mem_support
  rw [G.dist_comm (u := o) (v := a), ← leftLen] at toA
  rw [← rightLen] at toB
  have hLeft : L ≤ leftPart.length := by
    have h1 := diam x b
    have h2 := far o projection.onPath
    change G.dist x b = projection.arm.length + rightPart.length at toB
    change projection.arm.reverse.length = G.dist x o at outLen
    simp only [Walk.length_reverse] at outLen
    omega
  have hRight : L ≤ rightPart.length := by
    have h1 := diam x a
    have h2 := far o projection.onPath
    change G.dist x a = projection.arm.length + leftPart.length at toA
    change projection.arm.reverse.length = G.dist x o at outLen
    simp only [Walk.length_reverse] at outLen
    omega
  have outLong : L ≤ outgoing.length := outLen.symm ▸ far o projection.onPath
  let arm₁ := leftPart.reverse.take L
  let arm₂ := rightPart.take L
  let arm₃ := outgoing.take L
  have armLeft {v : V} (h : v ∈ arm₁.support) : v ∈ leftPart.support := by
    have some := (leftPart.reverse.isSubwalk_take L).support_subset h
    simpa using some
  have armRight {v : V} (h : v ∈ arm₂.support) : v ∈ rightPart.support :=
    (rightPart.isSubwalk_take L).support_subset h
  have armOut {v : V} (h : v ∈ arm₃.support) : v ∈ projection.arm.support := by
    have some := (outgoing.isSubwalk_take L).support_subset h
    simpa [outgoing] using some
  have joined : (leftPart.append rightPart).IsPath := by
    rw [show leftPart.append rightPart = p from p.take_spec projection.onPath]
    exact hp
  refine ⟨⟨o, _, _, _, arm₁, arm₂, arm₃, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact Walk.isPath_of_isSubwalk (leftPart.reverse.isSubwalk_take L) leftPath.reverse
  · exact Walk.isPath_of_isSubwalk (rightPart.isSubwalk_take L) rightPath
  · exact Walk.isPath_of_isSubwalk (outgoing.isSubwalk_take L) outPath
  · simp [arm₁, min_eq_left hLeft]
  · simp [arm₂, min_eq_left hRight]
  · simp [arm₃, min_eq_left outLong]
  · intro v h₁ h₂
    exact common_support_of_isPath_append joined (armLeft h₁) (armRight h₂)
  · intro v h₁ h₃
    exact projection.meet _ (armOut h₃) (p.support_takeUntil_subset_support _ (armLeft h₁))
  · intro v h₂ h₃
    exact projection.meet _ (armOut h₃) (p.support_dropUntil_subset_support _ (armRight h₂))

/-- In a tree without a tripod of arm length h+1, every vertex lies
    within h edges of any diameter path. -/
theorem near_diameter_of_no_tripod (hT : G.IsTree) {a b : V}
    {p : G.Walk a b} (hp : p.IsPath)
    (diam : ∀ y z, G.dist y z ≤ p.length) (h : ℕ)
    (noTripod : ¬ Nonempty (Tripod G (h+1))) :
    ∀ x, ∃ v ∈ p.support, G.dist x v ≤ h := by
  classical
  intro x
  by_contra! far
  exact noTripod (tripod_of_far_from_diameter hT hp diam x (h+1)
    (fun v hv => Nat.succ_le_of_lt (far v hv)))

#print axioms tripod_of_far_from_diameter
#print axioms near_diameter_of_no_tripod

/-- Append the attaching path to the left part of the original path. -/
theorem PathProjection.left_join [DecidableEq V] {a b x : V} {p : G.Walk a b}
    (hp : p.IsPath) (q : PathProjection p x) :
    ((p.takeUntil q.point q.onPath).append q.arm.reverse).IsPath := by
  classical
  refine append_isPath_of_intersection (hp.takeUntil q.onPath) q.isPath.reverse ?_
  intro v hv hq
  exact q.meet v (by simpa using hq) (p.support_takeUntil_subset_support _ hv)

/-- Append the attaching path to the reversed right part of the original path. -/
theorem PathProjection.right_join [DecidableEq V] {a b x : V} {p : G.Walk a b}
    (hp : p.IsPath) (q : PathProjection p x) :
    ((p.dropUntil q.point q.onPath).reverse.append q.arm.reverse).IsPath := by
  classical
  refine append_isPath_of_intersection (hp.dropUntil q.onPath).reverse q.isPath.reverse ?_
  intro v hv hq
  exact q.meet v (by simpa using hq) (p.support_dropUntil_subset_support q.onPath (by simpa using hv))

/-- The attaching path and its base path have disjoint edge sets. -/
theorem PathProjection.spine_edges_disjoint {a b x : V} {p : G.Walk a b}
    (q : PathProjection p x) : p.edges.Disjoint q.arm.edges := q.edges_disjoint

/-- Attaching paths with distinct projections have disjoint edge sets. -/
theorem PathProjection.distinct_arms_edges_disjoint {a b x y : V} {p : G.Walk a b}
    (tree : G.IsTree) (hp : p.IsPath) (q : PathProjection p x) (s : PathProjection p y)
    (distinct : q.point ≠ s.point) : q.arm.edges.Disjoint s.arm.edges :=
  disjoint_edges_if_paths_meet_once _ _ (fun _ _ hq hs _ _ =>
    (List.disjoint_left.mp (arm_disjoint_of_projection_ne tree hp q s distinct) hq hs).elim)

end GraphBurning
