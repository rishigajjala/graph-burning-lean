import BurningBoundedLeafCover

namespace GraphBurningProbe

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {n : ℕ}

namespace AttachedPathPiece

/-- A path enumerated from its first endpoint, stopped after k vertices. -/
def fromStart (core : Finset V) (conn : (G.induce (↑core : Set V)).Connected)
    (path : Fin n → V) (steps : ∀ i j, i.val+1 = j.val → G.Adj (path i) (path j))
    (root : core) {k : ℕ} (hk : 0 < k) (hkn : k ≤ n)
    (link : G.Adj root.val (path ⟨0,by omega⟩)) : AttachedPathPiece G where
  core := core
  connected := conn
  length := k
  positive := hk
  path := fun i => path ⟨i.val, lt_of_lt_of_le i.isLt hkn⟩
  consecutive := fun _ _ hij => steps _ _ hij
  root := root
  link := link

/-- A path enumerated from its last endpoint back towards its first,
stopped after k vertices. -/
def fromEnd (core : Finset V) (conn : (G.induce (↑core : Set V)).Connected)
    (path : Fin n → V) (steps : ∀ i j, i.val+1 = j.val → G.Adj (path i) (path j))
    (root : core) {k : ℕ} (hk : 0 < k) (hkn : k ≤ n)
    (link : G.Adj root.val (path ⟨n-1,by omega⟩)) : AttachedPathPiece G where
  core := core
  connected := conn
  length := k
  positive := hk
  path := fun i => path ⟨n - 1 - i.val, by have := i.isLt; omega⟩
  consecutive := by
    intro i j hij
    apply SimpleGraph.Adj.symm
    apply steps
    change n - 1 - j.val + 1 = n - 1 - i.val
    have := j.isLt
    omega
  root := root
  link := link

end AttachedPathPiece

/-- Attaching a whole path to a core works at either endpoint. Reversing
its orientation does not change its vertex set or order. -/
theorem whole_attached_path_of_endpoint
    (core : Finset V) (conn : (G.induce (↑core : Set V)).Connected)
    (hn : 0 < n) (path : Fin n → V)
    (steps : ∀ i j, i.val+1 = j.val → G.Adj (path i) (path j))
    (root : core)
    (link : G.Adj root.val (path ⟨0,hn⟩) ∨ G.Adj root.val (path ⟨n-1,by omega⟩)) :
    ∃ P : AttachedPathPiece G, P.core = core ∧ P.length = n ∧
      Set.range P.path = Set.range path := by
  rcases link with hf | hb
  · exact ⟨.fromStart core conn path steps root hn (Nat.le_refl n) hf, rfl, rfl, rfl⟩
  · let P := AttachedPathPiece.fromEnd core conn path steps root hn (Nat.le_refl n) hb
    refine ⟨P, rfl, rfl, ?_⟩
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨⟨n-1-i.val,by omega⟩,rfl⟩
    · rintro ⟨i,rfl⟩
      refine ⟨⟨n-1-i.val,by change n-1-i.val < n; omega⟩, ?_⟩
      apply congrArg path
      apply Fin.ext
      change n-1-(n-1-i.val) = i.val
      have := i.isLt
      omega

/-- Split a path between two cores after its first k vertices. The two
pieces start at the incident cores. If the original path is injective,
their path ranges are disjoint as well. -/
theorem split_attached_path_at
    (A B : Finset V) (ca : (G.induce (↑A : Set V)).Connected)
    (cb : (G.induce (↑B : Set V)).Connected) (a : A) (b : B)
    (path : Fin n → V) (steps : ∀ i j, i.val+1 = j.val → G.Adj (path i) (path j))
    {k : ℕ} (hpos : 0 < k) (hcut : k < n)
    (left : G.Adj a.val (path ⟨0,by omega⟩))
    (right : G.Adj b.val (path ⟨n-1,by omega⟩)) :
    ∃ P Q : AttachedPathPiece G, P.core = A ∧ Q.core = B ∧
      P.length = k ∧ Q.length = n-k ∧
      Set.range P.path ∪ Set.range Q.path = Set.range path ∧
      (Function.Injective path → Disjoint (Set.range P.path) (Set.range Q.path)) := by
  let P := AttachedPathPiece.fromStart A ca path steps a hpos hcut.le left
  let Q := AttachedPathPiece.fromEnd B cb path steps b (k := n-k) (by omega) (by omega) right
  refine ⟨P,Q,rfl,rfl,rfl,rfl,?_,?_⟩
  · ext x
    constructor
    · rintro (⟨i,rfl⟩ | ⟨j,rfl⟩)
      · exact ⟨⟨i.val, by have hi : i.val < k := i.isLt; omega⟩,rfl⟩
      · exact ⟨⟨n-1-j.val,by omega⟩,rfl⟩
    · rintro ⟨i,rfl⟩
      by_cases hi : i.val < k
      · exact Or.inl ⟨⟨i.val,hi⟩,rfl⟩
      · apply Or.inr
        refine ⟨⟨n-1-i.val,by change n-1-i.val < n-k; have := i.isLt; omega⟩, ?_⟩
        apply congrArg path
        apply Fin.ext
        change n-1-(n-1-i.val) = i.val
        have := i.isLt
        omega
  · intro inj
    apply Set.disjoint_left.mpr
    rintro x ⟨i,rfl⟩ ⟨j,hj⟩
    have hi : i.val < k := i.isLt
    have hj' : j.val < n-k := j.isLt
    have eq := congrArg Fin.val (inj hj)
    change n-1-j.val = i.val at eq
    omega

end GraphBurningProbe
