import BurningExceptionalStarSchedule
import BurningPackedStarModels

open SimpleGraph Finset GraphBurning.IntegerStar GraphBurning.GraphStarStability
open GraphBurning.StarExtraction
open scoped Classical

namespace GraphBurning.ExceptionalCover
universe u
variable {V : Type u} [Fintype V] {T : SimpleGraph V}

/-- The two local tests for admitting a piece with p coarse star arms.
Both are measured at scale n, while the covering radius may use a different scale. -/
structure CoarsePacking (T : SimpleGraph V) (n p : ℕ) (ε : ℝ) where
  tips : Finset V
  count : tips.card=p
  length : |(T.edgeSet.ncard:ℝ)/n-p|≤ε
  separated : ∀ x∈tips,∀ y∈tips,x≠y → 2*(1-ε)≤(T.dist x y:ℝ)/n

/-- A local packing produces the actual scheduled coarse star on its
original subtree, including its specified embedding in the larger tree. -/
noncomputable def CoarsePacking.packedStar {W : Type u} {G : SimpleGraph W}
    {n k : ℕ} {ε : ℝ} (h : CoarsePacking T n (k+1) ε) (base : V) (tree : T.IsTree)
    (f : T →g G) (inj : Function.Injective f) (two : 2≤k) (s : Scales ((k:ℝ)+1))
    (mesh : 1/(n:ℝ)≤ε) (tiny : 50*((k:ℝ)+1+1)^2*ε≤s.error) : PackedStar G n :=
  { Vertex := V
    graph := T
    tree := tree
    base := base
    attach := f
    injective := inj
    extra := k
    many := two
    scales := s
    first := h.tips
    count := h.count
    error := ε
    mesh := mesh
    tiny := tiny
    length := by simpa only [←T.coe_edgeFinset,Set.ncard_coe_finset,Nat.cast_add,Nat.cast_one] using h.length
    separation := h.separated }

/-- A uniform upper length bound controls the number of exceptional
balls once their shifted radius is at least half of M. -/
theorem number_le_twice_length_bound (tree : T.IsTree) {H M R : ℕ} (rp : 0<R)
    (large : M≤2*R) (length : T.edgeSet.ncard≤H*M) :
    number T R≤max 1 (2*H) := by
  apply number_bounded tree rp
  exact length.trans ((Nat.mul_le_mul_left H large).trans_eq (by ring))

/-- An original exception, excluded by the coarse star test, has a
uniform positive excess over eM at the actual minimum covering number e.
No interval exclusion is needed when the piece has at least 3M edges. -/
theorem original_exception_gap (tree : T.IsTree) {n M shift B : ℕ} {ε : ℝ}
    (np : 0<n) (nM : n≤M) (closeScale : M≤2*n) (ep : 0<ε) (e1 : ε≤1)
    (width : number T (M-shift) ≤ B)
    (shift_small : (B:ℝ)*shift ≤ ε*n/2)
    (change_small : (B:ℝ)*(M-n:ℕ) ≤ ε*n/2) (long : 3*M≤T.edgeSet.ncard)
    (excluded : ∀ p,3≤p → p≤B → ¬Nonempty (CoarsePacking T n p ε)) :
    (number T (M-shift):ℝ)*M+ε*M/4 ≤ (T.edgeSet.ncard:ℝ) := by
  classical
  let p := number T (M-shift)
  let R := M-shift
  let E : ℝ := T.edgeSet.ncard
  have scale : (M:ℝ)≤2*n := by exact_mod_cast closeScale
  have nM' : (n:ℝ)≤M := by exact_mod_cast nM
  have npos : 0<(n:ℝ) := by exact_mod_cast np
  have large : 3*(M:ℝ)≤E := by dsimp only [E]; exact_mod_cast long
  have tol : ε*M≤M := by simpa only [one_mul] using (mul_le_mul_of_nonneg_right e1 (Nat.cast_nonneg M : (0:ℝ)≤M))
  by_cases three : 3≤p
  · by_contra! cheap
    have pB : (p:ℝ)≤B := by exact_mod_cast width
    have p3 : (3:ℝ) ≤ p := by exact_mod_cast three
    have rd : (M:ℝ)≤R+shift := by exact_mod_cast (show M≤R+shift by dsimp [R]; omega)
    have dr : (p:ℝ)*shift ≤ ε*n/2 :=
      (mul_le_mul_of_nonneg_right pB (Nat.cast_nonneg _)).trans shift_small
    have dn : (p:ℝ)*((M:ℝ)-n)≤ε*n/2 := by
      rw [Nat.cast_sub nM] at change_small
      exact (mul_le_mul_of_nonneg_right pB (sub_nonneg.mpr nM')).trans change_small
    have sr : (shift:ℝ) ≤ ε*n := by
      have one : (1:ℝ)≤p := by linarith
      have h := mul_le_mul_of_nonneg_right one (Nat.cast_nonneg shift : (0:ℝ)≤shift)
      nlinarith [mul_nonneg ep.le npos.le]
    have rad : R ≤ T.edgeSet.ncard := by dsimp [R]; omega
    have pack := number_mul_radius_le_edges tree (R:=R) rad
    have area : (p:ℝ)*R≤E := by dsimp only [p,R,E] at *; exact_mod_cast pack
    have left : -(ε*n)≤E-(p:ℝ)*n := by
      have h := mul_le_mul_of_nonneg_left (nM'.trans rd) (Nat.cast_nonneg p)
      nlinarith [mul_nonneg ep.le npos.le]
    have right : E-(p:ℝ)*n≤ε*n := by
      change E < (p:ℝ)*M+ε*M/4 at cheap
      nlinarith [mul_le_mul_of_nonneg_left scale ep.le]
    obtain ⟨P,card,apart⟩ := exact_packing tree R
    apply excluded p three width
    refine ⟨⟨P,card,abs_le.mpr ⟨?_,?_⟩,?_⟩⟩
    · change -ε ≤ E/n-p
      rw [le_sub_iff_add_le,le_div_iff₀ npos]
      linarith
    · change E/n-p ≤ ε
      rw [sub_le_iff_le_add,div_le_iff₀ npos]
      linarith
    · intro x hx y hy ne
      have h : (2:ℝ)*R≤T.dist x y := by exact_mod_cast (apart x hx y hy ne).le
      apply (le_div_iff₀ npos).mpr
      nlinarith
  · have p2 : (p:ℝ)≤2 := by exact_mod_cast (show p≤2 by omega)
    change (p:ℝ)*M+ε*M/4≤E
    linarith [mul_le_mul_of_nonneg_right p2 (Nat.cast_nonneg M : (0:ℝ)≤M)]

#print axioms CoarsePacking.packedStar
#print axioms original_exception_gap
end GraphBurning.ExceptionalCover
