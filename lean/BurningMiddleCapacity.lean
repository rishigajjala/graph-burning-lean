import BurningIntervalTourCover
import BurningIntervalGroups
import BurningSpineCoverTools

namespace GraphBurning.IntervalCover

open SimpleGraph Finset GraphBurningProbe

theorem odd_capacity {lo hi : ℕ} (order : lo≤hi) :
    (∑ r∈Ico lo hi,(2*r+1))+lo^2=hi^2 := by
  induction hi,order using Nat.le_induction with
  | base => simp
  | succ hi ord ih =>
    rw [sum_Ico_succ_top ord]
    nlinarith [ih]

/-- The middle label interval loses at most 2M units of path capacity
for every exceptional radius or offset of the low block. -/
theorem middle_capacity {M p q e L m : ℕ} (width : 2*q≤p) (missing : p+m=M)
    (room : L+p+e≤M) :
    m*(M+(p-2*q)) ≤ (∑ r∈Ico (L+(p-q)) (M-(q+e)),(2*r+1))+2*M*(L+e) := by
  let lo := L+(p-q)
  let hi := M-(q+e)
  have h : lo≤hi := by dsimp [lo,hi]; omega
  have exactCap := odd_capacity h
  have loEq : lo+q=L+p := by dsimp [lo]; omega
  have hiEq : hi+q+e=M := by dsimp [hi]; omega
  have loLe : lo≤M := by omega
  have hiLe : hi≤M := by omega
  change _≤(∑ r∈Ico lo hi,(2*r+1))+_
  have loss₁ : L*(lo+(p-q))≤2*M*L := by
    have t := Nat.mul_le_mul_left L (show lo+(p-q)≤2*M by omega)
    simpa [Nat.mul_comm] using t
  have loss₂ : e*((M-q)+hi)≤2*M*e := by
    have t := Nat.mul_le_mul_left e (show (M-q)+hi≤2*M by omega)
    simpa [Nat.mul_comm] using t
  have orig : m*(M+(p-2*q))+(p-q)^2=(M-q)^2 := by
    have x : M-q=(p-q)+m := by omega
    have y : M+(p-2*q)=2*(p-q)+m := by omega
    rw [x,y]; ring
  have ldiff : lo^2=(p-q)^2+L*(lo+(p-q)) := by dsimp [lo]; ring
  have hdiff : (M-q)^2=hi^2+e*((M-q)+hi) := by
    have x : M-q=hi+e := by omega
    rw [x]; ring
  rw [Nat.mul_add (2*M) L e]; omega

/-- Cover the entire collection of interval pieces with distinct
radii from the specified finset. Each row can lose one ball to
rounding its last segment. -/
theorem cover_intervals {I V : Type*} [Fintype I] {G : SimpleGraph V} (conn : G.Connected)
    {A : I→Type*} [∀ i,Fintype (A i)] (T : ∀ i,SimpleGraph (A i)) (tree : ∀ i,(T i).IsTree)
    (f : ∀ i,T i →g G) (a b : ∀ i,A i) (h : I→ℕ)
    (thin : ∀ i,(T i).edgeSet.ncard≤(T i).dist (a i) (b i)+h i)
    (S : Finset ℕ) (cap : ℕ) (large : ∀ r∈S,2*r+1≤cap)
    (total : (∑ i,((T i).edgeSet.ncard+h i+1+cap))≤∑ r∈S,(2*r+1)) :
    ∃ c : ℕ→V,∀ i x,∃ r∈S,G.dist (c r) (f i x)≤r := by
  classical
  obtain ⟨F,covers,pairs⟩ := groups_for_targets univ (fun i => (T i).edgeSet.ncard+h i+1)
    (fun r => 2*r+1) cap S large total
  choose center hit using fun i => interval_piece_cover (tree i) (a i) (b i) (h i) (thin i)
    (F i) (covers i (mem_univ _)).2
  let Slot := (i : I) × (F i : Type _)
  let label (z : Slot) := z.2.val
  let point (z : Slot) := f z.1 (center z.1 z.2)
  have distinct : Function.Injective label := by
    rintro ⟨i,r⟩ ⟨j,s⟩ eq
    change r.val=s.val at eq
    have e : i=j := by
      by_contra ne
      exact Finset.disjoint_left.mp (pairs i (mem_univ _) j (mem_univ _) ne) r.property (eq ▸ s.property)
    subst j
    exact congrArg (Sigma.mk i) (Subtype.ext eq)
  let c := Function.extend label point (fun _ => Classical.choice conn.nonempty)
  refine ⟨c,fun i x => ?_⟩
  obtain ⟨r,hr⟩ := hit i x
  let z : Slot := ⟨i,r⟩
  refine ⟨label z,(covers i (mem_univ _)).1 r.property,?_⟩
  rw [show c (label z)=point z from distinct.extend_apply ..]
  obtain ⟨p,hp⟩ := ((tree i).connected (center i r) x).exists_walk_length_eq_dist
  exact (SimpleGraph.dist_le (p.map (f i))).trans ((p.length_map _).trans hp ▸ hr)

end GraphBurning.IntervalCover
