import BurningOuterStarLabels
import BurningIntervalSurplus

namespace GraphBurning.IntervalCover

open SimpleGraph Finset GraphBurningProbe GraphBurning.IntegerStar GraphBurning.ExceptionalCover
universe u
variable {V : Type u} {G : SimpleGraph V}

/-- A finite tree partition into regular stars, interval pieces and a
bounded exceptional family either admits an M-round burning schedule
or has at most a constant number of missing arms. The threshold
depends only on the density, total length error and label offsets. -/
theorem burns_or_arm_lower {I J B : Type*} [Fintype I] [Nonempty I] [Fintype J] [Fintype B]
    (conn : G.Connected) (P : I→NearPiece G) (t : I→ℕ)
    {A : B→Type*} [∀ b,Fintype (A b)] (U : ∀ b,SimpleGraph (A b))
    (trees : ∀ b,(U b).IsTree) (f : ∀ b,U b →g G)
    {H : J→Type*} [∀ j,Fintype (H j)] (T : ∀ j,SimpleGraph (H j))
    (tree : ∀ j,(T j).IsTree) (g : ∀ j,T j →g G) (a b : ∀ j,H j)
    {M q p e u L C D K : ℕ} (positive : 0<M) (size : Fintype.card I=q)
    (arms : ∑ i,((P i).extra+1)=p) (many : ∀ i,2≤(P i).extra)
    (regular : ∀ i,(P i).regular M (t i)) (sumError : ∑ i,t i≤C*q) (maxError : ∀ i,6*t i≤q)
    (rank : ∀ i,2*(e+q)+2*t i≤M) (offset : 6*C+(e+1)≤L)
    (exceptions : ∑ j,number (U j) (M-u)=e) (highRoom : e≤u)
    (all : ∀ x,((∃ i,x∈(P i).support) ∨ (∃ j y,f j y=x)) ∨ ∃ j y,g j y=x)
    (density : M≤D*p) (long : ∀ j,24*D*M≤(T j).edgeSet.ncard)
    (thin : ∀ j,(T j).edgeSet.ncard≤(T j).dist (a j) (b j)+M)
    (outside : p≤M → (∑ j,(T j).edgeSet.ncard)≤(M-p+K)*M) :
    BurnsWithin G M ∨ M≤p+missingLimit (3*D) K (L+e) := by
  classical
  by_cases bounded : M≤p+missingLimit (3*D) K (L+e)
  · exact Or.inr bounded
  apply Or.inl
  let m := M-p
  have mEq : p+m=M := by dsimp [m]; omega
  have gap : missingLimit (3*D) K (L+e)<m := by omega
  have room : L+p+e≤M := by unfold missingLimit at gap; omega
  have three : 3*q≤p := by
    have h := sum_le_sum (s := (univ : Finset I)) (fun i _ => show 3≤(P i).extra+1 by have := many i; omega)
    rw [sum_const,card_univ,size,nsmul_eq_mul,arms] at h
    simpa [Nat.mul_comm] using h
  have enough : M≤3*D*(p-2*q) := calc
    _ ≤ D*p := density
    _ ≤ D*(3*(p-2*q)) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring
  let S := Ico (L+(p-q)) (M-(q+e))
  have budget := enough_middle_capacity positive (by omega : 2*q≤p) mEq enough gap
    (fun j => (T j).edgeSet.ncard) (fun _ => M) (outside (by omega))
    (fun j => (show 8*(3*D)*M=24*D*M by ring) ▸ long j) (fun _ => le_rfl)
  have cap (r : ℕ) (hr : r∈S) : 2*r+1≤2*M := by have h := (mem_Ico.mp hr).2; omega
  obtain ⟨ci,hitI⟩ := cover_intervals conn T tree g a b (fun _ => M) thin S (2*M) cap budget
  obtain ⟨co,hitO⟩ := outside_star_labels conn P t U trees f size arms many regular sumError maxError
    rank offset exceptions highRoom room
  let c (r : Fin M) := if r.val∈S then ci r.val else co r.val
  refine ⟨c,fun x => ?_⟩
  rcases all x with sites|⟨j,y,rfl⟩
  · obtain ⟨r,rm,ro,hit⟩ := hitO x sites
    exact ⟨⟨r,rm⟩,by simpa [c,show r∉S from ro] using hit⟩
  · obtain ⟨r,rs,hit⟩ := hitI j y
    have rm : r<M := by have h := (mem_Ico.mp rs).2; omega
    exact ⟨⟨r,rm⟩,by simpa [c,rs] using hit⟩

end GraphBurning.IntervalCover
