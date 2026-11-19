import BurningUnorderedStarFamily
import BurningMiddleCapacity

namespace GraphBurning.IntervalCover

open SimpleGraph Finset GraphBurningProbe GraphBurning.IntegerStar GraphBurning.ExceptionalCover GraphBurning.StarExtraction
universe u
variable {V : Type u} {G : SimpleGraph V}

/-- Assign distinct main and auxiliary labels to the regular stars
and the very largest labels to the exceptional pieces. The entire
middle interval of labels remains available for the interval pieces. -/
theorem outside_star_labels {I J : Type*} [Fintype I] [Nonempty I] [Fintype J]
    (conn : G.Connected) (P : I→NearPiece G) (t : I→ℕ)
    {A : J→Type*} [∀ j,Fintype (A j)] (U : ∀ j,SimpleGraph (A j))
    (trees : ∀ j,(U j).IsTree) (f : ∀ j,U j →g G)
    {M q p e u L C : ℕ} (size : Fintype.card I=q) (arms : ∑ i,((P i).extra+1)=p)
    (many : ∀ i,2≤(P i).extra) (model : ∀ i,(P i).regular M (t i))
    (sumError : ∑ i,t i≤C*q) (maxError : ∀ i,6*t i≤q)
    (rank : ∀ i,2*(e+q)+2*t i≤M) (offset : 6*C+(e+1)≤L)
    (exceptions : ∑ j,number (U j) (M-u)=e) (highRoom : e≤u) (room : L+p+e≤M) :
    ∃ c : ℕ→V, ∀ x, (∃ i,x∈(P i).support) ∨ (∃ j y,f j y=x) →
      ∃ r,r<M ∧ r∉Ico (L+(p-q)) (M-(q+e)) ∧ G.dist (c r) x≤r := by
  classical
  let order := (Fintype.equivFinOfCardEq size).symm
  obtain ⟨π,low⟩ := order_errors (fun i => t (order i)) (by rwa [order.sum_comp]) (fun i => maxError _) offset
  let ord := π.trans order
  let pick (j : ℕ) := if h : j<q then ord ⟨j,h⟩ else Classical.choice (inferInstance : Nonempty I)
  have chosen (i : Fin q) : pick i=ord i := by simp [pick,i.isLt]
  let w (j : ℕ) := (P (pick j)).extra
  have width : usedBefore w q+q=p := by
    rw [←usedBefore_arms,usedBefore,←Fin.sum_univ_eq_sum_range]
    simp only [w,chosen]
    exact (ord.sum_comp (fun j => (P j).extra+1)).trans arms
  have lower (i : ℕ) : 2*i≤usedBefore w i :=
    usedBefore_lower w 2 i (fun j hj => many _)
  have row (i : Fin q) : RowCover G (P (pick i)).support (M-(e+i.val+1)) (L+usedBefore w i) (w i) := by
    apply (P (pick i)).row conn (model _)
    · have rr := rank (pick i)
      have ii := i.isLt
      omega
    · have rr := low i
      change 3*t (ord i)+(e+1)≤L+i.val at rr
      rw [←chosen] at rr
      have prefBound := lower i.val
      omega
  choose main aux hit using row
  obtain ⟨X,covered,high⟩ := exceptional_blocks U trees f (M := M) (N := 0) (u := u) exceptions (by omega)
  choose ex eHit using fun j : Fin e => high j.val j.isLt
  let Aux := (i : Fin q) × Fin (w i)
  let lowLab (a : Aux) := L+usedBefore w a.1+a.2.val
  have stop (a : Aux) : lowLab a<L+(p-q) := by
    have mono := usedBefore_mono w (show a.1.val+1≤q by omega)
    rw [usedBefore_succ] at mono
    have ja := a.2.isLt
    dsimp [lowLab]; omega
  have ordered (a b : Aux) (le : a.1.val<b.1.val) : lowLab a<lowLab b := by
    have mono := usedBefore_mono w (show a.1.val+1≤b.1.val by omega)
    rw [usedBefore_succ] at mono
    have ja := a.2.isLt
    dsimp [lowLab]; omega
  have li : Function.Injective lowLab := by
    rintro ⟨i,x⟩ ⟨j,y⟩ eq
    have same : i=j := by
      apply Fin.ext
      rcases lt_trichotomy i.val j.val with h|h|h
      · exact ((ordered ⟨i,x⟩ ⟨j,y⟩ h).ne eq).elim
      · exact h
      · exact ((ordered ⟨j,y⟩ ⟨i,x⟩ h).ne eq.symm).elim
    subst j
    exact congrArg (Sigma.mk i) (Fin.ext (by simpa [lowLab] using eq))
  let Hi := Fin e ⊕ Fin q
  let rankLab : Hi→ℕ := Sum.elim (fun j : Fin e => j.val) (fun i : Fin q => e+i.val)
  have ranks (s : Hi) : rankLab s<e+q := by
    cases s with
    | inl j => change j.val<e+q; omega
    | inr i => change e+i.val<e+q; omega
  have ri : Function.Injective rankLab := by
    intro s u eq
    rcases s with j|i <;> rcases u with j'|i' <;> simp only [rankLab,Sum.elim_inl,Sum.elim_inr] at eq
    · exact congrArg Sum.inl (Fin.ext eq)
    · have := j.isLt; omega
    · have := j'.isLt; omega
    · exact congrArg Sum.inr (Fin.ext (by omega))
  let label : Hi ⊕ Aux→ℕ := Sum.elim (fun s => M-(rankLab s+1)) lowLab
  let point : Hi ⊕ Aux→V := Sum.elim (Sum.elim ex main) (fun a => aux a.1 a.2)
  have room' : L+(p-q)≤M-(q+e) := by omega
  have highVal (s : Hi) : M-(q+e)≤M-(rankLab s+1) ∧ M-(rankLab s+1)<M := by have := ranks s; omega
  have good (s : Hi ⊕ Aux) : label s<M ∧ label s∉Ico (L+(p-q)) (M-(q+e)) := by
    rcases s with h|a
    · exact ⟨(highVal h).2,fun z => (not_lt_of_ge (highVal h).1) (mem_Ico.mp z).2⟩
    · exact ⟨(stop a).trans_le (by omega),fun z => (not_le_of_gt (stop a)) (mem_Ico.mp z).1⟩
  have inj : Function.Injective label := by
    intro s z eq
    rcases s with h|a <;> rcases z with h'|a' <;> simp only [label,Sum.elim_inl,Sum.elim_inr] at eq
    · exact congrArg Sum.inl (ri (by have := ranks h; have := ranks h'; omega))
    · have := (highVal h).1; have := stop a'; omega
    · have := (highVal h').1; have := stop a; omega
    · exact congrArg Sum.inr (li eq)
  let c := Function.extend label point (fun _ => Classical.choice conn.nonempty)
  have done (s : Hi ⊕ Aux) (x : V) (hit : G.dist (point s) x≤label s) :
      ∃ r,r<M ∧ r∉Ico (L+(p-q)) (M-(q+e)) ∧ G.dist (c r) x≤r :=
    ⟨_,(good s).1,(good s).2,by rw [show c (label s)=point s from inj.extend_apply ..]; exact hit⟩
  refine ⟨c,fun x hx => ?_⟩
  rcases hx with ⟨j,site⟩|⟨j,y,rfl⟩
  · let i := ord.symm j
    have eq : pick i=j := (chosen i).trans (ord.apply_symm_apply j)
    rcases hit i x (eq ▸ site) with h|⟨a,h⟩
    · exact done (.inl (.inr i)) x h
    · exact done (.inr ⟨i,a⟩) x h
  · obtain ⟨i,site⟩ := covered j y
    exact done (.inl (.inl i)) (f j y) (by
      change G.dist (ex i) (f j y)≤M-(i.val+1)
      simpa only [Nat.zero_add] using eHit i _ site)

end GraphBurning.IntervalCover
