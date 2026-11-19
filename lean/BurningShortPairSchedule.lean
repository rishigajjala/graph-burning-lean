import BurningShortPairRow

namespace GraphBurning.IntegerStar

open SimpleGraph Finset GraphBurningProbe
variable {V : Type*} {G : SimpleGraph V}

private def blockWidth (w : ℕ → ℕ) (N e i : ℕ) :=
  if i<N then w i-1 else if i<N+e then 0 else w (i-e)

private theorem block_prefix (w : ℕ → ℕ) {q N e : ℕ} (Nq : N≤q) (many : ∀ i<q, 2≤w i)
    (j : ℕ) : usedBefore (blockWidth w N e) j+min N j = usedBefore w (j-min e (j-N)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [usedBefore_succ]
    by_cases early : j<N
    · have lo : j-min e (j-N)=j := by omega
      have hi : j+1-min e (j+1-N)=j+1 := by omega
      rw [lo] at ih
      rw [hi,usedBefore_succ]
      have bound := many j (by omega)
      simp only [blockWidth,if_pos early]
      omega
    by_cases idle : j<N+e
    · have eq : j+1-min e (j+1-N)=j-min e (j-N) := by omega
      rw [eq]
      simp only [blockWidth,if_neg early,if_pos idle,Nat.add_zero]
      omega
    · have lo : j-min e (j-N)=j-e := by omega
      have hi : j+1-min e (j+1-N)=(j-e)+1 := by omega
      rw [lo] at ih
      rw [hi,usedBefore_succ]
      simp only [blockWidth,if_neg early,if_neg idle]
      omega

/-- Assign the main balls and all auxiliary balls in the short-pair
case, including e exceptional balls interposed between the initial and
later main ranks. Of the first N short pairs, A use their main ball
alone. The next N−A use small auxiliary labels beginning at U. The
equalities also allow a deficit, with A=0 and U positive. -/
theorem burns_short_pair_schedule (conn : G.Connected) (S X : ℕ → Set V) (w : ℕ → ℕ)
    {q M A U N e : ℕ} (AN : A≤N) (Nq : N≤q) (many : ∀ i<q, 2≤w i)
    (arms : usedBefore (fun i => w i+1) q+e+U=M+A)
    (covers : ∀ x, (∃ i : Fin q, x∈S i) ∨ ∃ j : Fin e, x∈X j)
    (alone : ∀ i<A, RowCover G (S i) (M-(i+1)) (U+N-A+i) (w i-1))
    (pair : ∀ l : Fin (N-A), PairRow G (S (A+l.val)) (M-(A+l.val+1)) (U+l.val)
      (U+N-A+(A+l.val)) (w (A+l.val)-1))
    (exceptions : ∀ k<e, ∃ c : V, ∀ x∈X k, G.dist c x ≤ M-(N+k+1))
    (regular : ∀ (i : ℕ), i < q → N ≤ i → ∃ t,
      RegularAt G (S i) (w i) M (i+e+1) t ∧ 3*t+A+e+1 ≤ U+i) : BurnsWithin G M := by
  classical
  let width := blockWidth w N e
  let start := U+N-A
  let pieces := fun i => if i<N then S i else if i<N+e then X (i-N) else S (i-e)
  have order := usedBefore_arms w q
  have pref (j : ℕ) : usedBefore width j+min N j=usedBefore w (j-min e (j-N)) :=
    block_prefix w Nq many j
  have exactCount := pref (q+e)
  have minQ : min N (q+e)=N := by omega
  have qEq : q+e-min e (q+e-N)=q := by omega
  rw [minQ,qEq] at exactCount
  have coverAll (x : V) : ∃ i : Fin (q+e), x ∈ pieces i := by
    rcases covers x with ⟨i,hi⟩ | ⟨k,hk⟩
    · by_cases early : i.val<N
      · exact ⟨⟨i.val,by omega⟩,by simpa [pieces,early] using hi⟩
      · refine ⟨⟨i.val+e,by omega⟩,?_⟩
        have after : ¬i.val+e<N := by omega
        have after' : ¬i.val+e<N+e := by omega
        simpa [pieces,after,after'] using hi
    · refine ⟨⟨N+k.val,by omega⟩,?_⟩
      have stop : ¬N+k.val<N := by omega
      have idle : N+k.val<N+e := by omega
      simpa [pieces,stop,idle] using hk
  choose pm small aux hit using pair
  let lab (l : Fin (N-A)) : Fin start := ⟨U+l.val,by dsimp [start]; omega⟩
  have labInj : Function.Injective lab := by
    intro j k eq
    have h : U+j.val=U+k.val := congrArg Fin.val eq
    exact Fin.ext (by omega)
  let earlyCenters := Function.extend lab small (fun _ => Classical.choice conn.nonempty)
  have earlyHit (l : Fin (N-A)) : earlyCenters (lab l)=small l := labInj.extend_apply _ _ _
  refine burns_of_piece_rows conn width pieces coverAll earlyCenters le_rfl
    (by dsimp [start]; omega) ?_
  intro j hj
  by_cases first : j<N
  · have hw : width j = w j-1 := by simp [width,blockWidth,first]
    have hs : pieces j=S j := by simp [pieces,first]
    rw [hw,hs]
    have pre := pref j
    rw [show min N j=j by omega,show j-min e (j-N)=j by omega] at pre
    have grow := usedBefore_lower w 2 j (fun i hi => many i (by omega))
    have budget : U+N-A+j ≤ start+usedBefore width j := by dsimp [start]; omega
    by_cases one : j<A
    · obtain ⟨c,centers,cover⟩ := alone j one
      refine ⟨c,centers,fun x hx => Or.inr ?_⟩
      rcases cover x hx with h | ⟨k,h⟩
      · exact Or.inl h
      · exact Or.inr ⟨k,h.trans (by omega)⟩
    · obtain ⟨l,eq⟩ : ∃ l : Fin (N-A), A+l.val=j := ⟨⟨j-A,by omega⟩,by simp; omega⟩
      subst j
      refine ⟨pm l,aux l,fun x hx => ?_⟩
      rcases hit l x hx with main | pairHit | ⟨k,h⟩
      · exact Or.inr (Or.inl main)
      · exact Or.inl ⟨lab l,by rw [earlyHit]; exact pairHit⟩
      · exact Or.inr (Or.inr ⟨k,h.trans (by omega)⟩)
  · by_cases idle : j<N+e
    · have hw : width j=0 := by simp [width,blockWidth,first,idle]
      have hs : pieces j=X (j-N) := by simp [pieces,first,idle]
      rw [hw,hs]
      obtain ⟨c,cover⟩ := exceptions (j-N) (by omega)
      refine ⟨c,Fin.elim0,fun x hx => Or.inr (Or.inl ?_)⟩
      exact (cover x hx).trans (by omega)
    · have hw : width j=w (j-e) := by simp [width,blockWidth,first,idle]
      have hs : pieces j=S (j-e) := by simp [pieces,first,idle]
      rw [hw,hs]
      obtain ⟨t,model,margin⟩ := regular (j-e) (by omega) (by omega)
      have prep := pref j
      rw [show min N j=N by omega,show j-min e (j-N)=j-e by omega] at prep
      have growth := usedBefore_lower w 2 (j-e) (fun i hi => many i (by omega))
      have auxBound : j-e+e+1+3*t ≤ start+usedBefore width j := by dsimp [start]; omega
      obtain ⟨c,centers,h⟩ := model.row conn auxBound
      have eq : j-e+e+1=j+1 := by omega
      rw [eq] at h
      exact ⟨c,centers,fun x hx => Or.inr (h x hx)⟩

end GraphBurning.IntegerStar
