import BurningHomogeneousPieces

namespace GraphBurning.IntegerStar

open SimpleGraph Finset GraphBurningProbe RootedLimb
variable {V : Type*} {G : SimpleGraph V}

theorem usedBefore_arms (w : ℕ → ℕ) (n : ℕ) :
    usedBefore (fun j => w j+1) n = usedBefore w n+n := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih]; omega

theorem usedBefore_lower (w : ℕ → ℕ) (b n : ℕ) (enough : ∀ j<n, b ≤ w j) :
    b*n ≤ usedBefore w n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := ih (fun j hj => enough j (by omega))
    have room := enough n (by omega)
    rw [usedBefore_succ,Nat.mul_succ]
    omega

/-- Omitting the auxiliary blocks in the first a rows saves at least
two labels per omitted row. Every later row still supplies two labels. -/
theorem omitted_bounds (w : ℕ → ℕ) (a n : ℕ) (enough : ∀ j<n, 2 ≤ w j) :
    let width := fun j => if j<a then 0 else w j
    usedBefore width n+2*min a n ≤ usedBefore w n ∧ 2*(n-a) ≤ usedBefore width n := by
  let width := fun j => if j<a then 0 else w j
  change usedBefore width n+2*min a n ≤ usedBefore w n ∧ 2*(n-a) ≤ usedBefore width n
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨saved,growth⟩ := ih (fun j hj => enough j (by omega))
    have h := enough n (by omega)
    simp only [usedBefore_succ]
    by_cases before : n<a
    · simp only [width,if_pos before,Nat.add_zero] at *
      omega
    · simp only [width,if_neg before] at *
      omega

/-- Assemble row certificates on a covering family of vertex sets. -/
theorem burns_of_piece_rows (conn : G.Connected) {q M low start : ℕ} (width : ℕ → ℕ)
    (part : ℕ → Set V) (covers : ∀ x, ∃ i : Fin q, x ∈ part i)
    (early : Fin low → V) (lowRoom : low ≤ start) (room : start+usedBefore width q+q ≤ M)
    (rows : ∀ i<q, ∃ c : V, ∃ aux : Fin (width i) → V, ∀ x ∈ part i,
      (∃ k : Fin low, G.dist (early k) x ≤ k.val) ∨ G.dist c x ≤ M-(i+1) ∨
        ∃ j, G.dist (aux j) x ≤ start+usedBefore width i+j.val) : BurnsWithin G M := by
  have chosen (i : Fin q) := rows i i.isLt
  choose main aux hit using chosen
  apply burns_of_rows conn width lowRoom room early main aux
  intro x
  obtain ⟨i,h⟩ := covers x
  rcases hit i x h with top | rest
  · exact Or.inl top
  · exact Or.inr ⟨i,rest⟩

/-- Homogeneous pieces with positive arm excess. There are M+a arms
in total and every limb has at most M−a edges. The first a main balls
cover their pieces alone. All auxiliary balls have distinct labels
strictly below the main labels. -/
theorem burns_homogeneous_positive (conn : G.Connected) (P : ℕ → HubPiece G) {q M a : ℕ}
    (apos : 0<a) (aq : a≤q)
    (covers : ∀ x, ∃ i : Fin q, x ∈ (P i).support)
    (many : ∀ i<q, 2 ≤ (P i).extra)
    (arms : usedBefore (fun i => (P i).extra+1) q = M+a)
    (size : ∀ i<q, (P i).bounded (M-a))
    (minimum : ∀ i<q, (P i).minimumFirst) : BurnsWithin G M := by
  let w := fun i => (P i).extra
  let width := fun i => if i<a then 0 else w i
  have total : usedBefore w q+q=M+a := (usedBefore_arms w q).symm.trans arms
  have count := usedBefore_lower w 2 q many
  obtain ⟨saved,_⟩ := omitted_bounds w a q many
  change usedBefore width q+2*min a q ≤ usedBefore w q at saved
  rw [min_eq_left aq] at saved
  refine burns_of_piece_rows conn width (fun i => (P i).support) covers (low := 0) Fin.elim0
    (start := 1) (by omega) (by omega) ?_
  intro i hi
  by_cases early : i<a
  · have hub := (P i).hub_covers (size i hi) (show M-a ≤ M-(i+1) by omega)
    exact ⟨(P i).hub,fun _ => (P i).hub,fun x hx => Or.inr (Or.inl (hub x hx))⟩
  · obtain ⟨_,growth⟩ := omitted_bounds w a i (fun j hj => many j (by omega))
    change 2*(i-a) ≤ usedBefore width i at growth
    have cover := (P i).row conn (R := M-(i+1)) (b := 1+usedBefore width i) (minimum i hi)
      (size i hi) (by omega) (by omega)
    have eq : width i = (P i).extra := by simp [width,w,early]
    rw [eq]
    obtain ⟨c,centers,hit⟩ := cover
    exact ⟨c,centers,fun x hx => Or.inr (hit x hx)⟩

/-- Homogeneous pieces with negative arm excess. There are M−d arms
and each has at most M+d edges. Label zero repairs one vertex of the
first piece, while the nonzero auxiliary labels begin at d. -/
theorem burns_homogeneous_negative (conn : G.Connected) (P : ℕ → HubPiece G) {q M d : ℕ}
    (dpos : 0<d) (qpos : 0<q)
    (covers : ∀ x, ∃ i : Fin q, x ∈ (P i).support)
    (many : ∀ i<q, 2 ≤ (P i).extra)
    (arms : usedBefore (fun i => (P i).extra+1) q+d = M)
    (size : ∀ i<q, (P i).bounded (M+d))
    (minimum : ∀ i<q, (P i).minimumFirst) : BurnsWithin G M := by
  let w := fun i => (P i).extra
  have total : usedBefore w q+q+d=M := by rwa [← usedBefore_arms]
  have count := usedBefore_lower w 2 q many
  obtain ⟨z,c₀,aux₀,first⟩ := (P 0).repaired_row conn (R := M-(0+1)) (b := d)
    (minimum 0 qpos) (size 0 qpos) (by omega) (by have h := many 0 qpos; omega) (by omega) (by omega)
  refine burns_of_piece_rows conn w (fun i => (P i).support) covers (low := 1) (fun _ => z)
    (start := d) (by omega) (by omega) ?_
  intro i hi
  by_cases initial : i=0
  · subst i
    refine ⟨c₀,aux₀,fun x hx => ?_⟩
    rcases first x hx with rfl | h
    · exact Or.inl ⟨0,by simp⟩
    · exact Or.inr (by simpa using h)
  · have grow := usedBefore_lower w 2 i (fun j hj => many j (by omega))
    obtain ⟨c,aux,hit⟩ := (P i).row conn (R := M-(i+1)) (b := d+usedBefore w i)
      (minimum i hi) (size i hi) (by omega) (by omega)
    exact ⟨c,aux,fun x hx => Or.inr (hit x hx)⟩

end GraphBurning.IntegerStar
