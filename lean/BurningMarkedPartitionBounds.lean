import BurningMarkedPartition

namespace GraphBurning.TripodPartition
open SimpleGraph Finset
open scoped Classical
universe u v
variable {W : Type u} {H : SimpleGraph W} {I : Type v} {L : ℕ} {allow : I → Set (Sym2 W)}

noncomputable def markedCount (ps : List (Piece H I L allow)) := (ps.filter (fun P => 0<P.marks)).length

theorem Piece.edges_subset (P : Piece H I L allow) : (P.edges : Set (Sym2 W)) ⊆ H.edgeSet := by
  intro e he
  obtain ⟨f,hf,rfl⟩ := mem_image.mp he
  induction f using Sym2.inductionOn with
  | _ x y => exact P.embed.map_adj (P.G.mem_edgeFinset.mp hf)

theorem Partition.edge_disjoint [Fintype W] {a k : ℕ} {ps : List (Piece H I L allow)}
    (p : Partition a H.edgeFinset.card k H.edgeFinset ps) :
    ps.Pairwise (fun P Q => Disjoint P.edges Q.edges) := by
  let all := ps.flatMap (fun P => P.edges.toList)
  have same : all.toFinset=H.edgeFinset := by
    ext e
    simp only [all,List.mem_toFinset,List.mem_flatMap,Finset.mem_toList]
    refine ⟨?_,p.covered e⟩
    rintro ⟨P,_,he⟩
    exact H.mem_edgeFinset.mpr (P.edges_subset he)
  have len : all.length=H.edgeFinset.card := by
    simpa only [all,List.length_flatMap,Finset.length_toList,Piece.edge_card] using p.totals
  have nodup : all.Nodup :=
    Multiset.coe_nodup.mp <| (Multiset.toFinset_card_eq_card_iff_nodup (m:=(all : Multiset _))).mp (by
      change all.toFinset.card=all.length
      rw [same,len])
  have raw := (List.nodup_flatMap.mp nodup).2
  apply raw.imp
  intro x y apart
  exact disjoint_left.mpr (fun e ex ey => List.disjoint_left.mp apart (Finset.mem_toList.mpr ex) (Finset.mem_toList.mpr ey))

theorem Partition.count_bounds {a n k : ℕ} {E : Finset (Sym2 W)} {ps : List (Piece H I L allow)} (p : Partition a n k E ps) :
    a*ps.length≤n ∧ (k-ps.length)*(3*L) ≤ (5*a)*markedCount ps := by
  have counts (l : List (Piece H I L allow)) (ok : ∀ P∈l,a≤P.size ∧ P.size≤5*a) :
      a*l.length≤(l.map Piece.size).sum ∧ (l.map Piece.marks).sum*(3*L)≤(5*a)*markedCount l := by
    induction l with
    | nil => simp [markedCount]
    | cons h t ih =>
      have hs := ok h List.mem_cons_self
      obtain ⟨sm,m⟩ := ih (fun P hp => ok P (List.mem_cons_of_mem _ hp))
      have cap := h.mark_capacity.trans hs.2
      constructor
      · simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.mul_succ]; omega
      · by_cases live : 0<h.marks
        · simp only [markedCount,List.filter_cons,decide_eq_true_eq,live,if_true,List.length_cons,
            List.map_cons,List.sum_cons,Nat.add_mul,Nat.mul_succ]
          change _ ≤ (5*a)*markedCount t+5*a
          omega
        · have zero : h.marks=0 := by omega
          simpa [markedCount,live,zero] using m
  obtain ⟨small,cap⟩ := counts ps p.bounds
  exact ⟨small.trans_eq p.totals, (Nat.mul_le_mul_right (3*L) (Nat.sub_le_iff_le_add.mpr p.retained)).trans cap⟩

/-- The manuscript's positive fraction is obtained with the improved piece size bound 5H. -/
theorem Partition.scaled_marked_count {n k P h : ℕ} {E : Finset (Sym2 W)} {ps : List (Piece H I L allow)}
    (part : Partition (h*P) n k E ps) (scale : 0<P) (hpos : 0<h) (budget : n ≤ 2*P*P)
    {c δ : ℝ} (many : c*(P : ℝ) ≤ k) (arms : δ*(P:ℝ) ≤ L) (delta : 0≤δ) (room : 2 ≤ c*(h:ℝ)) :
    ((c-2/(h:ℝ))*δ/(2*(h:ℝ)))*(P:ℝ) ≤ markedCount ps := by
  obtain ⟨small,cap⟩ := part.count_bounds
  have hp : (0:ℝ)<P := by exact_mod_cast scale
  have hh : (0:ℝ)<h := by exact_mod_cast hpos
  have cuts0 : (h:ℝ)*P*ps.length ≤ 2*P*P := by exact_mod_cast small.trans budget
  have cuts : (ps.length:ℝ) ≤ 2/(h:ℝ)*P := by
    have eqn : ((h:ℝ)*ps.length)*P ≤ (2*(P:ℝ))*P := by simpa only [mul_right_comm] using cuts0
    have b := le_of_mul_le_mul_right eqn hp
    apply (le_of_mul_le_mul_left (a:=(h:ℝ)))
    · calc _ ≤ 2*(P:ℝ) := b
           _ = _ := by field_simp
    · exact hh
  have nonneg : 0 ≤ c-2/(h:ℝ) := sub_nonneg.mpr ((div_le_iff₀ hh).mpr room)
  have loss : (k:ℝ)-(ps.length:ℝ) ≤ ((k-ps.length:ℕ):ℝ) := by
    by_cases h : ps.length≤k
    · rw [Nat.cast_sub h]
    · rw [Nat.sub_eq_zero_of_le (by omega : k≤ps.length)]
      have : (k:ℝ) ≤ ps.length := by exact_mod_cast (show k≤ps.length by omega)
      simp; linarith
  have lower : (c-2/(h:ℝ))*P ≤ ((k-ps.length:ℕ):ℝ) := by nlinarith
  have orig : ((k-ps.length:ℕ):ℝ)*(3*(L:ℝ)) ≤ (5*((h:ℝ)*P))*(markedCount ps:ℝ) := by exact_mod_cast cap
  have push := (mul_le_mul lower (show 3*(δ*(P:ℝ)) ≤ 3*L by linarith) (by positivity) (by positivity)).trans orig
  have end1 : (3*((c-2/(h:ℝ))*δ*P))*P ≤ (5*(h:ℝ)*(markedCount ps:ℝ))*P := by
    calc
      _ = ((c-2/(h:ℝ))*P)*(3*(δ*P)) := by ring
      _ ≤ (5*((h:ℝ)*P))*(markedCount ps:ℝ) := push
      _ = _ := by ring
  have reduced := le_of_mul_le_mul_right end1 hp
  have mid : 0≤(c-2/(h:ℝ))*δ*P := by positivity
  have finish : (c-2/(h:ℝ))*δ*P ≤ 2*(h:ℝ)*(markedCount ps:ℝ) := by
    nlinarith [mul_nonneg hh.le (Nat.cast_nonneg (markedCount ps) : (0:ℝ) ≤ _)]
  calc
    _ = ((c-2/(h:ℝ))*δ*P)/(2*(h:ℝ)) := by ring
    _ ≤ _ := (div_le_iff₀ (by positivity)).mpr (by nlinarith)

end GraphBurning.TripodPartition
