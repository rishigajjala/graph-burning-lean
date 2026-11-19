import BurningTripodPacking

namespace GraphBurning.Tripod
open SimpleGraph Finset
open scoped Classical
variable {V : Type*} {G : SimpleGraph V} {L : ℕ}

private theorem arm_in {S : Set V} {T : Tripod G L} (contained : ∀ e∈T.edgeSet, ∀ x∈e, x∈S)
    {u v : V} (p : G.Walk u v) (edges : p.edgeSet ⊆ T.edgeSet) (hp : 0<p.length) :
    ∀ x∈p.support,x∈S := by
  intro x hx
  obtain ⟨e,he,hx⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil (Walk.not_nil_iff_lt_length.mpr hp)).mp hx
  exact contained e (edges he) x hx

private theorem support_down {S : Set V} {a b : V} (p : G.Walk a b) (inS : ∀ x∈p.support,x∈S)
    {z : S} (inside : z∈(p.induce S inS).support) : z.val∈p.support := by
  simpa [Walk.support_induce] using inside

private theorem length_down {S : Set V} {a b : V} (p : G.Walk a b) (inS : ∀ x∈p.support,x∈S) :
    (p.induce S inS).length=p.length := by
  induction p with
  | nil => rfl
  | cons adj p ih =>
    simp only [Walk.induce_cons,Walk.length_cons]
    rw [ih]

private theorem path_down {S : Set V} {a b : V} (p : G.Walk a b) (simple : p.IsPath)
    (inS : ∀ x∈p.support,x∈S) : (p.induce S inS).IsPath := by
  apply Walk.IsPath.of_map (f := (Embedding.induce S).toHom)
  rw [Walk.map_induce]; exact simple

noncomputable def restrict (T : Tripod G L) (positive : 0<L) (S : Set V)
    (contained : ∀ e∈T.edgeSet, ∀ x∈e, x∈S) : Tripod (G.induce S) L := by
  have h₁ := arm_in contained T.first (fun _ h => Or.inl (Or.inl h)) (by rw [T.first_length]; exact positive)
  have h₂ := arm_in contained T.second (fun _ h => Or.inl (Or.inr h)) (by rw [T.second_length]; exact positive)
  have h₃ := arm_in contained T.third (fun _ h => Or.inr h) (by rw [T.third_length]; exact positive)
  exact
    { center := ⟨T.center,h₁ _ T.first.start_mem_support⟩
      tip₁ := ⟨T.tip₁,h₁ _ T.first.end_mem_support⟩
      tip₂ := ⟨T.tip₂,h₂ _ T.second.end_mem_support⟩
      tip₃ := ⟨T.tip₃,h₃ _ T.third.end_mem_support⟩
      first := T.first.induce S h₁
      second := T.second.induce S h₂
      third := T.third.induce S h₃
      first_path := path_down T.first T.first_path h₁
      second_path := path_down T.second T.second_path h₂
      third_path := path_down T.third T.third_path h₃
      first_length := (length_down _ _).trans T.first_length
      second_length := (length_down _ _).trans T.second_length
      third_length := (length_down _ _).trans T.third_length
      first_second z p q := Subtype.ext (T.first_second z.val (support_down _ _ p) (support_down _ _ q))
      first_third z p q := Subtype.ext (T.first_third z.val (support_down _ _ p) (support_down _ _ q))
      second_third z p q := Subtype.ext (T.second_third z.val (support_down _ _ p) (support_down _ _ q)) }

private theorem edge_down {S : Set V} {a b : V} (p : G.Walk a b) (inS : ∀ x∈p.support,x∈S)
    {e : Sym2 S} (he : e∈(p.induce S inS).edgeSet) : Sym2.map Subtype.val e ∈ p.edgeSet := by
  change e∈(p.induce S inS).edges at he
  change Sym2.map Subtype.val e ∈ p.edges
  induction p with
  | nil => exact (List.not_mem_nil he).elim
  | cons adj p ih =>
    rw [Walk.induce_cons,Walk.edges_cons,List.mem_cons] at he
    rw [Walk.edges_cons,List.mem_cons]
    rcases he with rfl|he
    · exact Or.inl rfl
    · exact Or.inr (ih _ he)

theorem map_restricted_edge (T : Tripod G L) (positive : 0<L) (S : Set V)
    (contained : ∀ e∈T.edgeSet, ∀ x∈e, x∈S) {e : Sym2 S} (he : e ∈ (T.restrict positive S contained).edgeSet) :
    Sym2.map Subtype.val e ∈ T.edgeSet := by
  rcases he with (h|h)|h
  · exact Or.inl (Or.inl (edge_down T.first _ h))
  · exact Or.inl (Or.inr (edge_down T.second _ h))
  · exact Or.inr (edge_down T.third _ h)

end GraphBurning.Tripod
