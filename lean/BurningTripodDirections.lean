import BurningTripodPacking
import BurningBranchSubtrees

namespace GraphBurning.TripodPartition
open SimpleGraph Finset
open scoped Classical

private theorem bounded_subsum {K : Type*} (S : Finset K) (w : K → ℕ) (a b : ℕ) (ha : 0<a)
    (bound : ∀ k∈S,w k≤b) (enough : a ≤ ∑ k∈S,w k) :
    ∃ C⊆S, a ≤ ∑ k∈C,w k ∧ (∑ k∈C,w k)<a+b := by
  induction S using Finset.induction_on with
  | empty => simp at enough; omega
  | @insert k S fresh ih =>
    rw [sum_insert fresh] at enough
    by_cases rest : a ≤ ∑ k∈S,w k
    · obtain ⟨C,sub,low,high⟩ := ih (fun k hk => bound k (mem_insert_of_mem hk)) rest
      exact ⟨C,sub.trans (subset_insert _ _),low,high⟩
    · have h := bound k (mem_insert_self ..)
      exact ⟨insert k S,subset_rfl,by rwa [sum_insert fresh],by rw [sum_insert fresh]; omega⟩

/-- Group all child directions carrying the same marked tripod. Every nonempty
group has at most three members, while unmarked directions are singletons. -/
theorem choose_directions {V I : Type*} [Fintype V] {G : SimpleGraph V} {L : ℕ}
    (mark : I → Tripod G L) (apart : ∀ i j, i ≠ j → Disjoint (mark i).edgeSet (mark j).edgeSet)
    (v : V) (D : Finset V) (w : V → ℕ) (a : ℕ) (ha : 0<a)
    (bound : ∀ u∈D,w u≤a) (enough : a ≤ ∑ u∈D,w u) :
    ∃ U⊆D, a ≤ ∑ u∈U,w u ∧ (∑ u∈U,w u)<4*a ∧
      ∀ i u, u∈U → s(v,u)∈(mark i).edgeSet → ∀ t∈D, s(v,t)∈(mark i).edgeSet → t∈U := by
  let key (u : V) : I ⊕ V := if h : ∃ i, s(v,u)∈(mark i).edgeSet then .inl h.choose else .inr u
  have known (u : V) (i : I) (hit : s(v,u)∈(mark i).edgeSet) : key u=.inl i := by
    have h : ∃ j, s(v,u)∈(mark j).edgeSet := ⟨i,hit⟩
    have eq : h.choose=i := by
      by_contra ne
      exact Set.disjoint_left.mp (apart _ _ ne) h.choose_spec hit
    simp [key,h,eq]
  let fiber (k : I ⊕ V) := D.filter (fun u => key u=k)
  have three (k : I ⊕ V) : (fiber k).card≤3 := by
    cases k with
    | inl i =>
      let f (u : ↥(fiber (.inl i))) : ↥((mark i).incidentEdges v) := ⟨s(v,u.val),by
        refine ⟨?_,Sym2.mem_mk_left _ _⟩
        have eq := (mem_filter.mp u.prop).2
        change key u.val=.inl i at eq
        by_cases h : ∃ j, s(v,u.val)∈(mark j).edgeSet
        · have e := (known u.val h.choose h.choose_spec).symm.trans eq
          have eqn : h.choose=i := Sum.inl.inj e
          exact (congrArg (fun j => s(v,u.val)∈(mark j).edgeSet) eqn).mp h.choose_spec
        · simp [key,h] at eq⟩
      have inj : Function.Injective f := by
        intro x y eq
        have he : s(v,x.val)=s(v,y.val) := congrArg Subtype.val eq
        rcases Sym2.eq_iff.mp he with same|swap
        · exact Subtype.ext same.2
        · exact Subtype.ext (swap.2.trans swap.1)
      have card := Nat.card_le_card_of_injective f inj
      simpa only [Nat.card_coe_set_eq,Nat.card_eq_finsetCard] using card.trans ((mark i).incidentEdges_ncard_le_three v)
    | inr u =>
      have small : fiber (.inr u) ⊆ {u} := by
        intro x hx
        have eq := (mem_filter.mp hx).2
        change key x=.inr u at eq
        by_cases h : ∃ j, s(v,x)∈(mark j).edgeSet
        · simp [key,h] at eq
        · simpa [key,h] using eq
      have h := card_le_card small
      simpa using h.trans (by simp : ({u} : Finset V).card ≤ 3)
  let keys := D.image key
  let W (k : I ⊕ V) := ∑ u ∈ fiber k,w u
  have small (k : I ⊕ V) : W k≤3*a := calc
    _ ≤ ∑ _u ∈ fiber k,a := sum_le_sum (fun u hu => bound _ (mem_filter.mp hu).1)
    _ = (fiber k).card*a := by simp
    _ ≤ _ := Nat.mul_le_mul_right a (three k)
  have total : ∑ k∈keys,W k = ∑ u∈D,w u :=
    sum_fiberwise_of_maps_to (fun u hu => mem_image_of_mem key hu) w
  obtain ⟨C,hC,lo,hi⟩ := bounded_subsum keys W a (3*a) ha (fun k _ => small k) (total ▸ enough)
  let U := D.filter (fun u => key u∈C)
  have used : (∑ k∈C,W k)=∑ u∈U,w u := by
    have h := sum_fiberwise_of_maps_to (s:=U) (t:=C) (g:=key) (fun u hu => (mem_filter.mp hu).2) w
    rw [←h]
    apply sum_congr rfl
    intro k hk
    change ∑ u∈fiber k,w u = ∑ u∈U.filter (fun x => key x=k),w u
    apply sum_congr _ (fun _ _ => rfl)
    ext u
    simp [fiber,U,and_assoc]
    grind
  refine ⟨U,filter_subset _ _,used ▸ lo,by rw [←used]; omega,?_⟩
  intro i u hu hit t ht hit'
  have kk := (mem_filter.mp hu).2
  change key u∈C at kk
  exact mem_filter.mpr ⟨ht,((known t i hit').trans (known u i hit).symm) ▸ kk⟩

end GraphBurning.TripodPartition
