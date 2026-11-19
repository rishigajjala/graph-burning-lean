import BurningUnorderedStarFamily

namespace GraphBurning.StarExtraction

open SimpleGraph Finset GraphBurningProbe GraphBurning.IntegerStar
variable {I V : Type*} {G : SimpleGraph V}

noncomputable def atRank [Nonempty I] {q : ℕ} (e : Fin q ≃ I) (j : ℕ) : I :=
  if h : j<q then e ⟨j,h⟩ else Classical.choice (inferInstance : Nonempty I)

@[simp] theorem atRank_fin [Nonempty I] {q : ℕ} (e : Fin q ≃ I) (j : Fin q) : atRank e j=e j := by
  simp [atRank,j.isLt]

theorem reordered_arms [Fintype I] [Nonempty I] {q : ℕ} (e : Fin q ≃ I) (w : I → ℕ) :
    usedBefore (fun j => w (atRank e j)+1) q = ∑ i, (w i+1) := by
  rw [usedBefore,←Fin.sum_univ_eq_sum_range]
  simpa only [atRank_fin] using e.sum_comp (fun i => w i+1)

theorem order_with_first [Fintype I] (first : I) (eligible : Finset I) (t : I → ℕ)
    {N n C s L : ℕ} (size : Fintype.card I=N+n) (enough : N≤eligible.card) (positive : 0<N)
    (total : ∑ i, t i≤C*n) (small : ∀ i, 6*t i≤n) (space : 6*C+s≤L) :
    ∃ e : Fin (N+n) ≃ I, e ⟨0,by omega⟩=first ∧
      (∀ j : Fin N, 0 < j.val → e (Fin.castAdd n j)∈eligible) ∧
      ∀ j : Fin n, 3*t (e (Fin.natAdd N j))+s ≤ L+j.val := by
  classical
  have kept : N-1 ≤ (eligible.erase first).card := by
    by_cases h : first∈eligible
    · rw [card_erase_of_mem h]; omega
    · rw [erase_eq_of_notMem h]; omega
  obtain ⟨B,sub,bsize⟩ := exists_subset_card_eq kept
  have fresh : first∉B := fun h => (mem_erase.mp (sub h)).1 rfl
  let H := insert first B
  have hsize : H.card=N := by simp [H,card_insert_of_notMem fresh,bsize]; omega
  obtain ⟨ord,head,margin⟩ := order_after_selection H t size hsize.ge total small space
  let image := (univ : Finset (Fin N)).image (fun j => ord (Fin.castAdd n j))
  have covered : image=H := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp hx
      exact head j
    · have inj : Function.Injective (fun j : Fin N => ord (Fin.castAdd n j)) :=
        ord.injective.comp (fun _ _ h => Fin.ext (congrArg (fun k : Fin (N+n) => k.val) h))
      simp [image,card_image_of_injective _ inj,hsize]
  have mem : first∈image := covered ▸ mem_insert_self ..
  obtain ⟨j,_,here⟩ := mem_image.mp mem
  let z : Fin (N+n) := ⟨0,by omega⟩
  let pos := Fin.castAdd n j
  let π := Equiv.swap z pos
  let e := π.trans ord
  have pinned : e z=first := by change ord (π z)=first; simpa [π,pos] using here
  refine ⟨e,pinned,?_,?_⟩
  · intro k positiveK
    let v := Fin.castAdd n k
    have distinct : v≠z := fun h => by have := congrArg Fin.val h; change k.val=0 at this; omega
    have within : (π v).val<N := by
      by_cases eq : v=pos
      · rw [eq,show π pos=z by simp [π]]
        exact positive
      · rw [show π v=v from Equiv.swap_apply_of_ne_of_ne distinct eq]
        exact k.isLt
    have hit : e v∈H := by
      let l : Fin N := ⟨(π v).val,within⟩
      have eq : Fin.castAdd n l=π v := Fin.ext rfl
      change ord (π v)∈H
      simpa only [eq] using head l
    have notFirst : e v≠first := fun eq => distinct (e.injective (eq.trans pinned.symm))
    exact (mem_erase.mp (sub ((mem_insert.mp hit).resolve_left notFirst))).2
  · intro k
    have nk : Fin.natAdd N k≠z := fun h => by have := congrArg Fin.val h; change N+k.val=0 at this; omega
    have nj : Fin.natAdd N k≠pos := fun h => by have := congrArg Fin.val h; change N+k.val=j.val at this; omega
    change 3*t (ord (π (Fin.natAdd N k)))+s ≤ L+k.val
    rw [show π (Fin.natAdd N k) = _ from Equiv.swap_apply_of_ne_of_ne nk nj]
    exact margin k

/-- A sufficiently large unordered supply of actual homogeneous
models settles either nonzero sign of the arm excess. The finite
error estimates choose the tail order. -/
theorem burns_unordered_homogeneous_nonzero [Fintype I] [Nonempty I] (conn : G.Connected)
    (S : I→Set V) (w t : I→ℕ) (eligible : Finset I) {N n M a d C : ℕ}
    (size : Fintype.card I=N+n) (enough : N≤eligible.card) (start : 0<N) (aN : a≤N)
    (sign : (0<a ∧ d=0) ∨ (a=0 ∧ 0<d)) (many : ∀ i, 2≤w i)
    (count : (∑ i, (w i+1))+d=M+a) (every : ∀ x, ∃ i, x∈S i)
    (hom : ∀ i∈eligible, HomogeneousAt G (S i) (w i) (M+d-a))
    (model : ∀ i, UnrankedRegular G (S i) (w i) M (t i))
    (rank : ∀ i, 2*(N+n)+2*t i≤M)
    (total : ∑ i, t i≤C*n) (small : ∀ i, 6*t i≤n) (space : 6*C+(2*a+1)≤N) :
    BurnsWithin G M := by
  classical
  obtain ⟨e,initial,tail⟩ := order_after_selection eligible t size enough total small space
  let pick := atRank e
  have reach (x : V) : ∃ i : Fin (N+n), x∈S (pick i) := by
    obtain ⟨i,hi⟩ := every x
    exact ⟨e.symm i,by simpa [pick] using hi⟩
  have front (j : ℕ) (hj : j<N) := hom (e (Fin.castAdd n ⟨j,hj⟩)) (initial ⟨j,hj⟩)
  have same (j : ℕ) (hj : j<N) : e (Fin.castAdd n ⟨j,hj⟩)=pick j := (atRank_fin e _).symm
  have prefixHom (j : ℕ) (hj : j<N) : HomogeneousAt G (S (pick j)) (w (pick j)) (M+d-a) := by
    rw [←same j hj]
    exact front j hj
  have later (i : ℕ) (hi : i<N+n) (late : N ≤ i) :
      RegularAt G (S (pick i)) (w (pick i)) M (i+1) (t (pick i)) ∧ 3*t (pick i)+(2*a+1) ≤ i := by
    let k : Fin n := ⟨i-N,by omega⟩
    have pos : (Fin.natAdd N k).val=i := by dsimp [k]; omega
    have eq : pick i=e (Fin.natAdd N k) := by rw [←pos]; exact atRank_fin e _
    obtain ⟨P,width,sub,reg⟩ := model (pick i)
    have bound := tail k
    rw [←eq] at bound
    exact ⟨⟨P,width,sub,reg,by have h := rank (pick i); omega⟩,by change N+k.val=i at pos; omega⟩
  have sum := reordered_arms e w
  rcases sign with ⟨apos,rfl⟩ | ⟨rfl,dpos⟩
  · apply burns_mixed_positive conn (fun j => S (pick j)) (fun j => w (pick j)) apos
      (show a≤N+n by omega) reach (fun _ _ => many _) (by simpa [pick] using sum.trans (by simpa using count)) _ _
    · intro j hj
      have inRange : j<N := by omega
      simpa using prefixHom j inRange
    · intro i hi ha
      by_cases h : i<N
      · exact Or.inl (by simpa using prefixHom i h)
      · obtain ⟨reg,bound⟩ := later i hi (by omega)
        exact Or.inr ⟨_,reg,by omega⟩
  · apply burns_mixed_negative conn (fun j => S (pick j)) (fun j => w (pick j)) dpos
      (show 0<N+n by omega) reach (fun _ _ => many _) (by dsimp [pick]; rw [sum]; simpa using count) _ _
    · simpa using prefixHom 0 start
    · intro i hi pos
      by_cases h : i<N
      · exact Or.inl (by simpa using prefixHom i h)
      · obtain ⟨reg,bound⟩ := later i hi (by omega)
        exact Or.inr ⟨_,reg,by omega⟩

end GraphBurning.StarExtraction
