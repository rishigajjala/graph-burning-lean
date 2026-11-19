import BurningOddSpare
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

namespace GraphBurningProbe

open Finset

/-- Every integer between zero and the sum of the first t positive integers
is the sum of a subset of those integers. Indices start at zero. -/
theorem consecutive_subset_sum (t b : ℕ)
    (hb : b ≤ ∑ j ∈ range t, (j + 1)) :
    ∃ S ⊆ range t, ∑ j ∈ S, (j + 1) = b := by
  induction t generalizing b with
  | zero =>
    simp at hb
    exact ⟨∅, by simp, by simp [hb]⟩
  | succ t ih =>
    rw [sum_range_succ] at hb
    by_cases hsmall : b ≤ ∑ j ∈ range t, (j + 1)
    · obtain ⟨S, hS, heq⟩ := ih b hsmall
      exact ⟨S, hS.trans (range_mono (by omega)), heq⟩
    · have hcount : t ≤ ∑ j ∈ range t, (j + 1) := by
        calc
          t = ∑ _j ∈ range t, 1 := by simp
          _ ≤ _ := sum_le_sum fun j _ => by omega
      obtain ⟨S, hS, heq⟩ := ih (b - (t + 1)) (by omega)
      have ht : t ∉ S := fun h => notMem_range_self (hS h)
      refine ⟨insert t S, ?_, ?_⟩
      · intro j hj
        rcases mem_insert.mp hj with h | h
        · subst j
          simp
        · exact mem_range.mpr (Nat.lt_trans (mem_range.mp (hS h)) (Nat.lt_succ_self t))
      · rw [sum_insert ht, heq]
        omega

/-- Independent switches of sizes 2,4,...,2t can fill every even gap
up to their combined size. -/
theorem even_switch_subset_sum (t b : ℕ)
    (hb : 2 * b ≤ t * (t + 1)) :
    ∃ S ⊆ range t, ∑ j ∈ S, (2 * (j + 1)) = 2 * b := by
  have htri : 2 * (∑ j ∈ range t, (j + 1)) = t * (t + 1) := by
    clear hb
    induction t with
    | zero => simp
    | succ t ih =>
      rw [sum_range_succ]
      nlinarith
  obtain ⟨S, hS, heq⟩ := consecutive_subset_sum t b (by omega)
  exact ⟨S, hS, by rw [← mul_sum, heq]⟩

/-- Assign the labels from m through M-1, each of capacity 2j+1.
Every bin retains at least K units and the residual orders sum to m². -/
theorem bulk_odd_assignment {p K m M : ℕ} (hp : 0 < p) (hm : m ≤ M)
    (hroom : ∀ k, m ≤ k → k < M → p * (K + (2 * k + 1)) ≤ (k + 1)^2)
    (target : Fin p → ℕ) (hK : ∀ i, K ≤ target i)
    (hsum : ∑ i, target i = M^2) :
    ∃ (rem : Fin p → ℕ) (assign : ℕ → Fin p),
      (∀ i, K ≤ rem i) ∧ (∑ i, rem i = m^2) ∧
      ∀ i, rem i + (∑ j ∈ Ico m M, if assign j = i then 2 * j + 1 else 0) = target i := by
  classical
  induction M generalizing target with
  | zero =>
    obtain rfl : m = 0 := by omega
    exact ⟨target, fun _ => ⟨0, hp⟩, hK, hsum, by simp⟩
  | succ k ih =>
    by_cases heq : m = k + 1
    · subst m
      exact ⟨target, fun _ => ⟨0, hp⟩, hK, hsum, by simp⟩
    have hm' : m ≤ k := by omega
    have hle : (∑ _i : Fin p, (K + (2 * k + 1))) ≤ ∑ i, target i := by
      simpa [hsum] using hroom k hm' (by omega)
    have hpos : (univ : Finset (Fin p)).Nonempty := ⟨⟨0, hp⟩, mem_univ _⟩
    obtain ⟨v, _, hv⟩ := exists_le_of_sum_le hpos hle
    let next : Fin p → ℕ := fun i => if i = v then target i - (2 * k + 1) else target i
    have hnext (i : Fin p) : K ≤ next i := by
      by_cases h : i = v
      · subst i
        simp only [next, if_pos rfl]
        omega
      · simpa [next, h] using hK i
    have hpoint (i : Fin p) : next i + (if v = i then 2 * k + 1 else 0) = target i := by
      by_cases h : i = v
      · subst i
        simp [next, Nat.sub_add_cancel (show 2 * k + 1 ≤ target v by omega)]
      · simp [next, h, Ne.symm h]
    have htot : ∑ i, next i = k^2 := by
      have h := calc
        (∑ i, next i) + (2 * k + 1) =
            (∑ i, next i) + (∑ i : Fin p, if v = i then 2 * k + 1 else 0) := by simp
        _ = ∑ i, (next i + (if v = i then 2 * k + 1 else 0)) := (sum_add_distrib ..).symm
        _ = ∑ i, target i := sum_congr rfl (fun i _ => hpoint i)
        _ = (k+1)^2 := hsum
      nlinarith
    obtain ⟨rem, assign, hr, hs, ha⟩ :=
      ih hm' (fun j hj hjk => hroom j hj (by omega)) next hnext htot
    refine ⟨rem, fun j => if j = k then v else assign j, hr, hs, ?_⟩
    intro i
    rw [Nat.Ico_succ_right_eq_insert_Ico hm', sum_insert (by simp)]
    have hinner :
        (∑ j ∈ Ico m k, if (if j = k then v else assign j) = i then 2*j+1 else 0) =
          ∑ j ∈ Ico m k, if assign j = i then 2*j+1 else 0 := by
      apply sum_congr rfl
      intro j hj
      have hne := (mem_Ico.mp hj).2.ne
      simp [hne]
    rw [hinner, add_left_comm, ha]
    simpa [add_comm] using hpoint i


/-- A convenient sufficient condition for the iterative assignment: half
the protected square is enough for the common reserve, and m ≥ 4p. -/
theorem bulk_odd_assignment_of_reserve {p K m M : ℕ} (hp : 0 < p)
    (hm : m ≤ M) (hscale : 4 * p ≤ m) (hbase : 2 * (p * K) ≤ m^2)
    (target : Fin p → ℕ) (hK : ∀ i, K ≤ target i)
    (hsum : ∑ i, target i = M^2) :
    ∃ (rem : Fin p → ℕ) (assign : ℕ → Fin p),
      (∀ i, K ≤ rem i) ∧ (∑ i, rem i = m^2) ∧
      ∀ i, rem i + (∑ j ∈ Ico m M, if assign j = i then 2 * j + 1 else 0) = target i := by
  apply bulk_odd_assignment hp hm _ target hK hsum
  intro k hmk _
  have ha := Nat.mul_le_mul (show m ≤ k + 1 by omega) (show m ≤ k + 1 by omega)
  have hb := Nat.mul_le_mul_right (k + 1) (show 4 * p ≤ k + 1 by omega)
  nlinarith


/-- An index already used rules out at most two starting positions for a pair
of prescribed difference. Indices here run from 1 to m. -/
theorem exists_unused_shift_pair (used : Finset ℕ) {m j : ℕ}
    (hroom : 2 * used.card < m - j) :
    ∃ u, 1 ≤ u ∧ u + j ≤ m ∧ u ∉ used ∧ u + j ∉ used := by
  classical
  let blocked := used ∪ used.image (fun x => x - j)
  have hcount : blocked.card ≤ 2 * used.card := by
    calc
      blocked.card ≤ used.card + (used.image (fun x => x - j)).card := card_union_le .. 
      _ ≤ _ := by have h := card_image_le (s := used) (f := fun x => x - j); omega
  have hnot : ¬ Icc 1 (m - j) ⊆ blocked := by
    intro h
    have hc := card_le_card h
    have hlength : (Icc 1 (m - j)).card = m - j := by simp
    omega
  obtain ⟨u, hu, hgood⟩ := not_subset.mp hnot
  obtain ⟨hu1, hum⟩ := mem_Icc.mp hu
  refine ⟨u, hu1, by omega, fun h => hgood (mem_union_left _ h), ?_⟩
  intro h
  apply hgood
  apply mem_union_right
  exact mem_image.mpr ⟨u+j, h, by omega⟩

/-- Choose an independent pair of indices for each of a finite collection
of requested differences bounded by t. -/
theorem disjoint_shift_pairs_on {ι : Type*} (s : Finset ι)
    (gap : ι → ℕ) {m t : ℕ} (hgap : ∀ i, gap i ≤ t)
    (hsize : 4 * s.card ≤ m - t) :
    ∃ start : ι → ℕ,
      (∀ i ∈ s, 1 ≤ start i ∧ start i + gap i ≤ m) ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
        Disjoint ({start i, start i + gap i} : Finset ℕ)
          {start j, start j + gap j} := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp, by simp⟩
  | @insert a s ha ih =>
    have hnewSize : 4 * (s.card + 1) ≤ m - t := by simpa [ha] using hsize
    obtain ⟨u, hu, hd⟩ := ih (by omega)
    let used := (s.image u) ∪ (s.image fun i => u i + gap i)
    have hused : used.card ≤ 2*s.card := by
      have h₁ := card_image_le (s := s) (f := u)
      have h₂ := card_image_le (s := s) (f := fun i => u i + gap i)
      have h₃ := card_union_le (s.image u) (s.image fun i => u i + gap i)
      change ((s.image u) ∪ (s.image fun i => u i + gap i)).card ≤ _
      omega
    obtain ⟨v, hv₁, hv₂, hv₃, hv₄⟩ :=
      exists_unused_shift_pair used (m := m) (j := gap a) (by have := hgap a; omega)
    have hnew (i) (hi : i ∈ s) :
        Disjoint ({v, v + gap a} : Finset ℕ) {u i, u i + gap i} := by
      apply disjoint_left.mpr
      intro x hx hy
      have hy' : x ∈ used := by
        rcases mem_insert.mp hy with h | h
        · rw [h]
          exact mem_union_left _ (mem_image_of_mem _ hi)
        · rw [mem_singleton.mp h]
          exact mem_union_right _ (mem_image_of_mem _ hi)
      rcases mem_insert.mp hx with h | h
      · exact hv₃ (h ▸ hy')
      · exact hv₄ ((mem_singleton.mp h) ▸ hy')
    let w := fun i => if i = a then v else u i
    refine ⟨w, ?_, ?_⟩
    · intro i hi
      rcases mem_insert.mp hi with h | h
      · subst i
        simpa [w] using And.intro hv₁ hv₂
      · have hne : i ≠ a := fun e => ha (e ▸ h)
        simpa [w, hne] using hu i h
    · intro i hi j hj hij
      by_cases hi' : i = a
      · subst i
        have hj' := Ne.symm hij
        simpa [w, hj'] using hnew j ((mem_insert.mp hj).resolve_left hj')
      · have his := (mem_insert.mp hi).resolve_left hi'
        by_cases hj' : j = a
        · subst j
          simpa [w, hi'] using (hnew i his).symm
        · have hjs := (mem_insert.mp hj).resolve_left hj'
          simpa [w, hi', hj'] using hd i his j hjs hij

/-- For every bin and difference 1,...,t choose two distinct positive
indices at the requested distance, with all pairs disjoint in [1,m].
The capacities of the two associated odd labels differ by twice that distance. -/
theorem disjoint_bin_switches (p t m : ℕ) (hsize : 4 * (p * t) ≤ m - t) :
    ∃ u : Fin p × Fin t → ℕ,
      (∀ z, 1 ≤ u z ∧ u z < u z + (z.2.val + 1) ∧ u z + (z.2.val + 1) ≤ m) ∧
      ∀ z w, z ≠ w →
        Disjoint ({u z, u z + (z.2.val + 1)} : Finset ℕ) {u w, u w + (w.2.val + 1)} := by
  classical
  obtain ⟨u, hu, hd⟩ := disjoint_shift_pairs_on
    (univ : Finset (Fin p × Fin t)) (fun z => z.2.val + 1) (m := m) (t := t)
    (fun z => z.2.isLt) (by simpa using hsize)
  refine ⟨u, ?_, ?_⟩
  · intro z
    obtain ⟨h₁,h₂⟩ := hu z (mem_univ _)
    exact ⟨h₁, by omega, h₂⟩
  · exact fun z w h => hd z (mem_univ _) w (mem_univ _) h


/-- A collection of disjoint switches on the first m positive odd labels. The pair in
column j has index difference j+1 and transfers an even capacity of 2(j+1). -/
structure OddSwitches (p t m : ℕ) where
  low : Fin p × Fin t → ℕ
  bounds : ∀ z, 1 ≤ low z ∧ low z + (z.2.val + 1) ≤ m
  disjoint : ∀ z w, z ≠ w →
    Disjoint ({low z, low z + (z.2.val + 1)} : Finset ℕ) {low w, low w + (w.2.val + 1)}

theorem oddSwitches_nonempty (p t m : ℕ) (h : 4 * (p*t) ≤ m-t) :
    Nonempty (OddSwitches p t m) := by
  obtain ⟨u, hu, hd⟩ := disjoint_bin_switches p t m h
  exact ⟨⟨u, fun z => ⟨(hu z).1, (hu z).2.2⟩, hd⟩⟩

namespace OddSwitches

variable {p t m : ℕ} (S : OddSwitches p t m)

/-- Each switch has a lower index and an upper index. -/
def index (k : (Fin p × Fin t) × Bool) : ℕ :=
  if k.2 then S.low k.1 + (k.1.2.val+1) else S.low k.1

theorem index_mem (k : (Fin p × Fin t) × Bool) :
    S.index k ∈ Icc 1 m := by
  rcases k with ⟨z,b⟩
  obtain ⟨h₁,h₂⟩ := S.bounds z
  cases b <;> simp only [index, Bool.false_eq_true, ↓reduceIte, mem_Icc] <;> omega

theorem index_injective : Function.Injective S.index := by
  intro ⟨z,b⟩ ⟨w,c⟩ h
  by_cases hz : z = w
  · subst w
    cases b <;> cases c <;> simp_all [index]
  · exfalso
    apply (disjoint_left.mp (S.disjoint z w hz))
    · show S.index (z,b) ∈ ({S.low z, S.low z + (z.2.val+1)} : Finset ℕ)
      cases b <;> simp [index]
    · rw [h]
      cases c <;> simp [index]

def labels : Finset ℕ := univ.image S.index

theorem labels_subset : S.labels ⊆ Icc 1 m := by
  intro x hx
  obtain ⟨k, _, rfl⟩ := mem_image.mp hx
  exact S.index_mem k

theorem card_labels : S.labels.card = p*t*2 := by
  rw [labels, card_image_of_injective _ S.index_injective]
  simp

/-- Choose one end of every switch for its bin, leaving the other end with the last bin. -/
def owner (selected : Fin p → Fin t → Bool) (k : (Fin p × Fin t) × Bool) : Fin (p+1) :=
  if k.2 = selected k.1.1 k.1.2 then k.1.1.castSucc else Fin.last p

def baseLoad (i : Fin p) : ℕ := ∑ j : Fin t, (2*S.low (i,j)-1)

theorem switch_sum (selected : Fin p → Fin t → Bool) (i : Fin p) :
    (∑ k : (Fin p × Fin t) × Bool,
      if owner selected k = i.castSucc then 2*S.index k-1 else 0) =
      S.baseLoad i + ∑ j : Fin t, if selected i j then 2*(j.val+1) else 0 := by
  classical
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hdiff : Fin.last p ≠ i.castSucc := (Fin.castSucc_ne_last i).symm
  rw [sum_eq_single i]
  · rw [baseLoad, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    have hj := (S.bounds (i,j)).1
    rw [Fintype.sum_bool]
    cases h : selected i j <;> simp [owner, index, h, hdiff]
    omega
  · intro k _ hne
    apply sum_eq_zero
    intro j _
    rw [Fintype.sum_bool]
    cases h : selected k j <;> simp [owner, h, hdiff, hne]
  · simp

/-- Transfer the prescribed even difference to each nonlast bin independently. -/
theorem switches_fill (gap : Fin p → ℕ)
    (heven : ∀ i, 2 ∣ gap i) (hsize : ∀ i, gap i ≤ t*(t+1)) :
    ∃ selected : Fin p → Fin t → Bool, ∀ i : Fin p,
      (∑ k : (Fin p × Fin t) × Bool,
        if owner selected k = i.castSucc then 2*S.index k-1 else 0) =
      S.baseLoad i + gap i := by
  classical
  have hex (i : Fin p) : ∃ A ⊆ range t, ∑ j ∈ A, 2*(j+1) = gap i := by
    obtain ⟨q,hq⟩ := heven i
    obtain ⟨A, ha, hw⟩ := even_switch_subset_sum t q (by simpa [← hq] using hsize i)
    exact ⟨A, ha, hw.trans hq.symm⟩
  choose A hA hw using hex
  let selected := fun i (j : Fin t) => decide (j.val ∈ A i)
  refine ⟨selected, fun i => ?_⟩
  rw [S.switch_sum, Nat.add_left_cancel_iff]
  calc
    (∑ j : Fin t, if selected i j then 2*(j.val+1) else 0) =
      ∑ j ∈ range t, if j ∈ A i then 2*(j+1) else 0 := by
        simpa [selected] using Fin.sum_univ_eq_sum_range (fun j => if j ∈ A i then 2*(j+1) else 0) t
    _ = ∑ j ∈ A i, 2*(j+1) := by
      rw [← sum_filter]
      congr 1
      ext j
      simp only [mem_filter]
      exact ⟨And.right, fun h => ⟨hA i h, h⟩⟩
    _ = gap i := hw i


def initialLoad (b : Fin (p+1)) : ℕ :=
  ∑ k : (Fin p × Fin t) × Bool,
    if owner (fun _ _ => false) k = b then 2*S.index k-1 else 0

theorem initialLoad_castSucc (i : Fin p) : S.initialLoad i.castSucc = S.baseLoad i := by
  simpa [initialLoad] using S.switch_sum (fun _ _ => false) i

theorem initialLoad_le (b : Fin (p+1)) : S.initialLoad b ≤ 4*m*(p*t) := by
  calc
    S.initialLoad b ≤ ∑ _k : (Fin p × Fin t) × Bool, 2*m := by
      apply sum_le_sum
      intro k _
      have hk := (mem_Icc.mp (S.index_mem k)).2
      split <;> omega
    _ = _ := by simp; nlinarith

theorem sum_initialLoad : ∑ b, S.initialLoad b = ∑ n ∈ S.labels, (2*n-1) := by
  classical
  unfold initialLoad
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, ↓reduceIte]
  rw [labels, sum_image S.index_injective.injOn]

/-- Join the assignment of unused odd labels to an independent choice of
switch orientations. The result describes every nonlast bin exactly. -/
theorem join_spare_assignment (spare : ℕ → Fin (p+1)) (gap : Fin p → ℕ)
    (heven : ∀ i, 2 ∣ gap i) (hsize : ∀ i, gap i ≤ t*(t+1)) :
    ∃ f : ℕ → Fin (p+1), ∀ i : Fin p,
      (∑ n ∈ Icc 1 m, if f n = i.castSucc then 2*n-1 else 0) =
      (∑ n ∈ Icc 1 m \ S.labels, if spare n = i.castSucc then 2*n-1 else 0)
        + (S.initialLoad i.castSucc + gap i) := by
  classical
  obtain ⟨selected, hs⟩ := S.switches_fill gap heven hsize
  let f := Function.extend S.index (owner selected) spare
  refine ⟨f, fun i => ?_⟩
  let weight := fun (n : ℕ) => if f n = i.castSucc then 2*n-1 else 0
  have h1 : (∑ n ∈ Icc 1 m \ S.labels, weight n) =
      (∑ n ∈ Icc 1 m \ S.labels, if spare n = i.castSucc then 2*n-1 else 0) := by
    apply sum_congr rfl
    intro n hn
    have hout := (mem_sdiff.mp hn).2
    have hnpre : ¬∃ a, S.index a = n := by
      rintro ⟨a,rfl⟩
      exact hout (mem_image_of_mem _ (mem_univ _))
    simp [weight, f, Function.extend_apply' _ _ n hnpre]
  have h2 : (∑ n ∈ S.labels, weight n) = S.initialLoad i.castSucc + gap i := by
    rw [S.initialLoad_castSucc, ← hs i, labels, sum_image S.index_injective.injOn]
    apply sum_congr rfl
    intro k _
    simp only [weight, f, S.index_injective.extend_apply]
  change (∑ n ∈ Icc 1 m, weight n) = _
  rw [← sum_sdiff (f := weight) S.labels_subset, h1, h2]

end OddSwitches


/-- Sum of the one-based odd capacities. -/
theorem odd_capacity_Icc (m : ℕ) : (∑ n ∈ Icc 1 m, (2*n-1)) = m^2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hins : Icc 1 (m+1) = insert (m+1) (Icc 1 m) := by
      ext j
      simp only [mem_Icc, mem_insert]
      omega
    rw [hins, sum_insert (by simp), ih]
    have h : 2*(m+1)-1 = 2*m+1 := by omega
    rw [h]
    nlinarith

private theorem odd_range_to_Icc {β : Type*} [DecidableEq β] (m : ℕ)
    (f : ℕ → β) (i : β) :
    (∑ n ∈ range m, if f (n+1) = i then 2*n+1 else 0) =
      ∑ n ∈ Icc 1 m, if f n = i then 2*n-1 else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hins : Icc 1 (m+1) = insert (m+1) (Icc 1 m) := by
      ext j
      simp only [mem_Icc, mem_insert]
      omega
    rw [hins, sum_insert (by simp), sum_range_succ, ih]
    by_cases h : f (m+1)=i <;> simp [h]
    omega

/-- Specifying every nonlast bin and the total fixes the last bin too. -/
private theorem equal_of_castSucc_loads {p : ℕ} {f g : Fin (p+1) → ℕ}
    (h : ∀ i : Fin p, f i.castSucc = g i.castSucc) (hs : ∑ i, f i = ∑ i, g i) :
    ∀ i, f i = g i := by
  have hsum : ∑ i : Fin p, f i.castSucc = ∑ i : Fin p, g i.castSucc :=
    sum_congr rfl (fun i _ => h i)
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc g, hsum] at hs
  exact Fin.lastCases (Nat.add_left_cancel hs) h

/-- It suffices to distribute the ordinary labels with small, even deficits
in the nonlast bins. The reserved pairs fill those deficits exactly. -/
theorem exact_odd_assignment_of_spare (p t m K : ℕ)
    (hswitch : 4 * (p*t) ≤ m-t) (hcount : p+1 + p*t*2 ≤ m)
    (hreserve : 4*m*(p*t) + 2*m*(p+1) ≤ K) (hfill : 4*m ≤ t*(t+1))
    (target : Fin (p+1) → ℕ) (htarget : ∀ i, K ≤ target i) (htotal : ∑ i, target i = m^2)
    (spareAssignment : ∀ (U : Finset ℕ), U ⊆ Icc 1 m → p+1 ≤ U.card →
      ∀ cap : Fin (p+1) → ℕ, (∀ i, 2*m*(p+1) ≤ cap i) →
        (∑ i, cap i = ∑ n ∈ U, (2*n-1)) →
        ∃ (assign : ℕ → Fin (p+1)) (gap : Fin p → ℕ), ∀ i : Fin p,
          2 ∣ gap i ∧ gap i < 4*m ∧
          (∑ u ∈ U, if assign u = i.castSucc then 2*u-1 else 0) + gap i = cap i.castSucc) :
    ∃ f : ℕ → Fin (p+1), ∀ i, (∑ n ∈ range m, if f n = i then 2*n+1 else 0) = target i := by
  classical
  obtain ⟨S⟩ := oddSwitches_nonempty p t m hswitch
  let cap := fun i => target i - S.initialLoad i
  have hcap (i : Fin (p+1)) : 2*m*(p+1) ≤ cap i := by
    have h := S.initialLoad_le i
    have h' := htarget i
    dsimp [cap]
    omega
  have hrestore (i : Fin (p+1)) : cap i + S.initialLoad i = target i := by
    have h := S.initialLoad_le i
    have h' := htarget i
    dsimp [cap]
    omega
  have hsum : ∑ i, cap i + ∑ i, S.initialLoad i = m^2 := by
    rw [← sum_add_distrib, ← htotal]
    exact sum_congr rfl (fun i _ => hrestore i)
  let U := Icc 1 m \ S.labels
  have hU : U ⊆ Icc 1 m := sdiff_subset
  have hUcard : p+1 ≤ U.card := by
    simp only [U, card_sdiff_of_subset S.labels_subset, Nat.card_Icc, S.card_labels]
    omega
  have hUload : ∑ i, cap i = ∑ n ∈ U, (2*n-1) := by
    have hs := sum_sdiff (f := fun n => 2*n-1) S.labels_subset
    rw [odd_capacity_Icc] at hs
    rw [S.sum_initialLoad] at hsum
    dsimp [U]
    omega
  obtain ⟨assign, gap, hg⟩ := spareAssignment U hU hUcard cap hcap hUload
  obtain ⟨f, hf⟩ := S.join_spare_assignment assign gap (fun i => (hg i).1)
    (fun i => ((hg i).2.1.le.trans hfill))
  let load := fun (i : Fin (p+1)) => ∑ n ∈ Icc 1 m, if f n = i then 2*n-1 else 0
  have hpartial (i : Fin p) : load i.castSucc = target i.castSucc := by
    have h₁ := (hg i).2.2
    have h₂ := hrestore i.castSucc
    change (∑ n ∈ Icc 1 m, if f n = i.castSucc then 2*n-1 else 0) = _
    rw [hf]
    dsimp [U] at h₁
    omega
  have hsumload : ∑ i, load i = ∑ i, target i := by
    rw [htotal, ← odd_capacity_Icc]
    simp only [load, sum_comm (s := (univ : Finset (Fin (p+1)))) (t := Icc 1 m),
      sum_ite_eq, mem_univ, ↓reduceIte]
  refine ⟨fun n => f (n+1), fun i => ?_⟩
  rw [odd_range_to_Icc]
  exact equal_of_castSucc_loads hpartial hsumload i

/-- For each fixed positive number of bins, all sufficiently long path orders
of total M² admit a partition of the radii 0,...,M-1 into their exact odd
capacities. The threshold is uniform in M and in the individual orders. -/
theorem long_path_odd_partition (p : ℕ) :
    ∃ L : ℕ, ∀ (M : ℕ) (target : Fin (p+1) → ℕ),
      (∀ i, L ≤ target i) → (∑ i, target i = M^2) →
      ∃ f : ℕ → Fin (p+1), ∀ i, (∑ j ∈ range M, if f j = i then 2*j+1 else 0) = target i := by
  classical
  let a := 100*(p+1)^2
  let m := a^2
  let t := 2*a
  let K := 4*m*(p*t) + 2*m*(p+1)
  have hnums : (4*(p*t) + t ≤ m) ∧ (p+1 + p*t*2 ≤ m) ∧
      (4*m ≤ t*(t+1)) ∧ (4*(p+1) ≤ m) ∧ (2*((p+1)*K) ≤ m^2) := by
    dsimp [a,m,t,K]
    refine ⟨?_,?_,?_,?_,?_⟩ <;> ring_nf <;> omega
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hnums
  refine ⟨max K (m^2), ?_⟩
  intro M target hmin htotal
  have hm : m ≤ M := by
    by_contra! h
    have hsq := Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)
    have hv : target (Fin.last p) ≤ ∑ i, target i :=
      single_le_sum (f := target) (fun i _ => Nat.zero_le _) (mem_univ _)
    have hmax := hmin (Fin.last p)
    omega
  obtain ⟨rem,big,hrem,hsum,hbig⟩ := bulk_odd_assignment_of_reserve
    (p := p+1) (K := K) (by omega) hm h₄ h₅ target
    (fun i => (le_max_left _ _).trans (hmin i)) htotal
  obtain ⟨small,hsmall⟩ := exact_odd_assignment_of_spare p t m K
    (Nat.le_sub_of_add_le h₁) h₂ (by rfl) h₃ rem hrem hsum (approximate_odd_assignment m p)
  let f := fun j => if j < m then small j else big j
  refine ⟨f, fun i => ?_⟩
  let weight := fun j => if f j = i then 2*j+1 else 0
  have hlow : (∑ j ∈ range m, weight j) = rem i := by
    rw [← hsmall i]
    apply sum_congr rfl
    intro j hj
    simp only [weight, f, if_pos (mem_range.mp hj)]
  have hdiff : range M \ range m = Ico m M := by
    ext j
    simp only [mem_sdiff, mem_range, mem_Ico]
    omega
  have hhigh : (∑ j ∈ Ico m M, weight j) = ∑ j ∈ Ico m M, if big j = i then 2*j+1 else 0 := by
    apply sum_congr rfl
    intro j hj
    simp only [weight, f, if_neg (Nat.not_lt.mpr (mem_Ico.mp hj).1)]
  change (∑ j ∈ range M, weight j) = _
  rw [← sum_sdiff (f := weight) (range_mono hm), hdiff, hhigh, hlow, add_comm, hbig]

end GraphBurningProbe
