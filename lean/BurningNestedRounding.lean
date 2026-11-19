import BurningTwoBalls
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-! Rounding fractional covers of finite incidence systems with nested-row elimination. -/

namespace GraphBurningProbe.FiniteCoverExchange

variable {B : Type*} [Fintype B] [DecidableEq B]

/-- A mass function on the subsets of the finite candidate-ball set. -/
abbrev Weights (B : Type*) := Finset B → ℝ

def expectation (μ : Weights B) (f : Finset B → ℝ) : ℝ :=
  ∑ S, μ S * f S

def IsLaw (μ : Weights B) : Prop :=
  (∀ S, 0 ≤ μ S) ∧ expectation μ (fun _ => 1) = 1

noncomputable def indicator (P : Finset B → Prop) (S : Finset B) : ℝ :=
  open Classical in if P S then 1 else 0

noncomputable def prob (μ : Weights B) (P : Finset B → Prop) : ℝ :=
  expectation μ (indicator P)

def Hits {R : Type*} (covers : B → R → Prop) (x : R) (S : Finset B) : Prop :=
  ∃ b ∈ S, covers b x

private def atom (A : Finset B) (w : ℝ) (S : Finset B) : ℝ :=
  if A = S then w else 0

/-- Move ε mass from each of D,E to the two allocations obtained by transferring b. -/
def exchange (μ : Weights B) (D E : Finset B) (b : B) (ε : ℝ) : Weights B :=
  fun S => μ S - atom D ε S - atom E ε S + atom (D.erase b) ε S + atom (insert b E) ε S

private theorem sum_atom (A : Finset B) (w : ℝ) (f : Finset B → ℝ) :
    (∑ S, atom A w S * f S) = w * f A := by
  classical
  simp [atom, ite_mul]

theorem expectation_exchange (μ : Weights B) (D E : Finset B) (b : B) (ε : ℝ)
    (f : Finset B → ℝ) :
    expectation (exchange μ D E b ε) f =
      expectation μ f + ε * (f (D.erase b) + f (insert b E) - f D - f E) := by
  classical
  simp only [expectation, exchange, add_mul, sub_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, sum_atom]
  ring

theorem exchange_isLaw {μ : Weights B} (hμ : IsLaw μ) {D E : Finset B} {b : B} {ε : ℝ}
    (hne : D ≠ E) (hε : 0 ≤ ε) (hD : ε ≤ μ D) (hE : ε ≤ μ E) :
    IsLaw (exchange μ D E b ε) := by
  constructor
  · intro S
    have base : 0 ≤ μ S - atom D ε S - atom E ε S := by
      by_cases h₁ : D = S
      · subst S
        simpa [atom, Ne.symm hne] using sub_nonneg.mpr hD
      · by_cases h₂ : E = S
        · subst S
          simpa [atom, hne] using sub_nonneg.mpr hE
        · simpa [atom, h₁, h₂] using hμ.1 S
    have ha (A : Finset B) : 0 ≤ atom A ε S := by
      unfold atom
      split <;> simp_all
    exact add_nonneg (add_nonneg base (ha _)) (ha _)
  · rw [expectation_exchange, hμ.2]
    ring

/-- The probability of selecting each individual ball is unchanged. -/
theorem exchange_marginal (μ : Weights B) {D E : Finset B} {b : B} (ε : ℝ)
    (hbD : b ∈ D) (hbE : b ∉ E) (a : B) :
    prob (exchange μ D E b ε) (fun S => a ∈ S) = prob μ (fun S => a ∈ S) := by
  classical
  unfold prob
  rw [expectation_exchange]
  by_cases hab : a = b
  · subst a
    simp [indicator, hbD, hbE]
  · by_cases haD : a ∈ D <;> by_cases haE : a ∈ E <;> simp [indicator, hab, haD, haE]

omit [Fintype B] in
/-- If c remains in the donor and covers the old row whenever b does, the donor
    meets exactly the same old-row requirement after removing b. -/
theorem hits_erase_iff {R : Type*} {covers : B → R → Prop} {y : R} {D : Finset B}
    {b c : B} (hc : c ∈ D) (hcb : c ≠ b) (hdom : covers b y → covers c y) :
    Hits covers y (D.erase b) ↔ Hits covers y D := by
  constructor
  · rintro ⟨a, ha, hy⟩
    exact ⟨a, (Finset.mem_erase.mp ha).2, hy⟩
  · rintro ⟨a, ha, hy⟩
    by_cases h : a = b
    · subst a
      exact ⟨c, Finset.mem_erase.mpr ⟨hcb, hc⟩, hdom hy⟩
    · exact ⟨a, Finset.mem_erase.mpr ⟨h, ha⟩, hy⟩

theorem exchange_old_row_le {R : Type*} {covers : B → R → Prop} {y : R}
    (μ : Weights B) {D E : Finset B} {b c : B} {ε : ℝ} (hε : 0 ≤ ε)
    (hc : c ∈ D) (hcb : c ≠ b) (hdom : covers b y → covers c y) :
    prob μ (Hits covers y) ≤ prob (exchange μ D E b ε) (Hits covers y) := by
  classical
  have hgain : 0 ≤ indicator (Hits covers y) (insert b E) - indicator (Hits covers y) E := by
    by_cases h : Hits covers y E
    · obtain ⟨a, ha, hy⟩ := h
      have hi : Hits covers y (insert b E) := ⟨a, Finset.mem_insert_of_mem ha, hy⟩
      have ho : Hits covers y E := ⟨a, ha, hy⟩
      simp [indicator, hi, ho]
    · simp only [indicator, if_neg h, sub_zero]
      split <;> norm_num
  have heq : indicator (Hits covers y) (D.erase b) = indicator (Hits covers y) D := by
    simp only [indicator, hits_erase_iff hc hcb hdom]
  unfold prob
  rw [expectation_exchange, heq]
  linarith [mul_nonneg hε hgain]

/-- If the donor contains two balls meeting x and the recipient misses x, its
    coverage probability increases by precisely the exchanged mass. -/
theorem exchange_new_row {R : Type*} {covers : B → R → Prop} {x : R}
    (μ : Weights B) {D E : Finset B} {b c : B} (ε : ℝ)
    (hb : b ∈ D) (hc : c ∈ D) (hcb : c ≠ b)
    (hbx : covers b x) (hcx : covers c x) (hE : ¬ Hits covers x E) :
    prob (exchange μ D E b ε) (Hits covers x) = prob μ (Hits covers x) + ε := by
  classical
  have h₁ : Hits covers x D := ⟨b, hb, hbx⟩
  have h₂ : Hits covers x (D.erase b) := ⟨c, Finset.mem_erase.mpr ⟨hcb, hc⟩, hcx⟩
  have h₃ : Hits covers x (insert b E) := ⟨b, Finset.mem_insert_self _ _, hbx⟩
  unfold prob
  rw [expectation_exchange]
  simp [indicator, h₁, h₂, h₃, hE]

/-- One finite nested-row rounding step. A positive amount of mass can be
    transferred without decreasing any earlier row coverage or altering any marginal. -/
theorem improve_row {R : Type*} {covers : B → R → Prop} {old : Set R} {x : R}
    {μ : Weights B} (hμ : IsLaw μ) {D E : Finset B} {b c : B}
    (hD : 0 < μ D) (hE : 0 < μ E) (hb : b ∈ D) (hc : c ∈ D)
    (hcb : c ≠ b) (hbx : covers b x) (hcx : covers c x) (hmiss : ¬ Hits covers x E)
    (hdom : ∀ y ∈ old, covers b y → covers c y) :
    ∃ ν : Weights B, IsLaw ν ∧
      (∀ a, prob ν (fun S => a ∈ S) = prob μ (fun S => a ∈ S)) ∧
      (∀ y ∈ old, prob μ (Hits covers y) ≤ prob ν (Hits covers y)) ∧
      prob μ (Hits covers x) < prob ν (Hits covers x) := by
  let ε := min (μ D) (μ E)
  have hp : 0 < ε := lt_min hD hE
  have hbE : b ∉ E := fun h => hmiss ⟨b, h, hbx⟩
  have hne : D ≠ E := fun h => hbE (h ▸ hb)
  refine ⟨exchange μ D E b ε,
    exchange_isLaw hμ hne hp.le (min_le_left ..) (min_le_right ..),
    exchange_marginal μ ε hb hbE,
    fun y hy => exchange_old_row_le μ hp.le hc hcb (hdom y hy), ?_⟩
  rw [exchange_new_row μ ε hb hc hcb hbx hcx hmiss]
  linarith


/-- Finite additivity for the number of selected balls meeting one row. -/
theorem hit_count_expectation {R : Type*} (covers : B → R → Prop) (x : R) (μ : Weights B)
    [DecidablePred (fun b => covers b x)] :
    expectation μ (fun S => ((S.filter (fun b => covers b x)).card : ℝ)) =
      ∑ b ∈ Finset.univ.filter (fun b => covers b x), prob μ (fun S => b ∈ S) := by
  classical
  unfold expectation prob
  calc
    (∑ S, μ S * ((S.filter (fun b => covers b x)).card : ℝ)) =
        ∑ S, ∑ b ∈ Finset.univ.filter (fun b => covers b x),
          μ S * indicator (fun A => b ∈ A) S := by
      apply Finset.sum_congr rfl
      intro S _
      rw [← Finset.mul_sum]
      congr 1
      have hset : (Finset.univ.filter (fun b : B => covers b x)).filter (fun b => b ∈ S)
          = S.filter (fun b => covers b x) := by ext b; simp [and_comm]
      let U := Finset.univ.filter (fun b : B => covers b x)
      calc
        _ = ((U.filter (fun b => b ∈ S)).card : ℝ) := by rw [← hset]
        _ = ∑ b ∈ U, if b ∈ S then (1 : ℝ) else 0 := Finset.natCast_card_filter _ _
        _ = _ := by
          apply Finset.sum_congr rfl
          intro b _
          by_cases hm : b ∈ S <;> simp [indicator, hm]
    _ = _ := Finset.sum_comm

omit [DecidableEq B] in
/-- Strict failure at x produces a positive-mass recipient which misses x. -/
theorem exists_missed {R : Type*} {covers : B → R → Prop} {x : R}
    {μ : Weights B} (hμ : IsLaw μ) (hx : prob μ (Hits covers x) < 1) :
    ∃ E, 0 < μ E ∧ ¬ Hits covers x E := by
  classical
  by_contra! hn
  have heq : prob μ (Hits covers x) = expectation μ (fun _ => 1) := by
    apply Finset.sum_congr rfl
    intro E _
    by_cases hE : 0 < μ E
    · simp [indicator, hn E hE]
    · have hz : μ E = 0 := le_antisymm (le_of_not_gt hE) (hμ.1 E)
      simp [hz]
  linarith [hμ.2]

/-- If the expected number of selected x-balls exceeds the probability of hitting x,
    some allocation of positive mass contains two distinct x-balls. -/
theorem exists_double {R : Type*} {covers : B → R → Prop} {x : R}
    [DecidablePred (fun b => covers b x)] {μ : Weights B} (hμ : IsLaw μ)
    (hx : prob μ (Hits covers x) <
      expectation μ (fun S => ((S.filter (fun b => covers b x)).card : ℝ))) :
    ∃ D b c, 0 < μ D ∧ b ∈ D ∧ c ∈ D ∧ c ≠ b ∧ covers b x ∧ covers c x := by
  classical
  by_contra! hn
  apply hx.not_ge
  apply Finset.sum_le_sum
  intro S _
  by_cases hp : 0 < μ S
  · apply mul_le_mul_of_nonneg_left _ hp.le
    by_cases hs : Hits covers x S
    · simp only [indicator, if_pos hs]
      exact_mod_cast (Finset.card_le_one.mpr (by
        intro b hb c hc
        obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp hb
        obtain ⟨h₃, h₄⟩ := Finset.mem_filter.mp hc
        by_contra hne
        exact hn S b c hp h₁ h₃ (Ne.symm hne) h₂ h₄) :
          (S.filter (fun b => covers b x)).card ≤ 1)
    · have empty : S.filter (fun b => covers b x) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro b hb
        obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp hb
        exact hs ⟨b, h₁, h₂⟩
      simp [empty, indicator, hs]
  · have hz : μ S = 0 := le_antisymm (le_of_not_gt hp) (hμ.1 S)
    simp [hz]


omit [DecidableEq B] in
private theorem law_weight_le_one {μ : Weights B} (hμ : IsLaw μ) (S : Finset B) :
    μ S ≤ 1 := by
  have hs : ∑ A, μ A = 1 := by simpa [expectation] using hμ.2
  exact (Finset.single_le_sum (fun A _ => hμ.1 A) (Finset.mem_univ S)).trans_eq hs

omit [DecidableEq B] in
private theorem prob_le_one {μ : Weights B} (hμ : IsLaw μ) (P : Finset B → Prop) :
    prob μ P ≤ 1 := by
  calc
    prob μ P ≤ expectation μ (fun _ => 1) := by
      apply Finset.sum_le_sum
      intro S _
      apply mul_le_mul_of_nonneg_left _ (hμ.1 S)
      unfold indicator
      split <;> norm_num
    _ = 1 := hμ.2

omit [DecidableEq B] in
private theorem expectation_continuous (f : Finset B → ℝ) :
    Continuous (fun μ : Weights B => expectation μ f) := by
  unfold expectation
  fun_prop

omit [DecidableEq B] in
/-- Among laws with the original marginals that do at least as well on the old rows,
    one maximizes the probability of hitting the next row. -/
theorem exists_row_maximizer {R : Type*} (covers : B → R → Prop) (old : Set R) (x : R)
    {μ : Weights B} (hμ : IsLaw μ) :
    ∃ ν : Weights B, IsLaw ν ∧
      (∀ b, prob ν (fun S => b ∈ S) = prob μ (fun S => b ∈ S)) ∧
      (∀ y ∈ old, prob μ (Hits covers y) ≤ prob ν (Hits covers y)) ∧
      ∀ τ : Weights B, IsLaw τ →
        (∀ b, prob τ (fun S => b ∈ S) = prob μ (fun S => b ∈ S)) →
        (∀ y ∈ old, prob μ (Hits covers y) ≤ prob τ (Hits covers y)) →
        prob τ (Hits covers x) ≤ prob ν (Hits covers x) := by
  classical
  let K : Set (Weights B) := {ν | IsLaw ν ∧
    (∀ b, prob ν (fun S => b ∈ S) = prob μ (fun S => b ∈ S)) ∧
    (∀ y ∈ old, prob μ (Hits covers y) ≤ prob ν (Hits covers y))}
  have hP (P : Finset B → Prop) : Continuous (fun ν : Weights B => prob ν P) :=
    expectation_continuous _
  have hK : IsClosed K := by
    have rep : K =
        (⋂ S : Finset B, {ν : Weights B | 0 ≤ ν S}) ∩
        {ν | expectation ν (fun _ => 1) = 1} ∩
        (⋂ b : B, {ν : Weights B | prob ν (fun S => b ∈ S) = prob μ (fun S => b ∈ S)}) ∩
        (⋂ y : old, {ν : Weights B | prob μ (Hits covers y.val) ≤ prob ν (Hits covers y.val)}) := by
      ext ν
      simp only [K, IsLaw, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, Subtype.forall]
      tauto
    rw [rep]
    exact (((isClosed_iInter fun S =>
      isClosed_le continuous_const (continuous_apply S)).inter
      (isClosed_eq (expectation_continuous _) continuous_const)).inter
      (isClosed_iInter fun _ => isClosed_eq (hP _) continuous_const)).inter
      (isClosed_iInter fun _ => isClosed_le continuous_const (hP _))
  have compact : IsCompact K :=
    (isCompact_Icc (a := (fun _ : Finset B => (0 : ℝ))) (b := (fun _ => 1))).of_isClosed_subset hK
      (by intro ν hν; exact ⟨hν.1.1, law_weight_le_one hν.1⟩)
  have nonempty : K.Nonempty := ⟨μ, hμ, fun _ => rfl, fun _ _ => le_rfl⟩
  obtain ⟨ν, hν, best⟩ := compact.exists_isMaxOn nonempty (hP (Hits covers x)).continuousOn
  exact ⟨ν, hν.1, hν.2.1, hν.2.2,
    fun τ hl hm ho => isMaxOn_iff.mp best τ ⟨hl, hm, ho⟩⟩

/-- On rows already considered, any two balls meeting the new row have comparable incidence. -/
def NestedAt {R : Type*} (covers : B → R → Prop) (old : Set R) (x : R) : Prop :=
  ∀ b c, covers b x → covers c x →
    (∀ y ∈ old, covers b y → covers c y) ∨ (∀ y ∈ old, covers c y → covers b y)

/-- If the sum of the marginals in the new row is at least one, make its coverage
    certain while preserving all marginals and lower bounds in earlier rows. -/
theorem saturate_row {R : Type*} {covers : B → R → Prop} {old : Set R} {x : R}
    [DecidablePred (fun b => covers b x)] {μ : Weights B} (hμ : IsLaw μ)
    (nested : NestedAt covers old x)
    (hcount : 1 ≤ ∑ b ∈ Finset.univ.filter (fun b => covers b x), prob μ (fun S => b ∈ S)) :
    ∃ ν : Weights B, IsLaw ν ∧
      (∀ b, prob ν (fun S => b ∈ S) = prob μ (fun S => b ∈ S)) ∧
      (∀ y ∈ old, prob μ (Hits covers y) ≤ prob ν (Hits covers y)) ∧
      prob ν (Hits covers x) = 1 := by
  classical
  obtain ⟨ν, hl, hm, ho, best⟩ := exists_row_maximizer covers old x hμ
  refine ⟨ν, hl, hm, ho, ?_⟩
  apply le_antisymm (prob_le_one hl _)
  by_contra! hfail
  obtain ⟨E, hE, hmiss⟩ := exists_missed hl hfail
  have hmean : 1 ≤ expectation ν (fun S => ((S.filter (fun b => covers b x)).card : ℝ)) := by
    rw [hit_count_expectation]
    simpa only [hm] using hcount
  obtain ⟨D, b, c, hD, hb, hc, hne, hbx, hcx⟩ := exists_double hl (hfail.trans_le hmean)
  have impossible {b c : B} (hb : b ∈ D) (hc : c ∈ D) (hne : c ≠ b)
      (hbx : covers b x) (hcx : covers c x) (hdom : ∀ y ∈ old, covers b y → covers c y) :
      False := by
    obtain ⟨τ, hτ, hball, hold, hbetter⟩ :=
      improve_row hl hD hE hb hc hne hbx hcx hmiss hdom
    exact hbetter.not_ge (best τ hτ (fun b => (hball b).trans (hm b))
      (fun y hy => (ho y hy).trans (hold y hy)))
  rcases nested b c hbx hcx with hbc | hcb
  · exact impossible hb hc hne hbx hcx hbc
  · exact impossible hc hb hne.symm hcx hbx hcb


open Classical in
/-- A finite demand set admitting nested-row elimination has a law with the same
    marginals as the given one which covers every demand with probability one. -/
theorem saturate_rows {R : Type*} (covers : B → R → Prop) (rows : Finset R)
    {μ : Weights B} (hμ : IsLaw μ)
    (peel : ∀ S ⊆ rows, S.Nonempty → ∃ x ∈ S, NestedAt covers (↑(S.erase x)) x)
    (counts : ∀ x ∈ rows,
      1 ≤ ∑ b ∈ Finset.univ.filter (fun b => covers b x), prob μ (fun A => b ∈ A)) :
    ∃ ν : Weights B, IsLaw ν ∧
      (∀ b, prob ν (fun A => b ∈ A) = prob μ (fun A => b ∈ A)) ∧
      ∀ x ∈ rows, prob ν (Hits covers x) = 1 := by
  classical
  let claim (S : Finset R) := ∃ ν : Weights B, IsLaw ν ∧
    (∀ b, prob ν (fun A => b ∈ A) = prob μ (fun A => b ∈ A)) ∧
    ∀ x ∈ S, prob ν (Hits covers x) = 1
  suffices h : ∀ S : Finset R, S ⊆ rows → claim S from h rows (fun _ h => h)
  intro S
  induction S using Finset.strongInductionOn
  rename_i S ih
  · intro hsub
    by_cases hs : S.Nonempty
    · obtain ⟨x, hx, nested⟩ := peel S hsub hs
      obtain ⟨η, hη, hm, hrow⟩ :=
        ih (S.erase x) (Finset.erase_ssubset hx) ((Finset.erase_subset ..).trans hsub)
      have hsum := counts x (hsub hx)
      have hcount : 1 ≤ ∑ b ∈ Finset.univ.filter (fun b => covers b x),
          prob η (fun A => b ∈ A) := by simpa only [hm] using hsum
      obtain ⟨ν, hν, hn, ho, hxν⟩ := saturate_row hη nested hcount
      refine ⟨ν, hν, fun b => (hn b).trans (hm b), ?_⟩
      intro y hy
      by_cases he : y = x
      · simpa [he] using hxν
      · have hy' := Finset.mem_erase.mpr ⟨he, hy⟩
        exact le_antisymm (prob_le_one hν _) ((hrow y hy').ge.trans (ho y hy'))
    · refine ⟨μ, hμ, fun _ => rfl, fun x hx => ?_⟩
      exact (hs ⟨x, hx⟩).elim

omit [DecidableEq B] in
/-- A point of positive mass satisfies every event of probability one. -/
theorem holds_on_support {P : Finset B → Prop} {μ : Weights B}
    (hμ : IsLaw μ) (hP : prob μ P = 1) {S : Finset B} (hS : 0 < μ S) : P S := by
  classical
  by_contra hfail
  have pos (A : Finset B) : 0 ≤ μ A * (1 - indicator P A) := by
    apply mul_nonneg (hμ.1 A)
    unfold indicator
    split <;> norm_num
  have eq : (∑ A, μ A * (1 - indicator P A)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    change expectation μ (fun _ => 1) - prob μ P = 0
    rw [hμ.2, hP, sub_self]
  have hle := Finset.single_le_sum (fun A _ => pos A) (Finset.mem_univ S)
  rw [eq] at hle
  exact hS.not_ge (by simpa [indicator, hfail] using hle)


open Classical in
/-- The resulting law is supported on covers of the entire demand set. -/
theorem rounding_from_law {R : Type*} (covers : B → R → Prop) (rows : Finset R)
    {μ : Weights B} (hμ : IsLaw μ)
    (peel : ∀ S ⊆ rows, S.Nonempty → ∃ x ∈ S, NestedAt covers (↑(S.erase x)) x)
    (counts : ∀ x ∈ rows,
      1 ≤ ∑ b ∈ Finset.univ.filter (fun b => covers b x), prob μ (fun A => b ∈ A)) :
    ∃ ν : Weights B, IsLaw ν ∧
      (∀ b, prob ν (fun A => b ∈ A) = prob μ (fun A => b ∈ A)) ∧
      ∀ S, 0 < ν S → ∀ x ∈ rows, Hits covers x S := by
  obtain ⟨ν, hν, hm, hr⟩ := saturate_rows covers rows hμ peel counts
  exact ⟨ν, hν, hm, fun S hS x hx => holds_on_support hν (hr x hx) hS⟩

/-- The law obtained by selecting each candidate independently with its assigned weight. -/
noncomputable def independentLaw (w : B → ℝ) : Weights B :=
  fun S => (∏ b ∈ S, w b) * ∏ b ∈ Sᶜ, (1 - w b)

theorem independent_isLaw {w : B → ℝ} (h₀ : ∀ b, 0 ≤ w b) (h₁ : ∀ b, w b ≤ 1) :
    IsLaw (independentLaw w) := by
  classical
  constructor
  · exact fun S => mul_nonneg (Finset.prod_nonneg fun b _ => h₀ b)
      (Finset.prod_nonneg fun b _ => sub_nonneg.mpr (h₁ b))
  · simpa [expectation, independentLaw] using
      (Fintype.prod_add w (fun b => 1 - w b)).symm

theorem independent_marginal (w : B → ℝ) (b : B) :
    prob (independentLaw w) (fun A => b ∈ A) = w b := by
  classical
  let g (c : B) := if c = b then (0 : ℝ) else 1 - w c
  have prod_one : (∏ c, (w c + g c)) = w b := by
    calc
      _ = w b + g b := Finset.prod_eq_single b (by intros; simp_all [g]) (by simp)
      _ = _ := by simp [g]
  rw [← prod_one, Fintype.prod_add]
  apply Finset.sum_congr rfl
  intro A _
  by_cases hm : b ∈ A
  · have hcomp : (∏ c ∈ Aᶜ, (1 - w c)) = ∏ c ∈ Aᶜ, g c := by
      apply Finset.prod_congr rfl
      intro c hc
      have hne : c ≠ b := fun h => (Finset.mem_compl.mp hc) (h ▸ hm)
      simp [g, hne]
    simp [independentLaw, indicator, hm, hcomp]
  · have hzero : (∏ c ∈ Aᶜ, g c) = 0 :=
      Finset.prod_eq_zero (Finset.mem_compl.mpr hm) (by simp [g])
    simp [indicator, hm, hzero]

open Classical in
/-- A fractional cover of a finite demand set with nested-row elimination is a mixture
    of covers, with each candidate selected with precisely its fractional weight. -/
theorem fractional_cover_rounding {R : Type*} (covers : B → R → Prop) (rows : Finset R)
    (w : B → ℝ) (h₀ : ∀ b, 0 ≤ w b) (h₁ : ∀ b, w b ≤ 1)
    (peel : ∀ S ⊆ rows, S.Nonempty → ∃ x ∈ S, NestedAt covers (↑(S.erase x)) x)
    (feasible : ∀ x ∈ rows, 1 ≤ ∑ b ∈ Finset.univ.filter (fun b => covers b x), w b) :
    ∃ ν : Weights B, IsLaw ν ∧ (∀ b, prob ν (fun A => b ∈ A) = w b) ∧
      ∀ A, 0 < ν A → ∀ x ∈ rows, Hits covers x A := by
  have hc (x : R) (hx : x ∈ rows) : 1 ≤ ∑ b ∈ Finset.univ.filter (fun b => covers b x),
      prob (independentLaw w) (fun A => b ∈ A) := by
    simpa only [independent_marginal] using feasible x hx
  obtain ⟨ν, hν, hm, hrows⟩ :=
    rounding_from_law covers rows (independent_isLaw h₀ h₁) peel hc
  exact ⟨ν, hν, fun b => (hm b).trans (independent_marginal w b), hrows⟩

open Classical in
/-- Every fractional cover of a finite set of tree vertices by a finite family of
    vertex-centered balls is a mixture of covers with the prescribed ball marginals. -/
theorem tree_ball_fractional_cover_rounding {V : Type*} {G : SimpleGraph V}
    (hT : G.IsTree) (rows : Finset V) (center : B → V) (radius : B → ℕ)
    (w : B → ℝ) (h₀ : ∀ b, 0 ≤ w b) (h₁ : ∀ b, w b ≤ 1)
    (feasible : ∀ x ∈ rows,
      1 ≤ ∑ b ∈ Finset.univ.filter (fun b => G.dist (center b) x ≤ radius b), w b) :
    ∃ ν : Weights B, IsLaw ν ∧ (∀ b, prob ν (fun A => b ∈ A) = w b) ∧
      ∀ A, 0 < ν A → ∀ x ∈ rows, ∃ b ∈ A, G.dist (center b) x ≤ radius b := by
  classical
  let covers (b : B) (x : V) := G.dist (center b) x ≤ radius b
  refine fractional_cover_rounding covers rows w h₀ h₁ ?_ ?_
  swap
  · intro x hx
    refine (feasible x hx).trans_eq ?_
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext b
    simp [covers]
  intro S _ hS
  obtain ⟨x, hx, nested⟩ := GraphBurning.exists_demand_with_nested_ball_traces hT S hS
  refine ⟨x, hx, fun b c hb hc => ?_⟩
  rcases nested (center b) (center c) (radius b) (radius c) hb hc with hbc | hcb
  · exact Or.inl fun y hy => hbc y (Finset.mem_of_mem_erase hy)
  · exact Or.inr fun y hy => hcb y (Finset.mem_of_mem_erase hy)

omit [Fintype B] [DecidableEq B] in
/-- Capping each column at one preserves every fractional covering constraint. -/
theorem cap_row (s : Finset B) (w : B → ℝ) (nonneg : ∀ b, 0 ≤ w b)
    (feasible : 1 ≤ ∑ b ∈ s, w b) : 1 ≤ ∑ b ∈ s, min (w b) 1 := by
  classical
  by_cases big : ∃ b ∈ s, 1 ≤ w b
  · obtain ⟨b, hb, hbig⟩ := big
    have bound := Finset.single_le_sum
      (f := fun c => min (w c) 1) (fun c _ => le_min (nonneg c) zero_le_one) hb
    simpa only [min_eq_right hbig] using bound
  · refine feasible.trans_eq (Finset.sum_congr rfl ?_)
    intro b hb
    exact (min_eq_left (le_of_lt (lt_of_not_ge fun h => big ⟨b, hb, h⟩))).symm

open Classical in
/-- For unrestricted nonnegative fractional weights, each marginal of the law
    of tree covers is bounded by its fractional weight. -/
theorem tree_ball_fractional_cover_dominated {V : Type*} {G : SimpleGraph V}
    (hT : G.IsTree) (rows : Finset V) (center : B → V) (radius : B → ℕ)
    (w : B → ℝ) (h₀ : ∀ b, 0 ≤ w b)
    (feasible : ∀ x ∈ rows,
      1 ≤ ∑ b ∈ Finset.univ.filter (fun b => G.dist (center b) x ≤ radius b), w b) :
    ∃ ν : Weights B, IsLaw ν ∧ (∀ b, prob ν (fun A => b ∈ A) ≤ w b) ∧
      ∀ A, 0 < ν A → ∀ x ∈ rows, ∃ b ∈ A, G.dist (center b) x ≤ radius b := by
  obtain ⟨ν, hl, hit, hc⟩ := tree_ball_fractional_cover_rounding hT rows center radius
    (fun b => min (w b) 1) (fun b => le_min (h₀ b) zero_le_one) (fun b => min_le_right ..)
    (fun x hx => cap_row _ w h₀ (feasible x hx))
  exact ⟨ν, hl, fun b => (hit b).le.trans (min_le_left ..), hc⟩

/-- Marginal domination bounds the expected number of chosen candidates in any group. -/
theorem expected_count_le {ν : Weights B} {w : B → ℝ}
    (dom : ∀ b, prob ν (fun S => b ∈ S) ≤ w b) (group : Finset B) :
    expectation ν (fun S => ((S.filter (fun b => b ∈ group)).card : ℝ)) ≤
      ∑ b ∈ group, w b := by
  classical
  calc
    _ = ∑ b ∈ Finset.univ.filter (fun b => b ∈ group), prob ν (fun S => b ∈ S) :=
      hit_count_expectation (fun b (_ : Unit) => b ∈ group) () ν
    _ ≤ ∑ b ∈ Finset.univ.filter (fun b => b ∈ group), w b :=
      Finset.sum_le_sum fun b _ => dom b
    _ = _ := by simp

end GraphBurningProbe.FiniteCoverExchange
