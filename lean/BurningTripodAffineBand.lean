import BurningTripodSmallHole

open Set MeasureTheory
open GraphBurning.ConcentrationReplacement
open scoped Classical

namespace GraphBurning.TripodGain

abbrev Tile := ℝ → ℝ

def prefixRadius (tiles : List Tile) (n : ℕ) (t : ℝ) : ℝ :=
  ((tiles.take n).map (fun a => a t)).sum

def tileCost (tiles : List Tile) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (tiles.map (fun a => f (a t))).sum

private theorem top_prefix (tiles : List Tile) (t : ℝ) :
    prefixRadius tiles tiles.length t = tileCost tiles id t := by
  simp [prefixRadius,tileCost]

private theorem wrap_prefix (u d : Tile) (tiles : List Tile) {j : ℕ} (hj : j ≤ tiles.length) (t : ℝ) :
    prefixRadius (u :: (tiles ++ [d])) (j+1) t = u t + prefixRadius tiles j t := by
  simp [prefixRadius,List.take_append_of_le_length hj]

private theorem affine_ascending {f : ℝ → ℝ} (int : ∀ a b, IntervalIntegrable f volume a b)
    {a b : ℝ} (lt : a < b) :
    IntervalIntegrable (fun t => f (a+(b-a)*t)) volume 0 1 ∧
      (∫ t in (0:ℝ)..1, f (a+(b-a)*t)) = (primitive f b-primitive f a)/(b-a) := by
  have nz := sub_ne_zero.mpr lt.ne'
  constructor
  · simpa [nz] using ((int a b).comp_add_left a).comp_mul_left (c := b-a)
  · rw [intervalIntegral.integral_comp_add_mul f nz,primitive_sub int]
    simp [div_eq_inv_mul]

private theorem affine_descending {f : ℝ → ℝ} (int : ∀ a b, IntervalIntegrable f volume a b)
    {a b : ℝ} (lt : a < b) :
    IntervalIntegrable (fun t => f (b-(b-a)*t)) volume 0 1 ∧
      (∫ t in (0:ℝ)..1, f (b-(b-a)*t)) = (primitive f b-primitive f a)/(b-a) := by
  have nz := sub_ne_zero.mpr lt.ne'
  constructor
  · simpa [nz] using ((int b a).comp_sub_left b).comp_mul_left (c := b-a)
  · rw [intervalIntegral.integral_comp_sub_mul f nz,primitive_sub int]
    simp [div_eq_inv_mul]

/-- Each realization tiles the same interval. Its expected total radius
cost is uniform on the radius band, and every proper nonempty prefix has
a moving boundary, including for an odd number of tiles. -/
structure AffineBand (s r : ℝ) (tiles : List Tile) : Prop where
  range : ∀ g ∈ tiles, ∀ t ∈ Icc (0:ℝ) 1, s ≤ g t ∧ g t ≤ r
  cont : ∀ g ∈ tiles, Continuous g
  length_eq : ∀ t, tileCost tiles id t = tiles.length*(s+r)/2
  prefix_mono : ∀ j, j ≤ tiles.length → Monotone (prefixRadius tiles j)
  interior : ∀ j, 0 < j → j < tiles.length → StrictMono (prefixRadius tiles j)
  average : ∀ f : ℝ → ℝ, (∀ a b, IntervalIntegrable f volume a b) →
    IntervalIntegrable (tileCost tiles f) volume 0 1 ∧
      (∫ t in (0:ℝ)..1, tileCost tiles f t) =
        tiles.length*((primitive f r-primitive f s)/(r-s))

private def up (s r : ℝ) (t : ℝ) := s+(r-s)*t
private def down (s r : ℝ) (t : ℝ) := r-(r-s)*t

private theorem up_strict {s r : ℝ} (lt : s < r) : StrictMono (up s r) := by
  intro x y xy
  exact add_lt_add_right (mul_lt_mul_of_pos_left xy (sub_pos.mpr lt)) s

private theorem up_range {s r t : ℝ} (lt : s < r) (h : t ∈ Icc (0:ℝ) 1) :
    s ≤ up s r t ∧ up s r t ≤ r := by
  dsimp [up]
  have hb := mul_le_mul_of_nonneg_left h.2 (sub_nonneg.mpr lt.le)
  constructor <;> linarith [mul_nonneg (sub_nonneg.mpr lt.le) h.1]

private theorem down_range {s r t : ℝ} (lt : s < r) (h : t ∈ Icc (0:ℝ) 1) :
    s ≤ down s r t ∧ down s r t ≤ r := by
  dsimp [down]
  have hb := mul_le_mul_of_nonneg_left h.2 (sub_nonneg.mpr lt.le)
  constructor <;> linarith [mul_nonneg (sub_nonneg.mpr lt.le) h.1]

private theorem cost_wrap (u d : Tile) (T : List Tile) (f : ℝ → ℝ) :
    tileCost (u :: (T ++ [d])) f = fun t => f (u t) + tileCost T f t + f (d t) := by
  ext t
  simp [tileCost,add_assoc]

private theorem end_mono {s r : ℝ} {T : List Tile}
    (h : ∀ t, tileCost T id t = T.length*(s+r)/2) : Monotone (prefixRadius T T.length) := by
  intro x y _
  rw [top_prefix,top_prefix,h,h]

/-- Wrap any band in one complementary pair. Positive-slope members
come before negative-slope members, so the outer increasing radius makes
every internal boundary strictly increasing. -/
theorem wrap_band {s r : ℝ} (lt : s < r) {T : List Tile} (B : AffineBand s r T) :
    AffineBand s r (up s r :: (T ++ [down s r])) := by
  let S := up s r :: (T ++ [down s r])
  have len : S.length = T.length+2 := by simp [S]
  have eq (t : ℝ) : tileCost S id t = S.length*(s+r)/2 := by
    rw [len,show tileCost S id = _ from cost_wrap _ _ _ id]
    dsimp only [id]
    rw [B.length_eq]
    simp [up,down]; ring
  have inner {j : ℕ} (pos : 0 < j) (bound : j < S.length) : StrictMono (prefixRadius S j) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    have kbound : k ≤ T.length := by omega
    intro x y xy
    simp only [S,wrap_prefix _ _ _ kbound]
    exact add_lt_add_of_lt_of_le (up_strict lt xy) (B.prefix_mono k kbound xy.le)
  refine ⟨?_,?_,eq,?_,fun j p b => inner p b,?_⟩
  · intro g hg t ht
    simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hg
    rcases hg with rfl|hg|rfl
    · exact up_range lt ht
    · exact B.range _ hg t ht
    · exact down_range lt ht
  · intro g hg
    simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hg
    rcases hg with rfl|hg|rfl
    · unfold up; fun_prop
    · exact B.cont _ hg
    · unfold down; fun_prop
  · intro j hj
    change j ≤ S.length at hj
    rcases lt_or_eq_of_le hj with h|rfl
    · by_cases z : j=0
      · subst j; simp [prefixRadius,Monotone]
      · exact (inner (by omega) h).monotone
    · exact end_mono eq
  · intro f int
    obtain ⟨i₁,h₁⟩ := affine_ascending int lt
    obtain ⟨i₂,h₂⟩ := affine_descending int lt
    obtain ⟨i,h⟩ := B.average f int
    change IntervalIntegrable (fun t => f (up s r t)) volume 0 1 at i₁
    change IntervalIntegrable (fun t => f (down s r t)) volume 0 1 at i₂
    rw [cost_wrap]
    refine ⟨(i₁.add i).add i₂,?_⟩
    rw [intervalIntegral.integral_add (i₁.add i) i₂,intervalIntegral.integral_add i₁ i,h]
    change (∫ t in (0:ℝ)..1, f (s+(r-s)*t)) + _ + (∫ t in (0:ℝ)..1, f (r-(r-s)*t)) = _
    rw [h₁,h₂]
    simp; ring

private theorem empty_band (s r : ℝ) : AffineBand s r [] := by
  refine ⟨by simp,by simp,by simp [tileCost],?_,by simp,?_⟩
  · intro j _; simp [prefixRadius,Monotone]
  · intro f int
    change IntervalIntegrable (fun _ => (0:ℝ)) volume 0 1 ∧ _
    exact ⟨intervalIntegrable_const,by simp [tileCost]⟩

private theorem triple_band {s r : ℝ} (lt : s < r) :
    let m := (s+r)/2
    AffineBand s r [up s m,up m r,down s r] := by
  let m := (s+r)/2
  let T := [up s m,up m r,down s r]
  have sm : s < m := by dsimp [m]; linarith
  have mr : m < r := by dsimp [m]; linarith
  have eq (t : ℝ) : tileCost T id t = T.length*(s+r)/2 := by
    simp [T,tileCost,up,down,m]; ring
  have inner {j : ℕ} (hn : 0 < j) (cap : j < T.length) :
      StrictMono (prefixRadius T j) := by
    change j < 3 at cap
    interval_cases j
    · intro a b hab; simpa [T,prefixRadius] using up_strict sm hab
    · intro a b ab
      simpa [T,prefixRadius] using add_lt_add (up_strict sm ab) (up_strict mr ab)
  refine ⟨?_,?_,eq,?_,fun j hn cap => inner hn cap,?_⟩
  · intro g hg t ht
    change g ∈ T at hg
    simp [T] at hg
    rcases hg with rfl|rfl|rfl
    · obtain ⟨a,b⟩ := up_range sm ht
      exact ⟨a,b.trans mr.le⟩
    · obtain ⟨a,b⟩ := up_range mr ht
      exact ⟨sm.le.trans a,b⟩
    · exact down_range lt ht
  · intro g hg
    change g ∈ T at hg
    simp [T] at hg
    rcases hg with rfl|rfl|rfl
    · unfold up; fun_prop
    · unfold up; fun_prop
    · unfold down; fun_prop
  · intro j hj
    change j ≤ T.length at hj
    obtain h|rfl := lt_or_eq_of_le hj
    · by_cases h0 : j = 0
      · subst j; simp [prefixRadius,Monotone]
      · exact (inner (by omega) h).monotone
    · exact end_mono eq
  · intro f int
    obtain ⟨il,hl⟩ := affine_ascending int sm
    obtain ⟨ih,hh⟩ := affine_ascending int mr
    obtain ⟨id,hd⟩ := affine_descending int lt
    change IntervalIntegrable (tileCost T f) volume 0 1 ∧ _
    have cost_eq : tileCost T f = fun t => f (up s m t)+(f (up m r t)+f (down s r t)) := by
      funext t; simp [T,tileCost]
    rw [cost_eq]
    change IntervalIntegrable (fun t => f (up s m t)+(f (up m r t)+f (down s r t))) volume 0 1 ∧ _
    refine ⟨il.add (ih.add id),?_⟩
    change (∫ t in (0:ℝ)..1, f (s+(m-s)*t)+(f (m+(r-m)*t)+f (r-(r-s)*t))) = _
    rw [intervalIntegral.integral_add il (ih.add id),intervalIntegral.integral_add ih id,hl,hh,hd]
    simp only [List.length_cons,List.length_nil,Nat.reduceAdd,Nat.cast_ofNat]
    have a : m-s = (r-s)/2 := by dsimp [m]; ring
    have b : r-m = (r-s)/2 := by dsimp [m]; ring
    rw [a,b]
    field_simp
    ring

/-- A single uniform parameter produces the entire band tiling, for each
integer tile count m≥2. The odd case shares the parameter between
the half-range triple and all the complementary pairs. -/
theorem affine_band_of_count {s r : ℝ} (lt : s < r) (n : ℕ) (two : 2 ≤ n) :
    ∃ T : List Tile, T.length=n ∧ AffineBand s r T := by
  induction n using Nat.strong_induction_on with
  | h n IH =>
    by_cases eq2 : n=2
    · subst n
      exact ⟨_,rfl,wrap_band lt (empty_band s r)⟩
    by_cases eq3 : n=3
    · subst n
      exact ⟨_,rfl,triple_band lt⟩
    obtain ⟨T,hlen,hT⟩ := IH (n-2) (by omega) (by omega)
    refine ⟨_,?_,wrap_band lt hT⟩
    simp [hlen]; omega

/-- A path longer than two maximum radii supplies a new positive scale
at most half the old one. Its length matches an integer band tiling. -/
theorem next_scale {L r : ℝ} (pos : 0 < r) (long : 2*r < L) :
    ∃ s, 0 < s ∧ s ≤ r/2 ∧ ∃ T : List Tile,
      AffineBand s r T ∧ (T.length : ℝ)*(s+r) = L := by
  let k := Nat.ceil (L/r)
  have kbig : 2 < k := Nat.lt_ceil.mpr (by change (2:ℝ) < L/r; rwa [lt_div_iff₀ pos])
  let n := k-1
  have hn : 2 ≤ n := by dsimp [n]; omega
  have heq : n+1=k := by dsimp [n]; omega
  have nrho : (n:ℝ) < L/r := Nat.lt_ceil.mp (show n < k by omega)
  have rlo := (lt_div_iff₀ pos).mp nrho
  have kcap : L/r ≤ (n:ℝ)+1 := by
    have hk := Nat.le_ceil (L/r)
    change _ ≤ (k:ℝ) at hk
    rw [←heq,Nat.cast_add,Nat.cast_one] at hk
    exact hk
  have rhi := (div_le_iff₀ pos).mp kcap
  let s := L/n-r
  have np : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have sp : 0 < s := by
    dsimp [s]
    apply sub_pos.mpr ((lt_div_iff₀ np).mpr ?_)
    linarith
  have ns : (n:ℝ)*(s+r)=L := by dsimp [s]; field_simp; ring
  have sn : s ≤ r/2 := by
    apply (le_of_mul_le_mul_left ?_ np)
    have extra := mul_le_mul_of_nonneg_right (show 2 ≤ (n:ℝ) by exact_mod_cast hn) pos.le
    linarith only [extra,ns,rhi]
  obtain ⟨T,hlen,hT⟩ := affine_band_of_count (show s < r by linarith) n hn
  exact ⟨s,sp,sn,T,hT,by simpa [hlen] using ns⟩

end GraphBurning.TripodGain
#print axioms GraphBurning.TripodGain.affine_band_of_count
#print axioms GraphBurning.TripodGain.next_scale
