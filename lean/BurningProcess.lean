import SpanningTreeReduction

open SimpleGraph
namespace GraphBurningProbe

universe u
variable {V : Type u} {G : SimpleGraph V}

namespace BurningProcess

/-- Vertices already burning stay lit, and fire travels one edge per round. -/
def spread (G : SimpleGraph V) (B : Set V) : Set V :=
  {y | y∈B ∨ ∃ x∈B,G.Adj x y}

/-- A chronological process starts with no fire. In one round an unburned
vertex is ignited and fire spreads from the previous round's burned set. -/
inductive State (G : SimpleGraph V) : ℕ → Set V → Prop
  | start : State G 0 ∅
  | ignite {t : ℕ} {B : Set V} (prev : State G t B) (x : V) (fresh : x∉B) :
      State G (t+1) (insert x (spread G B))

/-- The process finishes by round k. Once all vertices burn there are
no more ignitions. -/
def FinishesBy (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ t≤k,State G t Set.univ

/-- If the requested ignition is already burning, one may ignite any
still-unburned vertex and keep every vertex the requested step would burn. -/
private theorem next_or_done {t : ℕ} {B : Set V} (run : State G t B) (wanted : V) :
    B=Set.univ ∨ ∃ C,State G (t+1) C ∧ insert wanted (spread G B)⊆C := by
  classical
  by_cases burnt : wanted∈B
  · by_cases done : B=Set.univ
    · exact Or.inl done
    · obtain ⟨x,unburned⟩ : ∃ x,x∉B := by
        by_contra! all
        exact done (Set.eq_univ_of_forall all)
      refine Or.inr ⟨_,run.ignite x unburned,?_⟩
      intro v hv
      rcases Set.mem_insert_iff.mp hv with eq|old
      · subst v
        exact Set.mem_insert_of_mem _ (show wanted∈spread G B from Or.inl burnt)
      · exact Set.mem_insert_of_mem _ old
  · exact Or.inr ⟨_,run.ignite wanted burnt,Set.Subset.rfl⟩

private theorem close_or_predecessor (conn : G.Connected) (a v : V) (r : ℕ)
    (h : G.dist a v≤r+1) :
    G.dist a v≤r ∨ ∃ x,G.dist a x≤r ∧ G.Adj x v := by
  obtain ⟨p,hp⟩ := conn.exists_walk_length_eq_dist v a
  rw [G.dist_comm] at hp
  cases p with
  | nil => left; simp
  | @cons v x a adj q =>
    right
    have t := G.dist_le q.reverse
    simp only [Walk.length_reverse] at t
    simp only [Walk.length_cons] at hp
    exact ⟨x,by omega,adj.symm⟩

private theorem realize (conn : G.Connected) {k : ℕ} (c : Fin k → V) :
    FinishesBy G k ∨ ∃ B,State G k B ∧ ∀ i v,G.dist (c i) v≤ i.val → v∈B := by
  induction k with
  | zero =>
    exact Or.inr ⟨∅,.start,fun i => Fin.elim0 i⟩
  | succ k ih =>
    rcases ih (fun i => c i.succ) with ⟨t,ht,done⟩|⟨B,run,covered⟩
    · exact Or.inl ⟨t,by omega,done⟩
    rcases next_or_done run (c 0) with eq|⟨C,step,keep⟩
    · exact Or.inl ⟨k,by omega,eq ▸ run⟩
    refine Or.inr ⟨C,step,fun i => Fin.cases ?_ (fun j => ?_) i⟩
    · intro v near
      have eq := (conn (c 0) v).dist_eq_zero_iff.mp (Nat.le_zero.mp near)
      exact keep (Set.mem_insert_iff.mpr (Or.inl eq.symm))
    · intro v near
      rcases close_or_predecessor conn (c j.succ) v j.val near with old|⟨w,reach,adj⟩
      · exact keep (Set.mem_insert_of_mem _ (show v∈spread G B from Or.inl (covered j v old)))
      · exact keep (Set.mem_insert_of_mem _ (show v∈spread G B from Or.inr ⟨w,covered j w reach,adj⟩))

private theorem state_covered (conn : G.Connected) {k : ℕ} {B : Set V} (run : State G k B) :
    ∃ c : Fin k → V, ∀ v∈B,∃ i,G.dist (c i) v≤ i.val := by
  induction run with
  | start => exact ⟨Fin.elim0,fun _ h => False.elim h⟩
  | @ignite t B prev x fresh ih =>
    obtain ⟨c,hc⟩ := ih
    let c' : Fin (t+1) → V := Fin.cases x c
    refine ⟨c',?_⟩
    intro v hv
    rcases Set.mem_insert_iff.mp hv with rfl|h
    · exact ⟨0,by simp [c']⟩
    rcases h with inside|⟨w,inside,adj⟩
    · obtain ⟨i,hi⟩ := hc v inside
      exact ⟨i.succ,show G.dist (c i) v≤ i.val+1 from hi.trans (Nat.le_succ _)⟩
    · obtain ⟨i,hi⟩ := hc w inside
      have tri := conn.dist_triangle (u:=c i) (v:=w) (w:=v)
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr adj] at tri
      exact ⟨i.succ,show G.dist (c i) v≤ i.val+1 by omega⟩

/-- The ascending-radius cover used in the proof is equivalent to legal
chronological burning in at most k rounds on every connected graph. The
radius i belongs to the source lit i rounds before the last round. -/
theorem burnsWithin_iff_finishesBy (conn : G.Connected) (k : ℕ) :
    BurnsWithin G k ↔ FinishesBy G k := by
  constructor
  · rintro ⟨c,cover⟩
    rcases realize conn c with done|⟨B,run,h⟩
    · exact done
    have eq : B=Set.univ := Set.eq_univ_of_forall (fun v => by
      obtain ⟨i,hi⟩ := cover v
      exact h i v hi)
    exact ⟨k,le_rfl,eq ▸ run⟩
  · rintro ⟨t,tk,run⟩
    obtain ⟨c,cover⟩ := state_covered conn run
    let center (i : Fin k) := if h : i.val<t then c ⟨i.val,h⟩ else Classical.choice conn.nonempty
    refine ⟨center,fun v => ?_⟩
    obtain ⟨i,h⟩ := cover v (Set.mem_univ v)
    refine ⟨i.castLE tk,?_⟩
    change G.dist (if h : i.val<t then c ⟨i.val,h⟩ else Classical.choice conn.nonempty) v ≤ i.val
    rw [dif_pos i.isLt]
    exact h


/-- The minimum number of rounds until every vertex is burning. -/
noncomputable def burningNumber (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | FinishesBy G k}

theorem finishesBy_card [Fintype V] (conn : G.Connected) : FinishesBy G (Fintype.card V) := by
  apply (burnsWithin_iff_finishesBy conn _).mp
  let e := Fintype.equivFin V
  exact ⟨e.symm,fun v => ⟨e v,by simp⟩⟩

/-- On a finite connected graph, an upper bound for the conventional burning
number is exactly the ball-cover predicate used in the main theorem. -/
theorem burningNumber_le_iff [Fintype V] (conn : G.Connected) (k : ℕ) :
    burningNumber G≤k ↔ BurnsWithin G k := by
  have attainable : ({n : ℕ | FinishesBy G n} : Set ℕ).Nonempty :=
    ⟨Fintype.card V,finishesBy_card conn⟩
  rw [burnsWithin_iff_finishesBy conn k]
  constructor
  · intro h
    obtain ⟨t,tm,done⟩ := (Nat.sInf_mem attainable : FinishesBy G (burningNumber G))
    exact ⟨t,tm.trans h,done⟩
  · intro done
    exact Nat.sInf_le (s := {n : ℕ | FinishesBy G n}) done

end BurningProcess
end GraphBurningProbe

#print axioms GraphBurningProbe.BurningProcess.burnsWithin_iff_finishesBy

#print axioms GraphBurningProbe.BurningProcess.burningNumber_le_iff
