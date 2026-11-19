import BurningWeightedSharp
import BurningScaleGain
import BurningBandTests

open SimpleGraph Set Finset
open GraphBurning.MetricRealization GraphBurning.OptimalSplit
open GraphBurning.BudgetDiscretization GraphBurning.ConcentrationReplacement
open GraphBurning.SharpConcentration
open scoped Classical

namespace GraphBurning.BandTests

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}
variable (tree : G.IsTree) (base : V) (w : Sym2 V → ℝ)
variable (positive : ∀ e ∈ G.edgeSet, 0 < w e) (nt : G.edgeSet.Nonempty)

local notation "Y" => Tree.ambientSpace tree w positive base
local notation "L" => (∑ e ∈ G.edgeFinset, w e)

/-- Embed the whole realized weighted tree in itself. -/
noncomputable def rootPiece : WeightedChild.Piece Y :=
  ⟨{ V := V, G := G, tree := tree, root := base, weight := w, positive := positive
     toParent := id, iso := isometry_id },nt⟩

include nt in
theorem ordinary_weighted {r : ℝ} (rp : 0 < r) (scale : 2*r ≤ L) :
    Ordinary Y r L := by
  letI : Nonempty Y := ⟨vertex _ base⟩
  apply ordinary_iff.mpr
  intro X _ point weight wn
  exact sharp_weighted_tree tree base w positive nt rp scale point weight wn

/-- When the larger cutoff exceeds half of the optimal split size, it
inherits a strict finite-demand coefficient from one fixed smaller scale. -/
theorem improved_of_small_cut {r : ℝ}
    (lower : (rootPiece tree base w positive nt).splitLength/2 < r)
    (strict : 2*r < L) :
    ∃ s, 0 < s ∧ s ≤ (rootPiece tree base w positive nt).splitLength/2 ∧
      (Improved Y s L → Improved Y r L) := by
  let C := rootPiece tree base w positive nt
  letI : Nonempty Y := ⟨vertex _ base⟩
  have Lp : 0 < L := C.length_pos
  have cap : C.splitLength ≤ 2*L/3 :=
    ((Tree.model tree w positive nt).optimal_bounds C.cut_spec).2
  obtain ⟨a,an,ac12,acut,one,two⟩ := (weightedDecomposition Y).local_family C
  obtain ⟨s,sp,sc,k,kp,tr⟩ := positive_scale_transfer Lp an ac12 acut lower strict
  refine ⟨s,sp,sc,?_⟩
  rintro ⟨b,_,bL,local_test⟩
  obtain ⟨c,cn,cL,transfer⟩ := tr.improved_coefficient Lp sp sc kp bL
  refine ⟨c,cn,cL,ordinary_iff.mpr ?_⟩
  intro X _ point weight wn
  let m := demandMass weight
  let f := metricConcentration point weight
  have mn : 0 ≤ m := Finset.sum_nonneg fun x _ => wn x
  have identity (x : X) : point x ∈ C.val.carrier := ⟨point x,rfl⟩
  have cover : LocalCoverTest L a m f := by
    constructor
    · intro q hq
      obtain ⟨z,covers⟩ := one q hq
      exact cover_mass_one point weight wn q z fun x _ => covers (point x) (identity x)
    · intro q qn qc
      obtain ⟨z,t,covers⟩ := two q qn qc
      exact cover_mass_two point weight wn _ _ z t fun x _ => covers (point x) (identity x)
  have low (q : ℝ) (qp : 0 < q) (qc : q ≤ C.splitLength/2) :
      0 ≤ defect L m f q := by
    apply sub_nonneg.mpr
    exact sharp_weighted_tree tree base w positive nt qp (by linarith only [cap,qc,Lp])
      point weight wn
  have small := ordinary_iff.mp local_test X point weight wn
  exact transfer m mn f (metricConcentration_mono point weight wn) cover low small

end GraphBurning.BandTests

#print axioms GraphBurning.BandTests.improved_of_small_cut
