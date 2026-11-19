# Lean proof of the exact large-order graph-burning bound

[GraphBurning.lean](GraphBurning.lean) proves `GraphBurningProbe.sufficientlyLargeGraphBound`.
There is an integer threshold `N` such that every finite connected graph of
order `n ≥ N` can be burned in at most `⌈√n⌉` rounds.
The theorem `GraphBurningProbe.sufficiently_large_burningNumber`
states the same bound for the minimum number of rounds in the
chronological process. [BurningProcess.lean](BurningProcess.lean)
connects the ball-cover characterization to legal runs, with a new
unburned vertex ignited each round until completion.

## Build and audit

Run `lake --no-cache --wfail build` in this directory. The package pins
Lean v4.32.0 in [lean-toolchain](lean-toolchain) and mathlib v4.32.0 in
[lakefile.toml](lakefile.toml). [lake-manifest.json](lake-manifest.json)
records the exact dependency revisions. The 281-module aggregate passed
this build against the pinned checkouts.

The final three `#print axioms` commands in [GraphBurning.lean](GraphBurning.lean)
audit the dense square-order bound, the large-order graph theorem, and
the statement for the burning number. Each reports exactly
`propext`, `Classical.choice`, and `Quot.sound`. The proof establishes
existence of a threshold.

## Checked results

- [BurningPadding.lean](BurningPadding.lean) reduces to square order.
  [BurningChainSkeleton.lean](BurningChainSkeleton.lean) finds a long path
  whose internal vertices have degree two when \(4\ell\le M\).
  [BurningChainShortening.lean](BurningChainShortening.lean) verifies
  its replacement by an edge, including the resulting order \((M-1)^2\),
  preservation of the leaf count, and transfer of a smaller cover.
  The descent allows [GraphBurning.lean](GraphBurning.lean) to derive the
  headline statement from the many-leaf covering case.
- [BurningOddPartition.lean](BurningOddPartition.lean) gives the exact
  assignment of odd capacities to any fixed number of sufficiently long
  paths at square order. Its greedy parity step
  [BurningOddSpare.lean](BurningOddSpare.lean) leaves a bounded even gap,
  then the reserved switches fill it exactly.
- [BurningBoundedLeafCover.lean](BurningBoundedLeafCover.lean) applies
  the partition when bounded connected parts are attached to the ends of
  the paths. [BurningLeafThreshold.lean](BurningLeafThreshold.lean)
  chooses a gap between short and long chain lengths, with a prescribed reserve
  in each half of a long interior. [BurningOrientedPaths.lean](BurningOrientedPaths.lean)
  verifies the split, and [BurningChainLayout.lean](BurningChainLayout.lean)
  distributes a supplied layout of cores and long chains using only one split.
  [BurningTerminalPaths.lean](BurningTerminalPaths.lean) proves the edge
  partition into maximal chains, the disjointness of chain interiors,
  and a bound on the number of chains in terms of the number of leaves.
  [BurningCoreQuotient.lean](BurningCoreQuotient.lean) shows that deleting long
  chain interiors leaves connected cores whose quotient is a tree.
  [BurningCoreAccounting.lean](BurningCoreAccounting.lean) counts the
  vertices of the cores and the deleted interiors and bounds each core's order.
  [BurningCoreCover.lean](BurningCoreCover.lean) uses these results to prove
  the bounded-leaf case for all sufficiently large orders.
- [BurningTwoBalls.lean](BurningTwoBalls.lean) proves the two-ball lemma
  using opposite placements along a diameter. [BurningRemainderLabels.lean](BurningRemainderLabels.lean)
  chooses a pair of labels avoiding previous labels and multiples of eight.
  [BurningRankedPacking.lean](BurningRankedPacking.lean) verifies the
  finite packing-to-hitting-set argument under its local intersection condition.
  [BurningTripodGuards.lean](BurningTripodGuards.lean) checks that incident
  edges at a minimum-depth vertex supply that condition for connected
  edge sets in a tree. [BurningTripodDegree.lean](BurningTripodDegree.lean)
  bounds the number of such edges for a tripod by three.
  [BurningTwoBalls.lean](BurningTwoBalls.lean) also shows that the absence
  of a tripod of arm length \(h+1\) forces every vertex to lie within
  distance \(h\) of a longest path.
  [BurningTripodPacking.lean](BurningTripodPacking.lean) combines these
  results to cut the tree into components within distance \(h\) of
  their diameter paths. [BurningForestComponents.lean](BurningForestComponents.lean)
  bounds the number of components. [BurningShortSpines.lean](BurningShortSpines.lean)
  gives a greedy cover of the paths, which
  [BurningShortDiameter.lean](BurningShortDiameter.lean) uses to rule out
  the short-total-diameter case of the sparse proof.
- [BurningFiniteBudget.lean](BurningFiniteBudget.lean) proves the finite
  weighted-demand criterion for a fractional cover subject to radius-group
  budgets. For tree balls it yields a law on covers with expected group
  counts within budget, using [BurningNestedRounding.lean](BurningNestedRounding.lean).
  [BurningRadiusMatching.lean](BurningRadiusMatching.lean) assigns distinct
  integer radii once the counts and strict upper tails have been bounded.
  [BurningBudgetDiscretization.lean](BurningBudgetDiscretization.lean)
  derives a distribution of integer-radius tree-ball covers from a
  concentration integral for probability masses on a finite demand set.
  The distribution bounds the expected total number of balls and each
  strict upper tail simultaneously.
- [BurningFourthMoment.lean](BurningFourthMoment.lean) proves a positive
  probability of controlling the total count and summable bounds on
  threshold failures for independent bounded groups.
  [BurningMomentSelection.lean](BurningMomentSelection.lean) gives
  a simultaneous outcome by a finite union bound.
  [BurningMatchingThresholds.lean](BurningMatchingThresholds.lean)
  converts the middle-threshold counts into a matching to integer radii.
  [BurningProbabilisticMatching.lean](BurningProbabilisticMatching.lean)
  combines the estimates, selection, and matching for independent
  bounded groups satisfying the expected-count and upper-tail tests.

- [BurningForestSpines.lean](BurningForestSpines.lean) projects the cut
  endpoints onto diameter paths and uses [BurningMarkedSpines.lean](BurningMarkedSpines.lean)
  to find disjoint long spines. The retained length in a sparse
  counterexample exceeds \((1-2\cdot10^{-6})M^2\). Every spine has an
  unmarked margin of length \(2M\) at either end.
- [BurningTreePieces.lean](BurningTreePieces.lean) partitions the edges of
  a tree with at least \(a\) edges into subtrees of size \(a\) through
  \(3a-2\). The proof recursively splits the tree at an edge and merges a
  small root component into an incident piece.
- [BurningSparseCapacity.lean](BurningSparseCapacity.lean) verifies the
  capacity surplus and the reservation of small repair labels.
  [BurningInitialBlocks.lean](BurningInitialBlocks.lean) forms the initial
  blocks and reserves three complementary pairs per spine.
  [BurningSpineAllocation.lean](BurningSpineAllocation.lean) constructs
  the fixed-order allocation with per-spine error at most 16, using
  the disjoint exchange supply in
  [BurningComplementaryPairs.lean](BurningComplementaryPairs.lean).
  [BurningBranchRepair.lean](BurningBranchRepair.lean) checks the local
  margin condition for branch coverage and the finite averaging argument
  from pointwise cut bounds to the number of repairs.
- [BurningCoverConditioning.lean](BurningCoverConditioning.lean) preserves
  the expected count and controls the strict tails after conditioning.
  [BurningIndependentRequests.lean](BurningIndependentRequests.lean)
  derives the matching from the local expected bounds on independently
  sampled covers with almost-sure count and radius bounds.
- [BurningStarTerminal.lean](BurningStarTerminal.lean) proves a stronger
  line concentration inequality for finite demands and verifies the
  terminal skew calculation given the tour and overlap estimates.
  [BurningStarOverlap.lean](BurningStarOverlap.lean) proves the simultaneous
  three-terminal witness from segment interpolation and the four-point
  inequality. [BurningTreeFourPoint.lean](BurningTreeFourPoint.lean)
  verifies that inequality for the actual path distances on finite
  weighted trees, as well as vertex gates at integer distances.

- [BurningSpineRemainder.lean](BurningSpineRemainder.lean) proves that each
  attachment is a tree of height at most \(h\), and that every component
  of the induced remainder contains a path of length \(2M\).
  [BurningSpineAccounting.lean](BurningSpineAccounting.lean) proves the
  exact edge decomposition and classifies original leaves into remainder
  leaves, spine endpoints and nonroot attachment leaves.
  [BurningRemainderForest.lean](BurningRemainderForest.lean) proves the
  forest cover and its capacity saving.
  [BurningSparseRemainderBridge.lean](BurningSparseRemainderBridge.lean)
  applies the cover to the induced remainder and gives the resulting
  unused-label surplus. [BurningBranchHeight.lean](BurningBranchHeight.lean)
  verifies the bound for endpoint extensions.
- [BurningCutBlocks.lean](BurningCutBlocks.lean) bounds the probability that
  a fixed coordinate is an internal boundary in the actual concatenated
  intervals of a block arrangement. The estimate holds even with every
  pair orientation fixed. [BurningCutRepair.lean](BurningCutRepair.lean)
  applies it to a common outcome across spines and obtains the required
  bound on the number of repairs.
- [BurningMetricRealization.lean](BurningMetricRealization.lean) constructs
  the compact metric realization of a finite weighted tree. It preserves
  vertex distances, has isometric real segments, and satisfies the
  four-point property at every point. For unit edges it connects a
  finite-demand integral test to the discrete cover law.
  [BurningTerminalTour.lean](BurningTerminalTour.lean) constructs the
  continuous terminal tour and bounds the first-visit time of every
  point in the realization.

- [BurningAssignedRows.lean](BurningAssignedRows.lean) constructs actual
  labeled rows after the exchanges. Every label is accounted for with
  its original multiplicity and every row is within 16 of its target.
  [BurningSpineAugmentation.lean](BurningSpineAugmentation.lean) checks
  the coordinate map from an extended and padded spine back to the
  original tree. The map does not increase distances.

- [BurningAttachmentAccounting.lean](BurningAttachmentAccounting.lean)
  counts the actual attachment edges and bounds the original leaf count in
  terms of the remainder, attachment leaves, and spine endpoints.
  [BurningSparseUniformCase.lean](BurningSparseUniformCase.lean) covers
  every attachment by enlarging the spine radii when the attachment edge
  count pays for those enlargements.
- [BurningSparseSmallBudget.lean](BurningSparseSmallBudget.lean) prepares
  the budgets for the other attachment case.
  [BurningPlanTiles.lean](BurningPlanTiles.lean) verifies the cut bound for
  the shuffled rows used in the cover.
  [BurningSparseSampleGeometry.lean](BurningSparseSampleGeometry.lean)
  verifies the endpoint and interior margins, and
  [BurningSampledSpineCover.lean](BurningSampledSpineCover.lean) selects
  one common arrangement and assigns distinct repair radii.
  [BurningSparseCase.lean](BurningSparseCase.lean) concludes the sparse
  square-order case.
- [BurningEqualTerminal.lean](BurningEqualTerminal.lean) proves the
  integrated concentration gain for demands of equal mass on the
  terminal subtrees under its routing and length hypotheses. It derives
  the order of the terminals and the separation estimate from a tour
  of their hull.

- [BurningFiniteTreeDemand.lean](BurningFiniteTreeDemand.lean) identifies
  the finite-demand concentration with the maximum mass of a set with
  pairwise distances at most twice the radius. This gives direct
  comparisons under perturbation of the distances.
  [BurningConcentrationReplacement.lean](BurningConcentrationReplacement.lean)
  verifies the scalar step that combines interval averages with estimates
  at smaller radii, including the transfer of a strict improvement.
- [BurningOptimalSplit.lean](BurningOptimalSplit.lean) proves attainment
  and the three-group conclusion for optimal branch weights.
  [BurningWeightedBranches.lean](BurningWeightedBranches.lean) constructs
  the branch-weight model for finite trees with positive edge lengths.
- [BurningTerminalSubgraphs.lean](BurningTerminalSubgraphs.lean) constructs
  the tip hull and verifies the routing and length hypotheses for separated
  terminal subgraphs. The resulting equal-mass bound permits finite demand
  sites inside edges.
- [BurningRootedLimbBalls.lean](BurningRootedLimbBalls.lean) constructs the
  main and auxiliary balls for a single near-star piece and verifies an
  exact residual-radius formula when the limbs meet at a common hub.

- [BurningOptimalChildren.lean](BurningOptimalChildren.lean) gives
  actual optimal two- and three-child decompositions of weighted trees.
  This includes cuts in the interior of an edge and strict leaf loss
  for each child from the unbalanced split.
- [BurningWeightedSharp.lean](BurningWeightedSharp.lean) proves the
  sharp integral bound for finite nonnegative demands on every
  positively weighted finite tree. The local covering family
  [BurningWeightedDiameterFamily.lean](BurningWeightedDiameterFamily.lean)
  uses the diameter and one longest attached path.
  [BurningSharpConcentration.lean](BurningSharpConcentration.lean) uses
  the separation of the finitely many demand sites to stop the
  recursion at a positive length.
  [BurningUniformIntegerCover.lean](BurningUniformIntegerCover.lean)
  turns the integral bound into a distribution of discrete covers
  with the uniform bounds on the expected count and strict tails.
- [BurningStarStability.lean](BurningStarStability.lean) proves the
  endpoint comparison and uses a finite set of dyadic scales.
  [BurningStarCoverGeometry.lean](BurningStarCoverGeometry.lean) checks
  the cover inequalities and the relative error bounds for near-star
  arms.
- [BurningMixedStarSchedule.lean](BurningMixedStarSchedule.lean) assigns
  distinct integer radii for the positive and negative arm excess cases.
  [BurningTightTipPacking.lean](BurningTightTipPacking.lean) and
  [BurningDoubleLimbRow.lean](BurningDoubleLimbRow.lean) verify two
  balanced cases. [BurningShortPairSchedule.lean](BurningShortPairSchedule.lean)
  assigns the radii for an initial family of short pairs followed by an
  ordinary near-star tail.

- [BurningStarTerminalCuts.lean](BurningStarTerminalCuts.lean) constructs the
  terminal subtrees by cutting edges, and proves the profile comparison
  after moving and rebalancing the finite vertex demand.
- [BurningIntegerStarRegime.lean](BurningIntegerStarRegime.lean) combines
  the five finite integer-schedule alternatives into a burning cover
  of the whole graph once their geometric and numerical inputs hold.
  [BurningConcentrationGain.lean](BurningConcentrationGain.lean) gives
  a strict quantitative improvement when the weighted tree fits in
  one ball of radius smaller than the covering scale.

- [BurningMarkedPartitionBounds.lean](BurningMarkedPartitionBounds.lean)
  partitions a dense tree into connected edge-disjoint pieces of
  normalized lengths between H and 5H. The retained tripod count
  bounds the number of marked pieces from below.
  [BurningMarkedRealization.lean](BurningMarkedRealization.lean)
  embeds the pieces isometrically and verifies that their images
  cover the ambient metric tree.
- [BurningSkewIntegerCover.lean](BurningSkewIntegerCover.lean) converts
  the two-half skew test into a distribution of integer covers.
  [BurningDenseMatch.lean](BurningDenseMatch.lean) conditions and
  jointly matches the local covers, using the aggregate tail gain.
  [BurningMarkedCoefficientSavings.lean](BurningMarkedCoefficientSavings.lean)
  bounds the sum of the deficits of the least uniform coefficients
  in a dense counterexample, given a positive skew on marked pieces.
- [BurningAlmostSharpTrim.lean](BurningAlmostSharpTrim.lean)
  reduces a nearly sharp normalized tree to a core with boundedly
  many leaves and controls the removed length.
  [BurningUniformWeightStability.lean](BurningUniformWeightStability.lean)
  transports uniform finite-demand bounds under changes of edge
  weights on a fixed tree.
- [BurningSeparatedMetricTips.lean](BurningSeparatedMetricTips.lean)
  derives the near-star skew inequality from a packing of separated
  tips. [BurningLinearStarUnit.lean](BurningLinearStarUnit.lean)
  strengthens the geometric error bound using the ordinary
  coefficient deficit and gives a near-star piece in the integer
  representation used by the cover schedules.
- [BurningReplacementSurplus.lean](BurningReplacementSurplus.lean)
  constructs the final distinct-radius cover from the unordered
  piece models, their length bounds, and the exceptional trees.
  It handles both surplus signs and the balanced case.
- [BurningTripodStages.lean](BurningTripodStages.lean) verifies the
  finite scale descent and the local concentration gain used in
  the classification of weighted tripods.

- [BurningWeightedClassification.lean](BurningWeightedClassification.lean)
  proves the concentration classification for every positive-weight finite
  tree with at least three leaves, at any positive cutoff at most half
  its total length. All these trees have positive skew. The ordinary
  coefficient has a strict saving or the tree has a packing with the
  extremal separation and length.
  [BurningThreeLeafScaled.lean](BurningThreeLeafScaled.lean) proves
  the base case at every cutoff. [BurningSkewInduction.lean](BurningSkewInduction.lean)
  lifts the large-split argument through suppression of degree-two vertices
  and handles the smaller cutoffs.
- [BurningScaleGain.lean](BurningScaleGain.lean) transfers a fixed positive
  surplus from a smaller cutoff. [BurningBandTests.lean](BurningBandTests.lean)
  combines concentration tests under overlapping covers.
  [BurningSkewPair.lean](BurningSkewPair.lean) and
  [BurningUnbalancedSkew.lean](BurningUnbalancedSkew.lean) apply the combination
  rule to two- and three-piece weighted-tree decompositions.
- [BurningBoundedTreeLimit.lean](BurningBoundedTreeLimit.lean)
  suppresses degree-two chains, extracts a subsequence with a fixed finite
  topology, and contracts zero-weight edges in the limit. Total lengths
  converge and the entire metric realizations converge in the sense of
  correspondences with distortion tending to zero.
  [BurningCompactPacking.lean](BurningCompactPacking.lean) gives a uniform
  smaller-radius cover or a limiting packing.
  [BurningContinuumPackingRigidity.lean](BurningContinuumPackingRigidity.lean)
  shows that the limiting packing forces equality in the length bound and
  a ball of the stated radius covering the whole realization.
  [BurningSmallCutSkew.lean](BurningSmallCutSkew.lean) combines these
  ideas to prove a strict gain for a small optimal split, given skew at
  every permitted smaller scale and strict slack in the length bound.
  [BurningBalancedBranchTriple.lean](BurningBalancedBranchTriple.lean)
  turns a balanced split at a branching vertex into three smaller trees.
  [BurningBalancedTerminalEdge.lean](BurningBalancedTerminalEdge.lean)
  identifies the long terminal edge when a balanced edge split retains
  all leaves.
- [BurningPackedStarModels.lean](BurningPackedStarModels.lean) constructs
  the replacement trees and their integer errors from coarse metric
  packings, preserving the exact edge counts.
  [BurningRecoveredArmCount.lean](BurningRecoveredArmCount.lean) proves the
  upper arm count. [BurningReverseArmCount.lean](BurningReverseArmCount.lean)
  proves an interval-cover alternative that bounds the lower arm count.
  [BurningArmCountWindow.lean](BurningArmCountWindow.lean) applies both
  bounds at square order and constructs the exceptional cover budget.
  [BurningCoarseArmWindow.lean](BurningCoarseArmWindow.lean) extracts
  the interval endpoints and covers from metric approximation to intervals.

- [BurningNearSharpCompactness.lean](BurningNearSharpCompactness.lean)
  controls the length lost by trimming and proves subsequential metric
  convergence for the original pieces.
  [BurningUniformMarkedSkew.lean](BurningUniformMarkedSkew.lean)
  proves one positive skew parameter for the marked pieces.
  [BurningDenseSquarePartition.lean](BurningDenseSquarePartition.lean)
  yields an actual partition of a putative dense counterexample with a
  uniform bound on the sum of coefficient deficits.
- [BurningDenseShapeGroups.lean](BurningDenseShapeGroups.lean)
  gives the star and interval models and bounds the number of exceptional
  pieces. [BurningCleanedSequence.lean](BurningCleanedSequence.lean)
  selects a single separation rank before the final radius shift.
  [BurningFinalCleanedSequence.lean](BurningFinalCleanedSequence.lean)
  applies the final integer schedule. [BurningDenseActualRows.lean](BurningDenseActualRows.lean)
  excludes an unbounded sequence of dense counterexamples.
