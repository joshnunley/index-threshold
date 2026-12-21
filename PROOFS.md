# Proof map

Read the [declarations and definitions](evidence/statements.txt) alongside this map. The unrestricted development uses namespace `RateCut`. The boundary tests are in `Threshold` and linear repair is in `Threshold.Repair`.

## Endpoints

| Paper | Start here | Interpretation |
|---|---|---|
| §2, storage | [broadcast_iff](Threshold/RateOperational.lean) | Operational upper comparison iff arbitrarily near storage exponents exist |
| §2, extraction | [contract](Threshold/RateContract.lean) | Supply representatives, anchors and the two inequalities on feasible ranks. The old instance then admits storage at the old threshold |
| §3 | [Clones.equiv](Threshold/RateUnicast.lean), [Clones.frame](Threshold/RateClones.lean) | Integer comparison in both directions, and injectivity on a set of messages through each coordinate |
| §4 | [Half.down](Threshold/RateDiagonal.lean), [Half.lift](Threshold/RateDecode.lean) | Converse for the actual requests and encoder for any framed input |
| §§3–4 | [Board.sixToThree_iff](Threshold/RateBoard.lean) | Direct source at six and target at three, independent of the external hardness theorem |
| §§4–6 | [Board.integer_iff and integer_low](Threshold/RateThree.lean) | Arbitrary rational input, target at least three integral |
| §5 | [Site.down and low](Threshold/RateFractionLow.lean), [Site.up](Threshold/RateFractionLift.lean) | Converse and rank obstruction from the actual graph. An encoder on the prepared input lifts to this graph |
| §§5–6 | [Board.interior_iff](Threshold/RateInterior.lean), [Graph.shift_iff](Threshold/RateShift.lean) | Targets strictly between two and three, then arbitrary integer translation |
| Theorem 2, unrestricted comparison | [Board.universal_iff and universal_low](Threshold/RateUniversal.lean) | One graph for the two implications and the lower bound, with no assumed helper test or graph certificate |
| Theorem 1, positive algorithmic side | [aligned_iff](Threshold/Alignment.lean), [below_iff](Threshold/Small.lean) | Exact numerical comparison iff finite labeling at two, or the elementary test below two |
| §2, linear repair | [tolerance and cost](Threshold/Prices.lean) | Finite-dimensional repair given the explicit quantitative bounds |

## What the types mean

`Game I` is a predicate on a demand and a missing set J. Receivers with i in J are ignored. [Valid](Threshold/RateCover.lean) says that equal broadcasts and equality on the complement of J and i imply the same letter at i. [Broadcast G r](Threshold/RateOperational.lean) quantifies over every positive real tolerance and then over finite input and output types and a function. The alphabet has at least two letters. Cost is the logarithm of output cardinality in base input cardinality. Every admissible encoder uses one output for each broadcast value, allowing unused values. `Board` requires every message to be demanded. `Graph` instead specifies one missing set per message and excludes loops. The side information graph in the article uses the complementary convention.

A rational source m/b uses natural m and positive b. The target u/(v+1) uses coprime u and v+1, with 2(v+1) < u. The constructions use finite types and predicates, including noncomputable choices. The paper explains how the graph itself can be listed effectively. The theorem `universal_low` excludes every smaller operational bound. Use it with `universal_iff` to get equality. This does not assert a minimizing finite block.

## Why the converse gives actual codes

1. [Storage](Threshold/RateStorage.lean) and [translation covering](Threshold/RateCover.lean) prove the two sides of storage duality with repetition and a covering loss tending to zero. [Regularization](Threshold/RateRegular.lean) compares original fibers of all projections on a retained class. [Log volumes](Threshold/RateVolume.lean), [compactness](Threshold/RateLimit.lean) and [rank conversion](Threshold/RateRank.lean) provide a rank function for the converse. No assumption of entropic duality is used.
2. The hypothesis `Payload` in [RateContract](Threshold/RateContract.lean) is exactly the bound on total rank over T and the lower bound on each representative's increment given T and the missing representatives. [Slicing](Threshold/RateSlice.lean) fixes the complementary coordinates and bounds all lists of possible letters. [Alphabet selection](Threshold/RateAlphabet.lean), [thinning](Threshold/RateThin.lean) and [trimming](Threshold/RateTrim.lean) produce a new exact storage set. Lean applies selection one coordinate at a time, losing at most a factor 2 per coordinate beyond alphabet compression. The paper uses one simultaneous selection with a single factor 2. Either constant disappears in the exponent.
3. [Clones](Threshold/RateClones.lean) reserves a position for every candidate missing set and gives unused positions the trivial receiver. This simplifies the finite type. The [random-table construction](Threshold/RateMask.lean) uses [finite counting](Threshold/RateTables.lean). Framed means local injectivity for every valid encoder. The construction proves this property rather than assuming it for arbitrary instances.
4. [Half tests](Threshold/RateHalf.lean) give the requests of the integer step. The [diagonal calculation](Threshold/RateDiagonal.lean) produces the extraction inequalities. The reverse direction applies the old encoder to input sums. It checks [the local tests](Threshold/RateProbes.lean) and [old demands](Threshold/RateSimulation.lean) separately.
5. [Fractional caps](Threshold/RateCap.lean) carry both a rank bound, including slack, and the extension of coordinate supports. [Composition](Threshold/RateBuild.lean) uses [rank propagation](Threshold/RateJoinRank.lean), [arms](Threshold/RateArms.lean) and [exchange](Threshold/RateExchange.lean). [Descent](Threshold/RateDescent.lean) constructs the unit numerator. [Attachment](Threshold/RatePattern.lean) gives one receiver per message. [The paths](Threshold/RateSites.lean) use n=b−1 steps, with n positive. The anchor walk has two steps. The [strict path bound](Threshold/RatePathRank.lean) and [tightness](Threshold/RateTight.lean) give the [payload](Threshold/RateFractionData.lean). The single-unicast input supplies one old request per endpoint. No clone construction is needed after this step.
6. [Layouts](Threshold/RateLayout.lean) specify actual positions and how demand differences are isolated, [arrangement](Threshold/RateArrange.lean) adds all cap positions, [bands](Threshold/RateBands.lean) exchange the two exterior blocks and [roof](Threshold/RateRoof.lean) handles the anchors. Both sides of the comparison refer to the graph built with the same caps. [Copies](Threshold/RateRepeat.lean), [integer reduction](Threshold/RateIntegers.lean) and [fractional parts](Threshold/RatePartsQ.lean) connect the steps. Lean uses three extra isolates in the initial integral reduction and an optional final integer conversion in the integer branch. Those are comparison-preserving choices within the paper's construction.

## What remains outside Lean

The finite labeling at two assigns colors encoded as subsets. Enumerating those labels or using connected components is a written algorithmic observation. There is no formal Turing-machine reduction, LP solver, theorem on the numerical computability of strict excess, or import of the undecidability results at six and 71. The paper proves the stronger promise using extra contractions and a polymatroid filter.

For linear codes the [intersection repair](Threshold/Repair.lean) discards a sum of bad intersections and trims to common width. [Linear decoding](Threshold/Linear.lean) constructs a genuine linear map into the specified ambient space with exact receiver validity. [The dimension bound](Threshold/Prices.lean) assumes image widths at least (e−δ)t, total dimension at most (ke+δ)t and, per message, sum of intersection dimensions at most δt. The field can be arbitrary. Taking limits of column ranks, forming the anchor quotient, justifying these estimates, treating jointly varying fields and proving that the same graph admits the fieldwise lifts are written arguments.

The two [reports](evidence/) list endpoint dependencies and types. No computational verification of large external instances is needed. All counting or selection used in the unrestricted formal argument is proved in Lean.
